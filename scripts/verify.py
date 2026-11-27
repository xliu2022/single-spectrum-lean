#!/usr/bin/env python3
"""Build all sources, audit every declaration, and check the exact main theorem.

Default: genuine Lake builds, one project module at a time in dependency
order, with LEAN_NUM_THREADS=1. The exact audit/MainTheorem.lean must actually
exit 0 before main_theorem_proved can become true. Preparation modes run no
Lean and always leave proof-completion flags false.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
import tomllib

ROOT = Path(__file__).resolve().parents[1]
REPORTS = ROOT / "verification"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.35.0-rc2"
EXPECTED_LEAN_VERSION = "4.35.0-rc2"
EXPECTED_MATHLIB_REVISION = "065356127b1dc0016f66b7283ce0ce2c4055aa55"
ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
MAIN_AUDIT = "audit/MainTheorem.lean"
MAIN_AUDIT_SOURCE = """module

import SingleSpectrum
import Solution

example : SingleSpectrum.PaperMainStatement := SingleSpectrum.paper_main

#print axioms SingleSpectrum.paper_main
#print axioms SingleSpectrum.interval_in_closure_of_single_turan_densities
"""
AXIOM_PASS_MARKER = "SINGLE_SPECTRUM_AXIOM_AUDIT_PASS"


class VerificationError(RuntimeError):
    def __init__(self, message: str, exit_code: int = 1):
        super().__init__(message)
        self.exit_code = exit_code if exit_code > 0 else 1


def clean_lean_text(text: str) -> str:
    """Blank nested comments and strings, preserving positions and newlines."""
    out, i, depth = list(text), 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                out[i:i+2] = "  "
                depth, i = depth + 1, i + 2
            elif text.startswith("-/", i):
                out[i:i+2] = "  "
                depth, i = depth - 1, i + 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif text.startswith("/-", i):
            out[i:i+2] = "  "
            depth, i = 1, i + 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out[i:end] = " " * (end - i)
            i = end
        elif text[i] == '"':
            out[i] = " "
            i += 1
            while i < len(text):
                char = text[i]
                if char != "\n":
                    out[i] = " "
                i += 1
                if char == "\\" and i < len(text):
                    if text[i] != "\n":
                        out[i] = " "
                    i += 1
                elif char == '"':
                    break
        else:
            i += 1
    if depth:
        raise VerificationError("Unterminated Lean block comment in source inspection")
    return "".join(out)


def project_imports(path: Path) -> list[str]:
    result = []
    for line in clean_lean_text(path.read_text()).splitlines():
        match = re.match(r"^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+?)\s*$", line)
        if match:
            for name in match.group(1).split():
                if name == "SingleSpectrum" or name.startswith("SingleSpectrum."):
                    if not re.fullmatch(r"SingleSpectrum(?:\.[A-Za-z_][A-Za-z_0-9']*)*", name):
                        raise VerificationError(f"Unrecognized import in {path}: {name}")
                    result.append(name)
    return result


def module_path(name: str) -> Path:
    return ROOT / (name.replace(".", "/") + ".lean")


def project_modules() -> set[str]:
    return {"SingleSpectrum", "Solution"} | {
        p.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".")
        for p in (ROOT / "SingleSpectrum").rglob("*.lean")}


def dependency_order(modules: set[str]) -> list[str]:
    """Require full aggregate reachability; order dependencies before importers."""
    complete, active, result = set(), [], []

    def visit(name: str) -> None:
        if name in complete:
            return
        if name in active:
            raise VerificationError("Cyclic imports: " + " -> ".join(active + [name]))
        path = module_path(name)
        if name not in modules or not path.is_file():
            raise VerificationError(f"Missing imported project source: {name}")
        active.append(name)
        for dependency in sorted(set(project_imports(path))):
            visit(dependency)
        active.pop()
        complete.add(name)
        result.append(name)

    visit("SingleSpectrum")
    visit("Solution")
    omitted = modules - complete
    if omitted:
        raise VerificationError("Modules omitted from aggregate; run --refresh-aggregate:\n" +
                                "\n".join(sorted(omitted)))
    return result


def audit_imports(modules: set[str]) -> str:
    return "".join(f"import all {name}\n" for name in sorted(modules))


def refresh_aggregate() -> int:
    modules = project_modules()
    names = sorted(modules - {"SingleSpectrum", "Solution"})
    header = """/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
-- Generated by scripts/verify.py --refresh-aggregate.
-- Import coverage is not a successful build or a proof-completion claim.
module

"""
    (ROOT / "SingleSpectrum.lean").write_text(
        header + "".join(f"public import {name}\n" for name in names))
    audit = ROOT / "audit/AllAxioms.lean"
    source, count = re.subn(r"(?m)(?:^import all [^\n]+\n)+", audit_imports(modules),
                            audit.read_text())
    if count != 1:
        raise VerificationError("Expected one block of private-view imports in the axiom audit")
    audit.write_text(source)
    return len(modules)


def snapshot() -> dict[str, str]:
    """Track additions/removals as well as edits to the verification boundary."""
    files = {module_path(name) for name in project_modules()}
    files.update((ROOT / "audit").rglob("*.lean"))
    files.update(ROOT / name for name in [
        "Challenge.lean", "comparator.json", "formalization.yaml", "LICENSE",
        "scripts/verify.py", "lean-toolchain", "lakefile.toml", "lake-manifest.json"])
    return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(files) if p.is_file()}


def preflight(report: dict) -> list[str]:
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    requirements = [r for r in config.get("require", []) if r.get("name") == "mathlib"]
    packages = [p for p in manifest.get("packages", []) if p.get("name") == "mathlib"]
    if toolchain != EXPECTED_TOOLCHAIN:
        raise VerificationError(f"Toolchain pin changed: {toolchain!r}")
    if len(requirements) != 1 or requirements[0].get("rev") != EXPECTED_MATHLIB_REVISION:
        raise VerificationError("lakefile.toml does not pin the required Mathlib revision")
    if len(packages) != 1 or packages[0].get("rev") != EXPECTED_MATHLIB_REVISION:
        raise VerificationError("lake-manifest.json does not pin the required Mathlib revision")
    if (ROOT / MAIN_AUDIT).read_text() != MAIN_AUDIT_SOURCE:
        raise VerificationError(f"{MAIN_AUDIT} must be exactly the canonical typecheck program")
    if not (ROOT / "audit/AllAxioms.lean").is_file():
        raise VerificationError("Missing all-declaration axiom audit")
    modules = project_modules()
    audit_source = (ROOT / "audit/AllAxioms.lean").read_text()
    if audit_imports(modules) not in audit_source:
        raise VerificationError("Axiom audit imports are incomplete; run --refresh-aggregate")
    order = dependency_order(modules)
    prohibited = []
    for name in sorted(modules):
        path, text = module_path(name), module_path(name).read_text()
        for match in re.finditer(r"\b(?:sorry|admit|axiom|native_decide)\b", clean_lean_text(text)):
            line = text[:match.start()].count("\n") + 1
            prohibited.append(f"{path.relative_to(ROOT)}:{line}: {match.group()}")
    if prohibited:
        raise VerificationError("Prohibited proof escape/declaration:\n" + "\n".join(prohibited))
    report.update(lean_toolchain=toolchain, mathlib_revision=packages[0]["rev"],
                  project_modules=len(modules), aggregate_import_closure_complete=True,
                  build_order=order,
                  lean_source_lines=sum(len(module_path(n).read_text().splitlines()) for n in modules),
                  main_audit_source_sha256=hashlib.sha256(MAIN_AUDIT_SOURCE.encode()).hexdigest())
    return order


class VerificationRun:
    def __init__(self, mode: str):
        now = datetime.now(timezone.utc)
        run_id = now.strftime("%Y%m%dT%H%M%S.%fZ") + f"-{os.getpid()}"
        self.directory = REPORTS / "runs" / run_id
        self.directory.mkdir(parents=True)
        self.env = os.environ.copy()
        self.env["LEAN_NUM_THREADS"] = "1"
        self.report = dict(schema_version=2, run_id=run_id, started_at_utc=now.isoformat(),
            mode=mode, status="not_started", verification_passed=False, main_theorem_proved=False,
            main_typecheck_succeeded=False, all_axioms_audit_passed=False,
            aggregate_import_closure_complete=False, source_unchanged=False,
            allowed_axioms=ALLOWED_AXIOMS, environment_overrides={"LEAN_NUM_THREADS": "1"},
            build_strategy="one Lake project-module target per invocation, topological order; final full-aggregate rehash", commands=[])
        self.before = snapshot()
        self.report["source_sha256_before"] = self.before
        self.save()

    def save(self) -> None:
        contents = json.dumps(self.report, indent=2, ensure_ascii=False) + "\n"
        (self.directory / "report.json").write_text(contents)
        temporary = REPORTS / f"report.{os.getpid()}.tmp"
        temporary.write_text(contents)
        temporary.replace(REPORTS / "report.json")

    def command(self, args: list[str], label: str) -> Path:
        log = self.directory / f"{len(self.report['commands']) + 1:04d}-{label}.log"
        entry = dict(command=args, exit_code=None, log=log.relative_to(ROOT).as_posix(), status="running")
        self.report["commands"].append(entry)
        self.save()
        print("RUN " + " ".join(args), flush=True)
        started, process = time.monotonic(), None
        try:
            with log.open("w") as stream:
                process = subprocess.Popen(args, cwd=ROOT, env=self.env, stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT, text=True, errors="replace", start_new_session=True)
                assert process.stdout is not None
                for line in process.stdout:
                    stream.write(line)
                    stream.flush()
                    print(line, end="", flush=True)
                code = process.wait()
            entry.update(exit_code=code, status="passed" if code == 0 else "failed")
            if code:
                raise VerificationError(f"Command failed ({code}): {' '.join(args)}", code)
        except BaseException as exc:
            if process is not None and process.poll() is None:
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
            if entry["exit_code"] is None:
                entry.update(exit_code=process.returncode if process else None,
                             status="interrupted" if isinstance(exc, KeyboardInterrupt) else "failed")
            entry["error"] = str(exc)
            raise
        finally:
            entry["seconds"] = round(time.monotonic() - started, 3)
            self.save()
        return log

    def finish(self, success: bool, status: str, error: str | None = None) -> bool:
        after = snapshot()
        changes = sorted(p for p in self.before.keys() | after.keys() if self.before.get(p) != after.get(p))
        exact_main_command_passed = any(
            len(entry["command"]) == 5 and
            entry["command"][1:] == ["env", "lean", "-j1", MAIN_AUDIT] and
            entry["exit_code"] == 0 and entry["status"] == "passed"
            for entry in self.report["commands"])
        self.report.update(source_sha256_after=after, source_unchanged=not changes, source_changes=changes,
                           status=status, finished_at_utc=datetime.now(timezone.utc).isoformat())
        if error:
            self.report["error"] = error
        if changes:
            success = False
            self.report["status"] = "sources_changed_during_verification"
        passed = bool(success and self.report["mode"] == "verify" and
                      self.report["all_axioms_audit_passed"] and
                      self.report["main_typecheck_succeeded"] and
                      exact_main_command_passed and not changes)
        self.report["verification_passed"] = passed
        self.report["main_theorem_proved"] = passed
        self.save()
        return not changes


def run_verification(args: argparse.Namespace) -> int:
    if args.refresh_aggregate:
        count = refresh_aggregate()
        run = VerificationRun("refresh_aggregate")
        run.report["project_modules"] = count
        run.finish(False, "aggregate_refreshed_not_built")
        print(f"Generated imports for {count} modules. No Lean was run; main_theorem_proved=false.")
        return 0
    run = VerificationRun("preflight" if args.preflight_only else "verify")
    try:
        run.report["status"] = "preflight"
        order = preflight(run.report)
        run.save()
        if args.preflight_only:
            stable = run.finish(False, "preflight_passed_not_built")
            print(f"Preflight passed for {len(order)} modules. No Lean was run; main_theorem_proved=false.")
            return 0 if stable else 1
        run.report["status"] = "checking_toolchain"
        log = run.command([args.lake, "env", "lean", "--version"], "lean-version")
        version = log.read_text().strip()
        run.report["actual_lean_version"] = version
        if not re.search(r"\bversion\s+" + re.escape(EXPECTED_LEAN_VERSION) + r"(?:\b|[,)])", version):
            raise VerificationError("Actual Lean executable does not match the pinned toolchain")
        mathlib = ROOT / ".lake/packages/mathlib"
        log = run.command(["git", "-C", str(mathlib), "rev-parse", "HEAD"], "mathlib-revision")
        revision = log.read_text().strip()
        run.report["actual_mathlib_revision"] = revision
        if revision != EXPECTED_MATHLIB_REVISION:
            raise VerificationError("Actual Mathlib checkout does not match the pinned revision")
        log = run.command(["git", "-C", str(mathlib), "status", "--porcelain", "--untracked-files=no"], "mathlib-status")
        if log.read_text().strip():
            raise VerificationError("The pinned Mathlib checkout has tracked modifications")
        run.report["status"] = "building"
        for index, module in enumerate(order):
            run.command([args.lake, "--fail-fast", "build", f"+{module}:olean"],
                        f"build-{index + 1:04d}-{module}")
        run.command([args.lake, "--rehash", "--fail-fast", "build"], "lake-build")
        run.report["status"] = "auditing_axioms"
        log = run.command([args.lake, "env", "lean", "-j1", "audit/AllAxioms.lean"], "all-axioms")
        if AXIOM_PASS_MARKER not in log.read_text():
            raise VerificationError("Axiom audit exited without its required completion marker")
        run.report["all_axioms_audit_passed"] = True
        run.report["status"] = "checking_exact_main_theorem"
        if (ROOT / MAIN_AUDIT).read_text() != MAIN_AUDIT_SOURCE:
            raise VerificationError("Exact main-typecheck program changed before execution")
        run.command([args.lake, "env", "lean", "-j1", MAIN_AUDIT], "main-theorem")
        # Set only after the actual canonical typecheck command has exited zero.
        run.report["main_typecheck_succeeded"] = True
        if not run.finish(True, "verified"):
            raise VerificationError("Sources changed during verification; no completion is certified")
        print(f"Verified {len(order)} project modules, every declaration's axioms, and exact PaperMainStatement.")
        return 0
    except (VerificationError, OSError, ValueError, KeyboardInterrupt) as exc:
        run.finish(False, "interrupted" if isinstance(exc, KeyboardInterrupt) else "failed", str(exc))
        print(f"VERIFICATION FAILED: {exc}\nReport: {REPORTS / 'report.json'}", file=sys.stderr)
        return 130 if isinstance(exc, KeyboardInterrupt) else getattr(exc, "exit_code", 1)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--preflight-only", action="store_true", help="inspect sources and pins without Lean")
    mode.add_argument("--refresh-aggregate", action="store_true", help="regenerate all-source imports without Lean")
    parser.add_argument("--lake", default="lake", help="Lake executable from the pinned toolchain")
    args = parser.parse_args()
    REPORTS.mkdir(exist_ok=True)
    # This lock prevents concurrent instances of this driver. Independently
    # launched team/compiler jobs must also be finished before acceptance.
    with (REPORTS / "verify.lock").open("w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("Another verifier owns the build lock; no commands started.", file=sys.stderr)
            return 2
        return run_verification(args)


if __name__ == "__main__":
    sys.exit(main())
