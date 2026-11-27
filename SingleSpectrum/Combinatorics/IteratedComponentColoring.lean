/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.ComponentColoring

/-!
# Enlarging all cycle factors

An auxiliary ternary relation keeps track of already enlarged factors.  This
also handles the zero-coordinate induction base without incorrectly treating
the empty categorical product as a three-uniform hypergraph with edges.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

private theorem component_color_eq_aux {A V C : Type*} [DecidableEq V]
    {H : RGraph 3 V} (E : A → A → A → Prop)
    (hE : ∀ c, ∃ a b, E a b c) (F : A × V → C)
    (hprop : ∀ a b c, E a b c → ∀ u v w, {u,v,w} ∈ H.edges →
      F (a,u) = F (b,v) → F (c,w) = F (a,u))
    (hcopies : ∀ (copy : Embedding tightFiveCycle H) a b u v,
      F (a,copy u) = F (b,copy v))
    {u v : V} (h : H.CycleComponentRel u v) :
    u = v ∨ ∀ a b, F (a,u) = F (b,v) := by
  induction h with
  | refl u => exact Or.inl rfl
  | symm h ih =>
    rcases ih with rfl | hi
    · exact Or.inl rfl
    · exact Or.inr (fun a b => (hi b a).symm)
  | trans h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · exact ih₂
    rcases ih₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inr (fun a b => (h₁ a a).trans (h₂ a b))
  | cycle copy u v => exact Or.inr (fun a b => hcopies copy a b u v)
  | edge he h ih =>
    rcases ih with h | hi
    · exact ((triple_edge_distinct he).1 h).elim
    right
    intro a c
    obtain ⟨s,t,hst⟩ := hE c
    have hc := hprop s t c hst _ _ _ he (hi s t)
    exact (hi a t).trans ((hi s t).symm.trans hc.symm)

private theorem universal_components_color_eq_aux {A V C : Type*}
    [DecidableEq V] [Nontrivial V] {H : RGraph 3 V}
    (E : A → A → A → Prop) (hE : ∀ c, ∃ a b, E a b c) (F : A × V → C)
    (hprop : ∀ a b c, E a b c → ∀ u v w, {u,v,w} ∈ H.edges →
      F (a,u) = F (b,v) → F (c,w) = F (a,u))
    (hcopies : ∀ (copy : Embedding tightFiveCycle H) a b u v,
      F (a,copy u) = F (b,copy v)) (hcomponents : H.CycleComponentsUniversal)
    (a b : A) (u v : V) : F (a,u) = F (b,v) := by
  by_cases huv : u = v
  · subst v
    obtain ⟨w,hwu⟩ := exists_ne u
    rcases component_color_eq_aux E hE F hprop hcopies (hcomponents u w) with huw | hc
    · exact (hwu huw.symm).elim
    · exact (hc a a).trans (hc b a).symm
  · rcases component_color_eq_aux E hE F hprop hcopies (hcomponents u v) with h | hc
    · exact (huv h).elim
    · exact hc a b

universe u v w

/-- Simultaneous enlargement of any finite family of cycle factors.  The
auxiliary relation has no isolated vertices, and equality of two colors on an
ordered product edge forces the third. -/
theorem monochromatic_cycle_products_extend {C : Type w} :
    ∀ n (V : Fin n → Type u) [∀ i, DecidableEq (V i)] [∀ i, Nontrivial (V i)]
      (H : ∀ i, RGraph 3 (V i)),
      (∀ i, (H i).CycleComponentsUniversal) → (∀ i, (H i).NoIsolatedVertices) →
      ∀ (A : Type v) (E : A → A → A → Prop),
      (∀ c, ∃ a b, E a b c) →
      ∀ F : A × (∀ i, V i) → C,
      (∀ p q r, E p.1 q.1 r.1 →
        (∀ i, {p.2 i,q.2 i,r.2 i} ∈ (H i).edges) → F p = F q → F r = F p) →
      (∀ (copies : ∀ i, Embedding tightFiveCycle (H i)) a b
        (s t : Fin n → Fin 5),
        F (a,fun i => copies i (s i)) = F (b,fun i => copies i (t i))) →
      ∀ a b x y, F (a,x) = F (b,y) := by
  intro n
  induction n with
  | zero =>
    intro V instD instN H hcomponents hno A E hE F hprop hseed a b x y
    let copies : ∀ i : Fin 0, Embedding tightFiveCycle (H i) := fun i => Fin.elim0 i
    let s : Fin 0 → Fin 5 := Fin.elim0
    have hs := hseed copies a b s s
    have hx : x = fun i => copies i (s i) := Subsingleton.elim _ _
    have hy : y = fun i => copies i (s i) := Subsingleton.elim _ _
    simpa only [hx,hy] using hs
  | succ n ih =>
    intro V instD instN H hcomponents hno A E hE F hprop hseed
    have hcopy (copy : Embedding tightFiveCycle (H 0)) :
        ∀ a b s t (x y : ∀ i : Fin n, V i.succ),
          F (a,Fin.cons (copy s) x) = F (b,Fin.cons (copy t) y) := by
      let E' : (A × Fin 5) → (A × Fin 5) → (A × Fin 5) → Prop :=
        fun p q r => E p.1 q.1 r.1 ∧ TightCycleTriple p.2 q.2 r.2
      have hE' : ∀ r, ∃ p q, E' p q r := by
        rintro ⟨c,z⟩
        obtain ⟨a,b,hab⟩ := hE c
        obtain ⟨s,t,hst⟩ := tightFiveCycle_twoCovered.noIsolatedVertices.exists_triple_ending z
        exact ⟨(a,s),(b,t),hab,hst⟩
      let F' : (A × Fin 5) × (∀ i : Fin n, V i.succ) → C :=
        fun p => F (p.1.1,Fin.cons (copy p.1.2) p.2)
      have hprop' : ∀ p q r, E' p.1 q.1 r.1 →
          (∀ i, {p.2 i,q.2 i,r.2 i} ∈ (H i.succ).edges) →
          F' p = F' q → F' r = F' p := by
        intro p q r haux hedges hcolor
        apply hprop _ _ _ haux.1 _ hcolor
        intro i
        refine Fin.cases ?_ (fun j => hedges j) i
        simpa using copy.toHom.map_mem haux.2
      have hseed' : ∀ (copies : ∀ i : Fin n, Embedding tightFiveCycle (H i.succ))
          a b (s t : Fin n → Fin 5),
          F' (a,fun i => copies i (s i)) = F' (b,fun i => copies i (t i)) := by
        intro copies a b s t
        let allCopies : ∀ i : Fin (n+1), Embedding tightFiveCycle (H i) := Fin.cons copy copies
        have hcons (z : Fin 5) (v : Fin n → Fin 5) :
            (fun i => allCopies i ((Fin.cons z v : Fin (n+1) → Fin 5) i)) =
              Fin.cons (copy z) (fun j => copies j (v j)) := by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i
        have hs := hseed allCopies a.1 b.1 (Fin.cons a.2 s) (Fin.cons b.2 t)
        simpa only [hcons] using hs
      have hrec := ih (fun i => V i.succ) (fun i => H i.succ)
        (fun i => hcomponents i.succ) (fun i => hno i.succ)
        (A × Fin 5) E' hE' F' hprop' hseed'
      intro a b s t x y
      exact hrec (a,s) (b,t) x y
    let Erest : (A × (∀ i : Fin n, V i.succ)) →
        (A × (∀ i : Fin n, V i.succ)) → (A × (∀ i : Fin n, V i.succ)) → Prop :=
      fun p q r => E p.1 q.1 r.1 ∧ ∀ i, {p.2 i,q.2 i,r.2 i} ∈ (H i.succ).edges
    have hErest : ∀ r, ∃ p q, Erest p q r := by
      rintro ⟨c,z⟩
      obtain ⟨a,b,hab⟩ := hE c
      choose s t hst using fun i => (hno i.succ).exists_triple_ending (z i)
      exact ⟨(a,s),(b,t),hab,hst⟩
    let Frest : (A × (∀ i : Fin n, V i.succ)) × V 0 → C :=
      fun p => F (p.1.1,Fin.cons p.2 p.1.2)
    have hproprest : ∀ a b c, Erest a b c → ∀ s t u,
        {s,t,u} ∈ (H 0).edges → Frest (a,s) = Frest (b,t) →
        Frest (c,u) = Frest (a,s) := by
      intro a b c haux s t u he hcolor
      apply hprop _ _ _ haux.1 _ hcolor
      intro i
      exact Fin.cases he (fun j => haux.2 j) i
    have hcopies : ∀ (copy : Embedding tightFiveCycle (H 0)) a b s t,
        Frest (a,copy s) = Frest (b,copy t) := by
      intro copy a b s t
      exact hcopy copy a.1 b.1 s t a.2 b.2
    intro a b x y
    have h := universal_components_color_eq_aux Erest hErest Frest hproprest hcopies
      (hcomponents 0) (a,Fin.tail x) (b,Fin.tail y) (x 0) (y 0)
    simpa only [Frest,Fin.cons_self_tail] using h

end SingleSpectrum
