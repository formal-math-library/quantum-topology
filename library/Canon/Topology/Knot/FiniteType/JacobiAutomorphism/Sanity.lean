import Canon.Topology.Knot.FiniteType.JacobiAutomorphism
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tests for `Jacobi.Diagram.Automorphism.IsAnti`

* First properties of graph automorphisms: they carry trivalent vertices to trivalent vertices
  and legs to legs, and at each trivalent vertex they either keep or reverse the cyclic order,
  never both; the identity is not an anti-automorphism.
* The tripod, one trivalent vertex with three legs: the automorphism given by a permutation of
  the legs is an anti-automorphism exactly when the permutation is odd; an automorphism that
  fixes the legs is not one.
* The tree with two trivalent vertices and four legs: exchanging the two legs at one vertex is
  an anti-automorphism, exchanging the legs at both vertices is not. The half-turn, which
  exchanges the two trivalent vertices, is not one; preceded by the exchange of the legs at one
  vertex it is one: there the cyclic order at a vertex is compared with the cyclic order at
  another vertex, its image.
* Composition: the composite reverses the cyclic order at `v` exactly when one of the two
  automorphisms does, the first at `v`, the second at the image of `v`; so for a finite diagram
  it is an anti-automorphism exactly when one of the two is.
* The strut, one edge joining two legs, has no anti-automorphism.
-/

namespace Jacobi.Diagram.AutomorphismSanity

open Sum

section General

variable {V L : Type*} {D : Diagram V L}

/-- The identity automorphism. -/
def refl (D : Diagram V L) : D.Automorphism where
  onVertex := Equiv.refl _
  onHalfEdge := Equiv.refl _
  vertexOf_onHalfEdge _ := rfl
  pair_onHalfEdge _ := rfl

/-- A half-edge at a leg is the half-edge of that leg. -/
theorem eq_inr_of_vertexOf {x : HalfEdge V L} {l : L} (h : vertexOf x = inr l) : x = inr l := by
  rcases x with ⟨v, i⟩ | m
  · exact absurd h (by simp [vertexOf])
  · simpa [vertexOf] using h

/-- A graph automorphism carries trivalent vertices to trivalent vertices. -/
theorem exists_onVertex_inl (φ : D.Automorphism) (v : V) : ∃ w, φ.onVertex (inl v) = inl w := by
  rcases h : φ.onVertex (inl v) with w | l
  · exact ⟨w, rfl⟩
  · have h0 := eq_inr_of_vertexOf ((φ.vertexOf_onHalfEdge (inl (v, 0))).trans h)
    have h1 := eq_inr_of_vertexOf ((φ.vertexOf_onHalfEdge (inl (v, 1))).trans h)
    have := φ.onHalfEdge.injective (h0.trans h1.symm)
    simp at this

/-- A graph automorphism carries legs to legs. -/
theorem exists_onVertex_inr (φ : D.Automorphism) (l : L) : ∃ m, φ.onVertex (inr l) = inr m := by
  rcases h : φ.onVertex (inr l) with w | m
  · have key : ∀ j : Fin 3, φ.onHalfEdge.symm (inl (w, j)) = inr l := fun j =>
      eq_inr_of_vertexOf (φ.onVertex.injective (by
        rw [← φ.vertexOf_onHalfEdge, Equiv.apply_symm_apply, h]; rfl))
    have := φ.onHalfEdge.symm.injective ((key 0).trans (key 1).symm)
    simp at this
  · exact ⟨m, rfl⟩

/-- The images of the three half-edges at a trivalent vertex `v` are the three half-edges at one
trivalent vertex `w`. -/
theorem exists_onHalfEdge_inl (φ : D.Automorphism) (v : V) :
    ∃ (w : V) (σ : Fin 3 → Fin 3), Function.Injective σ ∧
      ∀ i, φ.onHalfEdge (inl (v, i)) = inl (w, σ i) := by
  obtain ⟨w, hw⟩ := exists_onVertex_inl φ v
  have key : ∀ i, ∃ j, φ.onHalfEdge (inl (v, i)) = inl (w, j) := fun i => by
    have h := (φ.vertexOf_onHalfEdge (inl (v, i))).trans hw
    rcases hx : φ.onHalfEdge (inl (v, i)) with ⟨u, j⟩ | m
    · rw [hx] at h
      exact ⟨j, by rw [show u = w from inl_injective h]⟩
    · rw [hx] at h
      exact absurd h (by simp [vertexOf])
  choose σ hσ using key
  refine ⟨w, σ, fun i j hij => ?_, hσ⟩
  have := φ.onHalfEdge.injective ((hσ i).trans ((congrArg (fun k => (inl (w, k) : HalfEdge V L))
    hij).trans (hσ j).symm))
  simpa using this

/-- At each trivalent vertex a graph automorphism either reverses the cyclic order or keeps it:
it reverses it exactly when the image of the next half-edge is not always the next of the
image. -/
theorem reversesAt_iff_not_next (φ : D.Automorphism) (v : V) :
    φ.ReversesAt v ↔
      ¬ ∀ i : Fin 3, φ.onHalfEdge (inl (v, i + 1)) = next (φ.onHalfEdge (inl (v, i))) := by
  obtain ⟨w, σ, hσ, h⟩ := exists_onHalfEdge_inl φ v
  have key : ∀ σ : Fin 3 → Fin 3, Function.Injective σ →
      ((∀ i, σ (i + 1) + 1 = σ i) ↔ ¬ ∀ i, σ (i + 1) = σ i + 1) := by decide
  simp only [Automorphism.ReversesAt, h, next, inl.injEq, Prod.mk.injEq, true_and]
  exact key σ hσ

/-- The identity reverses no cyclic order, so it is not an anti-automorphism. -/
theorem not_isAnti_refl (D : Diagram V L) : ¬ (refl D).IsAnti := by
  have h : IsEmpty {v : V // (refl D).ReversesAt v} := ⟨fun ⟨v, hv⟩ => by
    have := hv 0
    simp [refl, next] at this⟩
  simp [Automorphism.IsAnti, Nat.card_of_isEmpty]

/-- A diagram without trivalent vertices has no anti-automorphism. -/
theorem not_isAnti_of_isEmpty [IsEmpty V] (φ : D.Automorphism) : ¬ φ.IsAnti := by
  simp [Automorphism.IsAnti, Nat.card_of_isEmpty]

/-- The number of reversed vertices, counted in a finite type of vertices. -/
theorem isAnti_iff_card_filter [Fintype V] [DecidableEq V] [DecidableEq L]
    (φ : D.Automorphism) : φ.IsAnti ↔ Odd (Finset.univ.filter fun v => ∀ i : Fin 3,
      next (φ.onHalfEdge (inl (v, i + 1))) = φ.onHalfEdge (inl (v, i))).card := by
  unfold Automorphism.IsAnti Automorphism.ReversesAt
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The composite of two graph automorphisms, `φ` first. -/
def comp (φ ψ : D.Automorphism) : D.Automorphism where
  onVertex := φ.onVertex.trans ψ.onVertex
  onHalfEdge := φ.onHalfEdge.trans ψ.onHalfEdge
  vertexOf_onHalfEdge x := by
    rw [Equiv.trans_apply, Equiv.trans_apply, ψ.vertexOf_onHalfEdge, φ.vertexOf_onHalfEdge]
  pair_onHalfEdge x := by
    rw [Equiv.trans_apply, Equiv.trans_apply, ψ.pair_onHalfEdge, φ.pair_onHalfEdge]

/-- The cyclic order at `v` against the cyclic order at its image: when `φ` carries the trivalent
vertex `v` to `w`, the composite of `φ` and `ψ` reverses the cyclic order at `v` exactly when
one of the two reverses it, `φ` at `v` or `ψ` at `w`, and not both. -/
theorem reversesAt_comp_iff (φ ψ : D.Automorphism) {v w : V} (h : φ.onVertex (inl v) = inl w) :
    (comp φ ψ).ReversesAt v ↔ (φ.ReversesAt v ↔ ¬ ψ.ReversesAt w) := by
  obtain ⟨w', σ, hσ, hφ⟩ := exists_onHalfEdge_inl φ v
  obtain rfl : w' = w := by
    have h0 := φ.vertexOf_onHalfEdge (inl (v, 0))
    rw [hφ] at h0
    exact inl_injective (h0.trans h)
  obtain ⟨u, τ, hτ, hψ⟩ := exists_onHalfEdge_inl ψ w'
  have key : ∀ σ τ : Fin 3 → Fin 3, Function.Injective σ → Function.Injective τ →
      ((∀ i, τ (σ (i + 1)) + 1 = τ (σ i)) ↔
        ((∀ i, σ (i + 1) + 1 = σ i) ↔ ¬ ∀ i, τ (i + 1) + 1 = τ i)) := by decide
  simp only [Automorphism.ReversesAt, comp, Equiv.trans_apply, hφ, hψ, next, inl.injEq,
    Prod.mk.injEq, true_and]
  exact key σ τ hσ hτ

/-- Parity under composition: the composite of two graph automorphisms of a finite diagram is an
anti-automorphism exactly when one of them is and the other is not. -/
theorem isAnti_comp_iff [Finite V] (φ ψ : D.Automorphism) :
    (comp φ ψ).IsAnti ↔ (φ.IsAnti ↔ ¬ ψ.IsAnti) := by
  classical
  have := Fintype.ofFinite V
  choose f hf using exists_onVertex_inl φ
  have hinj : Function.Injective f := fun a b hab =>
    inl_injective (φ.onVertex.injective ((hf a).trans ((congrArg inl hab).trans (hf b).symm)))
  have hbij : Function.Bijective f := hinj.bijective_of_finite
  have hcount : ∀ P : V → Prop, (Nat.card {v : V // P v} : ZMod 2) =
      ∑ v, if P v then (1 : ZMod 2) else 0 := fun P => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  have hsum : (Nat.card {v : V // (comp φ ψ).ReversesAt v} : ZMod 2) =
      Nat.card {v : V // φ.ReversesAt v} + Nat.card {v : V // ψ.ReversesAt v} := by
    rw [hcount, hcount, hcount, ← hbij.sum_comp fun w => if ψ.ReversesAt w then (1 : ZMod 2) else 0,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : φ.ReversesAt v <;> by_cases h2 : ψ.ReversesAt (f v) <;>
      simp only [reversesAt_comp_iff φ ψ (hf v), h1, h2, not_true_eq_false, not_false_eq_true,
        iff_true, iff_false, if_true, if_false] <;> decide
  simp only [Automorphism.IsAnti, ← ZMod.natCast_eq_one_iff_odd, hsum]
  generalize (Nat.card {v : V // φ.ReversesAt v} : ZMod 2) = x
  generalize (Nat.card {v : V // ψ.ReversesAt v} : ZMod 2) = y
  revert x y
  decide

/-- The square of a graph automorphism of a finite diagram is never an anti-automorphism. -/
theorem not_isAnti_comp_self [Finite V] (φ : D.Automorphism) : ¬ (comp φ φ).IsAnti := by
  rw [isAnti_comp_iff]
  tauto

end General

section Tripod

/-- The edges of the tripod: the `i`-th half-edge at the vertex is joined to the leg `i`. -/
def tripodPair : HalfEdge Unit (Fin 3) → HalfEdge Unit (Fin 3)
  | inl (_, i) => inr i
  | inr i => inl ((), i)

/-- The tripod: one trivalent vertex joined to three legs. -/
def tripod : Diagram Unit (Fin 3) where
  pair := Function.Involutive.toPerm tripodPair
    (show ∀ x, tripodPair (tripodPair x) = x by decide)
  pair_pair := by decide
  pair_ne := by decide

/-- The tripod is an open Jacobi diagram: its trivalent vertex is joined to a leg. -/
theorem tripod_linked (v : Unit) : ∃ l : Fin 3, tripod.Linked (inl v) (inr l) :=
  ⟨0, Relation.ReflTransGen.single ⟨inl ((), 0), rfl, rfl⟩⟩

/-- The automorphism of the tripod given by a permutation of its legs. -/
def tripodAut (σ : Equiv.Perm (Fin 3)) : tripod.Automorphism where
  onVertex := Equiv.sumCongr (Equiv.refl Unit) σ
  onHalfEdge := Equiv.sumCongr (Equiv.prodCongr (Equiv.refl Unit) σ) σ
  vertexOf_onHalfEdge := by rintro (⟨v, i⟩ | l) <;> rfl
  pair_onHalfEdge := by rintro (⟨v, i⟩ | l) <;> rfl

/-- The automorphism of the tripod given by a permutation of the legs is an anti-automorphism
exactly when the permutation is odd. -/
theorem isAnti_tripodAut_iff (σ : Equiv.Perm (Fin 3)) :
    (tripodAut σ).IsAnti ↔ Equiv.Perm.sign σ = -1 := by
  rw [isAnti_iff_card_filter]
  revert σ
  decide

/-- Exchanging two legs of the tripod is an anti-automorphism. -/
theorem isAnti_tripodAut_swap : (tripodAut (Equiv.swap 0 1)).IsAnti := by
  rw [isAnti_iff_card_filter]
  decide

/-- Rotating the three legs of the tripod is not an anti-automorphism. -/
theorem not_isAnti_tripodAut_rotate : ¬ (tripodAut (finRotate 3)).IsAnti := by
  rw [isAnti_iff_card_filter]
  decide

/-- An automorphism of the tripod that fixes its three legs fixes every half-edge, and is not an
anti-automorphism. -/
theorem not_isAnti_of_fix_legs (φ : tripod.Automorphism)
    (h : ∀ l, φ.onVertex (inr l) = inr l) : ¬ φ.IsAnti := by
  have hl : ∀ l, φ.onHalfEdge (inr l) = inr l := fun l =>
    eq_inr_of_vertexOf ((φ.vertexOf_onHalfEdge (inr l)).trans (h l))
  have hv : ∀ i, φ.onHalfEdge (inl ((), i)) = inl ((), i) := fun i =>
    (φ.pair_onHalfEdge (inr i)).symm.trans (by rw [hl]; rfl)
  have hempty : IsEmpty {v : Unit // φ.ReversesAt v} := ⟨fun ⟨v, hr⟩ => by
    have := hr 0
    rw [hv, hv] at this
    exact absurd this (by decide)⟩
  simp [Automorphism.IsAnti, Nat.card_of_isEmpty]

end Tripod

section TwoVertices

/-- The edges of the tree with two trivalent vertices: the half-edges `0` and `1` at the vertex
`v` are joined to the legs `(v, false)` and `(v, true)`, and the half-edges `2` at the two
vertices to each other. -/
def treePair : HalfEdge (Fin 2) (Fin 2 × Bool) → HalfEdge (Fin 2) (Fin 2 × Bool)
  | inl (v, i) => if i = 2 then inl (v + 1, 2) else inr (v, decide (i = 1))
  | inr (v, b) => inl (v, if b then 1 else 0)

/-- The tree with two trivalent vertices joined by an edge, each with two legs. -/
def tree : Diagram (Fin 2) (Fin 2 × Bool) where
  pair := Function.Involutive.toPerm treePair (show ∀ x, treePair (treePair x) = x by decide)
  pair_pair := by decide
  pair_ne := by decide

/-- The tree is an open Jacobi diagram: each trivalent vertex is joined to a leg. -/
theorem tree_linked (v : Fin 2) : ∃ l : Fin 2 × Bool, tree.Linked (inl v) (inr l) :=
  ⟨(v, false), Relation.ReflTransGen.single ⟨inl (v, 0), rfl, rfl⟩⟩

/-- Exchange of the two legs, and of the half-edges `0` and `1`, at the vertices `v` with
`s v = true`. -/
def treeSwapFun (s : Fin 2 → Bool) :
    HalfEdge (Fin 2) (Fin 2 × Bool) → HalfEdge (Fin 2) (Fin 2 × Bool)
  | inl (v, i) => inl (v, if s v then Equiv.swap 0 1 i else i)
  | inr (v, b) => inr (v, xor b (s v))

/-- The exchange of legs is an involution. -/
theorem treeSwapFun_involutive : ∀ s x, treeSwapFun s (treeSwapFun s x) = x := by
  decide

/-- The automorphism of the tree that exchanges the two legs at the vertices `v` with
`s v = true`. -/
def treeSwap (s : Fin 2 → Bool) : tree.Automorphism where
  onVertex := Equiv.sumCongr (Equiv.refl _)
    (Function.Involutive.toPerm (fun l : Fin 2 × Bool => (l.1, xor l.2 (s l.1)))
      (fun l => by simp))
  onHalfEdge := Function.Involutive.toPerm (treeSwapFun s) (treeSwapFun_involutive s)
  vertexOf_onHalfEdge := by rintro (⟨v, i⟩ | l) <;> rfl
  pair_onHalfEdge := by
    revert s
    decide

/-- Exchanging the legs at one vertex of the tree is an anti-automorphism; exchanging them at
both vertices, or at none, is not. -/
theorem isAnti_treeSwap_iff (s : Fin 2 → Bool) : (treeSwap s).IsAnti ↔ s 0 ≠ s 1 := by
  rw [isAnti_iff_card_filter]
  revert s
  decide

/-- Exchanging the legs at both vertices of the tree reverses two cyclic orders: it is not an
anti-automorphism. -/
theorem not_isAnti_treeSwap_both : ¬ (treeSwap fun _ => true).IsAnti := by
  rw [isAnti_iff_card_filter]
  decide

/-- The half-turn of the tree: it exchanges the two trivalent vertices and carries the legs and
the half-edges at each of them to those at the other, in the same order. -/
def treeFlip : tree.Automorphism where
  onVertex := Equiv.sumCongr (Equiv.swap 0 1) (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl Bool))
  onHalfEdge := Equiv.sumCongr (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl (Fin 3)))
    (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl Bool))
  vertexOf_onHalfEdge := by rintro (⟨v, i⟩ | l) <;> rfl
  pair_onHalfEdge := by decide

/-- The half-turn carries each trivalent vertex of the tree to the other one. -/
theorem treeFlip_onVertex (v : Fin 2) : treeFlip.onVertex (inl v) = inl (v + 1) := by
  revert v
  decide

/-- The half-turn carries the cyclic order at each trivalent vertex to the cyclic order at the
other one: it reverses none, and is not an anti-automorphism. -/
theorem not_isAnti_treeFlip : (∀ v, ¬ treeFlip.ReversesAt v) ∧ ¬ treeFlip.IsAnti := by
  refine ⟨by unfold Automorphism.ReversesAt; decide, ?_⟩
  rw [isAnti_iff_card_filter]
  decide

/-- Exchange of the legs at the vertices `v` with `s v = true`, followed by the half-turn: the
vertex `v` goes to the other vertex, and the cyclic order at `v` is carried to the opposite of
the cyclic order there exactly when `s v = true`. -/
theorem reversesAt_comp_treeSwap_treeFlip_iff (s : Fin 2 → Bool) (v : Fin 2) :
    (comp (treeSwap s) treeFlip).onVertex (inl v) = inl (v + 1) ∧
      ((comp (treeSwap s) treeFlip).ReversesAt v ↔ s v = true) := by
  unfold Automorphism.ReversesAt
  revert s v
  decide

/-- Exchange of the legs at one vertex of the tree followed by the half-turn is an
anti-automorphism that fixes no trivalent vertex; with the exchange at both vertices or at none
the composite is not one. -/
theorem isAnti_comp_treeSwap_treeFlip_iff (s : Fin 2 → Bool) :
    (comp (treeSwap s) treeFlip).IsAnti ↔ s 0 ≠ s 1 := by
  rw [isAnti_comp_iff, isAnti_treeSwap_iff]
  simp only [not_isAnti_treeFlip.2, not_false_eq_true, iff_true]

end TwoVertices

end Jacobi.Diagram.AutomorphismSanity
