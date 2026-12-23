import Canon.Other.Proofs.Lemmas.Topology.TileCocycle
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Potentials of cocycles on closed tiles

Let finitely many closed connected tiles cover a simply connected space. Let a mod 2 value be
given for pairs of anchors, additive on the anchors of each tile, and let every point have an
anchor that belongs to all the tiles at it. Then the values come from a potential on the tiles.
-/

open Set Filter Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A cocycle on the anchors of finitely many closed connected tiles of a simply connected space
has a potential: `f t + f t'` is the sum of the values between the anchors of two tiles and of a
common point. -/
theorem exists_potential_of_closed_tiles [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {T ι : Type*} [Finite T] {A : T → Set X} (hclosed : ∀ t, IsClosed (A t))
    (hcover : ∀ x, ∃ t, x ∈ A t) (hconn : ∀ t, IsPreconnected (A t))
    (IsAnchor : ι → T → Prop) {m : T → ι} (hm : ∀ t, IsAnchor (m t) t) {n : X → ι}
    (hn : ∀ t x, x ∈ A t → IsAnchor (n x) t) {P : ι → ι → ZMod 2}
    (hP : ∀ t a b d, IsAnchor a t → IsAnchor b t → IsAnchor d t → P a b + P b d = P a d) :
    ∃ f : T → ZMod 2, ∀ x t t', x ∈ A t → x ∈ A t' →
      f t + f t' = P (m t) (n x) + P (m t') (n x) := by
  have hopen : ∀ x, IsOpen {y | ∀ t, y ∈ A t → x ∈ A t} := fun x ↦ by
    have : {y | ∀ t, y ∈ A t → x ∈ A t} = (⋃ t : {t // x ∉ A t}, A t)ᶜ := by
      ext y
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, Subtype.exists, not_exists]
      exact ⟨fun h t ht hy ↦ ht (h t hy), fun h t hy ↦ by_contra fun ht ↦ h t ht hy⟩
    rw [this]
    exact (isClosed_iUnion_of_finite fun t ↦ hclosed _).isOpen_compl
  obtain ⟨Φ, hΦ⟩ := exists_tileValue (G := Multiplicative (ZMod 2)) (A := A)
    (q := fun x t ↦ Multiplicative.ofAdd (P (m t) (n x))) hcover hopen hconn
    fun x y hxy t t' ht ht' ↦ by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, CharTwo.neg_eq]
      have h₁ := hP t _ _ _ (hm t) (hn t x (hxy t ht)) (hn t y ht)
      have h₂ := hP t' _ _ _ (hm t') (hn t' x (hxy t' ht')) (hn t' y ht')
      have solve : ∀ a b c a' b' : ZMod 2, a + c = b → a' + c = b' → a + b = a' + b' := by decide
      exact solve _ _ _ _ _ h₁ h₂
  refine ⟨fun t ↦ (Φ t).toAdd, fun x t t' ht ht' ↦ ?_⟩
  have h := congrArg Multiplicative.toAdd (hΦ x t t' ht ht')
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, CharTwo.neg_eq] at h
  have solve : ∀ a b c d : ZMod 2, a + c = b + d → a + b = c + d := by decide
  exact solve _ _ _ _ h

end Canon
