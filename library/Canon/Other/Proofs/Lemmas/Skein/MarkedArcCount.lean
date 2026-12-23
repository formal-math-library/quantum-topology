import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Set.Card

/-!
# Counting arcs in the skein algebra of a marked surface

The number of arcs is additive under stacking, and both Kauffman bracket relations respect it
where `A + A⁻¹ = 1`.
-/

noncomputable section

open scoped Manifold ContDiff Polynomial
open Canon.Skein Polynomial

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {R : Type*} [CommRing R]

lemma ncard_statedEnds {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] (α : StatedTangle F) :
    α.statedEnds.ncard = α.numArcs * 2 := by
  rw [StatedTangle.statedEnds, ← Set.image_univ, Set.ncard_image_of_injective]
  · simp [Set.ncard_univ, Nat.card_eq_fintype_card]
  · rintro ⟨i, b⟩ ⟨j, b'⟩ e
    have mem : ∀ c : Bool, endTime c ∈ Set.Icc (0 : ℝ) 1 := by
      intro c; cases c <;> simp [endTime]
    obtain ⟨rfl, ht⟩ := α.isTangleBand.injective i j _ (mem b) _ (mem b') (congrArg Prod.fst e)
    cases b <;> cases b' <;> simp [endTime] at ht <;> rfl

lemma numArcs_eq {α β : StatedTangle S.punctured} (h : α.IsIsotopic β) :
    α.numArcs = β.numArcs := by
  induction h with
  | rel α β h => obtain ⟨e, -⟩ := h; simpa using Fintype.card_congr e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The number of arcs of an isotopy class. -/
def arcCount (x : TangleClass S.punctured) : ℕ :=
  Quotient.liftOn x (fun α => α.numArcs) fun _ _ => numArcs_eq

variable (S R) in
/-- The number of arcs as a character of the monoid of link classes. -/
def degreeMonoidHom : (S.linkClasses)ᵐᵒᵖ →* R[X] where
  toFun x := X ^ arcCount x.unop.1
  map_one' := pow_zero _
  map_mul' x y := by
    rw [← pow_add]
    congr 1
    rw [MulOpposite.unop_mul, Submonoid.coe_mul]
    induction x.unop.1 using Quotient.inductionOn with
    | h a =>
      induction y.unop.1 using Quotient.inductionOn with
      | h b => exact (Nat.add_comm b.numArcs a.numArcs)

/-- Where `A + A⁻¹ = 1` the number of arcs is a grading of the algebra. -/
theorem exists_arcDegree (A : Rˣ) (hA : (A : R) + ↑A⁻¹ = 1) :
    ∃ φ : S.MarkedSkeinAlgebra R A →ₐ[R] R[X],
      ∀ α h, φ (MarkedSurface.MarkedSkeinAlgebra.mk R A α h) = X ^ α.numArcs := by
  have hg : ∀ α h, MonoidAlgebra.lift R _ _ (degreeMonoidHom S R) (S.linkVector R α h) =
      X ^ α.numArcs := fun α h => by
    rw [MarkedSurface.linkVector, MonoidAlgebra.lift_single, one_smul]; rfl
  have hA2 : (A : R) ^ 2 + (↑A⁻¹ : R) ^ 2 = -1 := by
    have : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
    linear_combination ((A : R) + ↑A⁻¹ + 1) * hA - 2 * this
  have hrel : ∀ ⦃a b⦄, S.skeinRelation R A a b → MonoidAlgebra.lift R _ _ (degreeMonoidHom S R) a =
      MonoidAlgebra.lift R _ _ (degreeMonoidHom S R) b := by
    rintro a b (⟨α, αA, αB, h, hA', hB, ht, rfl, rfl⟩ | ⟨β, α, h, h', ht, rfl, rfl⟩)
    · obtain ⟨ψ, c, r, K, E, -, -, e, eA, eB⟩ := ht
      have n₁ := (ncard_statedEnds α).symm.trans ((congrArg Set.ncard (e.2.trans eA.2.symm)).trans
        (ncard_statedEnds αA))
      have n₂ := (ncard_statedEnds α).symm.trans ((congrArg Set.ncard (e.2.trans eB.2.symm)).trans
        (ncard_statedEnds αB))
      rw [map_add, map_smul, map_smul, hg, hg, hg, ← Nat.eq_of_mul_eq_mul_right two_pos n₁,
        ← Nat.eq_of_mul_eq_mul_right two_pos n₂, ← add_smul, hA, one_smul]
    · obtain ⟨ψ, c, r, -, -, e⟩ := ht
      have n := (ncard_statedEnds α).symm.trans ((congrArg Set.ncard
        (e.2.trans (by simp [columnEnds]))).trans (ncard_statedEnds β))
      rw [map_smul, hg, hg, ← Nat.eq_of_mul_eq_mul_right two_pos n, hA2, neg_neg, one_smul]
  exact ⟨RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R _ _ (degreeMonoidHom S R), hrel⟩, fun α h =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ hrel _).trans (hg α h)⟩

end Canon.MarkedSurface

end
