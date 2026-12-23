import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.BlowUp
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.LinkValue

/-!
# The Reshetikhin–Turaev formula under Kirby moves

In a modular category with a square root `D` of its dimension the two Gauss sums multiply to
`D ^ 2`, so the normalisation cancels the kinked circle of a blow-up. Hence the number of a framed
link is invariant under Kirby moves once band slides keep it.

## Main results

* `Canon.Modular.linkValue_eq_of_isUnitCircleAdded`
* `Canon.Modular.linkValue_eq_of_isKirbyEquivalent_of_slide`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon.Modular

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Finite (SimpleClass C)] [IsModularCategory k C]

variable {D : k} (hD : D ^ 2 = sphericalDim k C)

include hD

/-- A kinked circle with a new label does not change the number of a link. -/
theorem linkValue_eq_of_isUnitCircleAdded {A B : SpatialFramedLink}
    (h : A.IsUnitCircleAdded B) : linkValue k C D B = linkValue k C D A := by
  obtain ⟨d, hd⟩ := A.exists_isNumberedDiagram
  obtain ⟨o, B', hB, hrep, hp, hn⟩ := h.exists_stackLabelled hd.representsFramed
  have hS := IsModularCategory.isUnit_sMatrix (k := k) (C := C)
  have hmul := gaussSum_mul_gaussSumInv hS
  have hpos : gaussSum k C ≠ 0 := gaussSum_ne_zero hS
  have hneg : gaussSumInv k C ≠ 0 := gaussSumInv_ne_zero hS
  have hD0 : D ≠ 0 := fun h0 => by
    rw [← hD, h0, zero_pow two_ne_zero] at hmul
    exact mul_ne_zero hpos hneg hmul
  have hk := SlicedTangle.isComponentLabelled_kinkCircleDiagram o
  rw [linkValue_congr D hB, linkValue_eq D (hd.isComponentLabelled.stack hk) hrep,
    linkValue_eq D hd.isComponentLabelled hd.representsFramed, reshetikhinTuraevFormula,
    reshetikhinTuraevFormula, colouringSum_stackLabelled k C hd.isComponentLabelled hk,
    colouringSum_kinkCircleDiagram o hk, hp, hn]
  have hr : gaussSumInv k C / D ≠ 0 := div_ne_zero hneg hD0
  cases o
  · simp only [Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_one, add_zero]
    rw [show (A.sigmaPos : ℤ) - (A.sigmaNeg + 1) = A.sigmaPos - A.sigmaNeg - 1 by ring,
      zpow_sub_one₀ hr, pow_succ D (_ + 1)]
    field_simp
  · simp only [if_true, Nat.cast_add, Nat.cast_one, add_zero]
    rw [show (A.sigmaPos : ℤ) + 1 - A.sigmaNeg = A.sigmaPos - A.sigmaNeg + 1 by ring,
      zpow_add_one₀ hr, pow_succ D (_ + 1)]
    field_simp
    linear_combination colouringSum k C d hd.isComponentLabelled * (hmul.trans hD.symm)

/-- If band slides keep the number of a link, Kirby equivalence keeps it. -/
theorem linkValue_eq_of_isKirbyEquivalent_of_slide
    (hslide : ∀ A B : SpatialFramedLink,
      A.IsBandSlide B → linkValue k C D A = linkValue k C D B)
    {L L' : SpatialFramedLink} (h : L.IsKirbyEquivalent L') :
    linkValue k C D L = linkValue k C D L' := by
  have blowUp : ∀ {P Q : SpatialFramedLink}, P.IsBlowUp Q →
      linkValue k C D P = linkValue k C D Q := by
    rintro P Q ⟨A, B, ha, hab, hb⟩
    rw [linkValue_congr D ha, ← linkValue_congr D hb, linkValue_eq_of_isUnitCircleAdded hD hab]
  induction h with
  | rel P Q hPQ =>
    rcases hPQ with h | h | h | ⟨A, B, ha, hab, hb⟩
    · exact linkValue_congr D h
    · exact blowUp h
    · exact (blowUp h).symm
    · rw [linkValue_congr D ha, hslide A B hab, linkValue_congr D hb]
  | refl P => rfl
  | symm P Q _ ih => exact ih.symm
  | trans P Q S _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Canon.Modular

end
