/-
High points of the group of the deformed gauges.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.RileyArc
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripSign

/-!
# High points of the complement group

Two points of height above one in one orbit of the group of the deformed gauges differ by a
translation of the lattice of the meridian `1` and of `2√3 i`, and every orbit has a point in a
given compact set or above a given height.

## Main definitions

* `WRT.FigureEightAsymptotics.latticeShift`: the translations of the lattice.

## Main results

* `WRT.FigureEightAsymptotics.exists_latticeShift_of_height`
* `WRT.FigureEightAsymptotics.exists_compact_core_complementGroup`
-/

noncomputable section

open Complex Set
open scoped Real MatrixGroups

namespace WRT.FigureEightAsymptotics

open Hyperbolic
open Canon.UpperHalfSpace3.FigureEight (figureEightGroup toGroup cuspShift cuspShiftHom
  eq_cuspShift_of_height exists_compact_core)

/-- The translations by the lattice of `1` and `2√3 i`, as elements of the group. -/
def latticeShift : Multiplicative (ℤ × ℤ) →* complementGroup :=
  otherElement.symm.toMonoidHom.comp (toGroup.comp cuspShiftHom)

/-- A lattice shift is the element of a cusp shift. -/
theorem latticeShift_ofAdd (n j : ℤ) :
    latticeShift (Multiplicative.ofAdd (n, j)) = otherElement.symm (toGroup (cuspShift n j)) :=
  rfl

/-- The value of a lattice shift. -/
theorem coe_latticeShift (n j : ℤ) :
    (latticeShift (Multiplicative.ofAdd (n, j)) : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
      translation (n + j * (2 * Real.sqrt 3 * I)) := by
  rw [latticeShift_ofAdd, ← cuspTranslation_one, coe_otherElement_symm_cuspShift]

/-- A lattice shift keeps heights. -/
theorem latticeShift_smul_t (v : Multiplicative (ℤ × ℤ)) (q : UpperHalfSpace) :
    (latticeShift v • q).t = q.t := by
  show ((latticeShift (Multiplicative.ofAdd (v.toAdd.1, v.toAdd.2))).1 q).t = q.t
  rw [coe_latticeShift, translation_apply_t]

/-- The lattice shifts are distinct. -/
theorem latticeShift_injective : Function.Injective latticeShift := fun v w h => by
  have e := congrArg (fun x : complementGroup => (x • UpperHalfSpace.mk 0 1 one_pos).z) h
  change ((latticeShift (Multiplicative.ofAdd (v.toAdd.1, v.toAdd.2))).1 _).z =
    ((latticeShift (Multiplicative.ofAdd (w.toAdd.1, w.toAdd.2))).1 _).z at e
  rw [coe_latticeShift, coe_latticeShift] at e
  simp only [translation_apply_z] at e
  have h3 : (2 : ℝ) * √3 ≠ 0 := by positivity
  have him := congrArg Complex.im e
  have hre := congrArg Complex.re e
  simp at him hre
  refine Multiplicative.toAdd.injective (Prod.ext ?_ ?_)
  · exact_mod_cast hre
  · exact_mod_cast him

/-- Two points of height above one in one orbit differ by a lattice shift. -/
theorem exists_latticeShift_of_height {x : complementGroup} {q : UpperHalfSpace} (hq : 1 < q.t)
    (hx : 1 < (x • q).t) : ∃ v, x = latticeShift v := by
  obtain ⟨n, j, hnj⟩ := eq_cuspShift_of_height (γ := ⟨isometryGroupEquiv x.1, x.2⟩)
    (p := UpperHalfSpace.toOther q) hq <| by
      show 1 < (isometryGroupEquiv x.1 (UpperHalfSpace.toOther q)).height
      rw [isometryGroupEquiv_apply]
      exact hx
  exact ⟨Multiplicative.ofAdd (n, j), otherElement.injective
    (hnj.trans (otherElement.apply_symm_apply _).symm)⟩

/-- Every orbit meets a compact set or rises above a given height. -/
theorem exists_compact_core_complementGroup {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : Set UpperHalfSpace, IsCompact K ∧
      ∀ q, (∃ x : complementGroup, x • q ∈ K) ∨ ∃ x : complementGroup, H < (x • q).t := by
  obtain ⟨K, hK, hcov⟩ := exists_compact_core hH
  refine ⟨UpperHalfSpace.toOther.symm '' K, hK.image UpperHalfSpace.toOther.symm.continuous,
    fun q => ?_⟩
  have key : ∀ γ : figureEightGroup, ∃ x : complementGroup,
      γ • UpperHalfSpace.toOther q = UpperHalfSpace.toOther (x • q) := fun γ => by
    obtain ⟨g, hg⟩ := isometryGroupEquiv.surjective γ.1
    refine ⟨⟨g, mem_complementGroup.2 (hg ▸ γ.2)⟩, ?_⟩
    show γ.1 (UpperHalfSpace.toOther q) = UpperHalfSpace.toOther (g q)
    rw [← isometryGroupEquiv_apply, hg]
  rcases hcov (UpperHalfSpace.toOther q) with ⟨γ, h⟩ | ⟨γ, h⟩ <;>
    obtain ⟨x, hx⟩ := key γ <;> rw [hx] at h
  · exact .inl ⟨x, _, h, UpperHalfSpace.toOther.symm_apply_apply _⟩
  · exact .inr ⟨x, h⟩

end WRT.FigureEightAsymptotics

end
