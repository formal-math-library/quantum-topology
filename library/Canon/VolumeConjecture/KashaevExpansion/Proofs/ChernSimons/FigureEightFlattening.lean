import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.TileWeights
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FigureEightGluing

/-!
# The group of the flattened tetrahedra of the figure-eight knot

The pairings of the two tetrahedra are the face pairings of the figure-eight group, so they
generate it.

## Main results

* `VolumeConjecture.Expansion.FourOne.group_gluing`: the group is the figure-eight group.
-/

noncomputable section

open Matrix Complex
open scoped Real MatrixGroups QuadraticAlgebra

namespace VolumeConjecture.Expansion.FourOne

open Canon Canon.UpperHalfSpace3 Canon.IdealTetrahedron

/-- The first four pairings are the face pairings of the figure-eight group. -/
theorem pairing_zero (a : Fin 4) :
    gluing.pairing 0 a = EisensteinInt.toSL (FigureEight.pairingMatrix a) := by
  have hu : exp (π * I / 3) = EisensteinInt.omegaComplex + 1 := by
    rw [show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring]
    apply Complex.ext <;>
      simp [EisensteinInt.omegaComplex, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
        -Complex.ofReal_div]
    norm_num
  have he : (FigureEight.pairingMatrix a : Matrix (Fin 2) (Fin 2) EisensteinInt) =
      ![!![⟨1, -1⟩, -1; ⟨-1, -1⟩, ⟨1, 1⟩], !![1, -1; 0, 1], !![1, 0; 0, 1],
        !![1, -1; ⟨0, -1⟩, ⟨1, 1⟩]] a := by
    fin_cases a <;> decide +kernel
  refine Subtype.ext ((gluingData_isValid.coe_pairing isRoot_exp 0 a).2.trans ?_)
  rw [hu]
  ext r c
  rw [EisensteinInt.toSL_apply, he]
  fin_cases a <;> fin_cases r <;> fin_cases c <;>
    simp [gluingData, MatrixData.value, MatrixData.one, EisensteinInt.toComplex_apply,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring

/-- The pairings generate the figure-eight group. -/
theorem group_gluing : gluing.group = FigureEight.figureEightGroup := by
  have h0 : ∀ a, gluing.pairingIsometry 0 a =
      (FigureEight.groupPairing a : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) := fun a => by
    rw [IdealGluing.pairingIsometry, pairing_zero]
    rfl
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨⟨i, a⟩, rfl⟩
    show gluing.pairingIsometry i a ∈ FigureEight.figureEightGroup
    fin_cases i
    · exact (h0 a).symm ▸ (FigureEight.groupPairing a).2
    · have e : gluing.neighbour 0 (a - 1) = 1 ∧ gluing.perm 0 (a - 1) (a - 1) = a := by
        revert a; decide +kernel
      have h := isGauge.pairing_back 0 (a - 1)
      rw [e.1, e.2] at h
      rw [show gluing.pairingIsometry ((fun i => i) ⟨1, _⟩) a = _ from h, h0]
      exact Subgroup.inv_mem _ (FigureEight.groupPairing (a - 1)).2
  · intro g hg
    have hmem : (⟨g, hg⟩ : FigureEight.figureEightGroup) ∈
        Subgroup.closure (Set.range FigureEight.groupPairing) :=
      FigureEight.closure_groupPairing ▸ Subgroup.mem_top _
    have h1 := Subgroup.mem_map_of_mem FigureEight.figureEightGroup.subtype hmem
    rw [MonoidHom.map_closure] at h1
    refine (Subgroup.closure_le _).2 ?_ h1
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact Subgroup.subset_closure ⟨(0, a), h0 a⟩

end VolumeConjecture.Expansion.FourOne

end
