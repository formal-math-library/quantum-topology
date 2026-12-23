import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.Assembly
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.CrossingRelation
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.HomotopyInvariance
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Convex.Contractible

/-!
# The skein module of space at `A = -1`

Three-space is simply connected, so at `A = -1` a link with `n` components is `(-2)ⁿ` times the
empty link.
-/

noncomputable section

open scoped Manifold ContDiff
open Module

namespace Canon.Skein

open Canon.CharacterVariety

/-- The skein module of space at `A = -1` and the character ring of the trivial group. -/
lemma exists_spaceEquiv :
    ∃ ψ : SkeinModuleAtMinusOne (standardOrientation 3) ≃ₗ[ℂ]
        characterRing (FundamentalGroup (EuclideanSpace ℝ (Fin 3)) 0),
      ψ (SkeinModuleAtMinusOne.mk (standardOrientation 3) (FramedLink.emptyLink _ _)) = 1 ∧
      ∀ (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (g : Fin L.numComponents → FundamentalGroup (EuclideanSpace ℝ (Fin 3)) 0),
        (∀ i, LoopRepresents (L.curve i) (g i)) →
          ψ (SkeinModuleAtMinusOne.mk (standardOrientation 3) L) =
            (-1) ^ L.numComponents * ∏ i, traceElement _ (g i) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨-, -, -, -, -, ψ, -, h0, hψ⟩ := exists_characterRingEquiv_atMinusOne hE
    (standardOrientation 3) (0 : EuclideanSpace ℝ (Fin 3))
    (mk_eq_of_loopRepresents_of_free (mk_eq_of_curve_eq (standardOrientation 3) ℂ hE) (by simp) hE)
    (exists_crossing_relation hE (standardOrientation 3) ℂ)
  exact ⟨ψ, h0, hψ⟩

/-- At `A = -1` the empty link in space is not zero. -/
theorem mk_empty_ne_zero_atMinusOne :
    SkeinModule.mk (standardOrientation 3) ℂ (-1)
      (FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) ≠ 0 := fun h => by
  obtain ⟨ψ, h0, -⟩ := exists_spaceEquiv
  obtain ⟨e, he⟩ := SkeinModuleAtMinusOne.exists_linearEquiv_skeinModule
    (o := standardOrientation 3)
  rw [← he, LinearEquiv.map_eq_zero_iff] at h
  rw [h, map_zero] at h0
  exact zero_ne_one ((map_zero (characterPoint 1)).symm.trans
    ((congrArg (characterPoint 1) h0).trans (map_one _)))

/-- At `A = -1` a link in space is `(-2)ⁿ` times the empty link, `n` its number of components. -/
theorem mk_eq_smul_empty_atMinusOne (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    SkeinModule.mk (standardOrientation 3) ℂ (-1) L =
      (-2 : ℂ) ^ L.numComponents •
        SkeinModule.mk (standardOrientation 3) ℂ (-1) (FramedLink.emptyLink _ _) := by
  obtain ⟨ψ, h0, hψ⟩ := exists_spaceEquiv
  let p (i : Fin L.numComponents) : Path (L.curve i 0) (L.curve i 0) :=
    { toFun := fun t => L.curve i t
      continuous_toFun := (L.continuous_curve i).comp continuous_subtype_val
      source' := rfl
      target' := by simpa using L.periodic_curve i 0 }
  have hrep : ∀ i, LoopRepresents (L.curve i)
      (1 : FundamentalGroup (EuclideanSpace ℝ (Fin 3)) 0) := fun i =>
    ⟨p i, PathConnectedSpace.somePath _ _, fun _ => rfl, Subsingleton.elim _ _⟩
  have htr : ∀ (G : Type) [Group G], traceElement G 1 = 2 := fun G _ => by
    apply Subtype.ext
    show ((universalRepresentation G 1 : Matrix (Fin 2) (Fin 2) (representationRing G))).trace = _
    simp only [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
    rfl
  have hL : ψ (SkeinModuleAtMinusOne.mk (standardOrientation 3) L) =
      ψ ((-2 : ℂ) ^ L.numComponents • SkeinModuleAtMinusOne.mk (standardOrientation 3)
        (FramedLink.emptyLink _ _)) := by
    rw [hψ L _ hrep, map_smul, h0, htr, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Algebra.smul_def, mul_one, map_pow, map_neg, map_ofNat, ← mul_pow, neg_one_mul]
  obtain ⟨e, he⟩ := SkeinModuleAtMinusOne.exists_linearEquiv_skeinModule
    (o := standardOrientation 3)
  rw [← he, ψ.injective hL, map_smul, he]

end Canon.Skein

end
