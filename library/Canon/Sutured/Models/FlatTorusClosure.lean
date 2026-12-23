/-
A closure of the solid torus on the flat three-torus.
-/
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Sutured.Models.ClosureTransport
import Canon.Sutured.Models.SolidTorusClosure

/-!
# A closure on the flat three-torus

The solid torus with two sutures has a closure on the flat three-torus, of genus one, whose
surface is dual to the first coordinate.

## Main result

* `Sutured.SolidTorus.exists_flatClosure`: the closure on the flat torus.
-/

open scoped Manifold ContDiff
open Module Set Manifold

noncomputable section

namespace Sutured.SolidTorus

open Sutured.Test (ballDual eulerCharacteristic_level)
open Manifold.FlatTorus

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- The half turn of the first circle, to the three circles in a row. -/
def tripleEquiv : Circle × Circle × Circle ≃ (Fin 3 → Circle) where
  toFun q := ![Circle.exp Real.pi * q.1, q.2.1, q.2.2]
  invFun z := ((Circle.exp Real.pi)⁻¹ * z 0, z 1, z 2)
  left_inv q := by simp
  right_inv z := by
    funext i
    fin_cases i <;> simp

/-- The three-torus as the flat torus, with the first angle shifted by a half turn. -/
def toFlat : Torus3 ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯ FlatTorus 3 where
  toEquiv := ((Equiv.mk coord3 mk3 mk3_coord3 coord3_mk3).trans tripleEquiv).trans
    piCircle.symm.toEquiv
  contMDiff_toFun := by
    refine piCircle.symm.contMDiff.comp (contMDiff_pi _ fun i => ?_)
    fin_cases i
    · exact contMDiff_const.mul (contMDiff_fst.comp contMDiff_coord3)
    · exact contMDiff_fst.comp (contMDiff_snd.comp contMDiff_coord3)
    · exact contMDiff_snd.comp (contMDiff_snd.comp contMDiff_coord3)
  contMDiff_invFun := by
    have h := fun i : Fin 3 =>
      (contMDiff_pi_apply (M := fun _ : Fin 3 => Circle) (n := ∞) (fun _ : Fin 3 => 𝓡 1) i).comp
        piCircle.contMDiff
    exact contMDiff_mk3.comp ((contMDiff_const.mul (h 0)).prodMk ((h 1).prodMk (h 2)))

/-- The circles of the flat torus as characters. -/
theorem torusPhase_single_eq_piCircle (k : Fin 3) (q : FlatTorus 3) :
    torusPhase (Pi.single k 1) q = (piCircle q k : ℂ) := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [torusPhase_proj, piCircle_proj, Circle.coe_exp, Finset.sum_eq_single k]
  · simp; ring_nf
  · intro i _ hi
    simp [hi]
  · simp

/-- The dual map of the closure is the first coordinate. -/
theorem torusPhase_toFlat (y : Torus3) :
    torusPhase (Pi.single (0 : Fin 3) 1) (toFlat y) = ballDual y := by
  rw [torusPhase_single_eq_piCircle]
  show ((piCircle (piCircle.symm (tripleEquiv (coord3 y))) 0 : Circle) : ℂ) = _
  rw [piCircle.apply_symm_apply]
  simp [tripleEquiv, ballDual, coord3, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The matrix of the change of sign of the second coordinate. -/
def middleReflection : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, -1, 0; 0, 0, 1]

theorem middleReflection_mul_self : middleReflection * middleReflection = 1 := by decide

/-- An orientation preserving diffeomorphism to the flat torus that keeps the dual map. -/
theorem exists_preserves :
    ∃ Φ : Torus3 ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯ FlatTorus 3,
      torusOrientation.Preserves (FlatTorus.orientation 3) Φ ∧
        ∀ y, torusPhase (Pi.single (0 : Fin 3) 1) (Φ y) = ballDual y := by
  have hb : ∀ x, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) toFlat x) := fun x =>
    (toFlat.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have hf : ContMDiff (𝓡∂ 3) (𝓡 3) 1 toFlat := toFlat.contMDiff.of_le (by simp)
  have : PreconnectedSpace (FlatTorus 3) :=
    proj_surjective.denseRange.preconnectedSpace continuous_proj
  have : PreconnectedSpace Torus3 :=
    (toFlat.symm.surjective.denseRange).preconnectedSpace toFlat.symm.continuous
  rcases Manifold.Orientation.eq_or_eq_neg torusOrientation
      ((FlatTorus.orientation 3).comap toFlat hf hb) with h | h
  · exact ⟨toFlat, h ▸ Manifold.Orientation.preserves_comap _ _ hf hb, torusPhase_toFlat⟩
  · let R := involutionDiffeo middleReflection middleReflection_mul_self
    refine ⟨toFlat.trans R, ?_, fun y => ?_⟩
    · have h1 : torusOrientation.Preserves (-FlatTorus.orientation 3) toFlat := by
        rw [h]
        exact Manifold.Orientation.preserves_neg_neg_iff.2
          (Manifold.Orientation.preserves_comap _ _ hf hb)
      have h2 : (FlatTorus.orientation 3).Preserves (-FlatTorus.orientation 3) R := fun q =>
        Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg (orientation_toFun q 0)
          (orientation_toFun (R q) 0)
          (mfderiv_involutionDiffeo middleReflection middleReflection_mul_self q) (by
            rw [det_latticeMap]
            simp [middleReflection, Matrix.det_fin_three])
      have h3 : (-FlatTorus.orientation 3).Preserves (FlatTorus.orientation 3) R := by
        have := Manifold.Orientation.preserves_neg_neg_iff.2 h2
        rwa [show -(-FlatTorus.orientation 3) = FlatTorus.orientation 3 from
          Manifold.Orientation.neg_neg _] at this
      exact h1.diffeomorph_trans h3
    · rw [← torusPhase_toFlat y]
      obtain ⟨x, hx⟩ := proj_surjective (toFlat y)
      show torusPhase _ (R (toFlat y)) = _
      rw [← hx, involutionDiffeo_proj, torusPhase_proj, torusPhase_proj]
      simp [latticeMap_apply, middleReflection, Fin.sum_univ_three]

/-- The solid torus has a closure on the flat three-torus whose surface is dual to the first
coordinate. -/
theorem exists_flatClosure :
    ∃ C : sutures.Closure (FlatTorus.orientation 3),
      C.dual = torusPhase (Pi.single (0 : Fin 3) 1) ∧
        C.genus = 1 := by
  obtain ⟨Φ, hΦ, hd⟩ := exists_preserves
  refine ⟨closure.transport Φ hΦ, funext fun q => ?_, ?_⟩
  · show ballDual (Φ.symm q) = _
    rw [← hd, Φ.apply_symm_apply]
  · rw [SuturedManifold.Closure.genus_transport]
    have e : closure.surface =
        {y : Torus3 | (Test.circleTimesCoord y).1 = Circle.exp Real.pi} := by
      show inclM '' sutures.rPlus ∪ inclT '' _ = _
      rw [show sutures.rPlus = {p | height p = 1} from Set.ext fun p => (height_eq_one_iff p).symm]
      exact image_union_eq (one_pow 2)
    unfold SuturedManifold.Closure.genus
    rw [e, eulerCharacteristic_level Surface.isOfType_torusOverHalfSpace]
    norm_num

end Sutured.SolidTorus
