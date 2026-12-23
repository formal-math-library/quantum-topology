import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Published2.SphereVolume

/-!
# Tests for the volume form of the sphere

* The volume form is `1` on an orthonormal frame that is positive after the outward normal, and the
  opposite orientation of the space changes its sign.
* The integral over the sphere of dimension three is `2 π²`.
-/

namespace Published2.SphereVolume.Sanity

open Metric Module
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)] {o : Orientation ℝ E (Fin (n + 1))} {p : sphere (0 : E) 1}

/-- The value on tangent vectors. -/
theorem volumeForm_apply (v : Fin n → TangentSpace (𝓡 n) p) : volumeForm o p v =
    o.volumeForm (Fin.cons (p : E) fun i => mvfderiv (𝓡 n) (Subtype.val : sphere (0 : E) 1 → E) p (v i)) :=
  rfl

/-- The volume form is `1` on the frame that a positive orthonormal basis of the space gives when
its first vector is the outward normal. -/
theorem volumeForm_eq_one (b : OrthonormalBasis (Fin (n + 1)) ℝ E) (hb : b.toBasis.orientation = o)
    (hp : b 0 = p) (v : Fin n → TangentSpace (𝓡 n) p)
    (hv : ∀ i, mvfderiv (𝓡 n) (Subtype.val : sphere (0 : E) 1 → E) p (v i) = b i.succ) :
    volumeForm o p v = 1 := by
  have h : (Fin.cons (p : E) fun i => mvfderiv (𝓡 n) (Subtype.val : sphere (0 : E) 1 → E) p (v i)) = b :=
    funext fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      exacts [hp.symm, hv i]
  rw [volumeForm_apply, h, o.volumeForm_robust b hb, ← b.coe_toBasis, Basis.det_self]

/-- The opposite orientation gives the opposite form. -/
theorem volumeForm_neg (v : Fin n → TangentSpace (𝓡 n) p) :
    volumeForm (-o) p v = -volumeForm o p v := by
  rw [volumeForm_apply, volumeForm_apply, o.volumeForm_neg_orientation]
  rfl

/-- **Example.** The volume of the unit sphere of `ℝ⁴` is `2 π²`. -/
theorem integral_volumeForm [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)] :
    Manifold.integral (𝓡 3) (Manifold.sphereOrientation 3)
    (volumeForm (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation) = 2 * Real.pi ^ 2 := by
  refine (congrArg _ (Manifold.eq_smul_quatVolume (c := 1) fun p => ?_)).trans
    ((congrArg _ (funext fun p => one_smul ℝ (Manifold.quatVolume p))).trans Manifold.integral_quatVolume)
  rw [volumeForm_apply, Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 4) ℝ) rfl,
    Basis.det_apply]
  have hv : (Fin.cons (p : EuclideanSpace ℝ (Fin 4)) fun i => mvfderiv (𝓡 3)
      (Subtype.val : Manifold.RoundThree → EuclideanSpace ℝ (Fin 4)) p (Manifold.quatTriple p i)) =
      ![(p : EuclideanSpace ℝ (Fin 4)), Manifold.quatMul p (EuclideanSpace.single 0 1),
        Manifold.quatMul p (EuclideanSpace.single 1 1), Manifold.quatMul p (EuclideanSpace.single 2 1)] := by
    funext i
    fin_cases i
    exacts [rfl, Manifold.mvfderiv_coe_quatFrame p _, Manifold.mvfderiv_coe_quatFrame p _,
      Manifold.mvfderiv_coe_quatFrame p _]
  have hp := Manifold.sum_sq_of_mem_sphere_fin_four p
  refine (congrArg (fun v => Matrix.det (Basis.toMatrix _ v)) hv).trans ?_
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Basis.toMatrix_apply,
    Manifold.quatMul_apply_zero, Manifold.quatMul_apply_one, Manifold.quatMul_apply_two,
    Manifold.quatMul_apply_three]
  linear_combination ((p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
      (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 + 1) * hp

end Published2.SphereVolume.Sanity
