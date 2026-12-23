import Canon.RepresentationTheory.GeometricLanglands.Relative.HypersphericalDatum
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

noncomputable section

open CategoryTheory AlgebraicGeometry.AffineGroupScheme
open scoped TensorProduct

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Relative.HypersphericalDatum

variable (K : Type) [CommRing K]

/-- `SL₂` as a group functor on commutative `K`-algebras, `R ↦ SL₂(R)`. -/
def slG : CommAlgCat.{0} K ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) R)
  map φ := GrpCat.ofHom (Matrix.SpecialLinearGroup.map φ.hom.toRingHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Matrix.ext fun _ _ => rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Matrix.ext fun _ _ => rfl))

/-- The determinant form `ω(x, y) = x₀y₁ - x₁y₀` on `R²`. -/
def detForm (R : Type) [CommRing R] : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem detForm_apply (R : Type) [CommRing R] (x y : Fin 2 → R) :
    detForm R x y = x 0 * y 1 - x 1 * y 0 := rfl

theorem detForm_mulVec (R : Type) [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) : detForm R (M.mulVec x) (M.mulVec y) = M.det * detForm R x y := by
  simp only [detForm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- The determinant form is symplectic: alternating and `S ≅ S^*`. -/
theorem detForm_isSymplectic : (detForm K).IsSymplectic := by
  refine ⟨fun x => by simp only [detForm_apply]; ring, fun v w h => ?_, fun ξ => ?_⟩
  · have h1 := congrArg (fun f : Module.Dual K (Fin 2 → K) => f (Pi.single 1 1)) h
    have h0 := congrArg (fun f : Module.Dual K (Fin 2 → K) => f (Pi.single 0 1)) h
    simp [detForm_apply] at h1 h0
    funext i
    fin_cases i
    · exact h1
    · exact h0
  · refine ⟨![ξ (Pi.single 1 1), -ξ (Pi.single 0 1)], LinearMap.ext fun y => ?_⟩
    rw [detForm_apply, LinearMap.pi_apply_eq_sum_univ ξ y, Fin.sum_univ_two]
    have e : ∀ i : Fin 2, (fun j : Fin 2 => if i = j then (1 : K) else 0) = Pi.single i 1 :=
      fun i => funext fun j => by
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
    simp only [e, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- `R ⊗_K K² ≃ R²`. -/
def stdEquiv (R : Type) [CommRing R] [Algebra K R] : R ⊗[K] (Fin 2 → K) ≃ₗ[R] (Fin 2 → R) :=
  TensorProduct.piScalarRight K R R (Fin 2)

theorem stdEquiv_tmul (R : Type) [CommRing R] [Algebra K R] (r : R) (v : Fin 2 → K) :
    stdEquiv K R (r ⊗ₜ v) = fun i => v i • r := rfl

/-- `GL(R ⊗_K K²) ≃ GL₂(R)`, taking matrices in the standard basis. -/
def glMatEquiv (R : Type) [CommRing R] [Algebra K R] :
    (Module.End R (R ⊗[K] (Fin 2 → K)))ˣ ≃* (Matrix (Fin 2) (Fin 2) R)ˣ :=
  Units.mapEquiv (((stdEquiv K R).conjRingEquiv).trans
    (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin 2)).toRingEquiv).toMulEquiv

theorem stdEquiv_glMatEquiv_symm (R : Type) [CommRing R] [Algebra K R]
    (M : (Matrix (Fin 2) (Fin 2) R)ˣ) (x : R ⊗[K] (Fin 2 → K)) :
    stdEquiv K R (((glMatEquiv K R).symm M : Module.End R _) x) =
      (M : Matrix (Fin 2) (Fin 2) R).mulVec (stdEquiv K R x) := by
  set g := (glMatEquiv K R).symm M
  have hM : (M : Matrix (Fin 2) (Fin 2) R) =
      LinearMap.toMatrix' ((stdEquiv K R).conjRingEquiv (g : Module.End R _)) := by
    rw [← MulEquiv.apply_symm_apply (glMatEquiv K R) M]
    rfl
  rw [hM, LinearMap.toMatrix'_mulVec]
  change _ = stdEquiv K R ((g : Module.End R _) ((stdEquiv K R).symm (stdEquiv K R x)))
  rw [LinearEquiv.symm_apply_apply]

theorem glMatEquiv_apply (R : Type) [CommRing R] [Algebra K R]
    (g : (Module.End R (R ⊗[K] (Fin 2 → K)))ˣ) (i j : Fin 2) :
    ((glMatEquiv K R g : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) i j =
      stdEquiv K R ((g : Module.End R _) ((1 : R) ⊗ₜ Pi.single j 1)) i := by
  simp [glMatEquiv, LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conjRingEquiv, stdEquiv]

theorem stdEquiv_rTensor {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) (w : R ⊗[K] (Fin 2 → K)) (i : Fin 2) :
    stdEquiv K S (φ.toLinearMap.rTensor _ w) i = φ (stdEquiv K R w i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r v => simp [stdEquiv_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem glMatEquiv_map {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) (g : (Module.End R (R ⊗[K] (Fin 2 → K)))ˣ) :
    glMatEquiv K S (Units.map (Module.End.baseChangeAlgHom φ) g) =
      Units.map (φ.toRingHom.mapMatrix : Matrix (Fin 2) (Fin 2) R →+* _).toMonoidHom
        (glMatEquiv K R g) := by
  apply Units.ext
  ext i j
  rw [glMatEquiv_apply]
  change _ = φ (((glMatEquiv K R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
    Matrix (Fin 2) (Fin 2) R) i j)
  rw [glMatEquiv_apply, ← stdEquiv_rTensor]
  simp [Module.End.baseChangeAlgHom]

/-- The standard representation `SL₂ → GL(K²)`. -/
def stdRep : Representation (slG K) (Fin 2 → K) where
  app R := GrpCat.ofHom (((glMatEquiv K R).symm.toMonoidHom).comp
    Matrix.SpecialLinearGroup.toGL)
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun (t : Matrix.SpecialLinearGroup (Fin 2) R) =>
    (glMatEquiv K S).injective (by
      change glMatEquiv K S ((glMatEquiv K S).symm (Matrix.SpecialLinearGroup.toGL
          (Matrix.SpecialLinearGroup.map φ.hom.toRingHom t))) =
        glMatEquiv K S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv K R).symm (Matrix.SpecialLinearGroup.toGL t)))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      apply Units.ext
      ext i j
      rfl))

theorem stdEquiv_stdRep (R : CommAlgCat.{0} K) (h : Matrix.SpecialLinearGroup (Fin 2) R)
    (x : R ⊗[K] (Fin 2 → K)) :
    stdEquiv K R (Units.val (α := Module.End R (R ⊗[K] (Fin 2 → K))) (((stdRep K).app R).hom h) x) =
      (h : Matrix (Fin 2) (Fin 2) R).mulVec (stdEquiv K R x) :=
  stdEquiv_glMatEquiv_symm K R _ x

theorem baseChange_detForm (R : Type) [CommRing R] [Algebra K R] (x y : R ⊗[K] (Fin 2 → K)) :
    LinearMap.BilinForm.baseChange R (detForm K) x y =
      detForm R (stdEquiv K R x) (stdEquiv K R y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b w =>
      simp only [LinearMap.BilinForm.baseChange_tmul, stdEquiv_tmul, detForm_apply,
        Algebra.smul_def, map_sub, map_mul]
      ring

/-- The identification `A ⊗_ℤ ℤ² ≃ A² ≃ A ⊗_ℚ ℚ²` for a `ℚ`-algebra `A`. -/
def intRatEquiv (A : CommAlgCat.{0} ℚ) :=
  (stdEquiv ℤ ((restrictScalarsFunctor ℚ ℤ).obj A)).toAddEquiv.trans
    (stdEquiv ℚ A).symm.toAddEquiv

theorem stdEquiv_intRatEquiv (A : CommAlgCat.{0} ℚ) (x) :
    stdEquiv ℚ A (intRatEquiv A x) = stdEquiv ℤ ((restrictScalarsFunctor ℚ ℤ).obj A) x :=
  (stdEquiv ℚ A).apply_symm_apply _

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Relative.HypersphericalDatum
