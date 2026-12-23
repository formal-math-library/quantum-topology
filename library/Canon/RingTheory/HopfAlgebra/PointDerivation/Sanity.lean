import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.RepresentationTheory.Endoscopy.AffineSpringer
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.Basic

/-!
# Tests for the Lie algebra of an affine group scheme

On `SL_n` a point derivation is the matrix of its values at the entries, the bracket is the
commutator of matrices and the adjoint action is conjugation; for `n = 2` these matrices are
exactly the traceless ones.  A linear form is a point derivation exactly when it is primitive in
the dual, and a finite group has no nonzero point derivation.  Point derivations are Mathlib's
derivations with values in the ground ring.
-/

noncomputable section

namespace HopfAlgebra.PointDerivationSanity

open Coalgebra TensorProduct Matrix HopfAlgebra

section Agreement

universe u

variable (R : Type u) [CommRing R]

/-- The carrier is that of the tangent Lie algebra of a group object. -/
theorem agree_tangentLieSubalgebra (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)
    (D : WithConv (FunctionAlgebra R G →ₗ[R] R)) :
    D ∈ tangentLieSubalgebra R G ↔
      D ∈ pointDerivationSubalgebra R (FunctionAlgebra R G) :=
  Iff.rfl

/-- The carrier is that of `HopfAlgebra.lieAlgebra` with values in the base ring. -/
theorem agree_lieAlgebra (H : Type u) [CommRing H] [HopfAlgebra R H] (D : H →ₗ[R] R) :
    D ∈ HopfAlgebra.lieAlgebra R H R ↔
      WithConv.toConv D ∈ pointDerivationSubalgebra R H := by
  refine forall₂_congr fun a b ↦ ?_
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [mul_comm (counit (R := R) b)]

/-- Every linear form with the Leibniz rule is a point derivation, with the same values. -/
theorem exists_of_leibniz (H : Type u) [CommRing H] [HopfAlgebra R H] (D : H →ₗ[R] R)
    (hD : ∀ a b, D (a * b) = counit a * D b + D a * counit b) :
    ∃ ξ : PointDerivation R H, PointDerivation.toForm R H ξ = D :=
  ⟨PointDerivation.mk D hD, rfl⟩

/-- Point derivations are Mathlib's derivations with values in the ground ring, on which a function
acts by its value at the unit. -/
theorem exists_equiv_derivation (H : Type u) [CommRing H] [HopfAlgebra R H] :
    letI : Module H R := Module.compHom R (Bialgebra.counitAlgHom R H).toRingHom
    ∃ e : PointDerivation R H ≃+ Derivation R H R,
      ∀ ξ a, e ξ a = PointDerivation.toForm R H ξ a := by
  let _ : Module H R := Module.compHom R (Bialgebra.counitAlgHom R H).toRingHom
  have hs : ∀ (a : H) (x : R), a • x = counit (R := R) a * x := fun _ _ => rfl
  exact ⟨{
    toFun ξ := .mk' (PointDerivation.toForm R H ξ) fun a b => by
      rw [PointDerivation.toForm_mul, hs, hs, mul_comm (PointDerivation.toForm R H ξ a)]
    invFun D := .mk D fun a b =>
      (D.leibniz a b).trans (congrArg (counit (R := R) a * D b + ·) (mul_comm _ _))
    left_inv ξ := PointDerivation.ext fun _ => rfl
    right_inv D := Derivation.ext fun _ => rfl
    map_add' ξ η := Derivation.ext fun _ => rfl }, fun _ _ => rfl⟩

/-- The counit is not a point derivation. -/
theorem counit_not_pointDerivation (H : Type u) [CommRing H] [HopfAlgebra R H] [Nontrivial R] :
    ¬ ∃ ξ : PointDerivation R H, PointDerivation.toForm R H ξ = counit := by
  rintro ⟨ξ, h⟩
  have h1 := PointDerivation.toForm_one ξ
  rw [h, Bialgebra.counit_one] at h1
  exact one_ne_zero h1

/-- A linear form is a point derivation exactly when it is primitive in the dual: composed with
the product it is `D ⊗ ε + ε ⊗ D`. -/
theorem exists_toForm_eq_iff_primitive (H : Type u) [CommRing H] [HopfAlgebra R H]
    (D : H →ₗ[R] R) :
    (∃ ξ : PointDerivation R H, PointDerivation.toForm R H ξ = D) ↔
      D ∘ₗ LinearMap.mul' R H = LinearMap.mul' R R ∘ₗ
        (TensorProduct.map D counit + TensorProduct.map counit D) := by
  constructor
  · rintro ⟨ξ, rfl⟩
    exact TensorProduct.ext' fun a b => by simp [PointDerivation.toForm_mul, add_comm]
  · refine fun h => exists_of_leibniz R H D fun a b => ?_
    simpa [add_comm] using LinearMap.congr_fun h (a ⊗ₜ b)

/-- Non-example. The constant group scheme of a finite group has Lie algebra `0`: a point
derivation kills the idempotents `δ_x`. -/
theorem pointDerivation_functions_subsingleton (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    letI := Hadic.FunctionMonoid.hopfAlgebra R G
    Subsingleton (PointDerivation R (G → R)) := by
  let := Hadic.FunctionMonoid.hopfAlgebra R G
  have h0 : ∀ (ξ : PointDerivation R (G → R)) (x : G),
      PointDerivation.toForm R _ ξ (Pi.single x 1) = 0 := fun ξ x => by
    have h := PointDerivation.toForm_mul ξ (Pi.single x 1) (Pi.single x 1)
    change _ = (Pi.single x 1 : G → R) 1 * _ + _ * (Pi.single x 1 : G → R) 1 at h
    rw [← Pi.single_mul, mul_one] at h
    by_cases hx : x = 1
    · subst hx; simpa using h
    · simpa [Ne.symm hx] using h
  refine ⟨fun ξ η => PointDerivation.ext fun f => ?_⟩
  rw [pi_eq_sum_univ' f]
  simp [map_sum, h0]

end Agreement

section Adjoint

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- The point derivations are the tangent vectors at the unit: a linear form `D` is one exactly
when `ε + D t` is a point of the group over the dual numbers `k[t] / t²`. -/
theorem exists_toForm_eq_iff_dualNumber (D : H →ₗ[k] k) :
    (∃ ξ : PointDerivation k H, PointDerivation.toForm k H ξ = D) ↔
      ∃ φ : H →ₐ[k] DualNumber k, ∀ a, (φ a).fst = counit (R := k) a ∧ (φ a).snd = D a := by
  constructor
  · rintro ⟨ξ, rfl⟩
    let f : H →ₗ[k] DualNumber k :=
      { toFun := fun a => TrivSqZeroExt.inl (counit (R := k) a) +
          TrivSqZeroExt.inr (PointDerivation.toForm k H ξ a)
        map_add' := fun a b => TrivSqZeroExt.ext (by simp) (by simp)
        map_smul' := fun c a => TrivSqZeroExt.ext (by simp) (by simp) }
    exact ⟨AlgHom.ofLinearMap f (TrivSqZeroExt.ext (by simp [f]) (by
        simp [f, PointDerivation.toForm_one])) fun a b => TrivSqZeroExt.ext (by simp [f]) (by
        simp [f, PointDerivation.toForm_mul, mul_comm]), fun a => ⟨by simp [f], by simp [f]⟩⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨PointDerivation.mk D fun a b => ?_, rfl⟩
    rw [← (hφ (a * b)).2, map_mul, TrivSqZeroExt.snd_mul, (hφ a).1, (hφ a).2, (hφ b).1, (hφ b).2]
    simp [mul_comm]

/-- The adjoint action of the unit is the identity. -/
theorem adjoint_one (ξ : PointDerivation k H) :
    PointDerivation.adjoint (1 : WithConv (H →ₐ[k] k)).ofConv ξ = ξ :=
  LinearMap.congr_fun (map_one (lieAdjointRepresentation k H)) ξ

/-- The adjoint action of a product of points is the composite. -/
theorem adjoint_mul (g h : WithConv (H →ₐ[k] k)) (ξ : PointDerivation k H) :
    PointDerivation.adjoint (g * h).ofConv ξ =
      PointDerivation.adjoint g.ofConv (PointDerivation.adjoint h.ofConv ξ) :=
  LinearMap.congr_fun (map_mul (lieAdjointRepresentation k H) g h) ξ

/-- A point and its inverse are inverse to each other as linear forms, for the convolution. -/
theorem toConv_pointInv_mul (g : H →ₐ[k] k) :
    WithConv.toConv (pointInv g).toLinearMap * WithConv.toConv g.toLinearMap = 1 := by
  have h := congrArg (fun x : WithConv (H →ₐ[k] k) => WithConv.toConv x.ofConv.toLinearMap)
    (inv_mul_cancel (WithConv.toConv g))
  rwa [AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convOne] at h

/-- The adjoint action respects the bracket. -/
theorem adjoint_lie (g : H →ₐ[k] k) (ξ η : PointDerivation k H) :
    PointDerivation.adjoint g ⁅ξ, η⁆ =
      ⁅PointDerivation.adjoint g ξ, PointDerivation.adjoint g η⁆ := by
  have hlie : ∀ ξ η : PointDerivation k H,
      WithConv.toConv (PointDerivation.toForm k H ⁅ξ, η⁆) =
        WithConv.toConv (PointDerivation.toForm k H ξ) *
            WithConv.toConv (PointDerivation.toForm k H η) -
          WithConv.toConv (PointDerivation.toForm k H η) *
            WithConv.toConv (PointDerivation.toForm k H ξ) := fun _ _ => rfl
  have key : ∀ x y : WithConv (H →ₗ[k] k),
      WithConv.toConv g.toLinearMap * x * WithConv.toConv (pointInv g).toLinearMap *
        (WithConv.toConv g.toLinearMap * y * WithConv.toConv (pointInv g).toLinearMap) =
      WithConv.toConv g.toLinearMap * (x * y) * WithConv.toConv (pointInv g).toLinearMap :=
    fun x y => by
      rw [mul_assoc _ (WithConv.toConv (pointInv g).toLinearMap), ← mul_assoc _ _
        (WithConv.toConv (pointInv g).toLinearMap), ← mul_assoc _ (WithConv.toConv g.toLinearMap),
        toConv_pointInv_mul, one_mul]
      simp only [mul_assoc]
  refine PointDerivation.ext fun a => LinearMap.congr_fun (congrArg WithConv.ofConv ?_) a
  rw [PointDerivation.toConv_toForm_adjoint, hlie, hlie, PointDerivation.toConv_toForm_adjoint,
    PointDerivation.toConv_toForm_adjoint, key, key, mul_sub, sub_mul]

/-- The Lie algebra of a commutative group is abelian. -/
theorem lie_eq_zero_of_isCocomm [Coalgebra.IsCocomm k H] (ξ η : PointDerivation k H) :
    ⁅ξ, η⁆ = 0 :=
  PointDerivation.ext fun a => by
    rw [PointDerivation.toForm_lie, mul_comm, sub_self, map_zero, LinearMap.zero_apply]

/-- A commutative group acts trivially on its Lie algebra. -/
theorem adjoint_eq_id_of_isCocomm [Coalgebra.IsCocomm k H] (g : H →ₐ[k] k) :
    PointDerivation.adjoint g = LinearMap.id := by
  refine LinearMap.ext fun ξ => PointDerivation.ext fun a =>
    LinearMap.congr_fun (congrArg WithConv.ofConv ?_) a
  rw [PointDerivation.toConv_toForm_adjoint, mul_comm, ← mul_assoc, toConv_pointInv_mul, one_mul]
  rfl

end Adjoint

section SpecialLinear

variable {k : Type} [CommRing k] {n : ℕ}

/-- The matrix of a point derivation of `SL_n`. -/
def toMatrix (ξ : PointDerivation k (SpecialLinearFunctions k n)) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j ↦
    PointDerivation.toForm k _ ξ (SpecialLinearFunctions.entry k n i j)

/-- The matrix of a point of `SL_n`. -/
def pointMatrix (g : SpecialLinearFunctions k n →ₐ[k] k) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j ↦ g (SpecialLinearFunctions.entry k n i j)

/-- The comultiplication of an entry. -/
theorem comul_entry (i j : Fin n) :
    comul (R := k) (SpecialLinearFunctions.entry k n i j) =
      ∑ l, SpecialLinearFunctions.entry k n i l ⊗ₜ[k] SpecialLinearFunctions.entry k n l j :=
  SpecialLinearFunctions.comulAlg_entry k n i j

/-- The bracket is the commutator of matrices. -/
theorem toMatrix_lie (ξ η : PointDerivation k (SpecialLinearFunctions k n)) :
    toMatrix ⁅ξ, η⁆ = toMatrix ξ * toMatrix η - toMatrix η * toMatrix ξ := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [toMatrix, Matrix.of_apply]
  rw [PointDerivation.toForm_lie, LinearMap.convMul_apply, LinearMap.convMul_apply, comul_entry]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- The adjoint action is conjugation of matrices. -/
theorem toMatrix_adjoint (g : SpecialLinearFunctions k n →ₐ[k] k)
    (ξ : PointDerivation k (SpecialLinearFunctions k n)) :
    toMatrix (PointDerivation.adjoint g ξ) =
      pointMatrix g * toMatrix ξ * adjugate (pointMatrix g) := by
  ext i j
  have hR : rightShift (pointInv g) (SpecialLinearFunctions.entry k n i j) =
      ∑ m, adjugate (pointMatrix g) m j • SpecialLinearFunctions.entry k n i m := by
    rw [rightShift, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      comul_entry, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_tmul,
      AlgHom.id_apply]
    congr 1
    rw [pointInv, AlgHom.comp_apply]
    rw [show antipodeAlgHom k _ (SpecialLinearFunctions.entry k n m j) =
      adjugate (SpecialLinearFunctions.generic k n) m j from
        SpecialLinearFunctions.antipodeAlg_entry k n m j]
    exact congrFun (congrFun (AlgHom.map_adjugate g (SpecialLinearFunctions.generic k n)) m) j
  have hL : ∀ m, leftShift g (SpecialLinearFunctions.entry k n i m) =
      ∑ l, pointMatrix g i l • SpecialLinearFunctions.entry k n l m := by
    intro m
    rw [leftShift, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      comul_entry, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lid_tmul,
      AlgHom.id_apply]
    rfl
  simp only [toMatrix, Matrix.of_apply, PointDerivation.adjoint_apply, pointConjugation,
    AlgHom.comp_apply, hR, map_sum, map_smul, hL, smul_eq_mul, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- A point derivation of `SL_n` is determined by its matrix. -/
theorem toMatrix_injective :
    Function.Injective (toMatrix : PointDerivation k (SpecialLinearFunctions k n) → _) := by
  intro ξ η h
  refine PointDerivation.ext fun a ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ a
  change PointDerivation.toForm k _ ξ (SpecialLinearFunctions.mk k n p) =
    PointDerivation.toForm k _ η (SpecialLinearFunctions.mk k n p)
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      map_smul, PointDerivation.toForm_one, PointDerivation.toForm_one]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ij hp =>
    rw [map_mul, PointDerivation.toForm_mul, PointDerivation.toForm_mul, hp]
    exact congrArg₂ (· + ·)
      (congrArg _ (congrFun (congrFun h ij.1) ij.2)) rfl

/-- For `SL₂` every traceless matrix is the matrix of a point derivation. -/
theorem exists_toMatrix_eq (X : Matrix (Fin 2) (Fin 2) k) (hX : X.trace = 0) :
    ∃ ξ : PointDerivation k (SpecialLinearFunctions k 2), toMatrix ξ = X := by
  let N : Matrix (Fin 2) (Fin 2) (DualNumber k) :=
    Matrix.of fun i j ↦ TrivSqZeroExt.inl ((1 : Matrix (Fin 2) (Fin 2) k) i j) +
      TrivSqZeroExt.inr (X i j)
  have hN : N.det = 1 := by
    rw [Matrix.det_fin_two]
    rw [Matrix.trace_fin_two] at hX
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [N]
    · simp [N]
      linear_combination hX
  let F := SpecialLinearFunctions.lift (k := k) N hN
  have hfst : (TrivSqZeroExt.fstHom k k k).comp F =
      Bialgebra.counitAlgHom k (SpecialLinearFunctions k 2) :=
    SpecialLinearFunctions.algHom_ext fun i j ↦ by
      change TrivSqZeroExt.fst (F _) = SpecialLinearFunctions.counitAlg k 2 _
      rw [SpecialLinearFunctions.counitAlg_entry, SpecialLinearFunctions.lift_entry]
      simp [N]
  refine ⟨PointDerivation.mk ((TrivSqZeroExt.sndHom k k) ∘ₗ F.toLinearMap) fun a b ↦ ?_, ?_⟩
  · have ha : ∀ x, (F x).fst = counit (R := k) x := fun x ↦ DFunLike.congr_fun hfst x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, TrivSqZeroExt.sndHom_apply,
      TrivSqZeroExt.snd_mul, ha, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
  · ext i j
    simp [toMatrix, N, F, TrivSqZeroExt.sndHom_apply]

/-- For `SL₂` the matrix of a point derivation is traceless. -/
theorem trace_toMatrix (ξ : PointDerivation k (SpecialLinearFunctions k 2)) :
    (toMatrix ξ).trace = 0 := by
  have h := congrArg (PointDerivation.toForm k _ ξ) (SpecialLinearFunctions.det_generic k 2)
  rw [Matrix.det_fin_two, map_sub, PointDerivation.toForm_mul, PointDerivation.toForm_mul,
    PointDerivation.toForm_one] at h
  have hc : ∀ i j, counit (R := k) (SpecialLinearFunctions.entry k 2 i j) =
      (1 : Matrix (Fin 2) (Fin 2) k) i j := SpecialLinearFunctions.counitAlg_entry k 2
  simp [SpecialLinearFunctions.generic, hc] at h
  rw [Matrix.trace_fin_two]
  simp only [toMatrix, Matrix.of_apply]
  linear_combination h

/-- The Lie algebra of `SL₂` is not abelian. -/
theorem lie_ne_zero :
    ∃ ξ η : PointDerivation ℚ (SpecialLinearFunctions ℚ 2), ⁅ξ, η⁆ ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := exists_toMatrix_eq (k := ℚ) !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
  obtain ⟨η, hη⟩ := exists_toMatrix_eq (k := ℚ) !![0, 0; 1, 0] (by simp [Matrix.trace_fin_two])
  refine ⟨ξ, η, fun h ↦ ?_⟩
  have h' := toMatrix_lie ξ η
  rw [h, hξ, hη] at h'
  have := congrFun (congrFun h' 0) 0
  simp [toMatrix] at this

end SpecialLinear

section Field

/-- Conjugation by `diag (2, 1/2)` multiplies the upper entry of a tangent vector by `4`. -/
theorem adjoint_torus_upper :
    ∀ (g : SpecialLinearFunctions ℚ 2 →ₐ[ℚ] ℚ)
      (ξ : PointDerivation ℚ (SpecialLinearFunctions ℚ 2)),
      g (SpecialLinearFunctions.entry ℚ 2 0 0) = 2 →
      g (SpecialLinearFunctions.entry ℚ 2 0 1) = 0 →
      g (SpecialLinearFunctions.entry ℚ 2 1 0) = 0 →
      g (SpecialLinearFunctions.entry ℚ 2 1 1) = 1 / 2 →
      PointDerivation.toForm ℚ _ ξ (SpecialLinearFunctions.entry ℚ 2 0 1) = 1 →
      PointDerivation.toForm ℚ _ (PointDerivation.adjoint g ξ)
        (SpecialLinearFunctions.entry ℚ 2 0 1) = 4 := by
  intro g ξ h00 h01 h10 h11 hξ
  have h := congrFun (congrFun (toMatrix_adjoint g ξ) 0) 1
  simp [toMatrix, pointMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    h00, h01, h10, h11, hξ] at h
  rw [h]
  norm_num

/-- The bracket of the upper and lower tangent vectors has first diagonal entry `1`. -/
theorem lie_upper_lower :
    ∀ ξ η : PointDerivation ℚ (SpecialLinearFunctions ℚ 2),
      PointDerivation.toForm ℚ _ ξ (SpecialLinearFunctions.entry ℚ 2 0 0) = 0 →
      PointDerivation.toForm ℚ _ ξ (SpecialLinearFunctions.entry ℚ 2 0 1) = 1 →
      PointDerivation.toForm ℚ _ η (SpecialLinearFunctions.entry ℚ 2 0 0) = 0 →
      PointDerivation.toForm ℚ _ η (SpecialLinearFunctions.entry ℚ 2 0 1) = 0 →
      PointDerivation.toForm ℚ _ η (SpecialLinearFunctions.entry ℚ 2 1 0) = 1 →
      PointDerivation.toForm ℚ _ ⁅ξ, η⁆ (SpecialLinearFunctions.entry ℚ 2 0 0) = 1 := by
  intro ξ η a b c d e
  have h := congrFun (congrFun (toMatrix_lie ξ η) 0) 0
  simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, e] at h
  exact h

/-- Over a field the Lie algebra of `SL₃` is finite dimensional. -/
theorem finite_specialLinear :
    Module.Finite ℚ (PointDerivation ℚ (SpecialLinearFunctions ℚ 3)) :=
  inferInstance

end Field

end HopfAlgebra.PointDerivationSanity

end
