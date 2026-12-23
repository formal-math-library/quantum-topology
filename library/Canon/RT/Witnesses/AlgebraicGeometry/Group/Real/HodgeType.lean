import Canon.AlgebraicGeometry.Group.Real.HodgeType
import Canon.AlgebraicGeometry.Group.Real.HodgeType.Sanity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

open HopfAlgebra Complex TensorProduct ReductivePinningSanity.GL2 HodgeTypeSanity

namespace RT.Witnesses.AlgebraicGeometry.Group.Real.HodgeType

/-- The algebraic action of `ℂ^×` on `GL₂` by conjugation by `diag(z, 1)`: the Hodge cocharacter
of `U(1, 1)` (weights `-1, 0, 1` on the coordinates). -/
def u11GmAction : GmAction (GL2 ℂ) := conjDiagGmAction 1

/-- Two ring maps out of `ℂ[GL₂]` agreeing on the scalars and on the `x_{ij}` are equal. -/
lemma ringHom_ext_GL2 {B : Type*} [CommRing B] {f g : GL2 ℂ →+* B}
    (hC : ∀ c : ℂ, f (algebraMap ℂ (GL2 ℂ) c) = g (algebraMap ℂ (GL2 ℂ) c))
    (hx : ∀ i j, f (x i j) = g (x i j)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (det ℂ))
    (MvPolynomial.ringHom_ext (fun c => hC c) (fun ij => hx ij.1 ij.2))

/-- `det⁻¹` is the inverse of `det` under any algebra map. -/
lemma algHom_dinv {A : Type*} [Field A] [Algebra ℂ A] (f : GL2 ℂ →ₐ[ℂ] A) :
    f dinv = (f (x 0 0) * f (x 1 1) - f (x 0 1) * f (x 1 0))⁻¹ := by
  have := congrArg f (det_mul_dinv (k := ℂ))
  simp only [map_mul, map_sub, map_one] at this
  exact eq_inv_of_mul_eq_one_right this

/-- The values of `σ` on the coordinates. -/
def σv : Fin 2 → Fin 2 → GL2 ℂ :=
  ![![x 1 1 * dinv, x 1 0 * dinv], ![x 0 1 * dinv, x 0 0 * dinv]]

lemma σv_det : σv 0 0 * σv 1 1 - σv 0 1 * σv 1 0 = (dinv : GL2 ℂ) := by
  simp only [σv, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (dinv : GL2 ℂ) * det_mul_dinv (k := ℂ)

/-- `σ` on polynomials: conjugate the coefficients, `x_{ij} ↦ σv i j`. -/
def σPoly : MvPolynomial (Fin 2 × Fin 2) ℂ →+* GL2 ℂ :=
  MvPolynomial.eval₂Hom ((algebraMap ℂ (GL2 ℂ)).comp (starRingEnd ℂ)) fun ij => σv ij.1 ij.2

lemma isUnit_dinv : IsUnit (dinv : GL2 ℂ) :=
  IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact det_mul_dinv)

/-- The antilinear ring map `σ` of `ℂ[GL₂]`. -/
def σRing : GL2 ℂ →+* GL2 ℂ :=
  IsLocalization.Away.lift (det ℂ) (g := σPoly) (by
    rw [det]
    simp only [σPoly, map_sub, map_mul, MvPolynomial.eval₂Hom_X']
    rw [σv_det]
    exact isUnit_dinv)

lemma σRing_x (i j : Fin 2) : σRing (x i j) = σv i j := by
  simp [σRing, x, σPoly]

lemma σRing_algebraMap (c : ℂ) :
    σRing (algebraMap ℂ (GL2 ℂ) c) = algebraMap ℂ (GL2 ℂ) (starRingEnd ℂ c) := by
  change σRing (algebraMap (MvPolynomial (Fin 2 × Fin 2) ℂ) (GL2 ℂ) (MvPolynomial.C c)) = _
  simp [σRing, σPoly]

lemma σRing_det :
    σRing (x 0 0 * x 1 1 - x 0 1 * x 1 0) = dinv := by
  simp only [map_sub, map_mul, σRing_x]
  exact σv_det

lemma σRing_dinv : σRing dinv = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  have h1 := congrArg σRing (det_mul_dinv (k := ℂ))
  rw [map_mul, σRing_det, map_one] at h1
  linear_combination (x 0 0 * x 1 1 - x 0 1 * x 1 0) * h1 -
    σRing dinv * det_mul_dinv (k := ℂ)

lemma σRing_smul (c : ℂ) (h : GL2 ℂ) : σRing (c • h) = starRingEnd ℂ c • σRing h := by
  rw [Algebra.smul_def, map_mul, σRing_algebraMap, ← Algebra.smul_def]

/-- `σ` as an antilinear map. -/
def σₛₗ : GL2 ℂ →ₛₗ[starRingEnd ℂ] GL2 ℂ where
  toFun := σRing
  map_add' := map_add σRing
  map_smul' := σRing_smul

lemma σₛₗ_apply (h : GL2 ℂ) : σₛₗ h = σRing h := rfl

/-- `σ ⊗ σ` is multiplicative. -/
lemma map_σ_mul (u v : GL2 ℂ ⊗[ℂ] GL2 ℂ) :
    TensorProduct.map σₛₗ σₛₗ (u * v) =
      TensorProduct.map σₛₗ σₛₗ u * TensorProduct.map σₛₗ σₛₗ v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [mul_add, map_add, hc, hd]
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, σₛₗ_apply,
        map_mul]

/-- `σ ⊗ σ` as a ring map. -/
def σσRing : GL2 ℂ ⊗[ℂ] GL2 ℂ →+* GL2 ℂ ⊗[ℂ] GL2 ℂ where
  toFun := TensorProduct.map σₛₗ σₛₗ
  map_one' := by
    rw [Algebra.TensorProduct.one_def, TensorProduct.map_tmul, σₛₗ_apply, map_one]
  map_mul' := map_σ_mul
  map_zero' := map_zero _
  map_add' := map_add _

/-- The comultiplication of `det⁻¹`. -/
lemma comul_dinv :
    Bialgebra.comulAlgHom ℂ (GL2 ℂ) dinv = iL ℂ dinv * iR ℂ dinv := by
  have h1 := congrArg (Bialgebra.comulAlgHom ℂ (GL2 ℂ)) (det_mul_dinv (k := ℂ))
  simp only [map_mul, map_sub, map_one, comul_x, Fin.sum_univ_two, tmul_eq] at h1
  have hL := congrArg (iL ℂ) (det_mul_dinv (k := ℂ))
  have hR := congrArg (iR ℂ) (det_mul_dinv (k := ℂ))
  simp only [map_mul, map_sub, map_one] at hL hR
  linear_combination iL ℂ dinv * iR ℂ dinv * h1 -
    Bialgebra.comulAlgHom ℂ (GL2 ℂ) dinv * hL -
    Bialgebra.comulAlgHom ℂ (GL2 ℂ) dinv * (iL ℂ (x 0 0) * iL ℂ (x 1 1) -
      iL ℂ (x 0 1) * iL ℂ (x 1 0)) * iL ℂ dinv * hR

/-- The counit of `det⁻¹`. -/
lemma counit_dinv : Bialgebra.counitAlgHom ℂ (GL2 ℂ) dinv = 1 := by
  rw [algHom_dinv]
  simp

/-- The counit of `det⁻¹`, in `Coalgebra.counit` form. -/
@[simp] lemma counit_dinv' : Coalgebra.counit (R := ℂ) (dinv : GL2 ℂ) = 1 := counit_dinv

/-- `σ` is an involution on the coordinates. -/
lemma σRing_σv (i j : Fin 2) : σRing (σv i j) = x i j := by
  have hd := det_mul_dinv (k := ℂ)
  fin_cases i <;> fin_cases j <;>
    simp only [σv, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_mul, σRing_x, σRing_dinv]
  · linear_combination x 0 0 * hd
  · linear_combination x 0 1 * hd
  · linear_combination x 1 0 * hd
  · linear_combination x 1 1 * hd

lemma σσRing_apply (u : GL2 ℂ ⊗[ℂ] GL2 ℂ) : σσRing u = TensorProduct.map σₛₗ σₛₗ u := rfl

/-- The real structure `σ` of `U(1, 1)` on `GL₂`: `g ↦ J (g*)⁻¹ J`, `J = diag(-1, 1)`. -/
def u11Real : RealStructure (GL2 ℂ) where
  toSemilinearMap := σₛₗ
  map_one := map_one σRing
  map_mul := map_mul σRing
  involutive h := by
    have : σRing.comp σRing = RingHom.id (GL2 ℂ) := ringHom_ext_GL2
      (fun c => by simp [σRing_algebraMap])
      (fun i j => by rw [RingHom.comp_apply, σRing_x, RingHom.id_apply, σRing_σv])
    exact congrArg (· h) this
  comul_apply h := by
    have : (Bialgebra.comulAlgHom ℂ (GL2 ℂ)).toRingHom.comp σRing =
        σσRing.comp (Bialgebra.comulAlgHom ℂ (GL2 ℂ)).toRingHom := ringHom_ext_GL2
      (fun c => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          σRing_algebraMap, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
        rw [σσRing_apply]
        rw [TensorProduct.map_tmul, σₛₗ_apply, σₛₗ_apply, σRing_algebraMap, map_one])
      (fun i j => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, σRing_x,
          comul_x]
        rw [σσRing_apply]
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, σv, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.sum_univ_two, map_add, TensorProduct.map_tmul, σₛₗ_apply,
            σRing_x, map_mul, comul_x, comul_dinv] <;>
          simp only [Fin.isValue, tmul_eq, map_mul] <;>
          ring)
    exact congrArg (· h) this
  counit_apply h := by
    have : (Bialgebra.counitAlgHom ℂ (GL2 ℂ)).toRingHom.comp σRing =
        (starRingEnd ℂ).comp (Bialgebra.counitAlgHom ℂ (GL2 ℂ)).toRingHom := ringHom_ext_GL2
      (fun c => by simp [σRing_algebraMap])
      (fun i j => by
        fin_cases i <;> fin_cases j <;> simp [σRing_x, σv])
    exact congrArg (· h) this

lemma u11Real_apply (h : GL2 ℂ) : u11Real h = σRing h := rfl

/-- For `|z| = 1`, `z⁻¹ = z̄`. -/
lemma units_inv_eq_conj (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) :
    ((z⁻¹ : ℂˣ) : ℂ) = starRingEnd ℂ (z : ℂ) := by
  rw [Units.val_inv_eq_inv_val, Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
  simp

/-- `U(1)` preserves `U(1, 1)`: for `|z| = 1`, conjugation by `diag(z, 1)` commutes with `σ`. -/
lemma u11_act_comm (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) (h : GL2 ℂ) :
    u11GmAction.act z (u11Real h) = u11Real (u11GmAction.act z h) := by
  change conjDiagAlgHom (z ^ (1 : ℤ)) (σRing h) = σRing (conjDiagAlgHom (z ^ (1 : ℤ)) h)
  rw [zpow_one]
  have hz' := units_inv_eq_conj z hz
  have hz'' : (z : ℂ) = starRingEnd ℂ ((z⁻¹ : ℂˣ) : ℂ) := by rw [hz', Complex.conj_conj]
  have : (conjDiagAlgHom z).toRingHom.comp σRing = σRing.comp (conjDiagAlgHom z).toRingHom :=
    ringHom_ext_GL2 (fun c => by simp [σRing_algebraMap])
      (fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, σRing_x,
            conjDiagAlgHom_x, σv, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, map_mul, conjDiagAlgHom_dinv, σRing_smul] <;>
          simp only [Fin.isValue, ← hz', ← hz'', smul_mul_assoc])
  exact congrArg (· h) this

/-- `C = φ_{-1}` on the coordinates: `Int(diag(-1, 1))`. -/
lemma θ_x (i j : Fin 2) :
    u11GmAction.act (-1) (x i j) = if i = j then x i j else -x i j := by
  change conjDiagAlgHom ((-1 : ℂˣ) ^ (1 : ℤ)) (x i j) = _
  rw [conjDiagAlgHom_x]
  fin_cases i <;> fin_cases j <;> simp

lemma θ_dinv : u11GmAction.act (-1) dinv = dinv := conjDiagAlgHom_dinv _

/-- The compact form `τ = Cσ`, `g ↦ (g*)⁻¹` (real form `U(2)`). -/
def τ (h : GL2 ℂ) : GL2 ℂ := u11GmAction.act (-1) (u11Real h)

lemma τ_x00 : τ (x 0 0) = x 1 1 * dinv := by
  simp [τ, u11Real_apply, σRing_x, σv, θ_x, θ_dinv]

lemma τ_x01 : τ (x 0 1) = -(x 1 0 * dinv) := by
  simp [τ, u11Real_apply, σRing_x, σv, θ_x, θ_dinv]

lemma τ_x10 : τ (x 1 0) = -(x 0 1 * dinv) := by
  simp [τ, u11Real_apply, σRing_x, σv, θ_x, θ_dinv]

lemma τ_x11 : τ (x 1 1) = x 0 0 * dinv := by
  simp [τ, u11Real_apply, σRing_x, σv, θ_x, θ_dinv]

lemma τ_dinv : τ dinv = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  simp only [τ, u11Real_apply, σRing_dinv, map_sub, map_mul, θ_x]
  simp

/-- `|u|² + |v|² = 1` bounds `|u|`. -/
lemma norm_le_one_of {u v : ℂ} (h : u * starRingEnd ℂ u + v * starRingEnd ℂ v = 1) :
    ‖u‖ ≤ 1 := by
  rw [Complex.mul_conj, Complex.mul_conj] at h
  have h' : Complex.normSq u + Complex.normSq v = 1 := by exact_mod_cast h
  have hu : ‖u‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq]; linarith [Complex.normSq_nonneg v]
  nlinarith [norm_nonneg u]

/-- A point of `U(2)`: its coordinates and `det⁻¹` have norm at most `1`. -/
lemma norm_le_one {g : GL2 ℂ →ₐ[ℂ] ℂ} (hg : g ∈ realPoints τ) :
    (∀ i j, ‖g (x i j)‖ ≤ 1) ∧ ‖g dinv‖ ≤ 1 := by
  have hg' : ∀ h, g (τ h) = starRingEnd ℂ (g h) := hg
  have h00 := hg' (x 0 0)
  have h01 := hg' (x 0 1)
  have h10 := hg' (x 1 0)
  have h11 := hg' (x 1 1)
  have hd := hg' dinv
  rw [τ_x00, map_mul] at h00
  rw [τ_x01, map_neg, map_mul] at h01
  rw [τ_x10, map_neg, map_mul] at h10
  rw [τ_x11, map_mul] at h11
  rw [τ_dinv, map_sub, map_mul, map_mul] at hd
  have hdet := congrArg g (det_mul_dinv (k := ℂ))
  simp only [map_mul, map_sub, map_one] at hdet
  have r0 : g (x 0 0) * starRingEnd ℂ (g (x 0 0)) + g (x 0 1) * starRingEnd ℂ (g (x 0 1)) = 1 := by
    rw [← h00, ← h01]; linear_combination hdet
  have r1 : g (x 1 0) * starRingEnd ℂ (g (x 1 0)) + g (x 1 1) * starRingEnd ℂ (g (x 1 1)) = 1 := by
    rw [← h10, ← h11]; linear_combination hdet
  have rd : g dinv * starRingEnd ℂ (g dinv) + 0 * starRingEnd ℂ 0 = 1 := by
    rw [← hd]; linear_combination hdet
  refine ⟨fun i j => ?_, norm_le_one_of rd⟩
  fin_cases i <;> fin_cases j
  · exact norm_le_one_of r0
  · exact norm_le_one_of ((add_comm _ _).trans r0)
  · exact norm_le_one_of r1
  · exact norm_le_one_of ((add_comm _ _).trans r1)

/-- Every coordinate function is bounded on `U(2)`. -/
lemma bounded (h : GL2 ℂ) : ∃ C : ℝ, ∀ g ∈ realPoints τ, ‖g h‖ ≤ C := by
  let S : Subalgebra ℂ (GL2 ℂ) :=
    { carrier := {h | ∃ C : ℝ, ∀ g ∈ realPoints τ, ‖g h‖ ≤ C}
      mul_mem' := fun {a b} ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ => ⟨C₁ * C₂, fun g hg => by
        rw [map_mul, norm_mul]
        exact mul_le_mul (h₁ g hg) (h₂ g hg) (norm_nonneg _) ((norm_nonneg _).trans (h₁ g hg))⟩
      add_mem' := fun {a b} ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ => ⟨C₁ + C₂, fun g hg => by
        rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ g hg) (h₂ g hg))⟩
      algebraMap_mem' := fun c => ⟨‖c‖, fun g _ => by rw [AlgHom.commutes]; simp⟩ }
  have hx : ∀ i j, x i j ∈ S := fun i j => ⟨1, fun g hg => (norm_le_one hg).1 i j⟩
  have hd : dinv ∈ S := ⟨1, fun g hg => (norm_le_one hg).2⟩
  have htop := subalgebra_eq_top_of_mem S hx hd
  have : h ∈ S := htop ▸ Algebra.mem_top
  exact this

/-- The characters of `ℂ[GL₂]` real for `τ`, as functions. -/
lemma image_eq : (fun g : GL2 ℂ →ₐ[ℂ] ℂ => (g : GL2 ℂ → ℂ)) '' realPoints τ =
    {F | F 1 = 1} ∩ (⋂ a, ⋂ b, {F : GL2 ℂ → ℂ | F (a * b) = F a * F b}) ∩
      (⋂ a, ⋂ b, {F : GL2 ℂ → ℂ | F (a + b) = F a + F b}) ∩
      (⋂ (c : ℂ), ⋂ a, {F : GL2 ℂ → ℂ | F (c • a) = c * F a}) ∩
      (⋂ h, {F : GL2 ℂ → ℂ | F (τ h) = starRingEnd ℂ (F h)}) := by
  ext F
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨⟨⟨map_one g, map_mul g⟩, map_add g⟩, fun c a => by rw [map_smul, smul_eq_mul]⟩, hg⟩
  · rintro ⟨⟨⟨⟨h1, hm⟩, ha⟩, hs⟩, hr⟩
    have h0 : F 0 = 0 := by
      have := hs 0 0
      rwa [zero_smul, zero_mul] at this
    have hc : ∀ c : ℂ, F (algebraMap ℂ (GL2 ℂ) c) = algebraMap ℂ ℂ c := fun c => by
      have := hs c 1
      rw [← Algebra.algebraMap_eq_smul_one, h1, mul_one] at this
      exact this
    let f : GL2 ℂ →ₐ[ℂ] ℂ :=
      { toFun := F
        map_one' := h1
        map_mul' := hm
        map_zero' := h0
        map_add' := ha
        commutes' := hc }
    exact ⟨f, hr, rfl⟩

lemma isClosed_image :
    IsClosed ((fun g : GL2 ℂ →ₐ[ℂ] ℂ => (g : GL2 ℂ → ℂ)) '' realPoints τ) := by
  rw [image_eq]
  refine ((((isClosed_eq (continuous_apply 1) continuous_const).inter ?_).inter ?_).inter
    ?_).inter ?_
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).add (continuous_apply b))
  · exact isClosed_iInter fun c => isClosed_iInter fun a =>
      isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply a))
  · exact isClosed_iInter fun h =>
      isClosed_eq (continuous_apply _) (Complex.continuous_conj.comp (continuous_apply h))

/-- `U(2)` is compact. -/
lemma isCompact_image :
    IsCompact ((fun g : GL2 ℂ →ₐ[ℂ] ℂ => (g : GL2 ℂ → ℂ)) '' realPoints τ) := by
  choose C hC using bounded
  refine (isCompact_univ_pi fun h => isCompact_closedBall (0 : ℂ) (C h)).of_isClosed_subset
    isClosed_image ?_
  rintro _ ⟨g, hg, rfl⟩ h -
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hC h g hg

/-- The identity is a point of `U(2)`. -/
lemma counit_mem : Bialgebra.counitAlgHom ℂ (GL2 ℂ) ∈ realPoints τ := fun h => by
  change Coalgebra.counit (R := ℂ) (u11GmAction.act (-1) (u11Real h)) =
    starRingEnd ℂ (Coalgebra.counit (R := ℂ) h)
  rw [CoalgHomClass.counit_comp_apply]
  exact u11Real.counit_apply h

/-- Every point `g` of `GL₂(ℂ)` is joined to the identity along `λ ↦ (1 - λ) g + λ`. -/
lemma joined (g : GL2 ℂ →ₐ[ℂ] ℂ) :
    JoinedIn (Set.range fun g : GL2 ℂ →ₐ[ℂ] ℂ => (g : GL2 ℂ → ℂ)) (g : GL2 ℂ → ℂ)
      (Bialgebra.counitAlgHom ℂ (GL2 ℂ) : GL2 ℂ → ℂ) := by
  have hdet : g (x 0 0) * g (x 1 1) - g (x 0 1) * g (x 1 0) ≠ 0 := by
    intro h0
    have := congrArg g (det_mul_dinv (k := ℂ))
    simp only [map_mul, map_sub, map_one] at this
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  let N : ℂ → Fin 2 → Fin 2 → ℂ := fun l i j =>
    (1 - l) * g (x i j) + l * (if i = j then 1 else 0)
  let p : ℂ → ℂ := fun l => N l 0 0 * N l 1 1 - N l 0 1 * N l 1 0
  let P : Polynomial ℂ :=
    (Polynomial.C (g (x 0 0)) * (1 - Polynomial.X) + Polynomial.X) *
      (Polynomial.C (g (x 1 1)) * (1 - Polynomial.X) + Polynomial.X) -
      Polynomial.C (g (x 0 1)) * Polynomial.C (g (x 1 0)) * (1 - Polynomial.X) ^ 2
  have hP : ∀ l, P.eval l = p l := fun l => by
    simp only [P, p, N, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow]
    simp
    ring
  have hp0 : p 0 ≠ 0 := by simpa [p, N] using hdet
  have hP0 : P ≠ 0 := fun h => hp0 (by rw [← hP, h, Polynomial.eval_zero])
  have hZ : {l | p l = 0}.Countable :=
    ((Polynomial.finite_setOfPred_isRoot hP0).subset fun l (hl : p l = 0) => by
      show P.IsRoot l
      rw [Polynomial.IsRoot, hP, hl]).countable
  have hS : IsPathConnected {l | p l = 0}ᶜ :=
    hZ.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have := isPathConnected_iff_pathConnectedSpace.1 hS
  let Φ : ({l | p l = 0}ᶜ : Set ℂ) → GL2 ℂ → ℂ := fun s =>
    (liftGL2 (N s.1) (isUnit_iff_ne_zero.2 s.2) : GL2 ℂ →ₐ[ℂ] ℂ)
  have hcont : ∀ h, Continuous fun s => Φ s h := by
    intro h
    let T : Subalgebra ℂ (GL2 ℂ) :=
      { carrier := {h | Continuous fun s => Φ s h}
        mul_mem' := fun {a b} (ha : Continuous _) (hb : Continuous _) => by
          show Continuous fun s => Φ s (a * b)
          simp only [Φ, map_mul]
          exact ha.mul hb
        add_mem' := fun {a b} (ha : Continuous _) (hb : Continuous _) => by
          show Continuous fun s => Φ s (a + b)
          simp only [Φ, map_add]
          exact ha.add hb
        algebraMap_mem' := fun c => by
          show Continuous fun s => Φ s (algebraMap ℂ (GL2 ℂ) c)
          simp only [Φ, AlgHom.commutes]
          exact continuous_const }
    have hN : ∀ i j, Continuous fun s : ({l | p l = 0}ᶜ : Set ℂ) => N s.1 i j := fun i j =>
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    have hx : ∀ i j, x i j ∈ T := fun i j => by
      show Continuous fun s => Φ s (x i j)
      simp only [Φ, liftGL2_x]
      exact hN i j
    have hd : dinv ∈ T := by
      show Continuous fun s => Φ s dinv
      simp only [Φ, algHom_dinv, liftGL2_x]
      exact (((hN 0 0).mul (hN 1 1)).sub ((hN 0 1).mul (hN 1 0))).inv₀ fun s => s.2
    have htop := subalgebra_eq_top_of_mem T hx hd
    have : h ∈ T := htop ▸ Algebra.mem_top
    exact this
  have hΦ : Continuous Φ := continuous_pi hcont
  let s0 : ({l | p l = 0}ᶜ : Set ℂ) := ⟨0, hp0⟩
  let s1 : ({l | p l = 0}ᶜ : Set ℂ) := ⟨1, show p 1 ≠ 0 by simp [p, N]⟩
  have h0 : Φ s0 = g := congrArg DFunLike.coe (algHom_ext fun i j => by simp [s0, N])
  have h1 : Φ s1 = Bialgebra.counitAlgHom ℂ (GL2 ℂ) :=
    congrArg DFunLike.coe (algHom_ext fun i j => by
      rw [liftGL2_x, counit_x]
      simp [s1, N])
  have := (isPathConnected_range hΦ).joinedIn _ ⟨s0, rfl⟩ _ ⟨s1, rfl⟩
  rw [h0, h1] at this
  exact this.mono (by rintro _ ⟨s, rfl⟩; exact ⟨_, rfl⟩)

/-- `Cσ = τ` defines the compact real form `U(2)` of `GL₂`. -/
theorem isCompactRealForm_τ :
    IsCompactRealForm (fun h => u11GmAction.act (-1) (u11Real h)) := by
  change IsCompactRealForm τ
  unfold IsCompactRealForm IsCompactRealLocus
  exact ⟨isCompact_image, fun g => ⟨_, counit_mem, joined g⟩⟩

/-- `C = Int(diag(-1, 1))` is a Cartan involution of `U(1, 1)`. -/
theorem isCartanInvolution_u11 : u11Real.IsCartanInvolution (u11GmAction.act (-1)) where
  involutive h := by
    change conjDiagAlgHom ((-1 : ℂˣ) ^ (1 : ℤ)) (conjDiagAlgHom ((-1 : ℂˣ) ^ (1 : ℤ)) h) = h
    rw [← AlgHom.comp_apply, conjDiagAlgHom_comp,
      show ((-1 : ℂˣ) ^ (1 : ℤ)) * (-1) ^ (1 : ℤ) = 1 by simp, conjDiagAlgHom_one,
      AlgHom.id_apply]
  comm h := u11_act_comm (-1) (by simp) h
  isCompactRealForm := isCompactRealForm_τ

/-- `U(1, 1)` is of Hodge type: `ℂ^×` acts on `GL₂` by conjugation by `diag(z, 1)`, `U(1)`
preserves `U(1, 1)`, and `C = Int(diag(-1, 1))` is a Cartan involution (`Cσ` is `U(2)`). -/
def u11HodgeTypeStructure : u11Real.HodgeTypeStructure where
  toGmAction := u11GmAction
  act_comm := u11_act_comm
  isCartanInvolution := isCartanInvolution_u11

end RT.Witnesses.AlgebraicGeometry.Group.Real.HodgeType
