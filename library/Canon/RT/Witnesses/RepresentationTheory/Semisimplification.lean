import Canon.RepresentationTheory.Semisimplification
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped TensorProduct
open ReductiveEnvelope

namespace RT.Witnesses.RepresentationTheory.Semisimplification

section Generic

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

theorem tensorAct_eq_of_smul (g : LinearMap.GeneralLinearGroup ℚ W) (c : ℚ)
    (hg : (g : W →ₗ[ℚ] W) = c • LinearMap.id) (m : ℕ) :
    tensorAct g m = c ^ m • LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [tensorAct, LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, hg,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq]
  rw [MultilinearMap.map_smul_univ (PiTensorProduct.tprod ℚ) (fun _ => c) x]
  simp

/-- The trace pairing is perfect: a map `f` with `tr(h ∘ f) = 0` for all `h` is zero. -/
theorem eq_zero_of_trace {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℚ W₁] [Module.Finite ℚ W₁]
    [AddCommGroup W₂] [Module ℚ W₂] (f : W₁ →ₗ[ℚ] W₂)
    (h : ∀ h : W₂ →ₗ[ℚ] W₁, LinearMap.trace ℚ W₁ (h ∘ₗ f) = 0) : f = 0 := by
  by_contra hf
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra! H; exact hf (LinearMap.ext H)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hw
  have hc : φ.smulRight w ∘ₗ f = (φ ∘ₗ f).smulRight w := by ext; simp
  simpa [hc, hφ] using h (φ.smulRight w)

/-- On a line `W` over `ℚ` on which every `g ∈ GL(W)` acts by a scalar `s g`, the subgroup
`{g | s g ^ 2 = 1} = {±1}` is its own reductive envelope. -/
theorem isReductiveEnvelope_of_scalar [Module.Finite ℚ W] (s : LinearMap.GeneralLinearGroup ℚ W → ℚ)
    (hs : ∀ g : LinearMap.GeneralLinearGroup ℚ W, (g : W →ₗ[ℚ] W) = s g • LinearMap.id)
    (H : Subgroup (LinearMap.GeneralLinearGroup ℚ W)) (hH : ∀ g, g ∈ H ↔ s g ^ 2 = 1)
    (hs1 : s (-1) = -1) (w : ⨂[ℚ]^2 W) (hw : w ≠ 0) : H.IsReductiveEnvelope H := by
  have hequiv : ∀ {m n : ℕ} (f : ⨂[ℚ]^m W →ₗ[ℚ] ⨂[ℚ]^n W),
      IsEquivariant H f ↔ ∀ g ∈ H, s g ^ m • f = s g ^ n • f := by
    intro m n f
    refine forall₂_congr fun g _ => ?_
    rw [tensorAct_eq_of_smul g _ (hs g), tensorAct_eq_of_smul g _ (hs g), LinearMap.comp_smul,
      LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp]
  have hcancel : ∀ {m n : ℕ} (f : ⨂[ℚ]^m W →ₗ[ℚ] ⨂[ℚ]^n W) (a b : ℚ), a ≠ b →
      a • f = b • f → f = 0 := by
    intro m n f a b hab h
    refine LinearMap.ext fun x => ?_
    have hx := LinearMap.congr_fun h x
    simp only [LinearMap.smul_apply] at hx
    have h1 : (a - b) • f x = 0 := by rw [sub_smul, hx, sub_self]
    exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hab)
  have hzero : ∀ {m n : ℕ}, IsNegligible H (0 : ⨂[ℚ]^m W →ₗ[ℚ] ⨂[ℚ]^n W) :=
    ⟨fun g _ => by simp, fun h _ => by simp⟩
  refine ⟨le_rfl, fun g hg => ?_, fun m n f hf hneg => ?_, fun m n f hf => ⟨f, hf, ?_⟩⟩
  ·
    let f : ⨂[ℚ]^0 W →ₗ[ℚ] ⨂[ℚ]^2 W :=
      (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap.smulRight w
    have hf0 : f ≠ 0 := by
      intro h0
      have := LinearMap.congr_fun h0 ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1)
      simp [f] at this
      exact hw this
    have hfe : IsEquivariant H f := (hequiv f).2 fun g' hg' => by
      rw [(hH g').1 hg']; simp
    have := hg 0 2 f hfe
    rw [tensorAct_eq_of_smul g _ (hs g), tensorAct_eq_of_smul g _ (hs g), LinearMap.comp_smul,
      LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp] at this
    by_contra hgH
    exact hf0 (hcancel f _ _ (fun h => hgH ((hH g).2 (by simpa using h.symm))) this)
  · have hm1 := (hequiv f).1 hf (-1) ((hH _).2 (by simp [hs1]))
    rw [hs1] at hm1
    by_cases hmn : ((-1 : ℚ) ^ m = (-1) ^ n)
    · refine eq_zero_of_trace f fun h => hneg.2 h ((hequiv h).2 fun g hg => ?_)
      have h2 := (hH g).1 hg
      have : (s g - 1) * (s g + 1) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 this with h3 | h3
      · rw [sub_eq_zero.1 h3, one_pow, one_pow]
      · rw [eq_neg_of_add_eq_zero_left h3, hmn]
    · exact hcancel f _ _ hmn hm1
  · rw [sub_self]; exact hzero

end Generic

/-- The line `V = ℚ^1`. -/
abbrev V : Type := Fin 1 → ℚ

/-- The scalar by which `g ∈ GL(ℚ^1)` acts. -/
def scal (g : LinearMap.GeneralLinearGroup ℚ V) : ℚ := (g : V →ₗ[ℚ] V) (fun _ => 1) 0

theorem coe_eq_smul (g : LinearMap.GeneralLinearGroup ℚ V) :
    (g : V →ₗ[ℚ] V) = scal g • LinearMap.id := by
  refine LinearMap.ext fun v => funext fun i => ?_
  have hv : v = v 0 • (fun _ : Fin 1 => (1 : ℚ)) := by
    funext j; fin_cases j; simp
  rw [Subsingleton.elim i 0, hv]
  simp [scal, mul_comm]

/-- The ring of definition `R = ℤ ⊆ ℚ`. -/
abbrev R : Subring ℚ := ⊥

theorem finiteType_R : Algebra.FiniteType ℤ R :=
  Algebra.FiniteType.of_surjective (Algebra.ofId ℤ R) fun x => by
    obtain ⟨z, hz⟩ := Subring.mem_bot.1 x.2
    exact ⟨z, Subtype.ext (by simpa using hz)⟩

/-- The equation `x₀₀² - 1 = 0` of `μ₂ ⊆ GL_1`. -/
noncomputable def eqnMu2 : Set (MvPolynomial (Fin 1 × Fin 1) R) :=
  {MvPolynomial.X (0, 0) ^ 2 - 1}

/-- The `ℚ`-points `μ₂(ℚ) = {±1} ⊆ GL(ℚ^1)`. -/
noncomputable abbrev H : Subgroup (LinearMap.GeneralLinearGroup ℚ V) :=
  (ReductionModP.pointsSubgroup eqnMu2 R.subtype).map
    Matrix.GeneralLinearGroup.toLin.toMonoidHom

theorem scal_toLin (M : GL (Fin 1) ℚ) :
    scal (Matrix.GeneralLinearGroup.toLin M) = (M : Matrix (Fin 1) (Fin 1) ℚ) 0 0 := by
  simp [scal, Matrix.mulVec, dotProduct]

theorem eval_eqn (N : Matrix (Fin 1) (Fin 1) ℚ) :
    MvPolynomial.eval₂ R.subtype (fun ij => N ij.1 ij.2)
      (MvPolynomial.X (0, 0) ^ 2 - 1 : MvPolynomial (Fin 1 × Fin 1) R) = N 0 0 ^ 2 - 1 := by
  simp [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow]

theorem mem_H_iff (g : LinearMap.GeneralLinearGroup ℚ V) : g ∈ H ↔ scal g ^ 2 = 1 := by
  let T : Subgroup (GL (Fin 1) ℚ) :=
    ((powMonoidHom 2).comp Matrix.GeneralLinearGroup.det).ker
  have hT : ∀ M : GL (Fin 1) ℚ, M ∈ T ↔ (M : Matrix (Fin 1) (Fin 1) ℚ) 0 0 ^ 2 = 1 := by
    intro M
    simp only [T, MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply, Units.ext_iff,
      Units.val_pow_eq_pow_val, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one,
      Units.val_one]
  constructor
  · rintro ⟨M, hM, rfl⟩
    have hMT : M ∈ T := (Subgroup.closure_le T).2 (fun N hN => by
      have := hN _ rfl
      rw [eval_eqn] at this
      exact (hT N).2 (sub_eq_zero.1 this)) hM
    simpa [scal_toLin] using (hT M).1 hMT
  · intro h
    refine ⟨Matrix.GeneralLinearGroup.toLin.symm g, Subgroup.subset_closure ?_, by simp⟩
    rintro f rfl
    rw [eval_eqn, sub_eq_zero]
    rw [← MulEquiv.apply_symm_apply Matrix.GeneralLinearGroup.toLin g, scal_toLin] at h
    exact h

theorem scal_neg_one : scal (-1) = -1 := by
  simp [scal]

/-- A nonzero vector `e ⊗ e` of `V^{⊗2}`. -/
theorem tprod_ne_zero :
    PiTensorProduct.tprod ℚ (fun _ : Fin 2 => (fun _ : Fin 1 => (1 : ℚ))) ≠ 0 := by
  intro h0
  have := congrArg (PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap fun _ => LinearMap.proj 0)) h0
  simp [MultilinearMap.mkPiAlgebra_apply] at this

/-- `μ₂(ℚ) = {±1}` is its own reductive envelope in `GL(ℚ^1)`. -/
theorem isReductiveEnvelope_H : H.IsReductiveEnvelope H :=
  isReductiveEnvelope_of_scalar scal coe_eq_smul H mem_H_iff scal_neg_one _ tprod_ne_zero

end RT.Witnesses.RepresentationTheory.Semisimplification
