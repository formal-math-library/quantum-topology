import Canon.RepresentationTheory.Unitary.PropertyT
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Matrix Matrix.splitSpecialOrthogonalGroup

universe u

theorem exp_mem_unitary (x : ℝ) : Complex.exp (x * Complex.I) ∈ unitary ℂ := by
  rw [Unitary.mem_iff_star_mul_self, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

theorem scalar_mem_unitary {c : ℂ} (hc : c ∈ unitary ℂ) :
    c • (1 : ℂ →L[ℂ] ℂ) ∈ unitary (ℂ →L[ℂ] ℂ) := by
  rw [Unitary.mem_iff, star_smul, star_one]
  constructor <;> refine ContinuousLinearMap.ext fun z => ?_
  · change star c * (c * z) = z
    rw [← mul_assoc, Unitary.star_mul_self_of_mem hc, one_mul]
  · change c * (star c * z) = z
    rw [← mul_assoc, Unitary.mul_star_self_of_mem hc, one_mul]

/-- The character `k ↦ e^{ikθ}` of `ℤ` on `ℂ`. -/
noncomputable def intChar (θ : ℝ) : Multiplicative ℤ →* unitary (ℂ →L[ℂ] ℂ) where
  toFun k := ⟨Complex.exp (((θ * ((Multiplicative.toAdd k : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) • 1,
    scalar_mem_unitary (exp_mem_unitary _)⟩
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun z => by
    change Complex.exp (((θ * ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) : ℝ) : ℂ) *
      Complex.I) * z = z
    simp)
  map_mul' a b := Subtype.ext (ContinuousLinearMap.ext fun z => by
    change Complex.exp (((θ * ((Multiplicative.toAdd (a * b) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) * z =
      Complex.exp (((θ * ((Multiplicative.toAdd a : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (((θ * ((Multiplicative.toAdd b : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) * z)
    rw [toAdd_mul, Int.cast_add, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc])

theorem intChar_apply (θ : ℝ) (k : Multiplicative ℤ) (v : ℂ) : (intChar θ k : ℂ →L[ℂ] ℂ) v =
    Complex.exp (((θ * ((Multiplicative.toAdd k : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) * v :=
  rfl

/-- Non-instance: `ℤ` isolates `1` in no part of `ℤ̂` containing the characters `e^{ikθ}`
(`θ → 0` gives almost invariant unit vectors on every finite `Q`). -/
theorem not_isolated_int
    (S : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      (Multiplicative ℤ →* unitary (H →L[ℂ] H)) → Prop) (hS : ∀ θ, S ℂ (intChar θ)) :
    ¬ TrivialRepresentationIsolated (Multiplicative ℤ) S := by
  rintro ⟨Q, hQ, ε, hε, h⟩
  obtain ⟨M, hM⟩ := (hQ.finite_of_discrete.image
    fun g => |((Multiplicative.toAdd g : ℤ) : ℝ)|).bddAbove
  set θ := min 1 (ε / (2 * (|M| + 1))) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (div_pos hε (by positivity))
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθM : θ * (2 * (|M| + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hai : ∀ g ∈ Q, ‖(intChar θ g : ℂ →L[ℂ] ℂ) 1 - 1‖ < ε := by
    intro g hg
    have hk : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ |M| := (hM ⟨g, hg, rfl⟩).trans (le_abs_self M)
    rw [intChar_apply, mul_one, mul_comm _ Complex.I]
    calc _ ≤ ‖θ * ((Multiplicative.toAdd g : ℤ) : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = θ * |((Multiplicative.toAdd g : ℤ) : ℝ)| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθ0]
      _ < ε := by nlinarith [mul_le_mul_of_nonneg_left hk hθ0.le, abs_nonneg M]
  obtain ⟨v, hv0, hv⟩ := h ℂ (intChar θ) (hS θ) (fun _ => continuous_of_discreteTopology)
    inferInstance (fun W _ _ => Ideal.eq_bot_or_top W) ⟨1, norm_one, hai⟩
  have hne : Complex.exp (θ * Complex.I) ≠ 1 := fun h1 => by
    have hs : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.two_le_pi])
    have h0 := Complex.norm_exp_I_mul_ofReal_sub_one θ
    rw [mul_comm Complex.I, h1, sub_self, norm_zero, eq_comm, norm_eq_zero] at h0
    linarith
  have h1 := hv (Multiplicative.ofAdd 1)
  rw [intChar_apply, toAdd_ofAdd, Int.cast_one, mul_one] at h1
  have h2 : (Complex.exp (θ * Complex.I) - 1) * v = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hne (sub_eq_zero.1 h3)
  · exact hv0 h3

/-- Non-instance: `ℤ` does not have property (T). -/
theorem not_hasPropertyT_int : ¬ HasPropertyT (Multiplicative ℤ) :=
  not_isolated_int _ fun _ => trivial

/-- The finite group `ℤˣ` has property (T), with Kazhdan pair `(ℤˣ, 1)`: `v + π(-1)v` is
invariant and nonzero. -/
theorem hasPropertyT_units_int : HasPropertyT ℤˣ := by
  refine ⟨Set.univ, Set.finite_univ.isCompact, 1, one_pos,
    fun H _ _ _ π _ _ _ _ ⟨v, hv1, hv⟩ => ?_⟩
  have hT : ∀ w, (π (-1) : H →L[ℂ] H) ((π (-1) : H →L[ℂ] H) w) = w := fun w => by
    simpa using congrArg (fun U : unitary (H →L[ℂ] H) => (U : H →L[ℂ] H) w)
      (map_mul π (-1) (-1)).symm
  refine ⟨v + (π (-1) : H →L[ℂ] H) v, fun h0 => ?_, fun g => ?_⟩
  · have h2 : (π (-1) : H →L[ℂ] H) v = -v := by
      rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h0
    have h3 : ‖-v - v‖ = 2 := by
      rw [← neg_add', norm_neg, ← two_smul ℂ v, norm_smul, hv1, mul_one]; simp
    have := hv (-1) (Set.mem_univ _)
    rw [h2, h3] at this
    norm_num at this
  · rcases Int.units_eq_one_or g with rfl | rfl
    · simp
    · rw [map_add, hT, add_comm]

/-- Property (T) isolates `1_G` in every part of `Ĝ`, in particular in the automorphic
dual `G(F_v)^_AUT` at a place where `G(F_v)` has property (T). -/
theorem trivialRepresentationIsolated_of_hasPropertyT (G : Type u) [Group G] [TopologicalSpace G]
    (S : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      (G →* unitary (H →L[ℂ] H)) → Prop) (h : HasPropertyT G) :
    TrivialRepresentationIsolated G S := by
  obtain ⟨Q, hQ, ε, hε, hT⟩ := h
  exact ⟨Q, hQ, ε, hε, fun H _ _ _ π _ => hT H π trivial⟩

/-- `n(u)` for `u = (0, 2, 0)` in `SL₃(ℤ)`. -/
def unipZ : SpecialLinearGroup (Fin 3) ℤ := ⟨!![1, -2, -2; 0, 1, 2; 0, 0, 1], by
  simp [det_fin_three]⟩

/-- The rotation `e₀ ↦ e₁ ↦ -e₀` in `SL₃(ℤ)`. -/
def rotZ : SpecialLinearGroup (Fin 3) ℤ := ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], by
  simp [det_fin_three]⟩

/-- `n(u) = [[1, -2, -2], [0, 1, 2], [0, 0, 1]]` preserves `f = 2x₁x₃ + x₂²`. -/
theorem unipZ_mem : unipZ ∈ splitSpecialOrthogonalGroup 2 ℤ := by
  show (unipZ : Matrix (Fin 3) (Fin 3) ℤ)ᵀ * splitLorentzForm 2 ℤ * unipZ = splitLorentzForm 2 ℤ
  decide

/-- Non-instance: a rotation of `(x₁, x₂)` preserves `x₁² + x₂² + x₃²` but not `f`. -/
theorem rotZ_not_mem : rotZ ∉ splitSpecialOrthogonalGroup 2 ℤ := by
  show ¬ (rotZ : Matrix (Fin 3) (Fin 3) ℤ)ᵀ * splitLorentzForm 2 ℤ * rotZ = splitLorentzForm 2 ℤ
  decide

/-- Degenerate case: `SO_f` for `n = 0` is all of `SL₁(R)`, the trivial group. -/
theorem splitSpecialOrthogonalGroup_zero (R : Type*) [CommRing R] :
    splitSpecialOrthogonalGroup 0 R = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  have hg : (g : Matrix (Fin 1) (Fin 1) R) = 1 := by
    ext i j; fin_cases i; fin_cases j; simpa [Matrix.det_unique] using g.2
  show (g : Matrix (Fin 1) (Fin 1) R)ᵀ * splitLorentzForm 0 R * g = splitLorentzForm 0 R
  rw [hg]; simp

/-- The Weyl element `e₀ ↔ e₂`, `e₁ ↦ -e₁` in `SL₃(ℤ)`. -/
def weylZ : SpecialLinearGroup (Fin 3) ℤ := ⟨!![0, 0, 1; 0, -1, 0; 1, 0, 0], by
  simp [det_fin_three]⟩

/-- `diag(2, 1, 1/2)` in `SL₃(ℝ)`. -/
noncomputable def torusSL : SpecialLinearGroup (Fin 3) ℝ :=
  ⟨diagonal ![2, 1, 2⁻¹], by norm_num [det_diagonal, Fin.prod_univ_succ]⟩

/-- `n(u)`, `u = (0, 2, 0)`, in `SL₃(ℝ)`. -/
noncomputable def unipSL : SpecialLinearGroup (Fin 3) ℝ :=
  ⟨(unipZ : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom ℝ), by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, unipZ.2, map_one]⟩

/-- The Weyl element in `SL₃(ℝ)`. -/
noncomputable def weylSL : SpecialLinearGroup (Fin 3) ℝ :=
  ⟨(weylZ : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom ℝ), by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, weylZ.2, map_one]⟩

/-- `diag(2, 1, 1/2)` in `G(ℝ)`, `n = 2`. -/
noncomputable def torusR : splitSpecialOrthogonalGroup 2 ℝ :=
  ⟨torusSL, by
    show (torusSL : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * splitLorentzForm 2 ℝ * torusSL =
      splitLorentzForm 2 ℝ
    ext i j; fin_cases i <;> fin_cases j <;>
      simp (config := {decide := true}) [torusSL, splitLorentzForm, Matrix.mul_apply,
        Fin.sum_univ_succ, diagonal]⟩

/-- `n(u)` in `G(ℝ)`, `n = 2`. -/
noncomputable def unipR : splitSpecialOrthogonalGroup 2 ℝ :=
  ⟨unipSL, by
    show (unipSL : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * splitLorentzForm 2 ℝ * unipSL =
      splitLorentzForm 2 ℝ
    ext i j; fin_cases i <;> fin_cases j <;>
      simp (config := {decide := true}) [Matrix.map_apply, unipSL, unipZ, splitLorentzForm,
        Matrix.mul_apply, Fin.sum_univ_succ]
    norm_num⟩

/-- The Weyl element in `G(ℝ)`, `n = 2`. -/
noncomputable def weylR : splitSpecialOrthogonalGroup 2 ℝ :=
  ⟨weylSL, by
    show (weylSL : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * splitLorentzForm 2 ℝ * weylSL =
      splitLorentzForm 2 ℝ
    ext i j; fin_cases i <;> fin_cases j <;>
      simp (config := {decide := true}) [Matrix.map_apply, weylSL, weylZ, splitLorentzForm,
        Matrix.mul_apply, Fin.sum_univ_succ]⟩

/-- The stabiliser of `e₀` in `G(ℝ)`, `n = 2`. -/
def stabE0 : Subgroup (splitSpecialOrthogonalGroup 2 ℝ) where
  carrier := {g | (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 0 1 = Pi.single 0 1}
  one_mem' := by
    show ((1 : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 0 1 = _
    rw [SpecialLinearGroup.coe_one, one_mulVec]
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, SpecialLinearGroup.coe_mul,
      ← mulVec_mulVec] at ha hb ⊢
    rw [hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    conv_lhs => rw [← ha]
    rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul, inv_mul_cancel,
      Subgroup.coe_one, SpecialLinearGroup.coe_one, one_mulVec]

/-- `diag(2, 1, 1/2) ∈ A(ℝ)`, `a = 2`. -/
theorem torusR_mem_splitTorus : torusR ∈ splitTorus 2 :=
  Subgroup.subset_closure ⟨Units.mk0 2 two_ne_zero, by
    show diagonal ![2, 1, 2⁻¹] = _
    congr 1; funext i; fin_cases i <;> simp (config := {decide := true})⟩

/-- `n(u) ∈ N(ℝ) ≤ P(ℝ)`, `u = (0, 2, 0)`. -/
theorem unipR_mem_minimalParabolic : unipR ∈ minimalParabolic 2 :=
  Subgroup.mem_sup_right (Subgroup.subset_closure ⟨![0, 2, 0], rfl, rfl, by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp (config := {decide := true}) [Matrix.map_apply, unipR, unipSL, unipZ, vecMulVec,
        Matrix.single, dotProduct, Fin.sum_univ_succ, Pi.single_apply]⟩)

/-- Non-instance: `diag(2, 1, 1/2) ∉ N(ℝ)` (`N` fixes `e₀`). -/
theorem torusR_not_mem_unipotentRadical : torusR ∉ unipotentRadical 2 := fun h => by
  have hle : unipotentRadical 2 ≤ stabE0 := (Subgroup.closure_le _).2 fun g ⟨u, hu0, hul, hg⟩ => by
    show (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 0 1 = Pi.single 0 1
    rw [hg]; ext i; fin_cases i <;>
      simp (config := {decide := true}) [mulVec, dotProduct, Fin.sum_univ_succ, vecMulVec,
        Matrix.single, Pi.single_apply,
        hu0, show u 2 = 0 from hul]
  have := congrFun (hle h) 0
  simp (config := {decide := true}) [torusR, torusSL, mulVec, dotProduct, diagonal] at this

/-- Non-instance: the Weyl element is not in `M(ℝ)` (`M` fixes `e₀`). -/
theorem weylR_not_mem_anisotropicLevi : weylR ∉ anisotropicLevi 2 := fun h => by
  have hle : anisotropicLevi 2 ≤ stabE0 := (Subgroup.closure_le _).2 fun g hg => by
    show (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 0 1 = Pi.single 0 1
    ext i
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hg i 0 (Or.inr (Or.inr (Or.inl rfl))), Matrix.one_apply]
  have := congrFun (hle h) 0
  simp (config := {decide := true}) [Matrix.map_apply, weylR, weylSL, weylZ, mulVec, dotProduct,
    Fin.sum_univ_succ] at this

/-- Degenerate case `n = 0`: in the trivial group `G(ℝ) = SL₁(ℝ)`, `A`, `N` and `M` are trivial. -/
theorem splitTorus_zero_eq_bot :
    splitTorus 0 = ⊥ ∧ unipotentRadical 0 = ⊥ ∧ anisotropicLevi 0 = ⊥ := by
  have h : ∀ H : Subgroup (splitSpecialOrthogonalGroup 0 ℝ), H = ⊥ := fun H =>
    (Subgroup.eq_bot_iff_forall H).2 fun g _ => Subtype.ext (Subtype.ext (by
      ext i j
      fin_cases i; fin_cases j
      simpa [Matrix.det_unique] using g.1.2))
  exact ⟨h _, h _, h _⟩

/-- Degenerate case `n = 1`: `M(ℝ)` is trivial in `G(ℝ) ≅ SO(1,1)` (no middle block). -/
theorem anisotropicLevi_one_eq_bot : anisotropicLevi 1 = ⊥ := by
  refine Subgroup.closure_eq_bot_iff.2 fun g hg => Subtype.ext (Subtype.ext ?_)
  ext i j
  exact hg i j (by fin_cases i <;> simp)

/-- `ρ₃ = 1` (`SO(3,1)`, hyperbolic 3-space). -/
theorem rho_three : rho 3 = 1 := by norm_num [rho]

/-- Normalisation: the constants lie in `π_{-ρ_n}` (the trivial representation is a constituent
of `π_{±ρ_n}`). -/
theorem const_one_mem_principalSeriesSpace (n : ℕ) :
    ContinuousMap.const _ (1 : ℂ) ∈ principalSeriesSpace n (-(rho n : ℂ)) := by
  intro m _ a _ u _ g
  simp

/-- Non-instance: the constants are not in `π_{ρ_n}` for `n = 2` (`|2|^{2ρ₂} = 2`). -/
theorem const_one_not_mem_principalSeriesSpace_rho :
    ContinuousMap.const _ (1 : ℂ) ∉ principalSeriesSpace 2 (rho 2 : ℂ) := fun h => by
  have := h 1 (one_mem _) torusR torusR_mem_splitTorus 1 (one_mem _) 1
  have hρ : ((rho 2 : ℝ) : ℂ) + (rho 2 : ℝ) = 1 := by norm_num [rho]
  simp only [ContinuousMap.const_apply, mul_one, hρ, Complex.cpow_one] at this
  norm_num [torusR, torusSL, diagonal] at this

/-- Degenerate case: for the trivial group `SO(0,1)` the spherical constituent is nonzero (it is
the trivial representation). -/
theorem sphericalConstituent_zero_ne (s : ℂ) :
    ∃ x : (sphericalSpan 0 s).map (sphericalRadical 0 s).mkQ, x ≠ 0 := by
  have htriv : ∀ g : splitSpecialOrthogonalGroup 0 ℝ, g = 1 := fun g => by
    refine Subtype.ext (Subtype.ext ?_)
    ext i j; fin_cases i; fin_cases j; simpa [Matrix.det_unique] using g.1.2
  have hfix : ∀ (k : splitSpecialOrthogonalGroup 0 ℝ) (f : C(splitSpecialOrthogonalGroup 0 ℝ, ℂ)),
      rightRegular 0 k f = f := fun k f => by rw [htriv k, map_one]; rfl
  have hmem : ContinuousMap.const _ (1 : ℂ) ∈ principalSeriesSpace 0 s := by
    intro m _ a _ u _ g
    rw [htriv a]; simp
  have hV : ContinuousMap.const _ (1 : ℂ) ∈ sphericalSpan 0 s :=
    Submodule.mem_sInf.2 fun U hU => hU.2.2 _ hmem fun k _ => hfix k _
  have hW : sphericalRadical 0 s = ⊥ := sSup_eq_bot.2 fun U hU =>
    (Submodule.eq_bot_iff U).2 fun f hf => hU.2.2.2 f hf fun k _ => hfix k f
  refine ⟨⟨_, Submodule.mem_map_of_mem hV⟩, fun h0 => ?_⟩
  have := congrArg Subtype.val h0
  simp only [Submodule.coe_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hW,
    Submodule.mem_bot] at this
  exact one_ne_zero (congrFun (congrArg DFunLike.coe this) 1)

/-- `O(3) ∩ G(ℝ)` for `n = 2`, as a subgroup, to bound `K` from above. -/
def orthR : Subgroup (splitSpecialOrthogonalGroup 2 ℝ) where
  carrier := {g | (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * g = 1}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, SpecialLinearGroup.coe_one, transpose_one,
      Matrix.mul_one]
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, SpecialLinearGroup.coe_mul,
      transpose_mul] at ha hb ⊢
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (a : Matrix (Fin 3) (Fin 3) ℝ)ᵀ, ha,
      Matrix.one_mul, hb]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h0 : (a : Matrix (Fin 3) (Fin 3) ℝ) *
        ((a⁻¹ : splitSpecialOrthogonalGroup 2 ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      rw [← SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
    have h1 : ((a⁻¹ : splitSpecialOrthogonalGroup 2 ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        (a : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
      calc _ = (a : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * ((a : Matrix (Fin 3) (Fin 3) ℝ) *
            ((a⁻¹ : splitSpecialOrthogonalGroup 2 ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) := by
              rw [← Matrix.mul_assoc, ha, Matrix.one_mul]
        _ = _ := by rw [h0, Matrix.mul_one]
    rw [h1, transpose_transpose, ← h1, h0]

/-- The Weyl element `e₀ ↔ e₂`, `e₁ ↦ -e₁` is orthogonal, so lies in `K`, `n = 2`. -/
theorem weylR_mem_maximalCompact : weylR ∈ maximalCompact 2 :=
  Subgroup.subset_closure (by
    show (weylSL : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * weylSL = 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp (config := {decide := true}) [Matrix.map_apply, weylSL, weylZ, Matrix.mul_apply,
        Fin.sum_univ_succ])

/-- Non-instance: `diag(2, 1, 1/2) ∉ K` (`K ≤ O(3)`, and the `(0,0)` entry of `gᵀg` is `4`). -/
theorem torusR_not_mem_maximalCompact : torusR ∉ maximalCompact 2 := fun h => by
  have := congrFun (congrFun ((Subgroup.closure_le orthR).2 (fun _ hg => hg) h) 0) 0
  norm_num [torusR, torusSL, diagonal, Matrix.mul_apply, Fin.sum_univ_succ] at this

/-- The constants, `K`-fixed in `π_{-ρ_n}`, lie in its spherical span (the trivial constituent). -/
theorem const_one_mem_sphericalSpan (n : ℕ) :
    ContinuousMap.const _ (1 : ℂ) ∈ sphericalSpan n (-(rho n : ℂ)) :=
  Submodule.mem_sInf.2 fun _ hU => hU.2.2 _ (const_one_mem_principalSeriesSpace n)
    fun _ _ => rfl
