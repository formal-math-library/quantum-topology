import Canon.RepresentationTheory.Endoscopy.BaseChange

open scoped TensorProduct

namespace BaseChange.Sanity

/-- For the empty partition `𝔾_∅(R)` is all of `(R ⊗_ℚ K)^×`: the similitude factor of the base
change ranges over `(R ⊗ K)^×`, not over `R^×`.
Catalogue: nt-con-base-change-restriction-of-scalars-of-a-general-linear-group. -/
theorem baseChangeUnitarySimilitude_empty (F : Type*) [Field F] [NumberField F] (c : F ≃ₐ[ℚ] F)
    (K R : Type*) [CommRing K] [Algebra ℚ K] [CommRing R] [Algebra ℚ R] :
    baseChangeUnitarySimilitude F c (Fin.elim0 : Fin 0 → ℕ) K R = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun _ i => i.elim0

/-- Shapiro: for `q` surjective, a `W`-fixed element of `Ĝ^A` is determined by its value at `1`
(the fixed points of `ᴸ𝔾` are those of `Ĝ` under `ker q`, placed diagonally).
Catalogue: nt-con-base-change-restriction-of-scalars-of-a-general-linear-group. -/
theorem restrictScalarsDualAction_fixed_ext {W A Ghat : Type} [Group W] [Group A] [Group Ghat]
    (q : W →* A) (hq : Function.Surjective q) (ρ : W →* MulAut Ghat) (f f' : A → Ghat)
    (hf : ∀ σ, restrictScalarsDualAction q ρ σ f = f)
    (hf' : ∀ σ, restrictScalarsDualAction q ρ σ f' = f') (h1 : f 1 = f' 1) : f = f' := by
  funext τ
  obtain ⟨σ, rfl⟩ := hq τ
  rw [← hf σ, ← hf' σ]
  show ρ σ (f ((q σ)⁻¹ * q σ)) = ρ σ (f' ((q σ)⁻¹ * q σ))
  rw [inv_mul_cancel, h1]

/-- The square (5.3.1) commutes: `ζ̃ ∘ BC_H = BC_G ∘ η̃`.
Catalogue: nt-con-base-change-restriction-of-scalars-of-a-general-linear-group. -/
theorem restrictScalars_comp_baseChange {W A Ghat Hhat : Type} [Group W] [TopologicalSpace W]
    [Group A] [Group Ghat] [TopologicalSpace Ghat] [Group Hhat] [TopologicalSpace Hhat] (q : W →* A)
    {ρH : W →* MulAut Hhat} {ρG : W →* MulAut Ghat}
    {η : Hhat →* Ghat} (η' : LMorphism ρH ρG η) :
    (η'.restrictScalars q).toHom.comp (LMorphism.baseChange q ρH).toHom =
      (LMorphism.baseChange q ρG).toHom.comp η'.toHom := by
  refine SemidirectProduct.hom_ext (MonoidHom.ext fun h => ?_) (MonoidHom.ext fun w => ?_)
  · show (η'.restrictScalars q).toHom ((LMorphism.baseChange q ρH).toHom
        (SemidirectProduct.inl h)) =
      (LMorphism.baseChange q ρG).toHom (η'.toHom (SemidirectProduct.inl h))
    rw [(LMorphism.baseChange q ρH).toHom_inl, (η'.restrictScalars q).toHom_inl, η'.toHom_inl,
      (LMorphism.baseChange q ρG).toHom_inl]
    rfl
  · show (η'.restrictScalars q).toHom ((LMorphism.baseChange q ρH).toHom
        (SemidirectProduct.inr w)) =
      (LMorphism.baseChange q ρG).toHom (η'.toHom (SemidirectProduct.inr w))
    have hbc : (LMorphism.baseChange q ρH).toHom (SemidirectProduct.inr w) =
        SemidirectProduct.inr w := rfl
    rw [hbc]
    show SemidirectProduct.inl ((η.compLeft A) 1) *
      (LMorphism.baseChange q ρG).toHom (η'.toHom (SemidirectProduct.inr w)) = _
    rw [map_one, map_one, one_mul]

/-- The swap automorphism of the split algebra `ℚ × ℚ`. -/
def swapQQ : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ) where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The unit `1 ⊗ (2, 1)` of `ℚ ⊗_ℚ (ℚ × ℚ)`. -/
noncomputable def lam : (ℚ ⊗[ℚ] (ℚ × ℚ))ˣ where
  val := (1 : ℚ) ⊗ₜ ((2 : ℚ), (1 : ℚ))
  inv := (1 : ℚ) ⊗ₜ ((1 / 2 : ℚ), (1 : ℚ))
  val_inv := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
    congr 1 <;> norm_num [Prod.ext_iff]
  inv_val := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
    congr 1 <;> norm_num [Prod.ext_iff]

/-- `λ = 1 ⊗ (2, 1)` as an element of `𝔾_∅(ℚ) = (ℚ ⊗ (ℚ × ℚ))^×`. -/
noncomputable def lamPt :
    quasiSplitUnitarySimilitude ℚ AlgEquiv.refl (Fin.elim0 : Fin 0 → ℕ) (ℚ ⊗[ℚ] (ℚ × ℚ)) :=
  ⟨(lam, fun i => i.elim0), fun i => i.elim0⟩

/-- At a split place the Galois automorphism swaps the two factors: `c(1 ⊗ (2, 1)) = 1 ⊗ (1, 2)`.
Catalogue: nt-con-twisted-group-for-base-change-arthur-clozel. -/
theorem baseChangeGaloisAction_swap :
    Algebra.TensorProduct.lid ℚ (ℚ × ℚ) ((baseChangeGaloisAction ℚ AlgEquiv.refl
      (Fin.elim0 : Fin 0 → ℕ) (ℚ × ℚ) ℚ swapQQ lamPt).1.1 : ℚ ⊗[ℚ] (ℚ × ℚ)) = (1, 2) := by
  show Algebra.TensorProduct.lid ℚ (ℚ × ℚ) (Algebra.TensorProduct.congr AlgEquiv.refl swapQQ
    ((1 : ℚ) ⊗ₜ[ℚ] ((2 : ℚ), (1 : ℚ)))) = (1, 2)
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lid_tmul]
  simp [swapQQ]
  rfl

/-- The unit `1 ⊗ (4, 1)` of `ℚ ⊗_ℚ (ℚ × ℚ)`. -/
noncomputable def lam4 : (ℚ ⊗[ℚ] (ℚ × ℚ))ˣ where
  val := (1 : ℚ) ⊗ₜ ((4 : ℚ), (1 : ℚ))
  inv := (1 : ℚ) ⊗ₜ ((1 / 4 : ℚ), (1 : ℚ))
  val_inv := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
    congr 1 <;> norm_num [Prod.ext_iff]
  inv_val := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
    congr 1 <;> norm_num [Prod.ext_iff]

/-- The `1 × 1` unit matrix `(1 ⊗ (2, 1)) ⊗ 1` over `(ℚ ⊗_ℚ (ℚ × ℚ)) ⊗_ℚ ℚ`. -/
noncomputable def g2 : (Matrix (Fin 1) (Fin 1) ((ℚ ⊗[ℚ] (ℚ × ℚ)) ⊗[ℚ] ℚ))ˣ where
  val := Matrix.of fun _ _ => ((1 : ℚ) ⊗ₜ ((2 : ℚ), (1 : ℚ))) ⊗ₜ (1 : ℚ)
  inv := Matrix.of fun _ _ => ((1 : ℚ) ⊗ₜ ((1 / 2 : ℚ), (1 : ℚ))) ⊗ₜ (1 : ℚ)
  val_inv := by
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply,
      Subsingleton.elim a b, if_true, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.one_def]
    congr 2 <;> norm_num [Prod.ext_iff]
  inv_val := by
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply,
      Subsingleton.elim a b, if_true, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.one_def]
    congr 2 <;> norm_num [Prod.ext_iff]

/-- `(λ, g) = (1 ⊗ (4, 1), (1 ⊗ (2, 1)) ⊗ 1) ∈ 𝔾_{(1)}(ℚ)` for `K = ℚ × ℚ`
(`Φ = (1)`, so `g Φ ᵗg^c = g² = λ Φ`). -/
noncomputable def gPt :
    baseChangeUnitarySimilitude ℚ AlgEquiv.refl (fun _ : Fin 1 => 1) (ℚ × ℚ) ℚ :=
  ⟨(lam4, fun _ => g2), fun _ => by
    ext a b
    fin_cases a; fin_cases b
    simp [g2, lam4, Matrix.mul_apply, Matrix.alternatingAntidiagonal, Matrix.tensorConj,
      Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
    congr 2; norm_num⟩

/-- Non-degenerate (`s = 1`, `n⃗ = (1)`): at a split place the Galois automorphism also swaps the
factors of the matrix component, `c((1 ⊗ (2, 1)) ⊗ 1) = (1 ⊗ (1, 2)) ⊗ 1`.
Catalogue: nt-con-twisted-group-for-base-change-arthur-clozel. -/
theorem baseChangeGaloisAction_swap_matrix :
    ((baseChangeGaloisAction ℚ AlgEquiv.refl (fun _ : Fin 1 => 1) (ℚ × ℚ) ℚ swapQQ gPt).1.2 0 :
      Matrix (Fin 1) (Fin 1) ((ℚ ⊗[ℚ] (ℚ × ℚ)) ⊗[ℚ] ℚ)) 0 0 =
      ((1 : ℚ) ⊗ₜ[ℚ] ((1 : ℚ), (2 : ℚ))) ⊗ₜ[ℚ] (1 : ℚ) := by
  show Algebra.TensorProduct.map (Algebra.TensorProduct.congr AlgEquiv.refl swapQQ).toAlgHom
    (AlgHom.id ℚ ℚ) (((1 : ℚ) ⊗ₜ[ℚ] ((2 : ℚ), (1 : ℚ))) ⊗ₜ[ℚ] (1 : ℚ)) = _
  rw [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  rfl

/-- `gθ` lies in the coset `Nθ`.
Catalogue: nt-con-twisted-group-for-base-change-arthur-clozel. -/
theorem inl_mul_inr_mem_twistedCoset {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (g : N) (θ : G) :
    SemidirectProduct.inl g * SemidirectProduct.inr θ ∈
      SemidirectProduct.twistedCoset (φ := φ) θ := by
  show (SemidirectProduct.inl g * SemidirectProduct.inr θ : N ⋊[φ] G).right = θ
  simp

/-- For `θ ≠ 1` the coset `Nθ` misses `N` (it is not the subgroup).
Catalogue: nt-con-twisted-group-for-base-change-arthur-clozel. -/
theorem inl_not_mem_twistedCoset {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (g : N) (θ : G) (hθ : θ ≠ 1) :
    SemidirectProduct.inl g ∉ SemidirectProduct.twistedCoset (φ := φ) θ := fun h =>
  hθ ((show (SemidirectProduct.inl g : N ⋊[φ] G).right = θ from h).symm.trans
    (SemidirectProduct.right_inl g))

/-- `fθ(gθ) = f(g)` (right translation; left translation would give `f(θ⁻¹(g))`).
Catalogue: nt-def-the-function-f-on-the-twisted-coset. -/
theorem thetaTranslate_inl_mul_inr {N G Ω : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (f : N → Ω) (θ : G) (g : N) :
    SemidirectProduct.thetaTranslate (φ := φ) f θ
      ⟨_, inl_mul_inr_mem_twistedCoset (φ := φ) g θ⟩ = f g := by
  show f (SemidirectProduct.inl g * SemidirectProduct.inr θ * SemidirectProduct.inr θ⁻¹ :
    N ⋊[φ] G).left = f g
  rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, SemidirectProduct.left_inl]

/-- For `θ = 1` the coset is `N` and `fθ = f`.
Catalogue: nt-def-the-function-f-on-the-twisted-coset. -/
theorem thetaTranslate_one {N G Ω : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (f : N → Ω) (g : N) :
    SemidirectProduct.thetaTranslate (φ := φ) f 1 ⟨SemidirectProduct.inl g, rfl⟩ = f g := by
  show f (SemidirectProduct.inl g * SemidirectProduct.inr 1⁻¹ : N ⋊[φ] G).left = f g
  simp

open Classical in
/-- The indicator of the coset `gK`. -/
noncomputable def cosetInd {G : Type*} [Group G] (K : Subgroup G) (g : G) : G → ℤ :=
  fun z => if g⁻¹ * z ∈ K then 1 else 0

/-- `BC*(1_{gK} ⊗ 1_{hK}) = 1_{ghK}` for commutative `G`.
Catalogue: nt-con-base-change-transfer-of-hecke-functions. -/
theorem splitBaseChangeTransfer_cosetInd {G : Type*} [CommGroup G] (K : Subgroup G)
    (g h x : G) :
    K.splitBaseChangeTransfer (fun p : G × G => cosetInd K g p.1 * cosetInd K h p.2) x =
      cosetInd K (g * h) x := by
  unfold Subgroup.splitBaseChangeTransfer
  refine (finsum_eq_single _ (g : G ⧸ K) fun y hy => ?_).trans ?_
  · have hy' : g⁻¹ * y.out ∉ K := fun hm => hy (by
      rw [← QuotientGroup.out_eq' y]
      exact (QuotientGroup.eq.2 hm).symm)
    simp [cosetInd, hy']
  · obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
    have e : h⁻¹ * ((g * k)⁻¹ * x) = (g * h)⁻¹ * x * (k : G)⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev]
      first | ac_rfl | simp only [mul_comm, mul_left_comm, mul_assoc]
    have h1 : g⁻¹ * (g * (k : G)) ∈ K := by simp
    have h2 : h⁻¹ * ((g * k)⁻¹ * x) ∈ K ↔ (g * h)⁻¹ * x ∈ K := by
      rw [e]
      exact K.mul_mem_cancel_right (K.inv_mem k.2)
    show cosetInd K g (g : G ⧸ K).out * cosetInd K h ((g : G ⧸ K).out⁻¹ * x) =
      cosetInd K (g * h) x
    rw [hk]
    unfold cosetInd
    rw [if_pos h1, one_mul]
    by_cases hc : (g * h)⁻¹ * x ∈ K
    · rw [if_pos (h2.2 hc), if_pos hc]
    · rw [if_neg (mt h2.1 hc), if_neg hc]

/-- On `f₁ ⊗ f₂` the split transfer is the Hecke convolution `f₁ * f₂`.
Catalogue: nt-con-base-change-transfer-of-hecke-functions. -/
theorem splitBaseChangeTransfer_tmul {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G)
    {Ω : Type*} [CommRing Ω] (f₁ f₂ : G → Ω) :
    K.splitBaseChangeTransfer (fun p : G × G => f₁ p.1 * f₂ p.2) =
      K.sphericalConvolution f₁ f₂ :=
  rfl

/-- With pseudo-coefficients, each member of the packet sees trace `1/|Π|` of `φ_ϕ`.
Catalogue: nt-con-euler-poincar-function. -/
theorem eulerPoincareFunction_trace {G R : Type*} [TopologicalSpace G] [DecidableEq R]
    (tr : R → (G → ℂ) →ₗ[ℂ] ℂ) (temp : Set R) (packet : Finset R) (hP : ↑packet ⊆ temp)
    (φ : R → G → ℂ) (hφ : ∀ π ∈ packet, IsPseudoCoefficient tr temp π (φ π)) (π' : R)
    (hπ' : π' ∈ packet) :
    tr π' (eulerPoincareFunction packet φ) = (packet.card : ℂ)⁻¹ := by
  simp only [eulerPoincareFunction, map_smul, map_sum]
  rw [Finset.sum_congr rfl fun π hπ => (hφ π hπ).2.2 π' (hP hπ'), Finset.sum_ite_eq,
    if_pos hπ', smul_eq_mul, mul_one]

/-- `0` is never a pseudo-coefficient (of a tempered `π`, since `tr π(0) = 0 ≠ 1`; of any other
`π`, since pseudo-coefficients are only attached to `π ∈ temp`).
Catalogue: nt-con-euler-poincar-function. -/
theorem not_isPseudoCoefficient_zero {G R : Type*} [TopologicalSpace G] [DecidableEq R]
    (tr : R → (G → ℂ) →ₗ[ℂ] ℂ) (temp : Set R) (π : R) : ¬ IsPseudoCoefficient tr temp π 0 :=
  fun h => by simpa only [map_zero, if_true, zero_ne_one] using h.2.2 π h.1

/-- The empty packet gives `0`.
Catalogue: nt-con-euler-poincar-function. -/
theorem eulerPoincareFunction_empty {G R : Type*} (φ : R → G → ℂ) :
    eulerPoincareFunction ∅ φ = 0 := by
  simp [eulerPoincareFunction]

/-- A singleton packet gives its pseudo-coefficient.
Catalogue: nt-con-euler-poincar-function. -/
theorem eulerPoincareFunction_singleton {G R : Type*} (φ : R → G → ℂ) (π : R) :
    eulerPoincareFunction {π} φ = φ π := by
  simp [eulerPoincareFunction]

/-- No parameter over the trivial one: `φ_∞^{n⃗} = 0`.
Catalogue: nt-con-the-archimedean-test-function-n. -/
theorem archimedeanTestFunction_eq_zero {G R P P' : Type*} [DecidableEq P'] (Φ : Finset P)
    (η : P → P') (ϕ₁ : P') (coeff : P → ℂ) (packet : P → Finset R) (φ : R → G → ℂ)
    (h : ∀ ϕ ∈ Φ, η ϕ ≠ ϕ₁) : archimedeanTestFunction Φ η ϕ₁ coeff packet φ = 0 := by
  simp [archimedeanTestFunction, Finset.filter_eq_empty_iff.2 h]

/-- One parameter over the trivial one: `φ_∞^{n⃗} = c(ϕ) φ_ϕ`.
Catalogue: nt-con-the-archimedean-test-function-n. -/
theorem archimedeanTestFunction_singleton {G R P P' : Type*} [DecidableEq P'] (ϕ : P)
    (η : P → P') (coeff : P → ℂ) (packet : P → Finset R) (φ : R → G → ℂ) :
    archimedeanTestFunction {ϕ} η (η ϕ) coeff packet φ =
      coeff ϕ • eulerPoincareFunction (packet ϕ) φ := by
  simp [archimedeanTestFunction, Finset.filter_singleton]

/-- `Ξ(g, h)(v ⊗ w) = ξ(g)v ⊗ ξ(h)w`: `Ξ` is the external, not the internal, tensor square.
Catalogue: nt-con-labesse-s-twisted-lefschetz-function. -/
theorem externalTensorSquare_tmul {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ξ : Representation ℂ G V) (g h : G) (v w : V) :
    Representation.externalTensorSquare ξ (g, h) (v ⊗ₜ w) = ξ g v ⊗ₜ ξ h w := by
  rfl

/-- `H⁰ = H¹ = ℂ`, `θ` acting by `-1` on `H⁰` and `1` on `H¹`: Lefschetz number `-1 - 1 = -2`
(a dimension count would give `0`, an unsigned trace `0`).
Catalogue: nt-con-labesse-s-twisted-lefschetz-function. -/
theorem twistedLefschetzNumber_example :
    twistedLefschetzNumber 1 (fun _ => ℂ)
      (fun i => if i = 0 then -LinearMap.id else LinearMap.id) = -2 := by
  simp [twistedLefschetzNumber, Finset.sum_range_succ, LinearMap.trace_id]
  norm_num

/-- A Lefschetz function is compactly supported.
Catalogue: nt-con-labesse-s-twisted-lefschetz-function. -/
theorem IsTwistedLefschetzFunction.hasCompactSupport {G R : Type*} [TopologicalSpace G]
    {twTr : R → (G → ℂ) →ₗ[ℂ] ℂ} {stable : Set R} {d : ℕ} {H : R → ℕ → Type}
    [∀ π i, AddCommGroup (H π i)] [∀ π i, Module ℂ (H π i)] {A : ∀ π i, Module.End ℂ (H π i)}
    {f : G → ℂ} (h : IsTwistedLefschetzFunction twTr stable d H A f) : HasCompactSupport f :=
  h.1

/-- `0` is a Lefschetz function exactly when every `θ`-stable `π` has Lefschetz number `0`.
Catalogue: nt-con-labesse-s-twisted-lefschetz-function. -/
theorem isTwistedLefschetzFunction_zero_iff {G R : Type*} [TopologicalSpace G]
    (twTr : R → (G → ℂ) →ₗ[ℂ] ℂ) (stable : Set R) (d : ℕ) (H : R → ℕ → Type)
    [∀ π i, AddCommGroup (H π i)] [∀ π i, Module ℂ (H π i)] (A : ∀ π i, Module.End ℂ (H π i)) :
    IsTwistedLefschetzFunction twTr stable d H A 0 ↔
      ∀ π ∈ stable, twistedLefschetzNumber d (H π) (A π) = 0 :=
  ⟨fun h π hπ => by rw [← h.2 π hπ, map_zero], fun h =>
    ⟨HasCompactSupport.zero, fun π hπ => by rw [map_zero, h π hπ]⟩⟩

end BaseChange.Sanity
