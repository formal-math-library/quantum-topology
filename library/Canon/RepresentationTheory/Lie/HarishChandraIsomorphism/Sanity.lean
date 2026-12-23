import Canon.RepresentationTheory.Lie.HarishChandraIsomorphism

open LieAlgebra Module UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HarishChandraIsomorphism.Sanity

section General

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]

/-- Induction on `U(L)` over `algebraMap`, `ι`, `*` and `+`. -/
@[elab_as_elim]
theorem uea_induction {C : UniversalEnvelopingAlgebra K L → Prop}
    (alg : ∀ r, C (algebraMap K _ r)) (hι : ∀ x, C (ι K x))
    (mul : ∀ a b, C a → C b → C (a * b)) (add : ∀ a b, C a → C b → C (a + b))
    (u : UniversalEnvelopingAlgebra K L) : C u := by
  let S : Subalgebra K (UniversalEnvelopingAlgebra K L) :=
    { carrier := {a | C a}, mul_mem' := @mul, add_mem' := @add, algebraMap_mem' := alg }
  let g : L →ₗ⁅K⁆ S :=
    { toFun := fun x ↦ ⟨ι K x, hι x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (ι K) x y)
      map_smul' := fun t x ↦ Subtype.ext (map_smul (ι K) t x)
      map_lie' := fun {x y} ↦ by
        apply Subtype.ext
        change ι K ⁅x, y⁆ =
          ((⟨ι K x, hι x⟩ : S) * ⟨ι K y, hι y⟩ - ⟨ι K y, hι y⟩ * ⟨ι K x, hι x⟩ : S).1
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
        rfl }
  have h : S.val.comp (lift K g) = AlgHom.id K _ := by
    ext x; simp [-ι_apply, lift_ι_apply, g]
  have hu : S.val (lift K g u) = u := congrArg (fun F ↦ F u) h
  rw [← hu]; exact (lift K g u).2

/-- The shift by `χ` is translation by `χ` on `𝔥*`: `(shift χ u)(μ) = u(μ + χ)`.
Catalogue: rt-not-shift-automorphism-u. -/
theorem shift_eval [IsLieAbelian L] (χ μ : Dual K L) (u : UniversalEnvelopingAlgebra K L) :
    lift K (lieCharacterEquivLinearDual.symm μ) (shift χ u) =
      lift K (lieCharacterEquivLinearDual.symm (μ + χ)) u := by
  have h : (lift K (lieCharacterEquivLinearDual.symm μ)).comp (shift χ : _ →ₐ[K] _) =
      lift K (lieCharacterEquivLinearDual.symm (μ + χ)) := by
    ext x; simp [-ι_apply, lift_ι_apply, shift]; rfl
  exact congrArg (fun F ↦ F u) h

/-- The shift by a form `χ` moves every generator `x` with `χ(x) ≠ 0`: it is not the identity.
Catalogue: rt-not-shift-automorphism-u. -/
theorem shift_ι_ne [IsLieAbelian L] (χ : Dual K L) (x : L) (hx : χ x ≠ 0) :
    shift χ (ι K x) ≠ ι K x := by
  intro h
  have h' := congrArg (lift K (lieCharacterEquivLinearDual.symm (0 : Dual K L))) h
  rw [shift_eval, zero_add, lift_ι_apply, lift_ι_apply] at h'
  exact hx h'

/-- The shift by the zero form is the identity automorphism.
Catalogue: rt-not-shift-automorphism-u. -/
theorem shift_zero [IsLieAbelian L] : shift (0 : Dual K L) = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  ext x
  simp only [shift, neg_zero, LieHom.coe_comp, AlgHom.coe_toLieHom, AlgEquiv.coe_toAlgHom,
    Function.comp_apply, AlgEquiv.ofAlgHom_apply, lift_ι_apply, shiftLieHom_apply,
    LinearMap.zero_apply, map_zero, add_zero, AlgEquiv.refl_toAlgHom, AlgHom.toLieHom_id,
    LieHom.id_comp]

/-- With `H = 𝔤` and `N = 0` the Harish-Chandra projection is the identification `U(⊤) = U(𝔤)`.
Catalogue: rt-def-harish-chandra-isomorphism. -/
theorem harishChandraProjection_top_bot (u : UniversalEnvelopingAlgebra K (⊤ : LieSubalgebra K L)) :
    (⊤ : LieSubalgebra K L).harishChandraProjection ⊥
      (lift K ((ι K).comp (⊤ : LieSubalgebra K L).incl) u) = u := by
  let i := lift K ((ι K).comp (⊤ : LieSubalgebra K L).incl)
  let j :
      UniversalEnvelopingAlgebra K L →ₐ[K] UniversalEnvelopingAlgebra K (⊤ : LieSubalgebra K L) :=
    lift K ((ι K).comp (LieSubalgebra.topEquiv.symm : L ≃ₗ⁅K⁆ (⊤ : LieSubalgebra K L)).toLieHom)
  have hji : j.comp i = AlgHom.id K _ := by
    ext x
    simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      AlgHom.id_apply, i, j, lift_ι_apply, LieSubalgebra.coe_incl, LieEquiv.coe_toLieHom]
    rw [show LieSubalgebra.topEquiv.symm (x : L) = x from LieSubalgebra.topEquiv.symm_apply_apply x]
  have hinj : Function.Injective i := fun a a' e ↦ by
    have := congrArg j e
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hji, AlgHom.id_apply, AlgHom.id_apply] at this
  have hmem (u' : UniversalEnvelopingAlgebra K (⊤ : LieSubalgebra K L)) :
      i u - i u' ∈ (⊥ : Submodule K L).map (ι K).toLinearMap * ⊤ ↔ u' = u := by
    rw [Submodule.map_bot, Submodule.bot_mul, Submodule.mem_bot, sub_eq_zero]
    exact ⟨fun e ↦ hinj e.symm, fun e ↦ e ▸ rfl⟩
  have hex : ∃! u', i u - i u' ∈ (⊥ : Submodule K L).map (ι K).toLinearMap * ⊤ :=
    ⟨u, (hmem u).2 rfl, fun u' e ↦ (hmem u').1 e⟩
  rw [LieSubalgebra.harishChandraProjection, dif_pos hex]
  exact (hmem _).1 hex.exists.choose_spec

/-- `τ` with `σ = id` is the principal antiautomorphism: `τ(ξ) = -ξ`.
Catalogue: rt-con-antiautomorphism-u. -/
theorem twistedPrincipalAnti_refl (x : L) :
    twistedPrincipalAnti (LieEquiv.refl : L ≃ₗ⁅K⁆ L) (ι K x) = MulOpposite.op (-ι K x) := by
  rw [twistedPrincipalAnti, lift_ι_apply]
  rfl

/-- `τ` is the identity on the `-1`-eigenspace of `σ` (on `𝔥₀` for a Chevalley involution).
Catalogue: rt-con-antiautomorphism-u. -/
theorem twistedPrincipalAnti_of_neg (σ : L ≃ₗ⁅K⁆ L) (h : L) (hσ : σ h = -h) :
    twistedPrincipalAnti σ (ι K h) = MulOpposite.op (ι K h) := by
  rw [twistedPrincipalAnti, lift_ι_apply]
  show MulOpposite.op (-ι K (σ h)) = _
  rw [hσ, map_neg, neg_neg]

end General

section Killing

open LieModule LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- Miličić's `φ` shifts the argument by `+ρ`: `φ(u)(μ) = u(μ + ρ)`.
Catalogue: rt-not-shift-automorphism-u. -/
theorem rhoShift_eval (μ : Dual K H) (u : UniversalEnvelopingAlgebra K H) :
    lift K (lieCharacterEquivLinearDual.symm μ) (rhoShift H b u) =
      lift K (lieCharacterEquivLinearDual.symm (μ + b.rho)) u :=
  shift_eval _ _ _

variable {V : Type*} [AddCommGroup V] [Module (UniversalEnvelopingAlgebra K L) V] [Module K V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) V]

omit [IsScalarTower K (UniversalEnvelopingAlgebra K L) V] in
/-- If `z ∈ Z(𝔤)` has a unique projection `u` (`z - u ∈ 𝔫U(𝔤)`, `𝔫` the positive root spaces),
then `z` acts on any functional `f` killing `𝔫V` as `γ(z)` does: `f(zv) = f(γ(z)v)`.
Catalogue: rt-def-harish-chandra-isomorphism. -/
theorem harishChandraHom_covector (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L))
    (hz : ∃! u : UniversalEnvelopingAlgebra K H,
      (z : UniversalEnvelopingAlgebra K L) - lift K ((ι K).comp H.incl) u ∈
        (⨆ (i : H.root) (_ : b.IsPos i), (rootSpace H (i : Weight K H L)).toSubmodule).map
          (ι K).toLinearMap * ⊤)
    (f : V →ₗ[K] K)
    (hf : ∀ i : H.root, b.IsPos i → ∀ x ∈ rootSpace H (i : Weight K H L), ∀ v : V,
      f (ι K x • v) = 0) (v : V) :
    f ((z : UniversalEnvelopingAlgebra K L) • v) =
      f (lift K ((ι K).comp H.incl) (harishChandraHom H b z) • v) := by
  have hN : ∀ x ∈ ⨆ (i : H.root) (_ : b.IsPos i), (rootSpace H (i : Weight K H L)).toSubmodule,
      ∀ v : V, f (ι K x • v) = 0 := by
    intro x hx
    refine Submodule.iSup_induction _ (motive := fun x ↦ ∀ v : V, f (ι K x • v) = 0) hx ?_ ?_ ?_
    · intro i y hy
      by_cases hi : b.IsPos i
      · rw [iSup_pos hi] at hy; exact hf i hi y hy
      · rw [iSup_neg hi, Submodule.mem_bot] at hy; subst hy; intro v; simp
    · intro v; simp
    · intro y y' hy hy' v; rw [map_add, add_smul, map_add, hy, hy', add_zero]
  have hI : ∀ a ∈ (⨆ (i : H.root) (_ : b.IsPos i),
      (rootSpace H (i : Weight K H L)).toSubmodule).map (ι K).toLinearMap * ⊤,
      ∀ v : V, f (a • v) = 0 := by
    intro a ha
    refine Submodule.mul_induction_on (C := fun a ↦ ∀ v : V, f (a • v) = 0) ha ?_ ?_
    · rintro m ⟨x, hx, rfl⟩ n - v
      rw [mul_smul]; exact hN x hx _
    · intro a a' h h' v; rw [add_smul, map_add, h, h', add_zero]
  rw [harishChandraHom, LieSubalgebra.harishChandraProjection, dif_pos hz]
  have h0 := hI _ hz.exists.choose_spec v
  rwa [sub_smul, map_sub, sub_eq_zero] at h0

/-- Under the same hypotheses, a functional `f` killing `𝔫V` of `𝔥`-weight `λ + ρ` sees `z` act
by the scalar `χ_λ(z)`: `f(zv) = χ_λ(z) f(v)`.
Catalogue: rt-def-infinitesimal-character. -/
theorem infinitesimalCharacter_covector (l : Dual K H)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L))
    (hz : ∃! u : UniversalEnvelopingAlgebra K H,
      (z : UniversalEnvelopingAlgebra K L) - lift K ((ι K).comp H.incl) u ∈
        (⨆ (i : H.root) (_ : b.IsPos i), (rootSpace H (i : Weight K H L)).toSubmodule).map
          (ι K).toLinearMap * ⊤)
    (f : V →ₗ[K] K)
    (hf : ∀ i : H.root, b.IsPos i → ∀ x ∈ rootSpace H (i : Weight K H L), ∀ v : V,
      f (ι K x • v) = 0)
    (hh : ∀ (h : H) (w : V), f (ι K (h : L) • w) = (l + b.rho) h * f w) (v : V) :
    f ((z : UniversalEnvelopingAlgebra K L) • v) = infinitesimalCharacter H b l z * f v := by
  rw [harishChandraHom_covector H b z hz f hf v, infinitesimalCharacter]
  generalize harishChandraHom H b z = u
  revert v
  induction u using uea_induction with
  | alg r =>
    intro w
    simp only [AlgHom.commutes, algebraMap_smul, map_smul, smul_eq_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
  | hι h =>
    intro w
    rw [lift_ι_apply, lift_ι_apply]
    exact hh h w
  | mul a a' ha ha' =>
    intro w
    rw [map_mul (lift K ((ι K).comp H.incl)), mul_smul, ha, ha',
      map_mul (lift K (lieCharacterEquivLinearDual.symm (l + b.rho))), mul_assoc]
  | add a a' ha ha' =>
    intro w
    rw [map_add (lift K ((ι K).comp H.incl)), add_smul, map_add f, ha, ha',
      map_add (lift K (lieCharacterEquivLinearDual.symm (l + b.rho))), add_mul]

/-- Elements of `J_θ` act by zero on functionals killing `𝔫V` of `𝔥`-weight `λ + ρ`.
Catalogue: rt-def-infinitesimal-character. -/
theorem infinitesimalCharacterKernel_covector (l : Dual K H)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L))
    (hz : ∃! u : UniversalEnvelopingAlgebra K H,
      (z : UniversalEnvelopingAlgebra K L) - lift K ((ι K).comp H.incl) u ∈
        (⨆ (i : H.root) (_ : b.IsPos i), (rootSpace H (i : Weight K H L)).toSubmodule).map
          (ι K).toLinearMap * ⊤)
    (hzJ : z ∈ infinitesimalCharacterKernel H b l) (f : V →ₗ[K] K)
    (hf : ∀ i : H.root, b.IsPos i → ∀ x ∈ rootSpace H (i : Weight K H L), ∀ v : V,
      f (ι K x • v) = 0)
    (hh : ∀ (h : H) (w : V), f (ι K (h : L) • w) = (l + b.rho) h * f w) (v : V) :
    f ((z : UniversalEnvelopingAlgebra K L) • v) = 0 := by
  have h0 : infinitesimalCharacter H b l z = 0 := RingHom.mem_ker.mp hzJ
  rw [infinitesimalCharacter_covector H b l z hz f hf hh v, h0, zero_mul]

/-- At `λ = -ρ`, `I_{-ρ}` is the augmentation ideal `𝔥U(𝔥)` (evaluation at `0`), so
`J_{-ρ} = γ⁻¹(𝔥U(𝔥))`: `z ∈ J_{-ρ}` iff `γ(z)` has no constant term.
Catalogue: rt-def-infinitesimal-character. -/
theorem infinitesimalCharacterKernel_neg_rho :
    infinitesimalCharacterKernel H b (-b.rho) = harishChandraHom H b ⁻¹'
      (Ideal.span (Set.range (ι K : H → UniversalEnvelopingAlgebra K H)) : Set _) := by
  set I := Ideal.span (Set.range (ι K : H → UniversalEnvelopingAlgebra K H))
  set ε := lift K (lieCharacterEquivLinearDual.symm (0 : Dual K H))
  have hι (x : H) : ε (ι K x) = 0 := by rw [lift_ι_apply]; rfl
  have hsub (u : UniversalEnvelopingAlgebra K H) : u - algebraMap K _ (ε u) ∈ I := by
    induction u using uea_induction with
    | alg r =>
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      exact I.zero_mem
    | hι x =>
      rw [hι, map_zero, sub_zero]
      exact Ideal.subset_span ⟨x, rfl⟩
    | mul a a' ha ha' =>
      have e : a * a' - algebraMap K _ (ε (a * a')) = a * (a' - algebraMap K _ (ε a')) +
          algebraMap K _ (ε a') * (a - algebraMap K _ (ε a)) := by
        rw [map_mul ε, map_mul (algebraMap K _), mul_sub, mul_sub, Algebra.commutes (ε a') a,
          Algebra.commutes (ε a') (algebraMap K _ (ε a))]
        abel
      rw [e]
      exact I.add_mem (I.mul_mem_left _ ha') (I.mul_mem_left _ ha)
    | add a a' ha ha' =>
      rw [map_add, map_add, add_sub_add_comm]
      exact I.add_mem ha ha'
  have hker : RingHom.ker ε = I := by
    refine le_antisymm (fun u hu ↦ ?_) (Ideal.span_le.mpr ?_)
    · have h := hsub u
      rwa [RingHom.mem_ker.mp hu, map_zero, sub_zero] at h
    · rintro _ ⟨x, rfl⟩
      exact hι x
  rw [infinitesimalCharacterKernel, neg_add_cancel, hker]

/-- Evaluation at `λ + ρ` factors through `V_θ` (`ℂ_{λ+ρ}` is a `V_θ`-module).
Catalogue: rt-con-u-module-v. -/
theorem harishChandraQuotient_eval (l : Dual K H) :
    ∃ g : harishChandraQuotient H b l →ₗ[K] K, ∀ u : UniversalEnvelopingAlgebra K H,
      g (Submodule.Quotient.mk u) = lift K (lieCharacterEquivLinearDual.symm (l + b.rho)) u := by
  have hI : Ideal.span (harishChandraHom H b '' infinitesimalCharacterKernel H b l) ≤
      RingHom.ker (lift K (lieCharacterEquivLinearDual.symm (l + b.rho))) :=
    Ideal.span_le.mpr (by rintro _ ⟨z, hz, rfl⟩; exact hz)
  refine ⟨((Ideal.span (harishChandraHom H b '' infinitesimalCharacterKernel H b l)).restrictScalars
      K).liftQ (lift K (lieCharacterEquivLinearDual.symm (l + b.rho))).toLinearMap
      (fun x hx ↦ hI hx) ∘ₗ (Submodule.Quotient.restrictScalarsEquiv K _).symm.toLinearMap,
    fun u ↦ ?_⟩
  simp [Submodule.Quotient.restrictScalarsEquiv_symm_mk]

/-- `V_θ` is never zero: `γ(J_θ)U(𝔥)` is a proper ideal.
Catalogue: rt-con-u-module-v. -/
theorem harishChandraQuotient_nontrivial (l : Dual K H) :
    Nontrivial (harishChandraQuotient H b l) := by
  obtain ⟨g, hg⟩ := harishChandraQuotient_eval H b l
  refine nontrivial_of_ne (Submodule.Quotient.mk 1) 0 fun e ↦ ?_
  have h1 := hg 1
  rw [e, map_zero, map_one] at h1
  exact zero_ne_one h1

end Killing

section Rational

/-- Over `ℚ`, evaluating `shift χ (ι x)` at the zero form gives `χ(x)`: the shift adds `+χ`.
Catches the sign flip `ξ ↦ ξ - χ(ξ)` (the value would be `-χ(x)`).
Catalogue: rt-not-shift-automorphism-u. -/
theorem shift_ι_eval_zero_rat : ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L] [IsLieAbelian L]
    (χ : Dual ℚ L) (x : L),
    lift ℚ (lieCharacterEquivLinearDual.symm (0 : Dual ℚ L)) (shift χ (ι ℚ x)) = χ x := by
  intro L _ _ _ χ x
  have h : (lift ℚ (lieCharacterEquivLinearDual.symm (0 : Dual ℚ L))).comp
      (shift χ : _ →ₐ[ℚ] _) = lift ℚ (lieCharacterEquivLinearDual.symm χ) := by
    ext y; simp [-ι_apply, lift_ι_apply, shift]; exact zero_add (χ y)
  rw [← AlgEquiv.coe_toAlgHom, ← AlgHom.comp_apply, h, lift_ι_apply]
  rfl

/-- Over `ℚ`, with `H = 0` and `N = ℚX`, the projection of `1 + XY` is `1`, since `XY ∈ X·U(𝔤)`.
Catches the left ideal `U(𝔤)·N` in place of the right ideal `N·U(𝔤)` (for `X = E₁₁`,
`Y = E₁₂` in `𝔤𝔩₂`, `XY ∉ U(𝔤)X` and the value falls back to `0`).
Catalogue: rt-def-harish-chandra-isomorphism. -/
theorem harishChandraProjection_bot_rat : ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L] (X Y : L),
    (⊥ : LieSubalgebra ℚ L).harishChandraProjection (ℚ ∙ X) (1 + ι ℚ X * ι ℚ Y) = 1 := by
  intro L _ _ X Y
  let i := lift ℚ ((ι ℚ).comp (⊥ : LieSubalgebra ℚ L).incl)
  let ε : UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] ℚ := lift ℚ 0
  let ε₀ : UniversalEnvelopingAlgebra ℚ (⊥ : LieSubalgebra ℚ L) →ₐ[ℚ] ℚ := lift ℚ 0
  have hsc : (Algebra.ofId ℚ _).comp ε₀ = AlgHom.id ℚ _ := by
    ext ⟨y, hy⟩
    rw [LieSubalgebra.mem_bot] at hy
    subst hy
    simp [-ι_apply, ε₀, lift_ι_apply]
    exact (map_zero (ι ℚ)).symm
  have hI : ∀ w ∈ (ℚ ∙ X).map (ι ℚ).toLinearMap * ⊤, ε w = 0 := by
    intro w hw
    refine Submodule.mul_induction_on hw ?_ fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero]
    rintro m ⟨y, -, rfl⟩ n -
    simp [-ι_apply, ε, lift_ι_apply]
  have huniq : ∀ u, 1 + ι ℚ X * ι ℚ Y - i u ∈ (ℚ ∙ X).map (ι ℚ).toLinearMap * ⊤ → u = 1 := by
    intro u hu
    have h1 := hI _ hu
    have hu' : u = algebraMap ℚ _ (ε₀ u) := (congrArg (fun F ↦ F u) hsc).symm
    rw [hu', AlgHom.commutes] at h1
    simp [-ι_apply, ε, lift_ι_apply] at h1
    rw [hu', ← sub_eq_zero.mp h1, map_one]
  have hmem : 1 + ι ℚ X * ι ℚ Y - i 1 ∈ (ℚ ∙ X).map (ι ℚ).toLinearMap * ⊤ := by
    rw [map_one, add_sub_cancel_left]
    exact Submodule.mul_mem_mul ⟨X, Submodule.mem_span_singleton_self X, rfl⟩ trivial
  have hex : ∃! u, 1 + ι ℚ X * ι ℚ Y - i u ∈ (ℚ ∙ X).map (ι ℚ).toLinearMap * ⊤ :=
    ⟨1, hmem, huniq⟩
  rw [LieSubalgebra.harishChandraProjection, dif_pos hex]
  exact huniq _ hex.exists.choose_spec

/-- Over `ℚ`, `τ` fixes every `h` with `σ h = -h`.
Catches dropping `σ` (on `L = ℚ` with `σ = -1`, `τ(1) = -1 ≠ 1`).
Catalogue: rt-con-antiautomorphism-u. -/
theorem twistedPrincipalAnti_of_neg_rat : ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L]
    (σ : L ≃ₗ⁅ℚ⁆ L) (h : L), σ h = -h →
    twistedPrincipalAnti σ (ι ℚ h) = MulOpposite.op (ι ℚ h) := by
  intro L _ _ σ h hσ
  rw [twistedPrincipalAnti, lift_ι_apply]
  show MulOpposite.op (-ι ℚ (σ h)) = _
  rw [hσ, map_neg, neg_neg]

end Rational

section ClosedKilling

open LieModule LieAlgebra.IsKilling

/-- `φ` is translation by `+ρ` on `𝔥*`, stated for every Killing setup.
Catches shifting by `2ρ` (on `sl₂(ℂ)`, `φ(h)` at `0` would be `2`, not `ρ(h) = 1`).
Catalogue: rt-not-shift-automorphism-u. -/
theorem rhoShift_eval_closed : ∀ (K L : Type) [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] (H : LieSubalgebra K L)
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] (b : (rootSystem H).Base)
    (μ : Dual K H) (u : UniversalEnvelopingAlgebra K H),
    lift K (lieCharacterEquivLinearDual.symm μ) (rhoShift H b u) =
      lift K (lieCharacterEquivLinearDual.symm (μ + b.rho)) u := by
  intro K L _ _ _ _ _ _ H _ _ b μ u
  exact rhoShift_eval H b μ u

/-- If `u` is the unique element of `U(𝔥)` with `z - u ∈ 𝔫U(𝔤)`, then `γ(z) = u`.
Catches projecting along `𝔫̄U(𝔤)` (on `sl₂(ℂ)`, `γ(Ω)` would then be `h² + 2h` or `0`).
Catalogue: rt-def-harish-chandra-isomorphism. -/
theorem harishChandraHom_eq_of_forall_iff : ∀ (K L : Type) [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] (H : LieSubalgebra K L)
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] (b : (rootSystem H).Base)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L))
    (u : UniversalEnvelopingAlgebra K H),
    (∀ u' : UniversalEnvelopingAlgebra K H,
      (z : UniversalEnvelopingAlgebra K L) - lift K ((ι K).comp H.incl) u' ∈
        (⨆ (i : H.root) (_ : b.IsPos i), (rootSpace H (i : Weight K H L)).toSubmodule).map
          (ι K).toLinearMap * ⊤ ↔ u' = u) →
    harishChandraHom H b z = u := by
  intro K L _ _ _ _ _ _ H _ _ b z u hu
  have hex : ∃! u' : UniversalEnvelopingAlgebra K H,
      (z : UniversalEnvelopingAlgebra K L) - lift K ((ι K).comp H.incl) u' ∈
        (⨆ (i : H.root) (_ : b.IsPos i), (rootSpace H (i : Weight K H L)).toSubmodule).map
          (ι K).toLinearMap * ⊤ :=
    ⟨u, (hu u).2 rfl, fun u' h ↦ (hu u').1 h⟩
  rw [harishChandraHom, LieSubalgebra.harishChandraProjection, dif_pos hex]
  exact (hu _).1 hex.exists.choose_spec

/-- `J_θ = ker χ_λ`, stated for every Killing setup.
Catches `χ_λ` evaluating `γ(z)` at `λ` and `J_θ` dropping the `ρ`-shift: on
`sl₂(ℂ)` at `λ = 0`, `γ(Ω) = h² - 2h` vanishes at `0` but not at `ρ`.
Catalogue: rt-def-infinitesimal-character. -/
theorem mem_infinitesimalCharacterKernel_iff_closed : ∀ (K L : Type) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (b : (rootSystem H).Base) (l : Dual K H)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)),
    z ∈ infinitesimalCharacterKernel H b l ↔ infinitesimalCharacter H b l z = 0 := by
  intro K L _ _ _ _ _ _ H _ _ b l z
  exact RingHom.mem_ker

/-- Evaluation at `λ + ρ` factors through `V_θ`, stated for every Killing setup.
Catches dividing by `φ(γ(J_θ))U(𝔥)` (on `sl₂(ℂ)` at `λ = -ρ`, `φ(γ(Ω))` lies in that
ideal but has value `-1` at `0`).
Catalogue: rt-con-u-module-v. -/
theorem harishChandraQuotient_eval_closed : ∀ (K L : Type) [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] (H : LieSubalgebra K L)
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] (b : (rootSystem H).Base) (l : Dual K H),
    ∃ g : harishChandraQuotient H b l →ₗ[K] K, ∀ u : UniversalEnvelopingAlgebra K H,
      g (Submodule.Quotient.mk u) = lift K (lieCharacterEquivLinearDual.symm (l + b.rho)) u := by
  intro K L _ _ _ _ _ _ H _ _ b l
  exact harishChandraQuotient_eval H b l

end ClosedKilling

end HarishChandraIsomorphism.Sanity
