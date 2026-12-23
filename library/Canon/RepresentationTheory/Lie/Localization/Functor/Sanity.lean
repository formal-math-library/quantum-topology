import Canon.RepresentationTheory.Lie.Localization.Functor

universe u

open CategoryTheory LieAlgebra Module UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LocalizationFunctor.Sanity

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
    ext x
    simp only [AlgHom.toLieHom_comp, LieHom.coe_comp, AlgHom.coe_toLieHom, Subalgebra.coe_val,
      Function.comp_apply, lift_ι_apply, LieHom.coe_mk, AlgHom.toLieHom_id, LieHom.id_comp, g]
  have hu : S.val (lift K g u) = u := congrArg (fun F ↦ F u) h
  rw [← hu]; exact (lift K g u).2

/-- The shift by `χ` is translation by `χ` on `𝔥*`: `(shift χ u)(μ) = u(μ + χ)`.
Helper (copied from the sanity checks of `HarishChandraIsomorphism`). -/
theorem shift_eval [IsLieAbelian L] (χ μ : Dual K L) (u : UniversalEnvelopingAlgebra K L) :
    lift K (lieCharacterEquivLinearDual.symm μ) (shift χ u) =
      lift K (lieCharacterEquivLinearDual.symm (μ + χ)) u := by
  have h : (lift K (lieCharacterEquivLinearDual.symm μ)).comp (shift χ : _ →ₐ[K] _) =
      lift K (lieCharacterEquivLinearDual.symm (μ + χ)) := by
    ext x
    simp only [lieCharacterEquivLinearDual_symm_apply, shift, AlgHom.toLieHom_comp,
      LieHom.coe_comp, AlgHom.coe_toLieHom, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      AlgEquiv.ofAlgHom_apply, lift_ι_apply, shiftLieHom_apply, map_add, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply]
    rfl
  exact congrArg (fun F ↦ F u) h

end General

section Killing

open LieModule LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- Frenkel's map evaluated at `μ` is Miličić's infinitesimal character `χ_μ`: the image of `z` is
`γ(z)` shifted by `+ρ`, `φγ(z)(μ) = γ(z)(μ + ρ) = χ_μ(z)`.
Catalogue: rt-con-harish-chandra-homomorphism. -/
theorem harishChandraHomShifted_eval (μ : Dual K H)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    lift K (lieCharacterEquivLinearDual.symm μ) (harishChandraHomShifted H b z) =
      infinitesimalCharacter H b μ z :=
  shift_eval b.rho μ (harishChandraHom H b z)

variable {V : Type*} [AddCommGroup V] [Module (UniversalEnvelopingAlgebra K L) V] [Module K V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) V]

omit [IsScalarTower K (UniversalEnvelopingAlgebra K L) V] in
/-- If `z ∈ Z(𝔤)` has a unique projection `u` (`z - u ∈ 𝔫U(𝔤)`, `𝔫` the positive root spaces),
then `z` acts on any functional `f` killing `𝔫V` as `γ(z)` does: `f(zv) = f(γ(z)v)`. -/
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
by the scalar `χ_λ(z)`: `f(zv) = χ_λ(z) f(v)`. -/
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

/-- The Casimir example in general form: a central `z` (with unique projection) acts on a functional
killing `𝔫V` of `𝔥`-weight `μ + ρ` by the value of Frenkel's `φγ(z)` at `μ` (for `𝔰𝔩₂`, the
Casimir acts on the highest weight `μ` by `μ(μ + 2)/2`).
Catalogue: rt-con-harish-chandra-homomorphism. -/
theorem harishChandraHomShifted_covector (μ : Dual K H)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L))
    (hz : ∃! u : UniversalEnvelopingAlgebra K H,
      (z : UniversalEnvelopingAlgebra K L) - lift K ((ι K).comp H.incl) u ∈
        (⨆ (i : H.root) (_ : b.IsPos i), (rootSpace H (i : Weight K H L)).toSubmodule).map
          (ι K).toLinearMap * ⊤)
    (f : V →ₗ[K] K)
    (hf : ∀ i : H.root, b.IsPos i → ∀ x ∈ rootSpace H (i : Weight K H L), ∀ v : V,
      f (ι K x • v) = 0)
    (hh : ∀ (h : H) (w : V), f (ι K (h : L) • w) = (μ + b.rho) h * f w) (v : V) :
    f ((z : UniversalEnvelopingAlgebra K L) • v) =
      lift K (lieCharacterEquivLinearDual.symm μ) (harishChandraHomShifted H b z) * f v := by
  rw [show lift K (lieCharacterEquivLinearDual.symm μ) (harishChandraHomShifted H b z) =
    lift K (lieCharacterEquivLinearDual.symm (μ + b.rho)) (harishChandraHom H b z) from
    shift_eval _ _ _]
  exact infinitesimalCharacter_covector H b μ z hz f hf hh v

/-- Degenerate case: a scalar `c ∈ K ⊆ Z(𝔤)` (with unique projection, as in
`harishChandraHomShifted_covector`) is sent to the constant function `c` on `𝔥*`.
Catalogue: rt-con-harish-chandra-homomorphism. -/
theorem harishChandraHomShifted_algebraMap (c : K)
    (hz : ∃! u : UniversalEnvelopingAlgebra K H,
      algebraMap K (UniversalEnvelopingAlgebra K L) c - lift K ((ι K).comp H.incl) u ∈
        (⨆ (i : H.root) (_ : b.IsPos i), (rootSpace H (i : Weight K H L)).toSubmodule).map
          (ι K).toLinearMap * ⊤) :
    harishChandraHomShifted H b (algebraMap K (Subalgebra.center K _) c) =
      algebraMap K (UniversalEnvelopingAlgebra K H) c := by
  have hc : harishChandraHom H b (algebraMap K (Subalgebra.center K _) c) =
      algebraMap K (UniversalEnvelopingAlgebra K H) c := by
    rw [harishChandraHom, LieSubalgebra.harishChandraProjection]
    split_ifs with h
    · refine h.unique h.exists.choose_spec ?_
      rw [AlgHom.commutes]
      change algebraMap K (UniversalEnvelopingAlgebra K L) c - algebraMap K _ c ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _
    · exact absurd hz h
  rw [harishChandraHomShifted, hc, AlgEquiv.commutes]

end Killing

section Coinduced

variable {K : Type u} [CommRing K] {L : Type u} [LieRing L] [LieAlgebra K L]
  (B : LieSubalgebra K L)

/-- The counit `ε` of `U(𝔤)` (the lift of the zero character) as an element of
`Coind^𝔤_𝔟 K` (it is `U(𝔟)`-linear: `ε(ι(ξ)u) = 0` for `ξ ∈ 𝔟`). -/
noncomputable def counit : B.coinduced :=
  (ModuleCat.CoextendScalars.equiv B.envelopingIncl B.trivialModule).symm
    { toFun := fun u => lift K (0 : L →ₗ⁅K⁆ K) u
      map_add' := fun u v => map_add (lift K (0 : L →ₗ⁅K⁆ K)) u v
      map_smul' := fun r (u : UniversalEnvelopingAlgebra K L) => by
        have h : (lift K (0 : L →ₗ⁅K⁆ K)).comp (lift K ((ι K).comp B.incl)) =
            lift K (0 : B →ₗ⁅K⁆ K) := hom_ext K <| LieHom.ext fun x => by
          simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
            lift_ι_apply, LieHom.zero_apply]
        change lift K (0 : L →ₗ⁅K⁆ K) (B.envelopingIncl r * u) =
          lift K (0 : B →ₗ⁅K⁆ K) r * lift K (0 : L →ₗ⁅K⁆ K) u
        rw [map_mul, ← h]
        rfl }

/-- `p` is not zero: it takes the value `1` on the counit `ε ∈ Coind^𝔤_𝔟 K`.
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
theorem coinducedEval_counit : B.coinducedEval (counit B) = 1 :=
  map_one (lift K (0 : L →ₗ⁅K⁆ K))

/-- `p` is a map of `𝔟`-modules to the trivial module (`p(ξm) = 0` for `ξ ∈ 𝔟`), the degree-`0`
case of `Φ_𝔥 ∘ d = d ∘ Φ_𝔥 = 0` for `𝔥 ⊆ 𝔟`.
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
theorem coinducedEval_action (x : L) (hx : x ∈ B) (m : B.coinduced) :
    B.coinducedEval ⁅x, m⁆ = 0 := by
  have h := (ModuleCat.CoextendScalars.equiv B.envelopingIncl B.trivialModule m).map_smul
    (ι K (⟨x, hx⟩ : B)) (1 : UniversalEnvelopingAlgebra K L)
  change m (B.envelopingIncl (ι K (⟨x, hx⟩ : B)) * 1) =
    lift K (0 : B →ₗ⁅K⁆ K) (ι K (⟨x, hx⟩ : B)) * m 1 at h
  rw [LieSubalgebra.envelopingIncl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_ι_apply,
    lift_ι_apply, LieHom.zero_apply, zero_mul, mul_one] at h
  change m (1 * ι K x) = 0
  rw [one_mul]
  exact h

/-- On cochains with values in the trivial submodule `K·ε`, `Φ_𝔥` is restriction of cochains
`C^i(𝔤, K) → C^i(𝔥, K)`.
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
theorem cochainRestrictEval_counit (H : LieSubalgebra K L) (i : ℕ) (ω : L [⋀^Fin i]→ₗ[K] K) :
    B.cochainRestrictEval H i
        ((LinearMap.toSpanSingleton K B.coinduced (counit B)).compAlternatingMap ω) =
      ω.compLinearMap (H.incl : H →ₗ[K] L) := by
  ext v
  change B.coinducedEval (ω (fun j => (v j : L)) • counit B) = ω (fun j => (v j : L))
  rw [map_smul, coinducedEval_counit, smul_eq_mul, mul_one]

/-- Degenerate case: in degree `0` (`0`-cochains are values, `constOfIsEmpty`), `Φ_𝔥` is `p`.
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
theorem cochainRestrictEval_zero (H : LieSubalgebra K L) (m : B.coinduced) :
    B.cochainRestrictEval H 0 (AlternatingMap.constOfIsEmpty K L (Fin 0) m) =
      AlternatingMap.constOfIsEmpty K H (Fin 0) (B.coinducedEval m) :=
  rfl

end Coinduced

section Localization

variable {U D : Type u} [Ring U] [Ring D] (φ : U →+* D) (M : ModuleCat.{u} U)

/-- The class `[d ⊗ m]` in `D ⊗_U M`. -/
noncomputable def gen (d : D) (m : M) : (ModuleCat.tensorInduction φ).obj M :=
  Submodule.Quotient.mk (d ⊗ₜ[ℤ] m)

/-- `D ⊗_U M` is balanced: `[φ(u) ⊗ m] = [1 ⊗ um]`.
Catalogue: rt-con-localization-functor-lie-algebra-action. -/
theorem gen_balanced (u : U) (m : M) : gen φ M (φ u) m = gen φ M 1 (u • m) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(u, m), rfl⟩)

/-- `D` acts on `[e ⊗ m]` by left multiplication on `e`. -/
theorem gen_smul (d e : D) (m : M) : d • gen φ M e m = gen φ M (d * e) m :=
  (Submodule.Quotient.mk_smul _ d (e ⊗ₜ[ℤ] m)).symm.trans
    (congrArg Submodule.Quotient.mk (TensorProduct.smul_tmul' d e m))

/-- `[0 ⊗ m] = 0`. -/
theorem gen_zero (m : M) : gen φ M 0 m = 0 :=
  (congrArg Submodule.Quotient.mk (TensorProduct.zero_tmul D m)).trans
    (Submodule.Quotient.mk_zero _)

variable {k A L : Type u} [CommRing k] [CommRing A] [Algebra k A] [LieRing L] [LieAlgebra k L]
  (α : L →ₗ⁅k⁆ Derivation k A A) (N : ModuleCat.{u} (UniversalEnvelopingAlgebra k L))

/-- In `Loc_{𝔥,Y}(M)` the vector field `α(ξ)` (any `P ∈ D_Y` acting on `O_Y` as `α(ξ)`) acts on
`[1 ⊗ m]` as `ξ` acts on `m`.
Catalogue: rt-con-localization-functor-lie-algebra-action. -/
theorem localizationFunctor_vectorField (ξ : L) (P : Algebra.diffOp k A)
    (hP : (P : Module.End k A) = (α ξ : A →ₗ[k] A)) (m : N) :
    (P • gen (lift k (vectorFieldDiffOp α)).toRingHom N 1 m : (localizationFunctor α).obj N) =
      gen (lift k (vectorFieldDiffOp α)).toRingHom N 1 (ι k ξ • m) := by
  show P • gen _ N 1 m = gen _ N 1 (ι k ξ • m)
  rw [gen_smul, mul_one, ← gen_balanced]
  congr 1
  show P = lift k (vectorFieldDiffOp α) (ι k ξ)
  rw [lift_ι_apply]
  exact Subtype.ext hP

/-- For the zero action (`α = 0`), `Loc_{𝔥,Y}(M) = D_Y ⊗ M_𝔥`: `[1 ⊗ ξm] = 0`.
Catalogue: rt-con-localization-functor-lie-algebra-action. -/
theorem localizationFunctor_zero (ξ : L) (m : N) :
    (gen (lift k (vectorFieldDiffOp (0 : L →ₗ⁅k⁆ Derivation k A A))).toRingHom N 1 (ι k ξ • m) :
      (localizationFunctor (0 : L →ₗ⁅k⁆ Derivation k A A)).obj N) = 0 := by
  show gen _ N 1 (ι k ξ • m) = 0
  rw [← gen_balanced]
  have h : (lift k (vectorFieldDiffOp (0 : L →ₗ⁅k⁆ Derivation k A A))).toRingHom (ι k ξ) = 0 := by
    show lift k _ (ι k ξ) = 0
    rw [lift_ι_apply]; exact Subtype.ext (LinearMap.ext fun a => rfl)
  rw [h, gen_zero]

variable {n : ℕ} (e : Algebra.EtaleCoordinates k A n)

/-- In `Loc_{𝔥,Y,K_Y}(M)`, `α(ξ) + div(α ξ)` (the divergence for the volume form of the étale
coordinates `e`) acts on `[1 ⊗ m]` as `ξ` acts on `m`.
Catalogue: rt-con-canonical-bundle-twisted-localization-functor-loc-h-y-k-y. -/
theorem twistedLocalizationFunctor_vectorField (ξ : L)
    (P : Algebra.diffOp k A) (hP : (P : Module.End k A) = (α ξ : A →ₗ[k] A)) (m : N) :
    (P • gen (lift k (twistedVectorFieldDiffOp α e)).toRingHom N 1 m +
        Algebra.diffOpOfFun k A (e.divergence (α ξ)) •
          gen (lift k (twistedVectorFieldDiffOp α e)).toRingHom N 1 m :
        (twistedLocalizationFunctor α e).obj N) =
      gen (lift k (twistedVectorFieldDiffOp α e)).toRingHom N 1 (ι k ξ • m) := by
  show P • gen _ N 1 m + Algebra.diffOpOfFun k A (e.divergence (α ξ)) • gen _ N 1 m =
    gen _ N 1 (ι k ξ • m)
  rw [← add_smul, gen_smul, mul_one, ← gen_balanced]
  congr 1
  show P + _ = lift k (twistedVectorFieldDiffOp α e) (ι k ξ)
  rw [lift_ι_apply]
  exact congrArg (· + Algebra.diffOpOfFun k A (e.divergence (α ξ)))
    (Subtype.ext hP : P = vectorFieldDiffOp α ξ)

/-- With divergence-free vector fields (`Lie_{α ξ} ω = 0`, e.g. `α = ∂` on `𝔸¹` with `ω = dx`),
`Loc_{𝔥,Y,K_Y} = Loc_{𝔥,Y}`.
Catalogue: rt-con-canonical-bundle-twisted-localization-functor-loc-h-y-k-y. -/
theorem twistedLocalizationFunctor_zero (h0 : ∀ ξ, e.divergence (α ξ) = 0) :
    twistedLocalizationFunctor α e = localizationFunctor α := by
  have h : twistedVectorFieldDiffOp α e = vectorFieldDiffOp α :=
    LieHom.ext fun x => by
      show vectorFieldDiffOp α x + Algebra.diffOpOfFun k A (e.divergence (α x)) = _
      rw [h0, map_zero, add_zero]
  unfold twistedLocalizationFunctor localizationFunctor
  rw [h]

end Localization

section Coordinates

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}
  (e : Algebra.EtaleCoordinates k A n)

/-- `∂ᵢ xⱼ = δᵢⱼ`. -/
theorem partialDeriv_coord (i j : Fin n) :
    e.partialDeriv i (e.coord j) = if j = i then 1 else 0 := by
  change e.basis.coord i (KaehlerDifferential.D k A (e.coord j)) = _
  rw [← e.basis_eq, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- A vector field is determined by its values on the coordinates. -/
theorem derivation_ext {D E : Derivation k A A} (h : ∀ i, D (e.coord i) = E (e.coord i)) :
    D = E := by
  have h' : D.liftKaehlerDifferential = E.liftKaehlerDifferential := e.basis.ext fun i => by
    rw [e.basis_eq, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, h]
  ext y
  rw [← Derivation.liftKaehlerDifferential_comp_D D y,
    ← Derivation.liftKaehlerDifferential_comp_D E y, h']

/-- A vector field in coordinates, `D = Σⱼ D(xⱼ) ∂ⱼ`. -/
theorem apply_eq_sum (D : Derivation k A A) (y : A) :
    D y = ∑ j, D (e.coord j) * e.partialDeriv j y := by
  rw [← Derivation.liftKaehlerDifferential_comp_D D y,
    ← e.basis.sum_repr (KaehlerDifferential.D k A y)]
  simp only [map_sum, map_smul, e.basis_eq, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Coordinate vector fields commute, `∂ᵢ ∂ⱼ = ∂ⱼ ∂ᵢ`. -/
theorem partialDeriv_comm (i j : Fin n) (y : A) :
    e.partialDeriv i (e.partialDeriv j y) = e.partialDeriv j (e.partialDeriv i y) := by
  have h : ⁅e.partialDeriv i, e.partialDeriv j⁆ = 0 := derivation_ext e fun l => by
    rw [Derivation.commutator_apply, partialDeriv_coord, partialDeriv_coord]
    split_ifs <;> simp only [Derivation.map_one_eq_zero, map_zero, sub_zero, Derivation.zero_apply]
  have := congrArg (fun D : Derivation k A A => D y) h
  simpa only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] using this

/-- The divergence is a `1`-cocycle: `div⁅D, E⁆ = D(div E) - E(div D)` (`Lie_{[D,E]} ω =
[Lie_D, Lie_E] ω`), exactly what makes `ξ ↦ α(ξ) + div(α ξ)` a Lie morphism.
Catalogue: rt-con-canonical-bundle-twisted-localization-functor-loc-h-y-k-y. -/
theorem divergence_lie (D E : Derivation k A A) :
    e.divergence ⁅D, E⁆ = D (e.divergence E) - E (e.divergence D) := by
  have hL : ∀ D E : Derivation k A A, ∑ i, e.partialDeriv i (D (E (e.coord i))) =
      ∑ i, ∑ j, (D (e.coord j) * e.partialDeriv i (e.partialDeriv j (E (e.coord i))) +
        e.partialDeriv j (E (e.coord i)) * e.partialDeriv i (D (e.coord j))) := fun D E =>
    Finset.sum_congr rfl fun i _ => by
      rw [apply_eq_sum e D (E (e.coord i)), map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hR : ∀ D E : Derivation k A A, D (∑ i, e.partialDeriv i (E (e.coord i))) =
      ∑ i, ∑ j, D (e.coord j) * e.partialDeriv i (e.partialDeriv j (E (e.coord i))) :=
    fun D E => by
      rw [apply_eq_sum e D, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [partialDeriv_comm e]
  have hS : ∀ D E : Derivation k A A, ∑ i, ∑ j,
      e.partialDeriv j (E (e.coord i)) * e.partialDeriv i (D (e.coord j)) =
      ∑ i, ∑ j, e.partialDeriv j (D (e.coord i)) * e.partialDeriv i (E (e.coord j)) :=
    fun D E => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  change ∑ i, e.partialDeriv i (⁅D, E⁆ (e.coord i)) =
    D (∑ i, e.partialDeriv i (E (e.coord i))) - E (∑ i, e.partialDeriv i (D (e.coord i)))
  simp only [Derivation.commutator_apply, map_sub, Finset.sum_sub_distrib]
  rw [hL D E, hL E D, hR D E, hR E D]
  simp only [Finset.sum_add_distrib]
  rw [hS D E]
  abel

end Coordinates

section Divergence

open Polynomial

/-- `𝔸¹_ℚ = Spec ℚ[X]` with the étale coordinate `x = X` (`dX` a basis of `Ω[ℚ[X]⁄ℚ]`), volume form
`ω = dx`; for `𝔥 = Vect(𝔸¹)` acting by `α = id`, `Lie_{f∂} dx = f' dx`, so `div(f∂) = f'` (for
`f∂ = ∂`, `x∂`, `x²∂` the values are `0`, `1`, `2x`).
See more: GLC II (Kac–Moody localization and the FLE), Remark 10.5.5.
Catalogue: rt-con-canonical-bundle-twisted-localization-functor-loc-h-y-k-y. -/
noncomputable def affineLineCoordinates : Algebra.EtaleCoordinates ℚ ℚ[X] 1 where
  coord _ := X
  basis := (Module.Basis.singleton (Fin 1) ℚ[X]).map (KaehlerDifferential.polynomialEquiv ℚ).symm
  basis_eq _ := by
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply, LinearEquiv.symm_apply_eq,
      KaehlerDifferential.polynomialEquiv_D, derivative_X]

/-- The coordinate vector field of `affineLineCoordinates` is `d/dX`. -/
theorem affineLineCoordinates_partialDeriv :
    affineLineCoordinates.partialDeriv 0 = derivative' :=
  derivation_ext affineLineCoordinates fun i => by
    rw [partialDeriv_coord, if_pos (Subsingleton.elim _ _)]
    change (1 : ℚ[X]) = derivative X
    rw [derivative_X]

/-- The divergence on `𝔸¹` for `ω = dx` is `div(f∂) = f'`, `f = D(x)` (`Lie_{f∂} dx = f' dx`).
Catalogue: rt-con-canonical-bundle-twisted-localization-functor-loc-h-y-k-y. -/
theorem affineLineCoordinates_divergence (D : Derivation ℚ ℚ[X] ℚ[X]) :
    affineLineCoordinates.divergence D = derivative (D X) := by
  change ∑ i : Fin 1, affineLineCoordinates.partialDeriv i (D X) = _
  rw [Fin.sum_univ_one, affineLineCoordinates_partialDeriv, derivative'_apply]

/-- The divergence of the Euler field `x∂` for `ω = dx` is `1` (non-degeneracy of the model). -/
theorem affineLineCoordinates_euler :
    affineLineCoordinates.divergence ((X : ℚ[X]) • (derivative' : Derivation ℚ ℚ[X] ℚ[X])) =
      1 := by
  rw [affineLineCoordinates_divergence, Derivation.smul_apply, derivative'_apply, derivative_X,
    smul_eq_mul, mul_one, derivative_X]

end Divergence

end LocalizationFunctor.Sanity
