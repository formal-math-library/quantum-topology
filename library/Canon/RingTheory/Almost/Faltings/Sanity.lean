import Canon.RingTheory.Almost.Faltings
import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Instances.Nat

universe u v

open CategoryTheory DirectSum ZeroAtInfty IsLocalRing
open scoped NNReal

namespace AlmostFaltingsSanity

variable {O : Type u} [CommRing O] [IsLocalRing O]

/-- The almost zero module `O ⧸ 𝔪` becomes isomorphic to the zero module.
Catalogue: nt-def-category-of-almost-o-k-modules-faltings-almost-mathematics. -/
theorem almostification_quotient_iso_zero :
    Nonempty ((almostification.{u, u} O).obj (ModuleCat.of O (O ⧸ maximalIdeal O)) ≅
      (almostification O).obj (ModuleCat.of O PUnit)) := by
  let W := Ideal.almostIsoModule.{u, u} (maximalIdeal O)
  refine ⟨Localization.isoOfHom W.Q W
    (ModuleCat.ofHom (0 : (O ⧸ maximalIdeal O) →ₗ[O] PUnit.{u + 1}))
    (And.intro (fun x _ ε hε => ?_) fun _ _ _ => ⟨0, Subsingleton.elim _ _⟩)⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right r _ hε

/-- Degenerate case: over a field (`𝔪 = 0`) every module is almost zero, so it becomes isomorphic
to the zero module.
Catalogue: nt-def-category-of-almost-o-k-modules-faltings-almost-mathematics. -/
theorem almostification_field_iso_zero (F : Type u) [Field F] (M : ModuleCat.{u} F) :
    Nonempty ((almostification F).obj M ≅ (almostification F).obj (ModuleCat.of F PUnit)) := by
  let W := Ideal.almostIsoModule.{u, u} (maximalIdeal F)
  refine ⟨Localization.isoOfHom W.Q W (ModuleCat.ofHom (0 : M →ₗ[F] PUnit.{u + 1}))
    (And.intro (fun x _ ε hε => ?_) fun _ _ _ => ⟨0, Subsingleton.elim _ _⟩)⟩
  rw [maximalIdeal_eq_bot, Ideal.mem_bot] at hε
  rw [hε, zero_smul]

/-- Test helper: `M ↦ M[1/a]` (Mathlib's `ModuleCat.localizedModuleFunctor`) inverts the maps
whose kernel and cokernel are killed by `𝔪`, for `a ∈ 𝔪`. -/
theorem almostIsoModule_isInvertedBy_localizedModuleFunctor {a : O} (ha : a ∈ maximalIdeal O) :
    (Ideal.almostIsoModule.{u, u} (maximalIdeal O)).IsInvertedBy
      (ModuleCat.localizedModuleFunctor.{u} (Submonoid.powers a)) := by
  intro M N f ⟨hker, hcok⟩
  have ha' : a ∈ Submonoid.powers a := Submonoid.mem_powers a
  have hmap : ∀ (m : M) (s : Submonoid.powers a),
      (ModuleCat.localizedModuleMap (Submonoid.powers a) f).hom
        (IsLocalizedModule.mk' (M.localizedModuleMkLinearMap (Submonoid.powers a)) m s) =
        IsLocalizedModule.mk' (N.localizedModuleMkLinearMap (Submonoid.powers a)) (f.hom m) s := by
    intro m s
    exact IsLocalizedModule.map_mk' (Submonoid.powers a) _ _ f.hom m s
  have hbij : Function.Bijective (ModuleCat.localizedModuleMap (Submonoid.powers a) f).hom := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (Submonoid.powers a)
        (M.localizedModuleMkLinearMap (Submonoid.powers a)) x
      dsimp only [Function.uncurry_apply_pair] at hx ⊢
      rw [hmap, IsLocalizedModule.mk'_eq_zero'] at hx
      obtain ⟨t, ht⟩ := hx
      have h0 : f.hom (t • m) = 0 := by
        rw [Submonoid.smul_def, map_smul, ← Submonoid.smul_def, ht]
      rw [IsLocalizedModule.mk'_eq_zero']
      exact ⟨⟨a, ha'⟩ * t, by rw [mul_smul]; exact hker _ h0 a ha⟩
    · obtain ⟨⟨n, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (Submonoid.powers a)
        (N.localizedModuleMkLinearMap (Submonoid.powers a)) y
      obtain ⟨x, hx⟩ := hcok n a ha
      refine ⟨IsLocalizedModule.mk' (M.localizedModuleMkLinearMap (Submonoid.powers a)) x
        (⟨a, ha'⟩ * s), ?_⟩
      dsimp only [Function.uncurry_apply_pair]
      rw [hmap, hx]
      exact IsLocalizedModule.mk'_cancel_left _ n ⟨a, ha'⟩ s
  rw [ConcreteCategory.isIso_iff_bijective]
  exact hbij

/-- Non-instance (non-collapse): over a local domain with `a ≠ 0` in `𝔪`, `O` and `0` do not
become isomorphic almost modules; `M ↦ M[1/a]` factors through the localization and separates them.
Catalogue: nt-def-category-of-almost-o-k-modules-faltings-almost-mathematics. -/
theorem not_nonempty_almostification_iso_zero [IsDomain O] {a : O} (ha : a ∈ maximalIdeal O)
    (ha0 : a ≠ 0) :
    ¬ Nonempty ((almostification.{u, u} O).obj (ModuleCat.of O O) ≅
      (almostification O).obj (ModuleCat.of O PUnit)) := by
  rintro ⟨e⟩
  let L := Localization.Construction.lift
    (ModuleCat.localizedModuleFunctor.{u} (Submonoid.powers a))
    (almostIsoModule_isInvertedBy_localizedModuleFunctor ha)
  let e' : (ModuleCat.of O O).localizedModule (Submonoid.powers a) ≅
      (ModuleCat.of O PUnit.{u + 1}).localizedModule (Submonoid.powers a) := L.mapIso e
  have hsub : ∀ M : ModuleCat.{u} O, Subsingleton M →
      Subsingleton (M.localizedModule (Submonoid.powers a)) := by
    intro M _
    refine ⟨fun x y => ?_⟩
    obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (Submonoid.powers a)
      (M.localizedModuleMkLinearMap (Submonoid.powers a)) x
    obtain ⟨⟨n, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (Submonoid.powers a)
      (M.localizedModuleMkLinearMap (Submonoid.powers a)) y
    dsimp only [Function.uncurry_apply_pair]
    rw [Subsingleton.elim m 0, Subsingleton.elim n 0, IsLocalizedModule.mk'_zero,
      IsLocalizedModule.mk'_zero]
  have hzero : ∀ (M : ModuleCat.{u} O) (m : M),
      M.localizedModuleMkLinearMap (Submonoid.powers a) m = 0 → ∃ n : ℕ, a ^ n • m = 0 := by
    intro M m hm
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers a) _).1 hm
    exact ⟨n, hn⟩
  have := hsub (ModuleCat.of O PUnit.{u + 1}) inferInstance
  obtain ⟨n, hn⟩ := hzero (ModuleCat.of O O) 1 <| (ModuleCat.mono_iff_injective e'.hom).1
    inferInstance (Subsingleton.elim _ _)
  rw [smul_eq_mul, mul_one] at hn
  exact pow_ne_zero n ha0 hn

/-- Example 2.4 (i): the maximal ideal is `a`-isomorphic to `O` for every `a ∈ 𝔪`, via the
inclusion and multiplication by `a`.
Catalogue: nt-def-almost-isomorphism-relation-m-n-and-m-n. -/
theorem maximalIdeal_isAlmostIso_self : Module.IsAlmostIso (O := O) (maximalIdeal O) O := by
  intro a ha
  refine ⟨(maximalIdeal O).subtype, LinearMap.toSpanSingleton O _ ⟨a, ha⟩, ?_, ?_⟩
  · ext; simp
  · ext x; simp [mul_comm]

/-- An almost zero module (`O ⧸ 𝔪`) is almost isomorphic to `0`.
Catalogue: nt-def-almost-isomorphism-relation-m-n-and-m-n. -/
theorem quotient_isAlmostIso_zero :
    Module.IsAlmostIso (O := O) (O ⧸ maximalIdeal O) PUnit.{u + 1} := by
  intro a ha
  refine ⟨0, 0, Subsingleton.elim _ _, LinearMap.ext fun x => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [LinearMap.zero_comp, LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.id_coe,
    id_eq]
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, eq_comm,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right r _ ha

omit [IsLocalRing O] in
/-- Non-instance: over a domain, `O` is not `a`-isomorphic to `0` for `a ≠ 0` (both composites
must be multiplication by `a`).
Catalogue: nt-def-almost-isomorphism-relation-m-n-and-m-n. -/
theorem not_isAlmostIsoBy_self_zero [IsDomain O] {a : O} (ha : a ≠ 0) :
    ¬ Module.IsAlmostIsoBy a O PUnit.{u + 1} := by
  rintro ⟨f, g, -, hgf⟩
  have h := LinearMap.congr_fun hgf 1
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul,
    mul_one] at h
  exact ha (by rw [← h, Subsingleton.elim (f 1) 0, map_zero])

/-- Non-instance: over a local domain that is not a field, `O` is not almost isomorphic to `0`.
Catalogue: nt-def-almost-isomorphism-relation-m-n-and-m-n. -/
theorem not_isAlmostIso_self_zero [IsDomain O] {a : O} (ha : a ∈ maximalIdeal O) (ha0 : a ≠ 0) :
    ¬ Module.IsAlmostIso (O := O) O PUnit.{u + 1} :=
  fun h => not_isAlmostIsoBy_self_zero ha0 (h a ha)

/-- Example 2.4 (i): the maximal ideal is almost finitely presented (`𝔪 ≈_a O`).
Catalogue: nt-def-almost-finitely-generated-module. -/
theorem maximalIdeal_isAlmostFinitePresentation :
    Module.IsAlmostFinitePresentation O (maximalIdeal O) :=
  fun a ha => ⟨ModuleCat.of O O, inferInstanceAs (Module.FinitePresentation O O),
    maximalIdeal_isAlmostIso_self a ha⟩

omit [IsLocalRing O] in
/-- The `a`-isomorphism `M ≈_a N` with `a ≠ 0` embeds the free module `ℕ →₀ O` into `N`.
Catalogue: nt-def-almost-finitely-generated-module. -/
theorem injective_of_isAlmostIsoBy_free [IsDomain O] {a : O} (ha0 : a ≠ 0) {N : Type u}
    [AddCommGroup N] [Module O N] (f : (ℕ →₀ O) →ₗ[O] N) (g : N →ₗ[O] ℕ →₀ O)
    (hgf : g ∘ₗ f = a • LinearMap.id) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun x hx => Finsupp.ext fun i => ?_
  have h := congrArg (fun y => y i) (LinearMap.congr_fun hgf x)
  simp only [LinearMap.comp_apply, hx, map_zero, Finsupp.coe_zero, Pi.zero_apply,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, Finsupp.smul_apply, smul_eq_mul] at h
  simpa [ha0] using h.symm

/-- Non-instance: over a noetherian local domain that is not a field, the free module of countable
rank is not almost finitely generated.
Catalogue: nt-def-almost-finitely-generated-module. -/
theorem not_isAlmostFG_free [IsDomain O] [IsNoetherianRing O] {a : O} (ha : a ∈ maximalIdeal O)
    (ha0 : a ≠ 0) : ¬ Module.IsAlmostFG O (ℕ →₀ O) := by
  intro h
  obtain ⟨N, hN, f, g, -, hgf⟩ := h a ha
  have := Module.Finite.of_injective f (injective_of_isAlmostIsoBy_free ha0 f g hgf)
  exact Module.not_finite_of_infinite_basis Finsupp.basisSingleOne this

/-- Non-instance: over a noetherian local domain that is not a field, the free module of countable
rank is not almost finitely presented.
Catalogue: nt-def-almost-finitely-generated-module. -/
theorem not_isAlmostFinitePresentation_free [IsDomain O] [IsNoetherianRing O] {a : O}
    (ha : a ∈ maximalIdeal O) (ha0 : a ≠ 0) :
    ¬ Module.IsAlmostFinitePresentation O (ℕ →₀ O) := by
  intro h
  obtain ⟨N, hN, f, g, -, hgf⟩ := h a ha
  have := Module.Finite.of_injective f (injective_of_isAlmostIsoBy_free ha0 f g hgf)
  exact Module.not_finite_of_infinite_basis Finsupp.basisSingleOne this

/-- Characterisation: over every local ring, `IsAlmostFG` (two-sided `M ≈_a N`) agrees with
Almost.Basic's `Module.AlmostFG 𝔪` (one map `P → M` with `a`-killed kernel and cokernel).
Catalogue: nt-def-almost-finitely-generated-module. -/
theorem isAlmostFG_iff_almostFG (M : Type u) [AddCommGroup M] [Module O M] :
    Module.IsAlmostFG O M ↔ Module.AlmostFG (maximalIdeal O) M := by
  refine ⟨fun h ε hε => ?_, fun h a ha => ?_⟩
  · obtain ⟨N, hN, f, g, hfg, hgf⟩ := h ε hε
    refine ⟨N, hN, g, fun x hx => ?_, fun y => ⟨f y, LinearMap.congr_fun hgf y⟩⟩
    simpa [hx] using (LinearMap.congr_fun hfg x).symm
  · obtain ⟨P, hP, h, -, hcok⟩ := h a ha
    have hmem : ∀ m : M, (a • LinearMap.id : M →ₗ[O] M) m ∈ LinearMap.range h :=
      fun m => hcok m
    refine ⟨ModuleCat.of O (LinearMap.range h),
      inferInstanceAs (Module.Finite O (LinearMap.range h)),
      LinearMap.codRestrict _ _ hmem, (LinearMap.range h).subtype, ?_, ?_⟩
    · ext x
      simp
    · ext m
      simp

/-- Characterisation: `IsAlmostFinitePresentation` implies Almost.Basic's
`Module.AlmostFinitelyPresented 𝔪` (the converse needs `𝔪² = 𝔪`).
Catalogue: nt-def-almost-finitely-generated-module. -/
theorem almostFinitelyPresented_of_isAlmostFinitePresentation (M : Type u) [AddCommGroup M]
    [Module O M] (h : Module.IsAlmostFinitePresentation O M) :
    Module.AlmostFinitelyPresented (maximalIdeal O) M := by
  intro ε hε
  obtain ⟨N, hN, f, g, hfg, hgf⟩ := h ε hε
  refine ⟨N, hN, g, fun x hx => ?_, fun y => ⟨f y, LinearMap.congr_fun hgf y⟩⟩
  simpa [hx] using (LinearMap.congr_fun hfg x).symm

/-- Degenerate case: over a field (`𝔪 = 0`) every module is almost finitely generated and almost
finitely presented (`M ≈_0 0`).
Catalogue: nt-def-almost-finitely-generated-module. -/
theorem isAlmostFG_and_isAlmostFinitePresentation_field (F : Type u) [Field F] (M : Type v)
    [AddCommGroup M] [Module F M] :
    Module.IsAlmostFG F M ∧ Module.IsAlmostFinitePresentation F M := by
  have key : ∀ a ∈ maximalIdeal F, Module.IsAlmostIsoBy a M (ModuleCat.of F PUnit.{u + 1}) := by
    intro a ha
    rw [maximalIdeal_eq_bot, Ideal.mem_bot] at ha
    subst ha
    exact ⟨0, 0, by rw [zero_smul]; exact Subsingleton.elim _ _, by rw [zero_smul]; rfl⟩
  exact ⟨fun a ha => ⟨_, inferInstance, key a ha⟩, fun a ha => ⟨_, inferInstance, key a ha⟩⟩

/-- Test helper: an eventually zero real sequence as an element of `C₀(ℕ, ℝ)`. -/
noncomputable def finSeq (f : ℕ → ℝ) (n : ℕ) (hf : ∀ i ≥ n, f i = 0) : C₀(ℕ, ℝ) where
  toFun := f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact tendsto_atTop_of_eventually_const hf

/-- Test helper: `(1, 0, 0, …)`. -/
noncomputable def e₁ : DecreasingNullSeq :=
  ⟨finSeq (fun i => if i = 0 then 1 else 0) 1 (fun i hi => if_neg (by omega)), by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩ <;> simp only [finSeq, ZeroAtInftyContinuousMap.coe_mk]
      <;> split_ifs <;> first | (exfalso; omega) | norm_num⟩

/-- Test helper: `(½, ½, 0, …)`. -/
noncomputable def halves : DecreasingNullSeq :=
  ⟨finSeq (fun i => if i < 2 then 1 / 2 else 0) 2 (fun i hi => if_neg (by omega)), by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩ <;> simp only [finSeq, ZeroAtInftyContinuousMap.coe_mk]
      <;> split_ifs <;> first | (exfalso; omega) | norm_num⟩

/-- `(1, 0, 0, …)` majorizes `(½, ½, 0, …)` (partial sums `1, 1, 1, …` against
`½, 1, 1, …`) although it is not pointwise larger, and not conversely.
Catalogue: nt-def-majorization-order. -/
theorem e₁_majorizes_halves : e₁.Majorizes halves ∧ ¬ halves.Majorizes e₁ := by
  have key : ∀ i, ∑ j ∈ Finset.range (i + 1), halves.1 j ≤ ∑ j ∈ Finset.range (i + 1), e₁.1 j := by
    intro i
    rcases i with _ | _ | i
    · simp [e₁, halves, finSeq]; norm_num
    · simp [e₁, halves, finSeq, Finset.sum_range_succ]; norm_num
    · rw [Finset.sum_range_succ' _ (i + 2), Finset.sum_range_succ' _ (i + 1),
        Finset.sum_range_succ' _ (i + 2), Finset.sum_range_succ' _ (i + 1)]
      simp [e₁, halves, finSeq]
      norm_num
  refine ⟨key, fun h => ?_⟩
  have := h 0
  simp [e₁, halves, finSeq] at this
  norm_num at this

/-- Non-instance: `(0, 1, 0, …)` is a null sequence that is not decreasing, so it does not lie in
`ℓ^∞_≥(ℕ)_0`.
Catalogue: nt-def-majorization-order. -/
theorem not_mem_of_increase :
    ¬ ∃ γ : DecreasingNullSeq, ⇑γ.1 = fun i : ℕ => if i = 1 then (1 : ℝ) else 0 := by
  rintro ⟨γ, hγ⟩
  have h := γ.2.1 (Nat.zero_le 1)
  rw [hγ] at h
  norm_num at h

/-- Characterisation (the majorization order is antisymmetric): sequences majorizing each other
are equal.
Catalogue: nt-def-majorization-order. -/
theorem majorizes_antisymm {γ γ' : DecreasingNullSeq} (h : γ.Majorizes γ') (h' : γ'.Majorizes γ) :
    γ = γ' := by
  have hs : ∀ i, ∑ j ∈ Finset.range (i + 1), γ.1 j = ∑ j ∈ Finset.range (i + 1), γ'.1 j :=
    fun i => le_antisymm (h' i) (h i)
  refine Subtype.ext (ZeroAtInftyContinuousMap.ext fun i => ?_)
  rcases i with _ | i
  · simpa using hs 0
  · have h1 := hs (i + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (i + 1), hs i] at h1
    exact add_left_cancel h1

/-- Degenerate case: every `γ` majorizes `0`, and `0` majorizes `γ` only when `γ = 0`.
Catalogue: nt-def-majorization-order. -/
theorem majorizes_zero (γ : DecreasingNullSeq) :
    γ.Majorizes 0 ∧ ((0 : DecreasingNullSeq).Majorizes γ ↔ γ = 0) := by
  have h0 : γ.Majorizes 0 := fun i =>
    le_trans (le_of_eq (Finset.sum_eq_zero fun j _ => rfl)) (Finset.sum_nonneg fun j _ => γ.2.2 j)
  refine ⟨h0, fun h => majorizes_antisymm h0 h, ?_⟩
  rintro rfl
  exact h0

omit [IsLocalRing O] in
/-- Membership in `I_r` forces `|x| < |π|^r` when `|·| ≤ 1` on `O` and `|π| ≠ 0`.
Catalogue: nt-def-elementary-divisors. -/
theorem lt_of_mem_ltRpowIdeal (v : Valuation O ℝ≥0) (hv : ∀ x, v x ≤ 1) (π : O) (hπ : v π ≠ 0)
    (r : ℝ) {x : O} (hx : x ∈ v.ltRpowIdeal π r) : v x < v π ^ r := by
  have hpos : 0 < v π ^ r := NNReal.rpow_pos (pos_iff_ne_zero.2 hπ)
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => simpa using hpos
  | add y z _ _ hy hz => exact v.map_add_lt hy hz
  | smul b y _ hy =>
    rw [smul_eq_mul, map_mul]
    exact mul_lt_of_le_one_of_lt (hv b) hy

omit [IsLocalRing O] in
/-- `π ∉ I_1` while `π² ∈ I_1` (for `0 < |π| < 1`): `I_r` is cut out by a strict inequality.
Catalogue: nt-def-elementary-divisors. -/
theorem pi_not_mem_ltRpowIdeal_one (v : Valuation O ℝ≥0) (hv : ∀ x, v x ≤ 1) (π : O)
    (hπ : v π ≠ 0) (hπ1 : v π < 1) :
    π ∉ v.ltRpowIdeal π 1 ∧ π ^ 2 ∈ v.ltRpowIdeal π 1 := by
  refine ⟨fun h => ?_, Ideal.subset_span ?_⟩
  · simpa using lt_of_mem_ltRpowIdeal v hv π hπ 1 h
  · show v (π ^ 2) < v π ^ (1 : ℝ)
    rw [NNReal.rpow_one, map_pow, sq]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 hπ) hπ1

omit [IsLocalRing O] in
/-- If `a` lies in every `I_{γᵢ}`, it kills `⨁ᵢ O/I_{γᵢ}`.
Catalogue: nt-def-elementary-divisors. -/
theorem smul_directSum_eq_zero (I : ℕ → Ideal O) {a : O} (ha : ∀ i, a ∈ I i)
    (y : ⨁ i, O ⧸ I i) : a • y = 0 := by
  induction y using DirectSum.induction_on with
  | zero => exact smul_zero a
  | of i x =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← DirectSum.of_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right r _ (ha i)), map_zero]
  | add y z hy hz => rw [smul_add, hy, hz, add_zero]

/-- Whenever some `γ` realises
`M ≈ ⨁ᵢ O/I_{γᵢ}`, so does `γ_M`. -/
theorem isAlmostIso_elementaryDivisors (v : Valuation O ℝ≥0) (π : O) (M : Type v)
    [AddCommGroup M] [Module O M]
    (h : ∃ γ : DecreasingNullSeq,
      Module.IsAlmostIso (O := O) M (⨁ i, O ⧸ v.ltRpowIdeal π (γ.1 i))) :
    Module.IsAlmostIso (O := O) M
      (⨁ i, O ⧸ v.ltRpowIdeal π ((Module.elementaryDivisors v π M).1 i)) := by
  rw [Module.elementaryDivisors, dif_pos h]
  exact h.choose_spec

/-- Degenerate case: with dense absolute values (`|a| ≥ |π|^r` for some `a ∈ 𝔪`, each `r > 0`) and
`𝔪 = {|·| < 1}`, the zero module has elementary divisors `0`.
Catalogue: nt-def-elementary-divisors. -/
theorem elementaryDivisors_zero (v : Valuation O ℝ≥0) (hv : ∀ x, v x ≤ 1) (π : O) (hπ : v π ≠ 0)
    (hm : ∀ x, x ∈ maximalIdeal O ↔ v x < 1)
    (hdense : ∀ r : ℝ, 0 < r → ∃ a ∈ maximalIdeal O, v π ^ r ≤ v a) :
    Module.elementaryDivisors v π PUnit.{v + 1} = 0 := by
  have hex : ∃ γ : DecreasingNullSeq,
      Module.IsAlmostIso (O := O) PUnit.{v + 1} (⨁ i, O ⧸ v.ltRpowIdeal π (γ.1 i)) := by
    refine ⟨0, fun a ha => ⟨0, 0, ?_, Subsingleton.elim _ _⟩⟩
    refine LinearMap.ext fun y => (smul_directSum_eq_zero _ (fun i => ?_) y).symm
    refine Ideal.subset_span (?_ : v a < v π ^ ((0 : DecreasingNullSeq).1 i))
    simpa [show (0 : DecreasingNullSeq).1 i = 0 from rfl] using (hm a).1 ha
  have hspec := isAlmostIso_elementaryDivisors v π PUnit.{v + 1} hex
  set γ := Module.elementaryDivisors v π PUnit.{v + 1}
  refine Subtype.ext (ZeroAtInftyContinuousMap.ext fun i => ?_)
  show γ.1 i = 0
  by_contra hne
  have hr : 0 < γ.1 i := lt_of_le_of_ne (γ.2.2 i) (Ne.symm hne)
  obtain ⟨a, ha, hle⟩ := hdense _ hr
  obtain ⟨f, g, hfg, -⟩ := hspec a ha
  have h1 := LinearMap.congr_fun hfg (DirectSum.of _ i (Ideal.Quotient.mk _ 1))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq] at h1
  rw [Subsingleton.elim (g _) 0, map_zero, ← DirectSum.of_smul, eq_comm,
    ← map_zero (DirectSum.of (fun i => O ⧸ v.ltRpowIdeal π (γ.1 i)) i)] at h1
  replace h1 := DirectSum.of_injective i h1
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one,
    Ideal.Quotient.eq_zero_iff_mem] at h1
  exact absurd (lt_of_mem_ltRpowIdeal v hv π hπ _ h1) (not_lt.2 hle)

/-- In the source's setting (`|·| ≤ 1` on `O`, `𝔪 = {|·| < 1}`, dense absolute values,
`0 < |π| < 1`, and `O` the valuation ring of `|·|`: `|x| ≤ |y| ≠ 0` implies `y ∣ x`), the first
elementary divisor of `O ⧸ π` is `1`: `O/π ≈ O/I_1 ⊕ ⨁ O/I_0` is realised, and `≈_a` moves
annihilators by at most `a`.
Catalogue: nt-def-elementary-divisors. -/
theorem elementaryDivisors_quotient_span_zero (v : Valuation O ℝ≥0) (hv : ∀ x, v x ≤ 1) (π : O)
    (hπ : v π ≠ 0) (hπ1 : v π < 1) (hm : ∀ x, x ∈ maximalIdeal O ↔ v x < 1)
    (hdense : ∀ r : ℝ, 0 < r → ∃ a ∈ maximalIdeal O, v π ^ r ≤ v a)
    (hdvd : ∀ x y : O, v x ≤ v y → v y ≠ 0 → y ∣ x) :
    Module.elementaryDivisors v π (O ⧸ Ideal.span {π}) 0 = 1 := by
  have hπpos : 0 < v π := pos_iff_ne_zero.2 hπ
  have he : ∀ i, e₁.1 i = if i = 0 then 1 else 0 := fun i => rfl
  have hkill : ∀ y : O ⧸ Ideal.span {π}, π • y = 0 := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self π)
  have hex : ∃ γ : DecreasingNullSeq, Module.IsAlmostIso (O := O) (O ⧸ Ideal.span {π})
      (⨁ i, O ⧸ v.ltRpowIdeal π (γ.1 i)) := by
    refine ⟨e₁, fun a ha => ?_⟩
    have hva : v a < 1 := (hm a).1 ha
    have hB : v.ltRpowIdeal π (e₁.1 0) ≤ Ideal.span {π} := by
      refine Ideal.span_le.2 fun x hx => Ideal.mem_span_singleton.2 (hdvd x π ?_ hπ)
      have hx' : v x < v π ^ e₁.1 0 := hx
      rw [he, if_pos rfl, NNReal.rpow_one] at hx'
      exact hx'.le
    have hC : Ideal.span {π} ≤
        Submodule.comap (a • LinearMap.id : O →ₗ[O] O) (v.ltRpowIdeal π (e₁.1 0)) := by
      refine Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_)
      refine Ideal.subset_span (?_ : v (a • π) < v π ^ e₁.1 0)
      rw [he, if_pos rfl, NNReal.rpow_one, smul_eq_mul, map_mul]
      exact mul_lt_of_lt_one_left hπpos hva
    let f := DirectSum.lof O ℕ (fun i => O ⧸ v.ltRpowIdeal π (e₁.1 i)) 0 ∘ₗ
      Submodule.mapQ _ _ (a • LinearMap.id) hC
    let g := Submodule.factor hB ∘ₗ
      DirectSum.component O ℕ (fun i => O ⧸ v.ltRpowIdeal π (e₁.1 i)) 0
    refine ⟨f, g, DirectSum.linearMap_ext O fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi
        refine Submodule.linearMap_qext _ (LinearMap.ext fun r => ?_)
        simp only [f, g, LinearMap.comp_apply, DirectSum.component.lof_self, LinearMap.smul_apply,
          LinearMap.id_apply]
        rw [← LinearMap.map_smul]
        rfl
      · refine Submodule.linearMap_qext _ (LinearMap.ext fun r => ?_)
        have hc : DirectSum.component O ℕ (fun i => O ⧸ v.ltRpowIdeal π (e₁.1 i)) 0
            (DirectSum.lof O ℕ _ i (Submodule.mkQ _ r)) = 0 := by
          rw [DirectSum.component.of, dif_neg hi]
        have hr : a • r ∈ v.ltRpowIdeal π (e₁.1 i) := by
          refine Ideal.subset_span (?_ : v (a • r) < v π ^ e₁.1 i)
          rw [he, if_neg hi, NNReal.rpow_zero, smul_eq_mul, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' (hv r)) hva
        have hg : g (DirectSum.lof O ℕ _ i (Submodule.mkQ _ r)) = 0 := by
          simp only [g, LinearMap.comp_apply]
          rw [hc, map_zero]
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
        rw [hg, map_zero, ← LinearMap.map_smul, ← LinearMap.map_smul,
          Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hr, map_zero]
    · refine Submodule.linearMap_qext _ (LinearMap.ext fun r => ?_)
      simp only [f, g, LinearMap.comp_apply, DirectSum.component.lof_self, LinearMap.smul_apply,
        LinearMap.id_apply]
      rfl
  have hspec : Module.IsAlmostIso (O := O) (O ⧸ Ideal.span {π}) (⨁ i, O ⧸ v.ltRpowIdeal π
      ((Module.elementaryDivisors v π (O ⧸ Ideal.span {π})).1 i)) := by
    rw [Module.elementaryDivisors, dif_pos hex]
    exact hex.choose_spec
  set γ := Module.elementaryDivisors v π (O ⧸ Ideal.span {π})
  show γ.1 0 = 1
  refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
  ·
    obtain ⟨a, ha, hle⟩ := hdense (γ.1 0 - 1) (sub_pos.2 hlt)
    obtain ⟨f, g, hfg, -⟩ := hspec a ha
    have h1 : f (g (π • DirectSum.of (fun i => O ⧸ v.ltRpowIdeal π (γ.1 i)) 0
        (Ideal.Quotient.mk _ 1))) = (a • LinearMap.id : _ →ₗ[O] _)
          (π • DirectSum.of (fun i => O ⧸ v.ltRpowIdeal π (γ.1 i)) 0 (Ideal.Quotient.mk _ 1)) :=
      LinearMap.congr_fun hfg _
    rw [map_smul g, hkill, map_zero, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
      ← DirectSum.of_smul, ← map_zero (DirectSum.of (fun i => O ⧸ v.ltRpowIdeal π (γ.1 i)) 0)]
      at h1
    replace h1 := (DirectSum.of_injective 0 h1).symm
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one,
      Ideal.Quotient.eq_zero_iff_mem] at h1
    have h2 := lt_of_mem_ltRpowIdeal v hv π hπ _ h1
    rw [map_mul, show γ.1 0 = 1 + (γ.1 0 - 1) by ring, NNReal.rpow_add hπ, NNReal.rpow_one,
      mul_comm (v a)] at h2
    exact absurd h2 (not_lt.2 (by gcongr))
  ·
    set s := 1 - γ.1 0 with hs
    have hs0 : 0 < s := sub_pos.2 hlt
    have hs1 : s ≤ 1 := by linarith [γ.2.2 0]
    obtain ⟨a, ha, hle⟩ := hdense (s / 4) (by positivity)
    have hva : v a < 1 := (hm a).1 ha
    have hsq : v π ^ (s / 2) ≤ v (a ^ 2) := by
      rw [map_pow, show s / 2 = s / 4 * (2 : ℕ) by ring, NNReal.rpow_mul_natCast]
      exact pow_le_pow_left₀ (by positivity) hle 2
    have hpow_pos : ∀ r : ℝ, 0 < v π ^ r := fun r => NNReal.rpow_pos hπpos
    obtain ⟨b, hb⟩ := hdvd π (a ^ 2) (by
        calc v π = v π ^ (1 : ℝ) := (NNReal.rpow_one _).symm
          _ ≤ v π ^ (s / 2) :=
            NNReal.rpow_le_rpow_of_exponent_ge hπpos (hv π) (by linarith)
          _ ≤ _ := hsq)
      (ne_of_gt (lt_of_lt_of_le (hpow_pos _) hsq))
    have hvb : v b < v π ^ γ.1 0 := by
      refine not_le.1 fun hge => ?_
      have : v π ^ (s / 2 + γ.1 0) ≤ v π := by
        calc v π ^ (s / 2 + γ.1 0) = v π ^ (s / 2) * v π ^ γ.1 0 := NNReal.rpow_add hπ _ _
          _ ≤ v (a ^ 2) * v b := mul_le_mul' hsq hge
          _ = v π := by rw [← map_mul, ← hb]
      refine absurd this (not_le.2 ?_)
      calc v π = v π ^ (1 : ℝ) := (NNReal.rpow_one _).symm
        _ < v π ^ (s / 2 + γ.1 0) :=
          NNReal.rpow_lt_rpow_of_exponent_gt hπpos hπ1 (by linarith)
    have hbI : ∀ i, b ∈ v.ltRpowIdeal π (γ.1 i) := fun i =>
      Ideal.subset_span (lt_of_lt_of_le hvb
        (NNReal.rpow_le_rpow_of_exponent_ge hπpos (hv π) (γ.2.1 (Nat.zero_le i))))
    obtain ⟨f, g, -, hgf⟩ := hspec a ha
    have h1 : g (f (b • Ideal.Quotient.mk (Ideal.span {π}) 1)) =
        (a • LinearMap.id : _ →ₗ[O] _) (b • Ideal.Quotient.mk (Ideal.span {π}) 1) :=
      LinearMap.congr_fun hgf _
    rw [map_smul f, smul_directSum_eq_zero _ hbI, map_zero, LinearMap.smul_apply,
      LinearMap.id_apply, smul_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      mul_one, eq_comm, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    have hvb0 : v b ≠ 0 := by
      intro h0
      rw [hb, map_mul, h0, mul_zero] at hπpos
      exact lt_irrefl _ hπpos
    have hva0 : 0 < v a := lt_of_lt_of_le (hpow_pos _) hle
    have hw : 0 < v (a * b) := by
      rw [map_mul]; exact mul_pos hva0 (pos_iff_ne_zero.2 hvb0)
    have : v (a * b) = v a * (v (a * b) * v c) := by
      calc v (a * b) = v (π * c) := by rw [hc]
        _ = v (a * ((a * b) * c)) := by rw [hb]; congr 1; ring
        _ = v a * (v (a * b) * v c) := by rw [map_mul, map_mul]
    have hle' : v (a * b) ≤ v a * v (a * b) := by
      calc v (a * b) = v a * (v (a * b) * v c) := this
        _ ≤ v a * (v (a * b) * 1) := by gcongr; exact hv c
        _ = v a * v (a * b) := by rw [mul_one]
    exact absurd hle' (not_le.2 (mul_lt_of_lt_one_left hw hva))

end AlmostFaltingsSanity
