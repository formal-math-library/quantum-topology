import Canon.RingTheory.Ideal.CoherentFitting
import Canon.RingTheory.Ideal.CoherentFitting.Widening.CheckFittingPresentation
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Bezout

universe u v

open Matrix

section SystemOfParameters

/-- The range of a one-term sequence (auxiliary). -/
private theorem range_vecCons_single {α : Type*} (a : α) : Set.range ![a] = {a} := by
  rw [Set.range_unique]; rfl

/-- Dimension zero: in a field (here `ℚ`) the empty sequence is a system of parameters.
Catalogue: nt-def-system-of-parameters. -/
theorem isSystemOfParameters_rat_empty : IsLocalRing.IsSystemOfParameters (![] : Fin 0 → ℚ) := by
  refine ⟨by rw [ringKrullDim_eq_zero_of_field, Nat.cast_zero], ?_⟩
  rw [Set.range_eq_empty, Ideal.span_empty, Ideal.radical_bot_of_isReduced,
    IsLocalRing.maximalIdeal_eq_bot]

/-- In a field, the one-term sequence `(0)` is not a system of parameters: it generates an
`𝔪`-primary ideal, but its length is not `dim ℚ = 0`.
Catalogue: nt-def-system-of-parameters. -/
theorem not_isSystemOfParameters_rat_zero :
    ¬ IsLocalRing.IsSystemOfParameters (![0] : Fin 1 → ℚ) := by
  rintro ⟨h, -⟩
  rw [ringKrullDim_eq_zero_of_field, Nat.cast_one] at h
  exact zero_ne_one h

variable (p : ℕ) [Fact p.Prime]

/-- In the discrete valuation ring `ℤ_p` (dimension `1`), `(p)` is a system of parameters.
Catalogue: nt-def-system-of-parameters. -/
theorem isSystemOfParameters_padicInt : IsLocalRing.IsSystemOfParameters ![(p : ℤ_[p])] := by
  refine ⟨by rw [IsDiscreteValuationRing.ringKrullDim_eq_one ℤ_[p], Nat.cast_one], ?_⟩
  rw [range_vecCons_single, ← PadicInt.maximalIdeal_eq_span_p]
  exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).isPrime.radical

/-- In `ℤ_p`, `(0)` is not a system of parameters. The ideal `(0)` is prime, hence primary, and
it has `dim ℤ_p = 1` generator. It is not `𝔪`-primary.
Catalogue: nt-def-system-of-parameters. -/
theorem not_isSystemOfParameters_padicInt_zero :
    ¬ IsLocalRing.IsSystemOfParameters ![(0 : ℤ_[p])] := by
  rintro ⟨-, h⟩
  rw [range_vecCons_single, Ideal.span_singleton_eq_bot.2 rfl, Ideal.radical_bot_of_isReduced,
    PadicInt.maximalIdeal_eq_span_p] at h
  have hp : (p : ℤ_[p]) ∈ (⊥ : Ideal ℤ_[p]) := h ▸ Ideal.mem_span_singleton_self _
  exact PadicInt.prime_p.ne_zero (Ideal.mem_bot.1 hp)

end SystemOfParameters

section ArtinRees

/-- Agreement with Mathlib's Artin–Rees lemma: over a Noetherian ring, every non-zero-divisor
`f` has the Artin–Rees property.
Catalogue: nt-def-artin-rees-property. -/
theorem isArtinRees_of_isNoetherianRing {R : Type u} [CommRing R] [IsNoetherianRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) : IsArtinRees f := by
  refine ⟨hf, fun N _ _ _ M _ n => ?_⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (Ideal.span {f}) M
  refine ⟨n + k, ?_⟩
  rw [hk (n + k) (Nat.le_add_left k n), Nat.add_sub_cancel]
  exact Submodule.smul_mono le_rfl inf_le_right

/-- The pair `(ℤ, 0)` does not have the Artin–Rees property: `f` must be a non-zero-divisor.
Catalogue: nt-def-artin-rees-property. -/
theorem not_isArtinRees_int_zero : ¬ IsArtinRees (0 : ℤ) :=
  fun h => zero_notMem_nonZeroDivisors h.1

end ArtinRees

section Fitting

/-- If every `vᵢ` lies in `ker π`, then `det(v) • π x = 0` (auxiliary; adjugate argument). -/
private theorem det_smul_map_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (π : (Fin n → R) →ₗ[R] M) (v : Fin n → Fin n → R) (hv : ∀ i, π (v i) = 0)
    (x : Fin n → R) : (Matrix.of v).det • π x = 0 := by
  have key : (Matrix.of v).det • x = (x ᵥ* (Matrix.of v).adjugate) ᵥ* Matrix.of v := by
    rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
  rw [← map_smul, key, vecMul_eq_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_smul]
    change _ • π (v i) = 0
    rw [hv i, smul_zero]

/-- The identity `#M = #(O/Fitt(M))` for `M = ℤ/4` over `ℤ`: `Fitt_ℤ(ℤ/4) = (4)`.
Catalogue: nt-def-fitting-ideal. -/
theorem fittingIdeal_int_zmod_four : Module.fittingIdeal ℤ (ZMod 4) = Ideal.span {4} := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun π => iSup_le fun hπ => Ideal.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, hx⟩ := hπ 1
    have h := det_smul_map_eq_zero π v hv x
    rw [hx, zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact Ideal.mem_span_singleton.2 (by exact_mod_cast h)
  · let π : (Fin 1 → ℤ) →ₗ[ℤ] ZMod 4 :=
      (Int.castAddHom (ZMod 4)).toIntLinearMap ∘ₗ LinearMap.proj 0
    have hπ : Function.Surjective π := fun y => ⟨fun _ => (y.val : ℤ), by
      change (((y.val : ℕ) : ℤ) : ZMod 4) = y
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
    have hle : Module.fittingIdealOf π ≤ Module.fittingIdeal ℤ (ZMod 4) :=
      le_iSup_of_le 1 (le_iSup_of_le π (le_iSup_of_le hπ le_rfl))
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine hle (Ideal.subset_span ⟨fun _ _ => 4, fun _ => ?_, ?_⟩)
    · change ((4 : ℤ) : ZMod 4) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd 4 4).2 (by norm_num)
    · rw [det_unique]; rfl

/-- Degenerate case: the zero module has Fitting ideal `R`. Its presentation is `R⁰ → 0`, and
the empty determinant is `1`.
Catalogue: nt-def-fitting-ideal. -/
theorem fittingIdeal_punit (R : Type u) [CommRing R] : Module.fittingIdeal R PUnit.{v + 1} = ⊤ := by
  have hπ : Function.Surjective (0 : (Fin 0 → R) →ₗ[R] PUnit.{v + 1}) := fun _ => ⟨0, rfl⟩
  have hle : Module.fittingIdealOf (0 : (Fin 0 → R) →ₗ[R] PUnit.{v + 1}) ≤
      Module.fittingIdeal R PUnit.{v + 1} :=
    le_iSup_of_le 0 (le_iSup_of_le (0 : (Fin 0 → R) →ₗ[R] PUnit.{v + 1})
      (le_iSup_of_le hπ le_rfl))
  exact (Ideal.eq_top_iff_one _).2
    (hle (Ideal.subset_span ⟨fun i => i.elim0, fun i => i.elim0, det_isEmpty⟩))

/-- A free module of positive rank has Fitting ideal `0`: `Fitt_ℤ(ℤ) = 0` (the source's
`r > 0` case).
Catalogue: nt-def-fitting-ideal. -/
theorem fittingIdeal_int_self : Module.fittingIdeal ℤ ℤ = ⊥ := by
  refine eq_bot_iff.2 (iSup_le fun n => iSup_le fun π => iSup_le fun hπ => Ideal.span_le.2 ?_)
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_bot]
  refine Matrix.exists_mulVec_eq_zero_iff.1
    ⟨fun j => π fun k => if j = k then 1 else 0, fun h0 => ?_, ?_⟩
  · have hw : ∀ j, π (fun k => if j = k then (1 : ℤ) else 0) = 0 := fun j => congrFun h0 j
    obtain ⟨x, hx⟩ := hπ 1
    have h1 := LinearMap.pi_apply_eq_sum_univ π x
    rw [hx, Finset.sum_eq_zero fun j _ => by rw [hw j, smul_zero]] at h1
    exact one_ne_zero h1
  · funext i
    have h := LinearMap.pi_apply_eq_sum_univ π (v i)
    rw [hv i] at h
    simpa only [Matrix.mulVec, dotProduct, of_apply, smul_eq_mul, Pi.zero_apply] using h.symm

/-- For a presentation `π : ℤⁿ ↠ (ℤ/2)²` and vectors `vᵢ ∈ ker π`, `4 ∣ det(v)` (auxiliary). If
`det(v) ≠ 0`, the rows span a sublattice `H ≤ ker π` with `|det(v)| = [ℤⁿ : H]`, and
`[ℤⁿ : ker π] = 4` divides `[ℤⁿ : H]`. -/
private theorem four_dvd_det_of_zmod_two_sq {n : ℕ} (π : (Fin n → ℤ) →ₗ[ℤ] ZMod 2 × ZMod 2)
    (hπ : Function.Surjective π) (v : Fin n → Fin n → ℤ) (hv : ∀ i, π (v i) = 0) :
    (4 : ℤ) ∣ (Matrix.of v).det := by
  by_cases h0 : (Matrix.of v).det = 0
  · rw [h0]; exact dvd_zero 4
  let f := Matrix.toLin' (Matrix.of v)ᵀ
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    exact h0 (by rw [← det_transpose]; exact exists_mulVec_eq_zero_iff.1 ⟨x, hne, hx⟩)
  have hH : (LinearMap.range f).toAddSubgroup ≤ (π.toAddMonoidHom).ker := by
    rintro _ ⟨x, rfl⟩
    change π (f x) = 0
    have hfx : f x = ∑ i, x i • v i := by
      funext j
      simp only [f, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, transpose_apply, of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hfx, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hv i, smul_zero]
  have hdet := Submodule.natAbs_det_equiv (LinearMap.range f) (LinearEquiv.ofInjective f hf)
  have hcomp : (LinearMap.range f).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap ((LinearEquiv.ofInjective f hf : _ ≃ₗ[ℤ] _) :
        (Fin n → ℤ) →+ LinearMap.range f) = f := LinearMap.ext fun _ => rfl
  rw [hcomp, LinearMap.det_toLin', det_transpose] at hdet
  have hidx := AddSubgroup.relIndex_mul_index hH
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hπ] at hidx
  have h4 : Nat.card (⊤ : AddSubgroup (ZMod 2 × ZMod 2)) = 4 := by
    rw [AddSubgroup.card_top, Nat.card_eq_fintype_card]; rfl
  rw [h4] at hidx
  have hc : (Matrix.of v).det.natAbs = (LinearMap.range f).toAddSubgroup.index := hdet
  rw [← Int.natAbs_dvd_natAbs, hc, ← hidx]
  exact Dvd.intro_left _ rfl

/-- The module `(ℤ/2)²` has Fitting ideal `(4)` over `ℤ`, strictly smaller than its annihilator
`(2)`: this separates `Fitt` from `Ann` on a non-cyclic module. It is the sum `Σ nᵢ`
(here `1 + 1`) for `M = ℤ/2 ⊕ ℤ/2`, with `#M = 4 = #(ℤ/(4))`.
Catalogue: nt-def-fitting-ideal. -/
theorem fittingIdeal_int_zmod_two_sq :
    Module.fittingIdeal ℤ (ZMod 2 × ZMod 2) = Ideal.span {4} := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun π => iSup_le fun hπ => Ideal.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    exact Ideal.mem_span_singleton.2 (four_dvd_det_of_zmod_two_sq π hπ v hv)
  · let c : (Fin 2 → ℤ) →ₗ[ℤ] Fin 2 → ZMod 2 :=
      LinearMap.pi fun i => (Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ LinearMap.proj i
    let π : (Fin 2 → ℤ) →ₗ[ℤ] ZMod 2 × ZMod 2 :=
      (LinearMap.proj 0 ∘ₗ c).prod (LinearMap.proj 1 ∘ₗ c)
    have hπ : Function.Surjective π := fun y => ⟨![(y.1.val : ℤ), (y.2.val : ℤ)], by
      change ((((y.1.val : ℕ) : ℤ) : ZMod 2), (((y.2.val : ℕ) : ℤ) : ZMod 2)) = y
      rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]⟩
    have hle : Module.fittingIdealOf π ≤ Module.fittingIdeal ℤ (ZMod 2 × ZMod 2) :=
      le_iSup_of_le 2 (le_iSup_of_le π (le_iSup_of_le hπ le_rfl))
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine hle (Ideal.subset_span ⟨![![2, 0], ![0, 2]], fun i => ?_, ?_⟩)
    · fin_cases i <;> rfl
    · rw [det_fin_two_of]; rfl

/-- Independence of the presentation, in the form of the source: for every `n` and every
surjection `π : Rⁿ → M`, the Fitting ideal is generated by the determinants of the `n × n`
matrices whose columns `v₁, …, vₙ` lie in the kernel of `π`. -/
theorem fittingIdeal_eq_span_det_of_columns_mem_ker {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} (π : (Fin n → R) →ₗ[R] M)
    (hπ : Function.Surjective π) :
    Module.fittingIdeal R M = Ideal.span {d | ∃ v : Fin n → Fin n → R,
      (∀ j, v j ∈ LinearMap.ker π) ∧ (Matrix.of fun i j => v j i).det = d} := by
  rw [Module.fittingIdeal_eq_fittingIdealOf π hπ]
  unfold Module.fittingIdealOf
  congr 1
  ext d
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, fun j => LinearMap.mem_ker.2 (hv j), det_transpose (Matrix.of v)⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, fun j => LinearMap.mem_ker.1 (hv j), (det_transpose (Matrix.of v)).symm⟩

/-- Outside the source's domain: a module that is not finitely generated has no presentation
`Rⁿ → M`, and its Fitting ideal is the zero ideal. -/
theorem fittingIdeal_eq_bot_of_not_module_finite {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (h : ¬ Module.Finite R M) : Module.fittingIdeal R M = ⊥ :=
  eq_bot_iff.2 (iSup_le fun _ => iSup_le fun π => iSup_le fun hπ =>
    (h (Module.Finite.of_surjective π hπ)).elim)

end Fitting

section Coherent

/-- Agreement: a Noetherian ring is coherent.
Catalogue: nt-def-coherent-ring. -/
theorem IsCoherentRing.of_isNoetherianRing (R : Type u) [CommRing R] [IsNoetherianRing R] :
    IsCoherentRing R :=
  ⟨fun I _ => Module.finitePresentation_of_finite R I⟩

/-- A Bézout domain (for instance a valuation ring, Noetherian or not) is coherent. A finitely
generated ideal is principal, hence `0` or free of rank one.
Catalogue: nt-def-coherent-ring. -/
theorem IsCoherentRing.of_isBezout (R : Type u) [CommRing R] [IsDomain R] [IsBezout R] :
    IsCoherentRing R := by
  refine ⟨fun I hI => ?_⟩
  obtain ⟨a, rfl⟩ := (IsBezout.isPrincipal_of_FG I hI).principal
  by_cases ha : a = 0
  · subst ha
    rw [Submodule.span_zero_singleton]
    infer_instance
  · rw [LinearMap.span_singleton_eq_range]
    have hinj : Function.Injective (LinearMap.toSpanSingleton R R a) :=
      fun x y hxy => mul_right_cancel₀ ha hxy
    exact Module.FinitePresentation.of_equiv (LinearEquiv.ofInjective _ hinj)

/-- The standard example: `ℤ` is coherent. Since `ℤ` is Noetherian, every ideal of `ℤ` is a
finite module and hence finitely presented. Concretely, each ideal `(a)` of `ℤ` is `0` or free
of rank one, and the ring is not the zero ring.
Catalogue: nt-def-coherent-ring. -/
theorem isCoherentRing_int : IsCoherentRing ℤ :=
  ⟨fun I _ => Module.finitePresentation_of_finite ℤ I⟩

/-- In a coherent ring, the annihilator `ker(r ↦ r a)` of every element `a` is finitely
generated, since the principal ideal `(a) ≅ R/Ann(a)` is finitely presented.
Catalogue: nt-def-coherent-ring. -/
theorem IsCoherentRing.fg_ker_toSpanSingleton {R : Type u} [CommRing R] [IsCoherentRing R]
    (a : R) : (LinearMap.ker (LinearMap.toSpanSingleton R R a)).FG := by
  have hI : (LinearMap.range (LinearMap.toSpanSingleton R R a)).FG := by
    rw [← LinearMap.span_singleton_eq_range]
    exact Submodule.fg_span_singleton a
  have := IsCoherentRing.finitePresentation_of_fg _ hI
  rw [← LinearMap.ker_rangeRestrict]
  exact Module.FinitePresentation.fg_ker _ (LinearMap.surjective_rangeRestrict _)

end Coherent

/-- In the Boolean ring `ℕ → ℤ/2` the ideal `(x, y)` is generated by `x + y + xy`. -/
theorem span_pair_eq_nat_zmod_two (x y : ℕ → ZMod 2) :
    Ideal.span {x, y} = Ideal.span {x + y + x * y} := by
  have h1 : ∀ a b : ZMod 2, a * (a + b + a * b) = a := by decide
  have h2 : ∀ a b : ZMod 2, b * (a + b + a * b) = b := by decide
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_span_singleton'.2 ⟨x, funext fun n => h1 (x n) (y n)⟩,
      Ideal.mem_span_singleton'.2 ⟨y, funext fun n => h2 (x n) (y n)⟩⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have hx : x ∈ Ideal.span {x, y} := Ideal.subset_span (Set.mem_insert x {y})
    have hy : y ∈ Ideal.span {x, y} := Ideal.subset_span (Set.mem_insert_of_mem x rfl)
    exact Ideal.add_mem _ (Ideal.add_mem _ hx hy) (Ideal.mul_mem_left _ x hy)

/-- In `ℕ → ℤ/2` every principal ideal `(e)` is finitely presented: `e` is idempotent, so the
kernel of `r ↦ r e` is `(1 - e)`. -/
theorem finitePresentation_span_singleton_nat_zmod_two (e : ℕ → ZMod 2) :
    Module.FinitePresentation (ℕ → ZMod 2) (Ideal.span {e}) := by
  have he : ∀ a : ZMod 2, (1 - a) * a = 0 := by decide
  have hk : LinearMap.ker (LinearMap.toSpanSingleton (ℕ → ZMod 2) (ℕ → ZMod 2) e) =
      Ideal.span {1 - e} := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      Ideal.mem_span_singleton']
    constructor
    · intro hx
      exact ⟨x, by rw [mul_sub, mul_one, hx, sub_zero]⟩
    · rintro ⟨a, rfl⟩
      rw [mul_assoc, show (1 - e) * e = 0 from funext fun n => he (e n), mul_zero]
  have hr : LinearMap.range (LinearMap.toSpanSingleton (ℕ → ZMod 2) (ℕ → ZMod 2) e) =
      Ideal.span {e} := (LinearMap.span_singleton_eq_range _ _ e).symm
  have : Module.FinitePresentation (ℕ → ZMod 2)
      (LinearMap.range (LinearMap.toSpanSingleton (ℕ → ZMod 2) (ℕ → ZMod 2) e)) := by
    refine Module.finitePresentation_of_surjective _ (LinearMap.surjective_rangeRestrict _) ?_
    rw [LinearMap.ker_rangeRestrict, hk]
    exact Submodule.fg_span_singleton _
  exact Module.FinitePresentation.of_equiv (LinearEquiv.ofEq _ _ hr)

/-- `(0)` is not a system of parameters of `ℤ_2`: the ideal `(0)` is prime, hence primary, but
not `𝔪`-primary. The instance `p = 2` of `not_isSystemOfParameters_padicInt_zero`.
Catches a definition that only asks for ⸢primary⸣.
Catalogue: nt-def-system-of-parameters. -/
theorem not_isSystemOfParameters_padicInt_two_zero :
    ¬ IsLocalRing.IsSystemOfParameters ![(0 : ℤ_[2])] :=
  not_isSystemOfParameters_padicInt_zero 2

/-- `(ℤ, 2)` has the Artin–Rees property. With `M = 2ℤ ⊆ N = ℤ` one needs `m > n`:
`2ⁿℤ ∩ 2ℤ = 2ⁿℤ` is not inside `2ⁿ⁺¹ℤ`.
Catches a definition that forces `m = n`.
Catalogue: nt-def-artin-rees-property. -/
theorem isArtinRees_int_two : IsArtinRees (2 : ℤ) :=
  isArtinRees_of_isNoetherianRing (mem_nonZeroDivisors_of_ne_zero two_ne_zero)

/-- The Boolean ring `ℕ → ℤ/2` is coherent but not Noetherian. Every finitely generated ideal is
`(e)` with `e` idempotent, and `(e) ≅ R/(1 - e)`.
Catches: a definition requiring every ideal finitely presented, i.e. Noetherian.
Catalogue: nt-def-coherent-ring. -/
theorem isCoherentRing_nat_zmod_two : IsCoherentRing (ℕ → ZMod 2) := by
  have : IsBezout (ℕ → ZMod 2) := IsBezout.iff_span_pair_isPrincipal.2 fun x y =>
    ⟨⟨x + y + x * y, span_pair_eq_nat_zmod_two x y⟩⟩
  refine ⟨fun I hI => ?_⟩
  obtain ⟨e, rfl⟩ := (IsBezout.isPrincipal_of_FG I hI).principal
  exact finitePresentation_span_singleton_nat_zmod_two e

/-- The trivial extension `ℤ/2 ⊕ εV`, `V = ℕ → ℤ/2`, `ε² = 0`, is not coherent: the annihilator
of `ε·1` is `εV`, not finitely generated, so `(ε·1) ≅ R/εV` is not finitely presented.
Catches a definition in which finitely generated ideals are only asked to be finite.
Catalogue: nt-def-coherent-ring. -/
theorem not_isCoherentRing_trivSqZeroExt :
    ¬ IsCoherentRing (TrivSqZeroExt (ZMod 2) (ℕ → ZMod 2)) := by
  intro h
  obtain ⟨S, hS⟩ := IsCoherentRing.fg_ker_toSpanSingleton
    (TrivSqZeroExt.inr (1 : ℕ → ZMod 2) : TrivSqZeroExt (ZMod 2) (ℕ → ZMod 2))
  let W := Submodule.span (ZMod 2)
    ((TrivSqZeroExt.snd '' (↑S : Set (TrivSqZeroExt (ZMod 2) (ℕ → ZMod 2)))))
  have hW : ∀ x ∈ Submodule.span (TrivSqZeroExt (ZMod 2) (ℕ → ZMod 2))
      (↑S : Set (TrivSqZeroExt (ZMod 2) (ℕ → ZMod 2))),
      x.fst = 0 ∧ x.snd ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem s hs =>
      have h0 : s ∈ LinearMap.ker (LinearMap.toSpanSingleton _ _
          (TrivSqZeroExt.inr (1 : ℕ → ZMod 2) : TrivSqZeroExt (ZMod 2) (ℕ → ZMod 2))) :=
        hS ▸ Submodule.subset_span hs
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] at h0
      have h1 := congrFun (congrArg TrivSqZeroExt.snd h0) 0
      simp at h1
      exact ⟨h1, Submodule.subset_span ⟨s, hs, rfl⟩⟩
    | zero => exact ⟨rfl, W.zero_mem⟩
    | add x y _ _ hx hy => exact ⟨by simp [hx.1, hy.1], by simpa using W.add_mem hx.2 hy.2⟩
    | smul r x _ hx => exact ⟨by simp [hx.1], by simpa [hx.1] using W.smul_mem r.fst hx.2⟩
  have hv : ∀ v : ℕ → ZMod 2, v ∈ W := fun v => by
    have := (hW (TrivSqZeroExt.inr v) (hS ▸ by simp [LinearMap.mem_ker])).2
    simpa using this
  have : Module.Finite (ZMod 2) W := Module.Finite.span_of_finite _ (S.finite_toSet.image _)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  have : Finite (ℕ → ZMod 2) := Finite.of_injective (fun v => (⟨v, hv v⟩ : W))
    fun _ _ e => congrArg Subtype.val e
  exact not_finite (ℕ → ZMod 2)

/-- In `ℤ_p` the one-term sequence `(p²)` is a system of parameters: the radical of
`(p²)` is the maximal ideal (that `(p²) ≠ 𝔪` is not proved here). Compare the empty sequence of a field: here the
dimension is `1` and the generated ideal is `𝔪`-primary without being `𝔪`.
Catalogue: nt-def-system-of-parameters. -/
theorem isSystemOfParameters_padicInt_sq (p : ℕ) [Fact p.Prime] :
    IsLocalRing.IsSystemOfParameters ![(p : ℤ_[p]) ^ 2] := by
  refine ⟨by rw [IsDiscreteValuationRing.ringKrullDim_eq_one ℤ_[p], Nat.cast_one], ?_⟩
  rw [range_vecCons_single]
  apply le_antisymm
  · rw [← (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).isPrime.radical]
    refine Ideal.radical_mono (Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_))
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) 2 two_pos
  · rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨2, Ideal.mem_span_singleton_self _⟩

/-- The cyclic group `ℤ/6` has Fitting ideal `(6)` over `ℤ`: the identity `#M = #(ℤ/Fitt(M))` at a
module whose order is not a prime power.
Catalogue: nt-def-fitting-ideal. -/
theorem fittingIdeal_int_zmod_six : Module.fittingIdeal ℤ (ZMod 6) = Ideal.span {6} := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun π => iSup_le fun hπ => Ideal.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, hx⟩ := hπ 1
    have h := det_smul_map_eq_zero π v hv x
    rw [hx, zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact Ideal.mem_span_singleton.2 (by exact_mod_cast h)
  · let π : (Fin 1 → ℤ) →ₗ[ℤ] ZMod 6 :=
      (Int.castAddHom (ZMod 6)).toIntLinearMap ∘ₗ LinearMap.proj 0
    have hπ : Function.Surjective π := fun y => ⟨fun _ => (y.val : ℤ), by
      change (((y.val : ℕ) : ℤ) : ZMod 6) = y
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
    have hle : Module.fittingIdealOf π ≤ Module.fittingIdeal ℤ (ZMod 6) :=
      le_iSup_of_le 1 (le_iSup_of_le π (le_iSup_of_le hπ le_rfl))
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine hle (Ideal.subset_span ⟨fun _ _ => 6, fun _ => ?_, ?_⟩)
    · change ((6 : ℤ) : ZMod 6) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd 6 6).2 (by norm_num)
    · rw [det_unique]; rfl
