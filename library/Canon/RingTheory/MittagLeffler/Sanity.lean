import Canon.RingTheory.MittagLeffler
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.PowerSeries.Basic

universe u v

open CategoryTheory MonoidalCategory PowerSeries

namespace Module.MittagLefflerSanity

/-- A finitely presented module is Mittag-Leffler (`G = M`, `u = f`, `φ = v''`).
Catalogue: rt-def-mittag-leffler-module. -/
theorem isMittagLeffler_of_finitePresentation (A : Type u) [Ring A] (M : Type u) [AddCommGroup M]
    [Module A M] [Module.FinitePresentation A M] : Module.IsMittagLeffler A M := by
  intro F _ _ _ f
  refine ⟨ModuleCat.of A M, inferInstanceAs (Module.FinitePresentation A M), f, LinearMap.id,
    LinearMap.id_comp f, fun G'' _ _ _ v v'' hv => ⟨v'', hv.symm⟩⟩

/-- A finitely presented module is strictly Mittag-Leffler (`G = M`, `u = f`, `g = h = id`).
Catalogue: rt-def-strictly-mittag-leffler-module. -/
theorem isStrictlyMittagLeffler_of_finitePresentation (A : Type u) [Ring A] (M : Type u)
    [AddCommGroup M] [Module A M] [Module.FinitePresentation A M] :
    Module.IsStrictlyMittagLeffler A M :=
  fun _ _ _ _ f => ⟨ModuleCat.of A M, inferInstanceAs (Module.FinitePresentation A M), f,
    LinearMap.id, LinearMap.id, LinearMap.id_comp f, (LinearMap.id_comp f).symm⟩

/-- Strictly Mittag-Leffler implies Mittag-Leffler: `φ = h ∘ v''`.
Catalogue: rt-def-strictly-mittag-leffler-module. -/
theorem isMittagLeffler_of_isStrictlyMittagLeffler {A : Type u} [Ring A] {M : Type v}
    [AddCommGroup M] [Module A M] (hM : Module.IsStrictlyMittagLeffler A M) :
    Module.IsMittagLeffler A M := by
  intro F _ _ _ f
  obtain ⟨G, hG, u, g, h, hgu, hu⟩ := hM F f
  refine ⟨G, hG, u, g, hgu, fun G'' _ _ _ v v'' hv => ⟨h.comp v'', ?_⟩⟩
  rw [hu, ← hv, LinearMap.comp_assoc]

/-- A projective module is strictly Mittag-Leffler: `f` lands, through a section
`s : M → M →₀ A`, in the free module on a finite set `T`, and `h` restricts `s` to `T`.
Catalogue: rt-def-strictly-mittag-leffler-module. -/
theorem isStrictlyMittagLeffler_of_projective (A : Type u) [Ring A] (M : Type u) [AddCommGroup M]
    [Module A M] [Module.Projective A M] : Module.IsStrictlyMittagLeffler A M := by
  classical
  intro F _ _ _ f
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective A M›
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := F)
  let T : Set M := ↑(S.biUnion fun x => (s (f x)).support)
  have hT : ∀ x : F, s (f x) ∈ Finsupp.supported A A T := by
    intro x
    have hx : x ∈ Submodule.span A (S : Set F) := hS ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rw [Finsupp.mem_supported]
      intro a ha
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y, hy, ha⟩)
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => simp only [map_smul]; exact Submodule.smul_mem _ a hy
  have : Finite ↥T := Set.finite_coe_iff.mpr (Finset.finite_toSet _)
  let e := Finsupp.supportedEquivFinsupp (M := A) (R := A) T
  let h : M →ₗ[A] (T →₀ A) := e.toLinearMap ∘ₗ Finsupp.restrictDom A A T ∘ₗ s
  let g : (T →₀ A) →ₗ[A] M :=
    Finsupp.linearCombination A id ∘ₗ (Finsupp.supported A A T).subtype ∘ₗ e.symm.toLinearMap
  refine ⟨ModuleCat.of A (T →₀ A), inferInstanceAs (Module.FinitePresentation A (T →₀ A)),
    h ∘ₗ f, g, h, LinearMap.ext fun x => ?_, rfl⟩
  have hr : Finsupp.restrictDom A A T (s (f x)) = ⟨s (f x), hT x⟩ :=
    LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (M := A) (R := A) T) ⟨s (f x), hT x⟩
  simp only [g, h, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hr,
    Submodule.subtype_apply]
  exact LinearMap.congr_fun hs (f x)

/-- `ℚ` is not a Mittag-Leffler `ℤ`-module: for `f : ℤ → ℚ`, `1 ↦ 1`, the factorizations through
`n : ℤ → ℤ` force every `1/n` into the image of a finitely generated `G`, whose elements have
bounded denominators.
Catalogue: rt-def-mittag-leffler-module. -/
theorem not_isMittagLeffler_int_rat : ¬ Module.IsMittagLeffler ℤ ℚ := by
  intro hML
  obtain ⟨G, _, u, u'', hfac, huniv⟩ := hML ℤ (LinearMap.toSpanSingleton ℤ ℚ 1)
  have hdiv : ∀ n : ℕ, 0 < n → ∃ g : G, (n : ℚ) * u'' g = 1 := by
    intro n hn
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    obtain ⟨φ, hφ⟩ := huniv ℤ ((n : ℤ) • LinearMap.id)
      (LinearMap.toSpanSingleton ℤ ℚ (1 / n)) (LinearMap.ext_ring (by simp [hn']))
    refine ⟨φ 1, ?_⟩
    have h2 : u'' (u 1) = 1 := by simpa using LinearMap.congr_fun hfac 1
    have h3 : u'' (φ (n : ℤ)) = (n : ℚ) * u'' (φ 1) := by
      simpa [zsmul_eq_mul] using (u''.comp φ).map_smul (n : ℤ) (1 : ℤ)
    rw [hφ] at h2
    simp at h2
    rwa [h3] at h2
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := G)
  have key : ∃ D : ℕ, 0 < D ∧ ∀ g : G, ∃ z : ℤ, (D : ℚ) * u'' g = z := by
    refine ⟨∏ s ∈ S, (u'' s).den, Finset.prod_pos fun s _ => (u'' s).den_pos, fun g => ?_⟩
    have hg : g ∈ Submodule.span ℤ (S : Set G) := hS ▸ Submodule.mem_top
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun s => (u'' s).den) hx
      refine ⟨c * (u'' x).num, ?_⟩
      rw [hc]
      push_cast
      rw [← Rat.den_mul_eq_num]
      ring
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, mul_add, ha, hb]; push_cast; ring⟩
    | smul a x _ hx =>
      obtain ⟨b, hb⟩ := hx
      refine ⟨a * b, ?_⟩
      simp only [u''.map_smul, zsmul_eq_mul]
      rw [mul_left_comm, hb]
      push_cast; ring
  obtain ⟨D, hD0, hint⟩ := key
  obtain ⟨g, hg⟩ := hdiv (2 * D) (by omega)
  obtain ⟨z, hz⟩ := hint g
  have h2z : (2 : ℚ) * z = 1 := by rw [← hz, ← mul_assoc]; exact_mod_cast hg
  have : 2 * z = 1 := by exact_mod_cast h2z
  omega

/-- The argument of `not_isMittagLeffler_int_rat` over any ring `A` all of whose elements
are integers, for a module `M` with an additive `l : M → ℚ` and an `m` with `l m = 1` that is
divisible by every `n > 0`. -/
theorem not_isMittagLeffler_of_addMonoidHom {A : Type u} [Ring A] {M : Type u} [AddCommGroup M]
    [Module A M] (hA : ∀ a : A, ∃ z : ℤ, a = z) (l : M →+ ℚ) (m : M) (hm : l m = 1)
    (hdiv : ∀ n : ℕ, 0 < n → ∃ y : M, n • y = m) : ¬ Module.IsMittagLeffler A M := by
  intro hML
  have hl : ∀ (z : ℤ) (x : M), l ((z : A) • x) = z * l x := fun z x => by
    rw [Int.cast_smul_eq_zsmul, map_zsmul, zsmul_eq_mul]
  obtain ⟨G, _, u, u'', hfac, huniv⟩ := hML A (LinearMap.toSpanSingleton A M m)
  have hdiv' : ∀ n : ℕ, 0 < n → ∃ g : G, (n : ℚ) * l (u'' g) = 1 := by
    intro n hn
    obtain ⟨y, hy⟩ := hdiv n hn
    obtain ⟨φ, hφ⟩ := huniv A (LinearMap.toSpanSingleton A A (n : A))
      (LinearMap.toSpanSingleton A M y)
      (LinearMap.ext_ring (by simp [Nat.cast_smul_eq_nsmul, hy]))
    refine ⟨φ 1, ?_⟩
    have h1 : u'' (u 1) = m := by simpa using LinearMap.congr_fun hfac 1
    have h2 : u 1 = ((n : ℤ) : A) • φ 1 := by
      rw [hφ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, Int.cast_natCast,
        ← φ.map_smul, smul_eq_mul, mul_one]
    rw [← hm, ← h1, h2, u''.map_smul, hl]
    push_cast; ring
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := G)
  have key : ∃ D : ℕ, 0 < D ∧ ∀ g : G, ∃ z : ℤ, (D : ℚ) * l (u'' g) = z := by
    refine ⟨∏ s ∈ S, (l (u'' s)).den, Finset.prod_pos fun s _ => (l (u'' s)).den_pos,
      fun g => ?_⟩
    have hg : g ∈ Submodule.span A (S : Set G) := hS ▸ Submodule.mem_top
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun s => (l (u'' s)).den) hx
      refine ⟨c * (l (u'' x)).num, ?_⟩
      rw [hc]
      push_cast
      rw [← Rat.den_mul_eq_num]
      ring
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, mul_add, ha, hb]; push_cast; ring⟩
    | smul a x _ hx =>
      obtain ⟨b, hb⟩ := hx
      obtain ⟨z, rfl⟩ := hA a
      refine ⟨z * b, ?_⟩
      rw [u''.map_smul, hl, mul_left_comm, hb]
      push_cast; ring
  obtain ⟨D, hD0, hint⟩ := key
  obtain ⟨g, hg⟩ := hdiv' (2 * D) (by omega)
  obtain ⟨z, hz⟩ := hint g
  have h2z : (2 : ℚ) * z = 1 := by rw [← hz, ← mul_assoc]; exact_mod_cast hg
  have : 2 * z = 1 := by exact_mod_cast h2z
  omega

end Module.MittagLefflerSanity

namespace InjectiveHullSanity

variable (k : Type u) [Field k]

/-- The maximal ideal of `k⟦x⟧` is `(x)`. -/
theorem ker_constantCoeff : RingHom.ker (constantCoeff : k⟦X⟧ →+* k) = Ideal.span {X} := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]

/-- The coefficient of `xⁿ` as an element of `Hom_k(k⟦x⟧, k)` (the source's `x^{-n}`). -/
noncomputable def coeffDual (n : ℕ) : Algebra.DualModule k k⟦X⟧ := coeff n

/-- The coefficient of `xⁿ` (the source's `x^{-n}`) is killed by `m^{n+1}`, so lies in `E`.
Catalogue: rt-con-injective-hull-residue-field. -/
theorem coeff_mem_adicTorsion (n : ℕ) : coeffDual k n ∈
    Algebra.DualModule.adicTorsion k (RingHom.ker (constantCoeff : k⟦X⟧ →+* k)) := by
  refine Submodule.mem_iSup_of_mem (n + 1) ?_
  rw [Submodule.mem_torsionBySet_iff]
  rintro ⟨a, ha⟩
  rw [ker_constantCoeff, Ideal.span_singleton_pow, SetLike.mem_coe,
    Ideal.mem_span_singleton] at ha
  obtain ⟨b, rfl⟩ := ha
  refine LinearMap.ext fun s => ?_
  show coeff n (X ^ (n + 1) * b * s) = 0
  rw [mul_assoc, coeff_X_pow_mul', if_neg (by omega : ¬ n + 1 ≤ n)]

/-- `x^{-n}` (the coefficient of `xⁿ`) is an element of `E` for `k⟦x⟧ = MvPowerSeries Unit k`.
Catalogue: rt-con-injective-hull-residue-field. -/
theorem exists_injectiveHull_eq_coeffDual (n : ℕ) :
    ∃ e : MvPowerSeries.InjectiveHullResidueField Unit k,
      (e : Algebra.DualModule k (MvPowerSeries Unit k)) = coeffDual k n :=
  ⟨⟨coeffDual k n, coeff_mem_adicTorsion k n⟩, rfl⟩

/-- `x^{-n}` as an element of `E` for `k⟦x⟧ = MvPowerSeries Unit k`. -/
noncomputable def xInv (n : ℕ) : MvPowerSeries.InjectiveHullResidueField Unit k :=
  ⟨coeffDual k n, coeff_mem_adicTorsion k n⟩

/-- In `E = k[x⁻¹]`, `x` lowers degree: `x • x^{-(n+1)} = x^{-n}`.
Catalogue: rt-con-injective-hull-residue-field. -/
theorem X_smul_xInv_succ (n : ℕ) :
    (MvPowerSeries.X () : MvPowerSeries Unit k) • xInv k (n + 1) = xInv k n :=
  Subtype.ext <| LinearMap.ext fun (s : k⟦X⟧) => by
    show coeff (n + 1) (X * s) = coeff n s
    exact coeff_succ_X_mul n s

/-- In `E = k[x⁻¹]`, `x` annihilates the constant term `x⁰`.
Catalogue: rt-con-injective-hull-residue-field. -/
theorem X_smul_xInv_zero : (MvPowerSeries.X () : MvPowerSeries Unit k) • xInv k 0 = 0 :=
  Subtype.ext <| LinearMap.ext fun (s : k⟦X⟧) => by
    show coeff 0 (X * s) = 0
    exact coeff_zero_X_mul s

/-- The `k`-action on `Hom_k(R, k)`, through `k → R`, is the pointwise scaling of functionals
(the `k`-structure of `Module.Dual k R`).
Catalogue: rt-con-injective-hull-residue-field. -/
theorem dualModule_smul_eq {R : Type v} [CommRing R] [Algebra k R] (c : k)
    (φ : Algebra.DualModule k R) :
    (show Module.Dual k R from c • φ) = c • (show Module.Dual k R from φ) :=
  LinearMap.ext fun s => by
    show (show Module.Dual k R from φ) (algebraMap k R c * s) =
      c • (show Module.Dual k R from φ) s
    rw [← Algebra.smul_def, map_smul]

/-- The `R`-action on `Hom_k(R, k)`, `(r • φ)(s) = φ (r * s)` through `Algebra.DualModule.action`,
is Mathlib's precomposition action of `Rᵈᵐᵃ` on `Module.Dual k R` (the `DomMulAct` instance
`Module Sᵈᵐᵃ (M →ₛₗ[σ] M')`), definitionally; the synonym is kept because Mathlib's scalars are
`Rᵈᵐᵃ`, not `R`.
Catalogue: rt-con-injective-hull-residue-field. -/
theorem dualModule_smul_eq_domMulAct {R : Type v} [CommRing R] [Algebra k R] (r : R)
    (φ : Algebra.DualModule k R) :
    (show Module.Dual k R from r • φ) = DomMulAct.mk r • (show Module.Dual k R from φ) :=
  rfl

/-- At `R = k` the synthesised `Module k` instance on `Hom_k(k, k)` is the `R`-action
`Algebra.DualModule.module`, and so is the field action at `S = R`, reducibly: one term, not a
diamond.
Catalogue: rt-con-injective-hull-residue-field. -/
theorem moduleBase_self_eq : (inferInstance : Module k (Algebra.DualModule k k)) =
      Algebra.DualModule.module k k ∧
    @Algebra.DualModule.moduleField k k _ _ _ k _ (Algebra.id k) =
      Algebra.DualModule.module k k := by
  constructor <;> with_reducible_and_instances rfl

/-- The synthesised `Module ℕ` instance on `Hom_k(R, k)` is `AddCommMonoid.toNatModule`
(`nsmul`), reducibly: no action through `ℕ → R` competes with it.
Catalogue: rt-con-injective-hull-residue-field. -/
theorem moduleNat_eq {R : Type v} [CommRing R] [Algebra k R] :
    (inferInstance : Module ℕ (Algebra.DualModule k R)) = AddCommMonoid.toNatModule := by
  with_reducible_and_instances rfl

/-- Spanning: every element of `E` for `k⟦x⟧` is the finite `k`-combination
`∑_{n < N} e(xⁿ) • x^{-n}`, the `k`-scalars acting on `E` through `k → k⟦x⟧`.
Catalogue: rt-con-injective-hull-residue-field. -/
theorem exists_eq_sum_xInv (e : MvPowerSeries.InjectiveHullResidueField Unit k) :
    ∃ N : ℕ, e = ∑ n ∈ Finset.range N,
      (show Module.Dual k k⟦X⟧ from (e : Algebra.DualModule k k⟦X⟧)) (X ^ n) • xInv k n := by
  obtain ⟨φ, hφ⟩ := e
  have hdir : Directed (· ≤ ·) fun n : ℕ => Submodule.torsionBySet k⟦X⟧
      (Algebra.DualModule k k⟦X⟧) ↑(RingHom.ker (constantCoeff : k⟦X⟧ →+* k) ^ n) :=
    Monotone.directed_le fun m n hmn =>
      Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.pow_le_pow_right hmn)
  obtain ⟨N, hN⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hφ
  rw [Submodule.mem_torsionBySet_iff] at hN
  set ψ : Module.Dual k k⟦X⟧ := φ with hψ
  refine ⟨N, Subtype.ext ?_⟩
  rw [Submodule.coe_sum]
  simp_rw [Submodule.coe_smul_of_tower]
  show ψ = ∑ n ∈ Finset.range N, (show Module.Dual k k⟦X⟧ from ψ (X ^ n) • coeffDual k n)
  simp_rw [dualModule_smul_eq]
  refine LinearMap.ext fun s => ?_
  set p : k⟦X⟧ := ∑ n ∈ Finset.range N, coeff n s • X ^ n with hp
  have hdvd : (X : k⟦X⟧) ^ N ∣ s - p := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp only [hp, map_sub, map_sum, LinearMap.map_smul_of_tower, coeff_X_pow, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, if_pos hm, sub_self]
  obtain ⟨t, ht⟩ := hdvd
  have hX : (X : k⟦X⟧) ^ N ∈ RingHom.ker (constantCoeff : k⟦X⟧ →+* k) ^ N :=
    Ideal.pow_mem_pow (by simp [RingHom.mem_ker]) N
  have h0 : ψ (s - p) = 0 := by
    rw [ht]
    exact LinearMap.congr_fun (hN ⟨_, hX⟩) t
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, hp, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul]
  show coeff n s • ψ (X ^ n) = ψ (X ^ n) • coeff n s
  rw [smul_eq_mul, smul_eq_mul, mul_comm]

/-- Degenerate case: with no variables `m = 0`, so `E` is all of `Hom_k(k⟦x_∅⟧, k)`.
Catalogue: rt-con-injective-hull-residue-field. -/
theorem adicTorsion_empty : Algebra.DualModule.adicTorsion k
    (RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries Empty k →+* k)) = ⊤ := by
  refine eq_top_iff.2 fun φ _ => Submodule.mem_iSup_of_mem 1
    ((Submodule.mem_torsionBySet_iff _ _).2 ?_)
  rintro ⟨a, ha⟩
  have : a = 0 := by
    rw [SetLike.mem_coe, pow_one, RingHom.mem_ker] at ha
    ext n
    rw [Subsingleton.elim n 0]
    simpa using ha
  simp only [this, zero_smul]

/-- The first projection as an element of `Hom_ℚ(ℚ × ℚ, ℚ)`. -/
def fstDual : Algebra.DualModule ℚ (ℚ × ℚ) := LinearMap.fst ℚ ℚ ℚ

/-- Non-instance: `Γ_I Hom_k(R, k)` is not all of `Hom_k(R, k)`: for `R = ℚ × ℚ` and the
idempotent ideal `I = ℚ × 0`, the first projection is killed by no power of `I`.
Catalogue: rt-con-injective-hull-residue-field. -/
theorem fst_not_mem_adicTorsion : fstDual ∉
      Algebra.DualModule.adicTorsion ℚ (RingHom.ker (RingHom.snd ℚ ℚ)) := by
  intro h
  have hmono : Monotone fun n : ℕ => Submodule.torsionBySet (ℚ × ℚ)
      (Algebra.DualModule ℚ (ℚ × ℚ)) ↑(RingHom.ker (RingHom.snd ℚ ℚ) ^ n) := fun n m hnm =>
    Submodule.torsionBySet_le_torsionBySet_of_subset
      (SetLike.coe_subset_coe.mpr (Ideal.pow_le_pow_right hnm))
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp h
  rw [Submodule.mem_torsionBySet_iff] at hn
  have he : ((1, 0) : ℚ × ℚ) ^ n ∈ RingHom.ker (RingHom.snd ℚ ℚ) ^ n :=
    Ideal.pow_mem_pow (RingHom.mem_ker.mpr rfl) n
  have h1 := LinearMap.congr_fun (hn ⟨_, he⟩) (1, 0)
  change LinearMap.fst ℚ ℚ ℚ (((1, 0) : ℚ × ℚ) ^ n * (1, 0)) = 0 at h1
  have key : ((1, 0) : ℚ × ℚ) ^ n * (1, 0) = (1, 0) := by ext <;> simp
  rw [key] at h1
  simp at h1

end InjectiveHullSanity

namespace AlgebraicGeometry.MittagLefflerSanity

/-- An `𝒪_X`-module whose affine section modules are finitely presented is Mittag-Leffler.
Catalogue: rt-def-mittag-leffler-o-module-scheme-mittag-leffler-o-p-module-ind. -/
theorem isMittagLeffler_of_finitePresentation {X : Scheme.{u}} (M : X.Modules)
    (h : ∀ U : X.affineOpens, Module.FinitePresentation Γ(X, U.1) Γ(M, U.1)) :
    M.IsMittagLeffler := fun U => by
  have := h U
  exact Module.MittagLefflerSanity.isMittagLeffler_of_finitePresentation _ _

/-- On an affine scheme the global sections of a Mittag-Leffler `𝒪_X`-module form a
Mittag-Leffler `Γ(X, ⊤)`-module.
Catalogue: rt-def-mittag-leffler-o-module-scheme-mittag-leffler-o-p-module-ind. -/
theorem isMittagLeffler_top {X : Scheme.{u}} [IsAffine X] (M : X.Modules)
    (hM : M.IsMittagLeffler) : Module.IsMittagLeffler Γ(X, ⊤) Γ(M, ⊤) :=
  hM ⟨⊤, isAffineOpen_top X⟩

/-- The sheaf `ℚ~` on `Spec ℤ` attached to the `ℤ`-module `ℚ`. -/
noncomputable def tildeRat : (Spec (.of ℤ)).Modules := tilde (ModuleCat.of ℤ ℚ)

/-- Non-instance: `ℚ~` on `Spec ℤ` is not Mittag-Leffler, since its global sections `ℚ` are not a
Mittag-Leffler module over `Γ(Spec ℤ, ⊤) ≅ ℤ`.
Catalogue: rt-def-mittag-leffler-o-module-scheme-mittag-leffler-o-p-module-ind. -/
theorem not_isMittagLeffler_tildeRat : ¬ tildeRat.IsMittagLeffler := by
  intro h
  have := h ⟨⊤, isAffineOpen_top _⟩
  revert this
  let e := tilde.isoTop (R := CommRingCat.of ℤ) (ModuleCat.of ℤ ℚ)
  refine Module.MittagLefflerSanity.not_isMittagLeffler_of_addMonoidHom
    (fun a => ⟨(Scheme.ΓSpecIso (.of ℤ)).hom a, ?_⟩) e.inv.hom.toAddMonoidHom (e.hom (1 : ℚ)) ?_
    fun n hn => ⟨e.hom (1 / n : ℚ), ?_⟩
  · conv_lhs => rw [← Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of ℤ)) a]
    generalize (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom a = z
    exact map_intCast (ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv) z
  · exact Iso.hom_inv_id_apply e (1 : ℚ)
  · have h1 : n • (1 / n : ℚ) = 1 := by rw [nsmul_eq_mul]; field_simp
    have h2 := congrArg e.hom.hom h1
    rw [map_nsmul] at h2
    exact h2

/-- The unit `O_X` of `O^p`-modules on any space is Mittag-Leffler: its value at `(R, x)` is `R`,
a finitely presented `R`-module.
Catalogue: rt-def-mittag-leffler-o-module-scheme-mittag-leffler-o-p-module-ind. -/
theorem isMittagLeffler_unit (X : CommRingCat.{u} ⥤ Type u) : (𝟙_ (OpModule X)).IsMittagLeffler :=
  fun a => Module.MittagLefflerSanity.isMittagLeffler_of_finitePresentation
    ((testRing X ⋙ forget₂ _ RingCat).obj a) ((testRing X ⋙ forget₂ _ RingCat).obj a)

/-- The structure sheaf `O_X` of the affine line `X = 𝔸¹ = (R ↦ R)`, as an `O^p`-module, the unit
of `Mp(X, O)`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.3 (`O_X`, the unit object of `Mp(X, O)`). -/
noncomputable abbrev affineLineUnit : OpModule (forget CommRingCat.{0}) := 𝟙_ _

/-- Non-vacuous: the affine line has test schemes (`Spec ℤ → 𝔸¹`, `x = 0`), and its
`O^p`-module `O_X` is Mittag-Leffler.
Catalogue: rt-def-mittag-leffler-o-module-scheme-mittag-leffler-o-p-module-ind. -/
theorem affineLineUnit_isMittagLeffler :
    Nonempty (forget CommRingCat.{0}).Elements ∧ affineLineUnit.IsMittagLeffler :=
  ⟨⟨⟨CommRingCat.of ℤ, (0 : ℤ)⟩⟩, isMittagLeffler_unit _⟩

/-- The empty space, with no points in any ring. -/
def emptySpace : CommRingCat.{u} ⥤ Type u := (Functor.const _).obj PEmpty

/-- Degenerate case: on the empty space, which has no test schemes, every `O^p`-module is
Mittag-Leffler.
Catalogue: rt-def-mittag-leffler-o-module-scheme-mittag-leffler-o-p-module-ind. -/
theorem isMittagLeffler_emptySpace (P : OpModule emptySpace.{u}) : P.IsMittagLeffler := fun a =>
  isEmptyElim (show PEmpty from a.unop.unop.2)

end AlgebraicGeometry.MittagLefflerSanity

namespace Ideal.RegularSequenceLengthSanity

/-- The zero ideal of a nonzero ring is cut out by the empty regular sequence: `m(0) = 0`.
Catalogue: rt-not-mn-length-regular-sequence-cutting-out-zn. -/
theorem regularSequenceLength_bot (A : Type u) [CommRing A] [Nontrivial A] :
    (⊥ : Ideal A).regularSequenceLength = 0 := by
  refine le_antisymm (iInf_le_of_le [] (iInf_le_of_le ?_ (iInf_le_of_le Ideal.ofList_nil ?_)))
    zero_le
  · exact ⟨RingTheory.Sequence.IsWeaklyRegular.nil A A, by simp⟩
  · simp

/-- `(2) ⊂ ℤ` is cut out by the regular sequence `[2]` and by no shorter one: `m((2)) = 1`.
Catalogue: rt-not-mn-length-regular-sequence-cutting-out-zn. -/
theorem regularSequenceLength_span_two : (Ideal.span {(2 : ℤ)}).regularSequenceLength = 1 := by
  apply le_antisymm
  · refine iInf_le_of_le [2] (iInf_le_of_le ?_ (iInf_le_of_le (Ideal.ofList_singleton 2) ?_))
    · refine ⟨(RingTheory.Sequence.isWeaklyRegular_cons_iff ℤ 2 []).mpr ⟨?_, .nil ℤ _⟩, ?_⟩
      · intro a b hab
        simp only [smul_eq_mul] at hab
        omega
      · rw [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top, ne_comm, Ne,
          Ideal.span_singleton_eq_top, isUnit_iff_exists_inv]
        rintro ⟨b, hb⟩
        omega
    · simp
  · refine le_iInf fun rs => le_iInf fun _ => le_iInf fun hI => ?_
    rcases rs with _ | ⟨r, rs⟩
    · rw [Ideal.ofList_nil, eq_comm, Ideal.span_singleton_eq_bot] at hI
      norm_num at hI
    · exact_mod_cast (show 1 ≤ (r :: rs).length by simp)

/-- The unit ideal is cut out by no regular sequence (`M/rsM ≠ 0` fails): `m(A) = ⊤`.
Catalogue: rt-not-mn-length-regular-sequence-cutting-out-zn. -/
theorem regularSequenceLength_top (A : Type u) [CommRing A] :
    (⊤ : Ideal A).regularSequenceLength = ⊤ :=
  eq_top_iff.mpr <| le_iInf fun _ => le_iInf fun hrs => le_iInf fun hI =>
    (hrs.top_ne_smul (by rw [hI, Submodule.top_smul])).elim

end Ideal.RegularSequenceLengthSanity
