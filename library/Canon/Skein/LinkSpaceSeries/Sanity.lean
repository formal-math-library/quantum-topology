/-
Tests for the free vector space on framed links and its module of formal power series.
-/
import Canon.Skein.LinkSpaceSeries
import Canon.Skein.FramedLink.Sanity
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Tests for `ℂ ℒ_M` and `ℂ ℒ_M[[h]]`
-/

namespace Skein

open scoped Manifold ContDiff Topology
open Filter

/-! ### The ring `ℂ[[h]]` and its `h`-adic topology -/

namespace HSeries

/-- The ring `ℂ[[h]]` is Mathlib's ring of power series over `ℂ`: the identification is a
bijection. -/
theorem toPowerSeries_bijective : Function.Bijective toPowerSeries :=
  Function.bijective_id

/-- The indeterminate `h` is the variable `X` of Mathlib's ring of power series. -/
theorem toPowerSeries_h : toPowerSeries h = PowerSeries.X :=
  rfl

/-- A series is divisible by `hⁿ` exactly when its coefficients below `n` vanish. -/
theorem h_pow_dvd_iff {n : ℕ} {a : HSeries} :
    h ^ n ∣ a ↔ ∀ m < n, PowerSeries.coeff m (toPowerSeries a) = 0 :=
  PowerSeries.X_pow_dvd_iff

/-- The `h`-adic topology, as the source describes it: for each series `a` the sets
`a + hⁿ ℂ[[h]]`, `n ≥ 0`, form a basis of neighbourhoods of `a`. -/
theorem hasBasis_nhds (a : HSeries) :
    (𝓝 a).HasBasis (fun _ : ℕ => True) fun n => {b | h ^ n ∣ b - a} := by
  have key := Ideal.hasBasis_nhds_adic hIdeal (toPowerSeries a)
  have e : (fun n : ℕ => (fun y => toPowerSeries a + y) ''
      ((hIdeal ^ n : Ideal (PowerSeries ℂ)) : Set (PowerSeries ℂ))) =
      fun n => {b : HSeries | h ^ n ∣ b - a} := by
    funext n
    ext b
    simp only [hIdeal, Set.mem_image, SetLike.mem_coe, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have e1 : toPowerSeries a + y - toPowerSeries a = y := by ring
      change PowerSeries.X ^ n ∣ toPowerSeries a + y - toPowerSeries a
      rwa [e1]
    · intro hb
      exact ⟨toPowerSeries b - toPowerSeries a, hb, add_sub_cancel _ _⟩
  rw [e] at key
  exact key

/-- The powers of `h` tend to `0`. -/
theorem tendsto_h_pow : Tendsto (fun n : ℕ => h ^ n) atTop (𝓝 (0 : HSeries)) := by
  refine (hasBasis_nhds 0).tendsto_right_iff.2 fun n _ => ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [sub_zero]
  exact pow_dvd_pow h hm

/-- The topology is not discrete: the set `{0}` is not open, since every `hⁿ ℂ[[h]]` contains the
non-zero series `hⁿ`. -/
theorem not_isOpen_singleton_zero : ¬ IsOpen ({0} : Set HSeries) := by
  intro ho
  obtain ⟨n, -, hn⟩ := (hasBasis_nhds 0).mem_iff.1 (ho.mem_nhds (Set.mem_singleton 0))
  have h0 : h ^ n ∈ ({0} : Set HSeries) := hn (by simp)
  have hX : (PowerSeries.X : PowerSeries ℂ) ^ n ≠ 0 := pow_ne_zero n PowerSeries.X_ne_zero
  exact hX h0

/-- The series without constant term form an open set, the neighbourhood `h ℂ[[h]]` of `0`; it
is neither empty nor everything. -/
theorem isOpen_setOf_constantCoeff_eq_zero :
    IsOpen {a : HSeries | PowerSeries.constantCoeff (toPowerSeries a) = 0} ∧
      (0 : HSeries) ∈ {a : HSeries | PowerSeries.constantCoeff (toPowerSeries a) = 0} ∧
      (1 : HSeries) ∉ {a : HSeries | PowerSeries.constantCoeff (toPowerSeries a) = 0} := by
  refine ⟨isOpen_iff_mem_nhds.2 fun a ha => (hasBasis_nhds a).mem_iff.2 ⟨1, trivial, ?_⟩, ?_, ?_⟩
  · intro b hb
    rw [Set.mem_ofPred_eq, pow_one] at hb
    have hb' : (PowerSeries.X : PowerSeries ℂ) ∣ toPowerSeries b - toPowerSeries a := hb
    rw [PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at hb'
    exact hb'.trans ha
  · exact map_zero _
  · change ¬ PowerSeries.constantCoeff (1 : PowerSeries ℂ) = 0
    simp

/-- Points are closed: a non-zero series lies outside some `hⁿ ℂ[[h]]`. -/
theorem isClosed_singleton_zero : IsClosed ({0} : Set HSeries) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro a ha
  have ha0 : toPowerSeries a ≠ 0 := ha
  obtain ⟨m, hm⟩ : ∃ m, PowerSeries.coeff m (toPowerSeries a) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact ha0 (PowerSeries.ext hcon)
  refine (hasBasis_nhds a).mem_iff.2 ⟨m + 1, trivial, fun b hb hb0 => hm ?_⟩
  rw [Set.mem_singleton_iff] at hb0
  rw [Set.mem_ofPred_eq, hb0, zero_sub, dvd_neg, h_pow_dvd_iff] at hb
  exact hb m (Nat.lt_succ_self m)

/-- The series `1 - h` is invertible in `ℂ[[h]]`, its inverse being the geometric series `∑ hⁿ`;
among polynomials it has no inverse. -/
theorem isUnit_one_sub_h : IsUnit (1 - h : HSeries) := by
  have hc : IsUnit (PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℂ)) := by simp
  exact PowerSeries.isUnit_iff_constantCoeff.2 hc

/-- The indeterminate `h` is not invertible. -/
theorem not_isUnit_h : ¬ IsUnit h := by
  intro hu
  have hc : IsUnit (PowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℂ)) :=
    PowerSeries.isUnit_iff_constantCoeff.1 hu
  simp at hc

end HSeries

/-! ### The module `V[[h]]` -/

namespace SeriesModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [AddCommGroup V] [Module ℂ V] in
/-- A formal power series is given by its coefficients, and every sequence of vectors is the
sequence of coefficients of exactly one series: the sums `∑ vₙ hⁿ` need not be finite. -/
theorem existsUnique_apply_eq (f : ℕ → V) : ∃! v : SeriesModule V, ∀ n, v n = f n :=
  ⟨f, fun _ => rfl, fun _ hv => SeriesModule.ext hv⟩

/-- The action of `ℂ[[h]]` on `V[[h]]` is the Cauchy product: the `n`-th coefficient of `a • v`
is `∑_{i + j = n} aᵢ vⱼ`. -/
theorem smul_apply (a : HSeries) (v : SeriesModule V) (n : ℕ) :
    (a • v) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff p.1 (HSeries.toPowerSeries a) • v p.2 :=
  rfl

/-- Multiplication by `h` shifts the coefficients: the constant coefficient of `h • v` is `0`. -/
theorem h_smul_apply_zero (v : SeriesModule V) : (HSeries.h • v) 0 = 0 := by
  change ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 0,
    PowerSeries.coeff p.1 (PowerSeries.X : PowerSeries ℂ) • v p.2 = 0
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_zero_X, zero_smul]

/-- Multiplication by `h` shifts the coefficients: the coefficient of `hⁿ⁺¹` in `h • v` is the
coefficient of `hⁿ` in `v`. -/
theorem h_smul_apply_succ (v : SeriesModule V) (n : ℕ) : (HSeries.h • v) (n + 1) = v n := by
  change ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
    PowerSeries.coeff p.1 (PowerSeries.X : PowerSeries ℂ) • v p.2 = v n
  rw [Finset.sum_eq_single (1, n)]
  · rw [PowerSeries.coeff_one_X, one_smul]
  · rintro ⟨i, j⟩ hij hne
    have hi : i ≠ 1 := by
      rintro rfl
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      exact hne (by simp only [Prod.mk.injEq, true_and]; omega)
    rw [PowerSeries.coeff_X, if_neg hi, zero_smul]
  · intro hn
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)) hn

/-- Multiplication by `h` is injective: the module `V[[h]]` has no `h`-torsion. -/
theorem h_smul_injective (v w : SeriesModule V) (hvw : HSeries.h • v = HSeries.h • w) :
    v = w := by
  ext n
  rw [← h_smul_apply_succ v n, ← h_smul_apply_succ w n, hvw]

/-- A constant series multiplies the coefficients by its constant. -/
theorem smul_apply_of_eq_C (c : ℂ) (a : HSeries) (ha : HSeries.toPowerSeries a = PowerSeries.C c)
    (v : SeriesModule V) (n : ℕ) : (a • v) n = c • v n := by
  rw [smul_apply, ha, Finset.sum_eq_single (0, n)]
  · rw [PowerSeries.coeff_zero_C]
  · rintro ⟨i, j⟩ hij hne
    have hi : i ≠ 0 := by
      rintro rfl
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      exact hne (by simp only [Prod.mk.injEq, true_and]; omega)
    rw [PowerSeries.coeff_C, if_neg hi, zero_smul]
  · intro hn
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)) hn

/-- The constant coefficient of `a • v` is the constant coefficient of `a` times that of `v`. -/
theorem smul_apply_zero (a : HSeries) (v : SeriesModule V) :
    (a • v) 0 = PowerSeries.constantCoeff (HSeries.toPowerSeries a) • v 0 := by
  rw [smul_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The geometric series: if all coefficients of the series `v` are equal to the vector `x`,
then `(1 - h) • v` is the series with constant coefficient `x` and no other term.  So `V[[h]]`
contains series with infinitely many non-zero coefficients, and the action of `ℂ[[h]]` is not
coefficient by coefficient. -/
theorem one_sub_h_smul_of_const (x : V) (v : SeriesModule V) (hv : ∀ n, v n = x) (n : ℕ) :
    ((1 - HSeries.h) • v) n = if n = 0 then x else 0 := by
  rw [sub_smul, one_smul]
  cases n with
  | zero =>
    change v 0 - (HSeries.h • v) 0 = _
    rw [h_smul_apply_zero, sub_zero, if_pos rfl, hv]
  | succ n =>
    change v (n + 1) - (HSeries.h • v) (n + 1) = _
    rw [h_smul_apply_succ, hv, hv, sub_self, if_neg (Nat.succ_ne_zero n)]

/-- For `V = ℂ` the module `V[[h]]` is the ring `ℂ[[h]]` itself, as a module over itself: the
Cauchy product is the product of power series. -/
theorem exists_linearEquiv_self :
    ∃ e : SeriesModule ℂ ≃ₗ[HSeries] HSeries,
      ∀ (v : SeriesModule ℂ) (n : ℕ), PowerSeries.coeff n (HSeries.toPowerSeries (e v)) = v n := by
  refine ⟨{ toFun := fun v => (PowerSeries.mk fun n => v n : PowerSeries ℂ)
            map_add' := fun v w => PowerSeries.ext fun n => ?_
            map_smul' := fun a v => PowerSeries.ext fun n => ?_
            invFun := fun a => fun n => PowerSeries.coeff n (HSeries.toPowerSeries a)
            left_inv := fun v => SeriesModule.ext fun n => PowerSeries.coeff_mk n _
            right_inv := fun a => PowerSeries.ext fun n => PowerSeries.coeff_mk n _ },
    fun v n => PowerSeries.coeff_mk n _⟩
  · change PowerSeries.coeff n (PowerSeries.mk fun n => (v + w) n) =
      PowerSeries.coeff n ((PowerSeries.mk fun n => v n) + PowerSeries.mk fun n => w n)
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, add_apply]
  · change PowerSeries.coeff n (PowerSeries.mk fun n => (a • v) n) =
      PowerSeries.coeff n ((HSeries.toPowerSeries a : PowerSeries ℂ) * PowerSeries.mk fun n => v n)
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, smul_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [PowerSeries.coeff_mk, smul_eq_mul]

end SeriesModule

/-! ### The vector space `ℂ ℒ_M` and the module `ℂ ℒ_M[[h]]` -/

section LinkSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The isotopy classes of framed links form a basis of the first component: the class `c` is the
basis vector `Finsupp.single c 1`. -/
theorem exists_basis_fst :
    ∃ b : Module.Basis (LinkClass I M) ℂ (linkSpaceSeries I M).1,
      ∀ c, b c = Finsupp.single c 1 :=
  ⟨(Finsupp.basisSingleOne : Module.Basis (LinkClass I M) ℂ (LinkClass I M →₀ ℂ)),
    fun c => congrFun Finsupp.coe_basisSingleOne c⟩

/-- The dimension of the first component is the number of isotopy classes of framed links. -/
theorem rank_fst : Module.rank ℂ (linkSpaceSeries I M).1 = Cardinal.mk (LinkClass I M) :=
  (rank_finsupp_self (R := ℂ) (LinkClass I M)).trans (Cardinal.lift_uzero _)

/-- The universal property of the free vector space: every map from the isotopy classes of framed
links to a complex vector space extends to exactly one linear map on the first component. -/
theorem existsUnique_linearMap_fst {W : Type*} [AddCommGroup W] [Module ℂ W]
    (φ : LinkClass I M → W) :
    ∃! f : (linkSpaceSeries I M).1 →ₗ[ℂ] W, ∀ c, f (Finsupp.single c 1) = φ c := by
  change ∃! f : (LinkClass I M →₀ ℂ) →ₗ[ℂ] W, ∀ c, f (Finsupp.single c 1) = φ c
  refine ⟨Finsupp.linearCombination ℂ φ, fun c => ?_, fun g hg => Finsupp.lhom_ext fun c a => ?_⟩
  · rw [Finsupp.linearCombination_single, one_smul]
  · rw [← Finsupp.smul_single_one c a, map_smul, map_smul, hg,
      Finsupp.linearCombination_single, one_smul]

/-- The empty link gives a basis vector: the first component is not zero, whatever `M` is. -/
theorem single_mk_empty_ne_zero [IsManifold I ∞ M] [T2Space M] :
    (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) ∅) 1 :
      (linkSpaceSeries I M).1) ≠ 0 :=
  Finsupp.single_ne_zero.2 one_ne_zero

variable {I M}

/-- Two framed links give the same basis vector exactly when they are isotopic. -/
theorem single_mk_eq_single_mk_iff {L L' : FramedLink I M} :
    (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1 :
        (linkSpaceSeries I M).1) =
      Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L') 1 ↔ L.IsotopicB L' :=
  (Finsupp.single_left_injective one_ne_zero).eq_iff.trans
    FramedLinkSanity.linkClass_mk_eq_mk_iff

/-- The basis vectors of a non-empty framed link and of the empty link are different, and no
multiple of one is the other. -/
theorem single_mk_ne_smul_single_mk_empty [T2Space M] [IsManifold I ∞ M] {L : FramedLink I M}
    (hL : L ≠ ∅) (a : ℂ) :
    (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1 :
        (linkSpaceSeries I M).1) ≠
      a • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) ∅) 1 := by
  have hne : (Quotient.mk (FramedLink.isotopySetoid I M) L : LinkClass I M) ≠
      Quotient.mk (FramedLink.isotopySetoid I M) ∅ := fun h =>
    hL (FramedLinkSanity.linkClass_mk_eq_mk_empty_iff.1 h)
  intro h
  have h1 := DFunLike.congr_fun h (Quotient.mk (FramedLink.isotopySetoid I M) L)
  change (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) (1 : ℂ))
      (Quotient.mk (FramedLink.isotopySetoid I M) L) =
    (a • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) ∅) (1 : ℂ))
      (Quotient.mk (FramedLink.isotopySetoid I M) L) at h1
  rw [Finsupp.single_eq_same, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero] at h1
  exact one_ne_zero h1

variable (I M)

/-- Setting `h = 0` in the second component gives the first component back: the constant
coefficient is a map of the second component onto the first, it turns the action of a series
into multiplication by its constant coefficient, and its kernel is the image of multiplication
by `h`. -/
theorem exists_constantCoeff :
    ∃ ε : (linkSpaceSeries I M).2 →+ (linkSpaceSeries I M).1, Function.Surjective ε ∧
      (∀ (a : HSeries) (v : (linkSpaceSeries I M).2),
        ε (a • v) = PowerSeries.constantCoeff (HSeries.toPowerSeries a) • ε v) ∧
      ∀ v : (linkSpaceSeries I M).2, ε v = 0 ↔
        ∃ w : (linkSpaceSeries I M).2, v = HSeries.h • w := by
  change ∃ ε : SeriesModule (LinkSpace I M) →+ LinkSpace I M, Function.Surjective ε ∧
    (∀ (a : HSeries) (v : SeriesModule (LinkSpace I M)),
      ε (a • v) = PowerSeries.constantCoeff (HSeries.toPowerSeries a) • ε v) ∧
    ∀ v : SeriesModule (LinkSpace I M), ε v = 0 ↔ ∃ w : SeriesModule (LinkSpace I M),
      v = HSeries.h • w
  refine ⟨⟨⟨fun v => v 0, rfl⟩, fun _ _ => rfl⟩, fun x => ⟨fun n => if n = 0 then x else 0, rfl⟩,
    fun a v => SeriesModule.smul_apply_zero a v, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · refine ⟨fun n => v (n + 1), SeriesModule.ext fun n => ?_⟩
    cases n with
    | zero => exact hv.trans (SeriesModule.h_smul_apply_zero (V := LinkSpace I M) _).symm
    | succ n =>
      exact (SeriesModule.h_smul_apply_succ (V := LinkSpace I M) (fun n => v (n + 1)) n).symm
  · rintro ⟨w, rfl⟩
    exact SeriesModule.h_smul_apply_zero w

/-- The elements of the second component are the formal power series with coefficients in the
first: every sequence of vectors of the first component is the sequence of coefficients of
exactly one element of the second. -/
theorem existsUnique_snd_apply_eq (f : ℕ → (linkSpaceSeries I M).1) :
    ∃! v : (linkSpaceSeries I M).2, ∀ n, v n = f n :=
  SeriesModule.existsUnique_apply_eq (V := LinkSpace I M) f

/-- The second component has no `h`-torsion. -/
theorem h_smul_injective_snd (v w : (linkSpaceSeries I M).2)
    (hvw : HSeries.h • v = HSeries.h • w) : v = w :=
  SeriesModule.h_smul_injective (V := LinkSpace I M) v w hvw

/-- Multiplication by `h` shifts the coefficients of a series of the second component: the
coefficient of `hⁿ⁺¹` in `h • v` is the coefficient of `hⁿ` in `v`. -/
theorem h_smul_snd_apply_succ (v : (linkSpaceSeries I M).2) (n : ℕ) :
    (HSeries.h • v) (n + 1) = v n :=
  SeriesModule.h_smul_apply_succ (V := LinkSpace I M) v n

/-- The action on the second component is continuous in the scalar for the `h`-adic topology of
`ℂ[[h]]`: the coefficients of `a • v` below `n` depend only on `a` modulo `hⁿ`, so the series
`a` for which they all vanish form an open set. -/
theorem isOpen_setOf_smul_snd_apply_eq_zero (v : (linkSpaceSeries I M).2) (n : ℕ) :
    IsOpen {a : HSeries | ∀ m < n, (a • v) m = 0} := by
  refine isOpen_iff_mem_nhds.2 fun a ha => (HSeries.hasBasis_nhds a).mem_iff.2 ⟨n, trivial, ?_⟩
  intro b hb m hm
  have hb' : ∀ i < n, PowerSeries.coeff i (HSeries.toPowerSeries b) =
      PowerSeries.coeff i (HSeries.toPowerSeries a) := fun i hi => by
    have h0 := (HSeries.h_pow_dvd_iff.1 hb) i hi
    rw [map_sub, map_sub, sub_eq_zero] at h0
    exact h0
  have e : (b • v) m = (a • v) m := by
    change ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        PowerSeries.coeff p.1 (HSeries.toPowerSeries b) • (v : SeriesModule (LinkSpace I M)) p.2 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        PowerSeries.coeff p.1 (HSeries.toPowerSeries a) • (v : SeriesModule (LinkSpace I M)) p.2
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : p.1 < n := lt_of_le_of_lt
      (Finset.HasAntidiagonal.mem_antidiagonal.1 hp ▸ Nat.le_add_right _ _) hm
    rw [hb' p.1 hp1]
  exact e.trans (ha m hm)

/-- The `h`-adic topology of the ring of scalars is not discrete, and the second component has
no torsion for the powers of `h`: the series `a` of `ℂ[[h]]` with `a • v = 0` do not form an open
set when `v` is not zero, because every neighbourhood of `0` contains a power of `h`. -/
theorem not_isOpen_setOf_smul_snd_eq_zero {v : (linkSpaceSeries I M).2} (hv : v ≠ 0) :
    ¬ IsOpen {a : HSeries | a • v = 0} := by
  intro ho
  have h0 : (0 : HSeries) ∈ {a : HSeries | a • v = 0} := zero_smul _ v
  obtain ⟨n, -, hn⟩ := (HSeries.hasBasis_nhds 0).mem_iff.1 (ho.mem_nhds h0)
  have hmem : HSeries.h ^ n ∈ {a : HSeries | a • v = 0} := hn (by simp)
  have key : ∀ k : ℕ, HSeries.h ^ k • v = 0 → v = 0 := by
    intro k
    induction k with
    | zero => intro h1; rwa [pow_zero, one_smul] at h1
    | succ k ih =>
      intro h1
      refine ih (h_smul_injective_snd I M _ 0 ?_)
      rw [smul_zero, ← mul_smul, ← pow_succ']
      exact h1
  exact hv (key n hmem)

end LinkSpace

/-! ### Examples -/

/-- The real line has no framed link but the empty one, so its first component is the line
spanned by the empty link. -/
theorem finrank_fst_real : Module.finrank ℂ (linkSpaceSeries 𝓘(ℝ, ℝ) ℝ).1 = 1 := by
  have : Unique (LinkClass 𝓘(ℝ, ℝ) ℝ) :=
    ⟨⟨Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, ℝ) ℝ) ∅⟩,
      FramedLinkSanity.linkClass_eq_mk_empty_of_real⟩
  exact (Module.finrank_finsupp_self (R := ℂ) (ι := LinkClass 𝓘(ℝ, ℝ) ℝ)).trans
    Fintype.card_unique

/-- In the thickened plane the stacks of `n` cylinders are pairwise non-isotopic, so the first
component is not finite-dimensional. -/
theorem not_finite_fst_thickenedPlane :
    ¬ Module.Finite ℂ (linkSpaceSeries (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)).1 := by
  intro hfin
  have hinf := FramedLinkSanity.infinite_linkClass_thickenedPlane
  have hlt := Module.rank_lt_aleph0 ℂ (linkSpaceSeries (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)).1
  rw [rank_fst] at hlt
  exact (Cardinal.aleph0_le_mk _).not_gt hlt

/-- In `ℝ³` the annuli around the unit circle with different numbers of full twists are pairwise
non-isotopic, so the first component is not finite-dimensional. -/
theorem not_finite_fst_euclidean :
    ¬ Module.Finite ℂ
      (linkSpaceSeries 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).1 := by
  intro hfin
  obtain ⟨f, hf, -⟩ := FramedLinkSanity.exists_injective_linkClass_twistedAnnulus
  have hinf : Infinite (LinkClass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
    Infinite.of_injective f hf
  have hlt := Module.rank_lt_aleph0 ℂ
    (linkSpaceSeries 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).1
  rw [rank_fst] at hlt
  exact (Cardinal.aleph0_le_mk _).not_gt hlt

/-- The 3-sphere, the unit sphere of `ℝ⁴`, is a compact 3-manifold as in the source; the empty
link spans a line in its first component. -/
theorem single_mk_empty_ne_zero_sphere :
    (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∅) 1 :
      (linkSpaceSeries (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).1) ≠ 0 :=
  single_mk_empty_ne_zero _ _

end Skein
