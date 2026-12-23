/-
Tests for the Kauffman bracket skein module of formal power series of framed links.
-/
import Canon.Skein.SeriesSkeinModule
import Canon.Skein.LinkSpaceSeries.Sanity
import Canon.Skein.Module.Relation
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.RealLine

/-!
# Tests for the Kauffman bracket skein module `K(M)` over `ℂ[[h]]`
-/

namespace Skein

open scoped Manifold ContDiff Topology
open Filter

/-! ### The unit `t = e^{h/4}` -/

namespace HSeries

/-- The coefficients of `e^{ch}`: the coefficient of `hⁿ` is `cⁿ / n!`. -/
theorem coeff_exp (c : ℂ) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries (exp c)) = c ^ n / (n.factorial : ℂ) := by
  change PowerSeries.coeff n (PowerSeries.rescale c (PowerSeries.exp ℂ)) = _
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

/-- The coefficients of `t = e^{h/4}`: the coefficient of `hⁿ` is `(1/4)ⁿ / n!`. -/
theorem coeff_t (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries (t : HSeries)) = (1 / 4 : ℂ) ^ n / (n.factorial : ℂ) :=
  coeff_exp _ n

/-- The series `t` begins `1 + h/4 + ⋯`. -/
theorem coeff_one_t : PowerSeries.coeff 1 (toPowerSeries (t : HSeries)) = 1 / 4 := by
  rw [coeff_t]
  norm_num

/-- The constant coefficient of `t` is `1`. -/
theorem constantCoeff_t : PowerSeries.constantCoeff (toPowerSeries (t : HSeries)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_t]
  norm_num

/-- The inverse of `t` is the series `e^{-h/4}`. -/
theorem coeff_t_inv (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries ((t⁻¹ : HSeriesˣ) : HSeries)) =
      (-(1 / 4) : ℂ) ^ n / (n.factorial : ℂ) :=
  coeff_exp _ n

/-- The constant coefficient of `t⁻¹` is `1`. -/
theorem constantCoeff_t_inv :
    PowerSeries.constantCoeff (toPowerSeries ((t⁻¹ : HSeriesˣ) : HSeries)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_t_inv]
  norm_num

/-- The fourth power of `t` is the exponential series `e^h`. -/
theorem t_pow_four : toPowerSeries ((t : HSeries) ^ 4) = PowerSeries.exp ℂ := by
  change (PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ)) ^ 4 = PowerSeries.exp ℂ
  rw [← map_pow, PowerSeries.exp_pow_eq_rescale_exp, ← RingHom.comp_apply,
    ← PowerSeries.rescale_mul]
  norm_num

/-- The powers of `t`: `tᵏ = e^{kh/4}`. -/
theorem toPowerSeries_t_pow (k : ℕ) :
    toPowerSeries ((t : HSeries) ^ k) = PowerSeries.rescale ((k : ℂ) / 4) (PowerSeries.exp ℂ) := by
  change (PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ)) ^ k = _
  rw [← map_pow, PowerSeries.exp_pow_eq_rescale_exp, ← RingHom.comp_apply,
    ← PowerSeries.rescale_mul, mul_one_div]

/-- The powers of `t⁻¹`: `t⁻ᵏ = e^{-kh/4}`. -/
theorem toPowerSeries_t_inv_pow (k : ℕ) :
    toPowerSeries (((t⁻¹ : HSeriesˣ) : HSeries) ^ k) =
      PowerSeries.rescale (-((k : ℂ) / 4)) (PowerSeries.exp ℂ) := by
  change (PowerSeries.rescale (-(1 / 4) : ℂ) (PowerSeries.exp ℂ)) ^ k = _
  rw [← map_pow, PowerSeries.exp_pow_eq_rescale_exp, ← RingHom.comp_apply,
    ← PowerSeries.rescale_mul, mul_neg, mul_one_div]

/-- The unit `t` is the series `t` of `Kauffman.seriesT`, which is given there as a Hahn series
with exponents in `ℕ`. -/
theorem toPowerSeries_seriesT :
    HahnSeries.toPowerSeries (Kauffman.seriesT : HahnSeries ℕ ℂ) = toPowerSeries (t : HSeries) :=
  RingEquiv.apply_symm_apply _ _

/-- The series `t` is not a constant: `t ≠ 1`. -/
theorem t_ne_one : t ≠ 1 := by
  intro h1
  have h2 := coeff_one_t
  rw [h1] at h2
  change PowerSeries.coeff 1 (1 : PowerSeries ℂ) = 1 / 4 at h2
  rw [PowerSeries.coeff_one] at h2
  norm_num at h2

end HSeries

/-! ### Constant series and the `h`-adic topology of `V[[h]]` -/

namespace SeriesModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [Module ℂ V] in
/-- The constant coefficient of the constant series of `x` is `x`. -/
theorem const_apply_zero (x : V) : const x 0 = x :=
  if_pos rfl

omit [Module ℂ V] in
/-- The higher coefficients of the constant series of `x` vanish. -/
theorem const_apply_succ (x : V) (n : ℕ) : const x (n + 1) = 0 :=
  if_neg (Nat.succ_ne_zero n)

omit [Module ℂ V] in
/-- Different vectors have different constant series. -/
theorem const_injective : Function.Injective (const : V → SeriesModule V) := fun x y hxy => by
  rw [← const_apply_zero x, ← const_apply_zero y, hxy]

omit [Module ℂ V] in
/-- The constant series of a sum is the sum of the constant series. -/
theorem const_add (x y : V) : const (x + y) = const x + const y := by
  refine SeriesModule.ext fun n => ?_
  cases n with
  | zero => rfl
  | succ n => exact (add_zero (0 : V)).symm

/-- A constant of `ℂ[[h]]` times the constant series of `x` is the constant series of the
multiple of `x`. -/
theorem smul_const_of_eq_C (c : ℂ) (a : HSeries) (ha : HSeries.toPowerSeries a = PowerSeries.C c)
    (x : V) : a • const x = const (c • x) := by
  refine SeriesModule.ext fun n => ?_
  rw [smul_apply_of_eq_C c a ha]
  cases n with
  | zero => rw [const_apply_zero, const_apply_zero]
  | succ n => rw [const_apply_succ, const_apply_succ, smul_zero]

/-- The coefficients of `hⁿ • u`: multiplication by `hⁿ` shifts the coefficients by `n`. -/
theorem h_pow_smul_apply (n : ℕ) (u : SeriesModule V) (m : ℕ) :
    (HSeries.h ^ n • u) m = if m < n then 0 else u (m - n) := by
  induction n generalizing m with
  | zero => rw [pow_zero, one_smul, if_neg (Nat.not_lt_zero m), Nat.sub_zero]
  | succ n ih =>
    rw [pow_succ', mul_smul]
    cases m with
    | zero => rw [h_smul_apply_zero, if_pos (Nat.succ_pos n)]
    | succ m =>
      rw [h_smul_apply_succ, ih, Nat.succ_sub_succ]
      simp only [Nat.succ_lt_succ_iff]

/-- A series lies in `v + hⁿ V[[h]]` exactly when its coefficients below `n` are those of `v`. -/
theorem exists_eq_add_h_pow_smul_iff {n : ℕ} {v w : SeriesModule V} :
    (∃ u : SeriesModule V, w = v + HSeries.h ^ n • u) ↔ ∀ m < n, w m = v m := by
  constructor
  · rintro ⟨u, rfl⟩ m hm
    rw [add_apply, h_pow_smul_apply, if_pos hm, add_zero]
  · intro hw
    let u : SeriesModule V := fun m => w (m + n) - v (m + n)
    refine ⟨u, SeriesModule.ext fun m => ?_⟩
    have e := h_pow_smul_apply n u m
    by_cases hm : m < n
    · rw [if_pos hm] at e
      calc w m = v m + 0 := (hw m hm).trans (add_zero _).symm
        _ = v m + (HSeries.h ^ n • u) m := by rw [e]
    · rw [if_neg hm] at e
      have e2 : u (m - n) = w m - v m := by
        change w (m - n + n) - v (m - n + n) = w m - v m
        rw [Nat.sub_add_cancel (not_lt.1 hm)]
      calc w m = v m + (w m - v m) := (add_sub_cancel _ _).symm
        _ = v m + (HSeries.h ^ n • u) m := by rw [e, e2]

/-- Every series is its constant coefficient plus a multiple of `h`. -/
theorem exists_eq_const_add_h_smul (v : SeriesModule V) :
    ∃ u : SeriesModule V, v = const (v 0) + HSeries.h • u := by
  have key : ∀ m < 1, v m = const (v 0) m := fun m hm => by
    obtain rfl : m = 0 := by omega
    exact (const_apply_zero (v 0)).symm
  obtain ⟨u, hu⟩ := exists_eq_add_h_pow_smul_iff.2 key
  exact ⟨u, hu.trans (by rw [pow_one])⟩

/-- The `h`-adic topology of `V[[h]]`: for each series `v` the sets `v + hⁿ V[[h]]`, `n ≥ 0`,
form a basis of neighbourhoods of `v`. -/
theorem hasBasis_nhds (v : SeriesModule V) :
    (𝓝 v).HasBasis (fun _ : ℕ => True) fun n => {w | ∃ u, w = v + HSeries.h ^ n • u} := by
  have key := AddGroupFilterBasis.nhds_hasBasis
    ((Ideal.span {HSeries.h}).ringFilterBasis.moduleFilterBasis
      ((Ideal.span {HSeries.h}).adic_module_basis (SeriesModule V))).toAddGroupFilterBasis v
  have hmem : ∀ (n : ℕ) (y : SeriesModule V),
      y ∈ ((Ideal.span {HSeries.h}) ^ n • ⊤ : Submodule HSeries (SeriesModule V)) ↔
        ∃ u, y = HSeries.h ^ n • u := fun n y => by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨u, _, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, Submodule.mem_top, hu.symm⟩⟩
  refine key.to_hasBasis ?_ ?_
  · rintro U ⟨n, rfl⟩
    refine ⟨n, trivial, ?_⟩
    rintro w ⟨u, rfl⟩
    exact ⟨HSeries.h ^ n • u, (hmem n _).2 ⟨u, rfl⟩, rfl⟩
  · intro n _
    refine ⟨((Ideal.span {HSeries.h}) ^ n • ⊤ : Submodule HSeries (SeriesModule V)), ⟨n, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨u, rfl⟩ := (hmem n y).1 hy
    exact ⟨u, rfl⟩

/-- The `h`-adic topology is the topology of convergence of each coefficient: a series lies in
the closure of a set exactly when the set contains series with the same coefficients up to any
given order. -/
theorem mem_closure_iff {S : Set (SeriesModule V)} {v : SeriesModule V} :
    v ∈ closure S ↔ ∀ n : ℕ, ∃ w ∈ S, ∀ m < n, w m = v m := by
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds v)]
  constructor
  · intro hv n
    obtain ⟨w, hwS, hw⟩ := hv n trivial
    exact ⟨w, hwS, exists_eq_add_h_pow_smul_iff.1 hw⟩
  · intro hv n _
    obtain ⟨w, hwS, hw⟩ := hv n
    exact ⟨w, hwS, exists_eq_add_h_pow_smul_iff.2 hw⟩

/-- Points of `V[[h]]` are closed: a series all of whose coefficients up to any order vanish is
zero. -/
theorem isClosed_singleton_zero : IsClosed ({0} : Set (SeriesModule V)) := by
  rw [← closure_subset_iff_isClosed]
  intro v hv
  rw [mem_closure_iff] at hv
  refine SeriesModule.ext fun m => ?_
  obtain ⟨w, hw, hwm⟩ := hv (m + 1)
  rw [Set.mem_singleton_iff] at hw
  rw [← hwm m (Nat.lt_succ_self m), hw]

/-- The topology is not discrete when `V` is not zero: the series `hⁿ x` tend to `0`. -/
theorem tendsto_h_pow_smul (u : SeriesModule V) :
    Tendsto (fun n : ℕ => HSeries.h ^ n • u) atTop (𝓝 0) := by
  refine (hasBasis_nhds 0).tendsto_right_iff.2 fun n _ => ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  refine exists_eq_add_h_pow_smul_iff.2 fun k hk => ?_
  rw [h_pow_smul_apply, if_pos (lt_of_lt_of_le hk hm), zero_apply]

/-- A complex linear map from `V` to `ℂ[[h]]`, given by its coefficients `γ i : V → ℂ`, extends
to a `ℂ[[h]]`-linear map from `V[[h]]` to `ℂ[[h]]`: the series `∑ vₙ hⁿ` goes to the series whose
coefficient of `hᵐ` is `∑_{i + n = m} γ i (vₙ)`. -/
theorem exists_linearMap_coeff (γ : ℕ → V →ₗ[ℂ] ℂ) :
    ∃ Φ : SeriesModule V →ₗ[HSeries] HSeries, ∀ (v : SeriesModule V) (m : ℕ),
      PowerSeries.coeff m (HSeries.toPowerSeries (Φ v)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, γ p.1 (v p.2) := by
  refine ⟨{ toFun := fun v => (PowerSeries.mk fun m =>
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, γ p.1 (v p.2) : PowerSeries ℂ)
            map_add' := fun v w => PowerSeries.ext fun m => ?_
            map_smul' := fun a v => PowerSeries.ext fun m => ?_ },
    fun v m => ?_⟩
  · change PowerSeries.coeff m (PowerSeries.mk fun m =>
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, γ p.1 ((v + w) p.2)) =
      PowerSeries.coeff m ((PowerSeries.mk fun m =>
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, γ p.1 (v p.2)) + PowerSeries.mk fun m =>
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, γ p.1 (w p.2))
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [add_apply, map_add]
  · change PowerSeries.coeff m (PowerSeries.mk fun m =>
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, γ p.1 ((a • v) p.2)) =
      PowerSeries.coeff m (HSeries.toPowerSeries a * PowerSeries.mk fun m =>
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, γ p.1 (v p.2))
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk, smul_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum,
      Finset.sum_sigma']
    apply Finset.sum_nbij' (fun ⟨⟨i, _n⟩, ⟨j, k⟩⟩ ↦ ⟨(j, i + k), (i, k)⟩)
      (fun ⟨⟨j, _l⟩, ⟨i, k⟩⟩ ↦ ⟨(i, j + k), (j, k)⟩) <;>
      aesop (add simp [add_assoc, add_comm, add_left_comm, mul_assoc, mul_comm, mul_left_comm])
  · change PowerSeries.coeff m (PowerSeries.mk fun m =>
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, γ p.1 (v p.2)) = _
    rw [PowerSeries.coeff_mk]

end SeriesModule

/-! ### The module `K(M)` -/

namespace seriesSkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-- The submodule `S(M)` of relations is closed in the `h`-adic topology. -/
theorem isClosed_seriesSkeinSubmodule :
    IsClosed (seriesSkeinSubmodule o : Set (SeriesModule (LinkSpace I M))) := by
  unfold seriesSkeinSubmodule
  rw [Submodule.coe_sInf]
  exact isClosed_biInter fun S hS => hS.1

/-- The submodule `S(M)` contains the skein relations and the framing relations. -/
theorem seriesSkeinRelators_subset :
    seriesSkeinRelators o ⊆ (seriesSkeinSubmodule o : Set (SeriesModule (LinkSpace I M))) :=
  fun _ hx => Submodule.mem_sInf.2 fun _ hS => hS.2 hx

/-- Every element of `K(M)` is the class of a formal power series of framed links. -/
theorem mk_surjective : Function.Surjective (mk o) :=
  Submodule.mkQ_surjective _

/-- The class of a series vanishes exactly when the series lies in `S(M)`. -/
theorem mk_eq_zero_iff {v : SeriesModule (LinkSpace I M)} :
    mk o v = 0 ↔ v ∈ seriesSkeinSubmodule o :=
  Submodule.Quotient.mk_eq_zero _

variable {o}

/-- The skein relation in `K(M)`: `[L] + t [L₀] + t⁻¹ [L∞] = 0` for a skein triple. -/
theorem mk_skeinTriple {L L0 Li : FramedLink I M} (h : IsSkeinTriple o L L0 Li) :
    mk o (linkSeries L) + (HSeries.t : HSeries) • mk o (linkSeries L0) +
      ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) • mk o (linkSeries Li) = 0 := by
  rw [← map_smul, ← map_smul, ← map_add, ← map_add, mk_eq_zero_iff]
  exact seriesSkeinRelators_subset o (Or.inl ⟨L, L0, Li, h, rfl⟩)

/-- The framing relation in `K(M)`: `[L ⊔ O] = -(t² + t⁻²) [L]` for the union of a framed link
with a trivial framed knot. -/
theorem mk_trivialUnion {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    mk o (linkSeries L') =
      -(((HSeries.t : HSeries) ^ 2 + ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) ^ 2) •
        mk o (linkSeries L)) := by
  rw [eq_neg_iff_add_eq_zero, ← map_smul, ← map_add, mk_eq_zero_iff]
  exact seriesSkeinRelators_subset o (Or.inr ⟨L, L', h, rfl⟩)

variable (o)

/-- The constant series of a relation of the Kauffman bracket skein module at `A = -1` is a
multiple of `h` in `K(M)`. -/
theorem exists_mk_const_eq_h_smul {r : LinkSpace I M} (hr : r ∈ skeinSubmodule o ℂ (-1)) :
    ∃ y : seriesSkeinModule o, mk o (SeriesModule.const r) = HSeries.h • y := by
  have hdvd : ∀ a : HSeries, PowerSeries.constantCoeff (HSeries.toPowerSeries a) = 0 →
      ∃ b : HSeries, a = HSeries.h * b := fun a ha => PowerSeries.X_dvd_iff.2 ha
  obtain ⟨a, ha⟩ := hdvd (1 - (HSeries.t : HSeries)) (by
    rw [map_sub, map_sub, map_one, map_one, HSeries.constantCoeff_t, sub_self])
  obtain ⟨b, hb⟩ := hdvd (1 - ((HSeries.t⁻¹ : HSeriesˣ) : HSeries)) (by
    rw [map_sub, map_sub, map_one, map_one, HSeries.constantCoeff_t_inv, sub_self])
  obtain ⟨d, hd⟩ := hdvd (1 + 1 - ((HSeries.t : HSeries) ^ 2 +
      ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) ^ 2)) (by
    rw [map_sub, map_sub, map_add, map_add, map_one, map_one, map_add, map_add, map_pow, map_pow,
      map_pow, map_pow, HSeries.constantCoeff_t, HSeries.constantCoeff_t_inv]
    norm_num)
  induction hr using Submodule.span_induction with
  | mem r hr =>
    rcases (SkeinModule.mem_skeinRelators o ℂ (-1)).1 hr with
      ⟨Lp, L0, Li, hT, hx⟩ | ⟨L, L', hT, hx⟩
    · have hx' : r = Finsupp.single (SkeinModule.classOf Lp) 1 +
          Finsupp.single (SkeinModule.classOf L0) 1 +
          Finsupp.single (SkeinModule.classOf Li) 1 := by
        rw [hx]
        simp [sub_eq_add_neg]
      refine ⟨a • mk o (linkSeries L0) + b • mk o (linkSeries Li), ?_⟩
      rw [hx', SeriesModule.const_add, SeriesModule.const_add]
      change mk o (linkSeries Lp + linkSeries L0 + linkSeries Li) = _
      rw [map_add, map_add, smul_add, smul_smul, smul_smul, ← ha, ← hb, sub_smul, sub_smul,
        one_smul, one_smul, ← sub_eq_zero, ← mk_skeinTriple hT]
      abel
    · have hx' : r = Finsupp.single (SkeinModule.classOf L') 1 +
          (Finsupp.single (SkeinModule.classOf L) 1 +
            Finsupp.single (SkeinModule.classOf L) 1) := by
        rw [hx]
        simp [add_smul]
      refine ⟨d • mk o (linkSeries L), ?_⟩
      rw [hx', SeriesModule.const_add, SeriesModule.const_add]
      change mk o (linkSeries L' + (linkSeries L + linkSeries L)) = _
      rw [map_add, map_add, smul_smul, ← hd, sub_smul, add_smul, one_smul, mk_trivialUnion hT]
      abel
  | zero =>
    refine ⟨0, ?_⟩
    have e : SeriesModule.const (0 : LinkSpace I M) = 0 :=
      SeriesModule.ext fun n => by cases n <;> rfl
    rw [e, map_zero, smul_zero]
  | add x y _ _ hx hy =>
    obtain ⟨y1, h1⟩ := hx
    obtain ⟨y2, h2⟩ := hy
    exact ⟨y1 + y2, by rw [SeriesModule.const_add, map_add, h1, h2, smul_add]⟩
  | smul c x _ hx =>
    obtain ⟨y1, h1⟩ := hx
    let a' : HSeries := (PowerSeries.C c : PowerSeries ℂ)
    refine ⟨a' • y1, ?_⟩
    rw [← SeriesModule.smul_const_of_eq_C c a' rfl, map_smul, h1, smul_comm]

/-- The module `K(M)` is separated for the `h`-adic topology: an element which is divisible by
every power of `h` is zero.  This is what the closure of the submodule of relations is for. -/
theorem eq_zero_of_forall_exists_h_pow_smul (x : seriesSkeinModule o)
    (hx : ∀ n : ℕ, ∃ y : seriesSkeinModule o, x = HSeries.h ^ n • y) : x = 0 := by
  obtain ⟨v, rfl⟩ := mk_surjective o x
  have hv : v ∈ closure (seriesSkeinSubmodule o : Set (SeriesModule (LinkSpace I M))) := by
    refine SeriesModule.mem_closure_iff.2 fun n => ?_
    obtain ⟨y, hy⟩ := hx n
    obtain ⟨u, rfl⟩ := mk_surjective o y
    have hmem : v - HSeries.h ^ n • u ∈ seriesSkeinSubmodule o := by
      rw [← mk_eq_zero_iff, map_sub, map_smul, hy, sub_self]
    refine ⟨v - HSeries.h ^ n • u, hmem, fun m hm => ?_⟩
    have e := SeriesModule.h_pow_smul_apply n u m
    rw [if_pos hm] at e
    calc (v - HSeries.h ^ n • u) m = v m - (HSeries.h ^ n • u) m := rfl
      _ = v m := by rw [e, sub_zero]
  rw [(isClosed_seriesSkeinSubmodule o).closure_eq] at hv
  exact (mk_eq_zero_iff o).2 hv

/-- **Setting `h = 0`.**  At `h = 0` the series `t` becomes `1` and the relations become those
of the Kauffman bracket skein module at `A = -1`: there is an additive map of `K(M)` onto
`Skein.SkeinModule o ℂ (-1)` which turns the action of a power series into multiplication by its
constant coefficient, sends the class of a framed link to the class of that link, and whose
kernel is `h K(M)`.  So `K(M) / h K(M)` is the Kauffman bracket skein module at `A = -1`. -/
theorem exists_specialization :
    ∃ ρ : seriesSkeinModule o →+ SkeinModule o ℂ (-1), Function.Surjective ρ ∧
      (∀ (a : HSeries) (x : seriesSkeinModule o),
        ρ (a • x) = PowerSeries.constantCoeff (HSeries.toPowerSeries a) • ρ x) ∧
      (∀ L : FramedLink I M, ρ (mk o (linkSeries L)) = SkeinModule.mk o ℂ (-1) L) ∧
      ∀ x : seriesSkeinModule o, ρ x = 0 ↔ ∃ y : seriesSkeinModule o, x = HSeries.h • y := by
  let σ : HSeries →+* ℂ := PowerSeries.constantCoeff.comp HSeries.toPowerSeries
  let ρ₀ : SeriesModule (LinkSpace I M) →ₛₗ[σ] SkeinModule o ℂ (-1) :=
    { toFun := fun v => SkeinModule.ofFree o ℂ (-1) (v 0)
      map_add' := fun v w => map_add (SkeinModule.ofFree o ℂ (-1)) (v 0) (w 0)
      map_smul' := fun a v => by
        have e := SeriesModule.smul_apply_zero a v
        change SkeinModule.ofFree o ℂ (-1) ((a • v) 0) = σ a • SkeinModule.ofFree o ℂ (-1) (v 0)
        rw [e, map_smul]
        rfl }
  have hρ₀ : ∀ v, ρ₀ v = SkeinModule.ofFree o ℂ (-1) (v 0) := fun _ => rfl
  have hlink : ∀ L : FramedLink I M, ρ₀ (linkSeries L) = SkeinModule.mk o ℂ (-1) L := fun L => by
    rw [hρ₀]
    change SkeinModule.ofFree o ℂ (-1) (SeriesModule.const _ 0) = _
    rw [SeriesModule.const_apply_zero]
    rfl
  have hσh : σ HSeries.h = 0 := by
    change PowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℂ) = 0
    exact PowerSeries.constantCoeff_X
  have hσt : σ (HSeries.t : HSeries) = 1 := HSeries.constantCoeff_t
  have hσt' : σ ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) = 1 := HSeries.constantCoeff_t_inv
  let N : Submodule HSeries (SeriesModule (LinkSpace I M)) := LinearMap.ker ρ₀
  have hN : seriesSkeinSubmodule o ≤ N := by
    refine sInf_le ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro v hv
      refine (SeriesModule.hasBasis_nhds v).mem_iff.2 ⟨1, trivial, ?_⟩
      rintro w ⟨u, rfl⟩ hw
      refine hv ?_
      have e : ρ₀ (v + HSeries.h ^ 1 • u) = ρ₀ v := by
        rw [map_add, map_smulₛₗ, map_pow, hσh, pow_one, zero_smul, add_zero]
      exact e.symm.trans hw
    · rintro x (⟨L, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
      · change ρ₀ _ = 0
        rw [map_add, map_add, map_smulₛₗ, map_smulₛₗ, hσt, hσt', one_smul, one_smul, hlink, hlink,
          hlink, SkeinModule.mk_skeinTriple o ℂ (-1) h]
        simp
      · change ρ₀ _ = 0
        rw [map_add, map_smulₛₗ, map_add, map_pow, map_pow, hσt, hσt', hlink, hlink,
          SkeinModule.mk_trivialUnion o ℂ (-1) h]
        simp
  let ρ : (SeriesModule (LinkSpace I M) ⧸ seriesSkeinSubmodule o) →ₛₗ[σ] SkeinModule o ℂ (-1) :=
    (seriesSkeinSubmodule o).liftQ ρ₀ hN
  refine ⟨ρ.toAddMonoidHom, fun y => ?_, fun a x => map_smulₛₗ ρ a x, fun L => hlink L,
    fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := SkeinModule.ofFree_surjective o ℂ (-1) y
    exact ⟨mk o (SeriesModule.const x), by
      change SkeinModule.ofFree o ℂ (-1) (SeriesModule.const x 0) = _
      rw [SeriesModule.const_apply_zero]⟩
  · obtain ⟨v, rfl⟩ := mk_surjective o x
    have hv0 : v 0 ∈ skeinSubmodule o ℂ (-1) := (Submodule.Quotient.mk_eq_zero _).1 hx
    obtain ⟨y, hy⟩ := exists_mk_const_eq_h_smul o hv0
    obtain ⟨u, hu⟩ := SeriesModule.exists_eq_const_add_h_smul v
    refine ⟨y + mk o u, ?_⟩
    calc mk o v = mk o (SeriesModule.const (v 0) + HSeries.h • u) := congrArg (mk o) hu
      _ = HSeries.h • (y + mk o u) := by rw [map_add, map_smul, hy, smul_add]
  · rintro ⟨y, rfl⟩
    exact (map_smulₛₗ ρ HSeries.h y).trans (by rw [hσh, zero_smul])

omit [IsManifold I ∞ M] in
/-- Two framed links give the same element of `ℂ ℒ_M[[h]]` exactly when they are isotopic. -/
theorem linkSeries_eq_iff {L L' : FramedLink I M} :
    linkSeries L = linkSeries L' ↔ L.IsotopicB L' := by
  constructor
  · intro h
    exact Quotient.exact
      (Finsupp.single_left_injective one_ne_zero (SeriesModule.const_injective h))
  · intro h
    unfold linkSeries
    rw [Quotient.sound h]

/-- **Comparison with the skein module over `ℂ[[h]]`.**  With `A = -t` the relations of `K(M)`
are those of the Kauffman bracket skein module with scalars `ℂ[[h]]`: there is a linear map from
`Skein.SkeinModule o ℂ[[h]] (-t)` to `K(M)` which sends the class of each framed link to the
class of that link. -/
theorem exists_linearMap_skeinModule :
    ∃ Λ : SkeinModule o HSeries (-HSeries.t) →ₗ[HSeries] seriesSkeinModule o,
      ∀ L : FramedLink I M, Λ (SkeinModule.mk o HSeries (-HSeries.t) L) = mk o (linkSeries L) := by
  refine ⟨SkeinModule.lift o HSeries (-HSeries.t) (fun L => mk o (linkSeries L))
    (fun L L' h => by rw [linkSeries_eq_iff.2 h]) (fun Lp L0 Li h => ?_) (fun L L' h => ?_),
    fun L => SkeinModule.lift_mk o HSeries (-HSeries.t) _ _ _ _ L⟩
  · have e := mk_skeinTriple h
    rw [inv_neg, Units.val_neg, Units.val_neg, neg_smul, neg_smul, ← neg_add,
      eq_neg_iff_add_eq_zero, ← add_assoc]
    exact e
  · rw [mk_trivialUnion h, inv_neg, Units.val_neg, Units.val_neg, neg_mul_neg, neg_mul_neg, pow_two,
      pow_two]

end seriesSkeinModule

/-! ### Examples -/

namespace seriesSkeinModule

/-- **The 3-sphere.**  The class of the empty link in `K(S³)` is not zero, for either orientation
of the sphere: at `h = 0` it goes to the class of the empty link in the skein module at
`A = -1`, which is free on that class. -/
theorem mk_empty_ne_zero_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    mk o (linkSeries ∅) ≠ 0 := by
  obtain ⟨ρ, -, -, hρ, -⟩ := exists_specialization o
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := ℂ) o (-1)
  intro h0
  have h1 := hρ ∅
  rw [h0, map_zero] at h1
  rw [← h1, map_zero] at he
  exact zero_ne_one he

/-- The class of the empty link in `K(ℝ³)` is not zero. -/
theorem mk_empty_ne_zero_euclidean :
    mk (Manifold.Orientation.euclidean 3) (linkSeries ∅) ≠ 0 := by
  obtain ⟨ρ, -, -, hρ, -⟩ := exists_specialization (Manifold.Orientation.euclidean 3)
  intro h0
  have h1 := hρ ∅
  rw [h0, map_zero] at h1
  have h2 := SkeinModule.bracket_mk (R := ℂ) (-1) ∅
  rw [← h1, map_zero, FramedLink.bracket_empty] at h2
  exact zero_ne_one h2

/-- **A skein triple of `ℝ³`.**  The kink, a framed knot of `ℝ³` with one crossing, and its two
smoothings form a skein triple, so their classes in `K(ℝ³)` satisfy the skein relation. -/
theorem mk_kink_add :
    mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.kink) +
      (HSeries.t : HSeries) • mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.kinkZero) +
      ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) •
        mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.kinkInfty) = 0 :=
  mk_skeinTriple Kink.isSkeinTriple_kink

/-- **The unknot.**  The round annulus is a trivial framed knot of `ℝ³`; its class in `K(ℝ³)` is
`-(t² + t⁻²)` times the class of the empty link. -/
theorem mk_roundRing :
    mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.roundRing) =
      -(((HSeries.t : HSeries) ^ 2 + ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) ^ 2) •
        mk (Manifold.Orientation.euclidean 3) (linkSeries ∅)) :=
  mk_trivialUnion Kink.isTrivialUnion_roundRing

/-- **The framing.**  The kink is the trivial framed knot with one more twist of the framing,
and in `K(ℝ³)` its class is `t³` times the class of the trivial framed knot: the skein relation
and the framing relation give `[kink] = -t (t² + t⁻²)² [∅] + t⁻¹ (t² + t⁻²) [∅]`, which is
`-t³ (t² + t⁻²) [∅]`. -/
theorem mk_kink :
    mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.kink) =
      (HSeries.t : HSeries) ^ 3 •
        mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.roundRing) := by
  have hinv : (HSeries.t : HSeries) * ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) = 1 :=
    HSeries.t.mul_inv
  have hInfty : mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.kinkInfty) =
      -(((HSeries.t : HSeries) ^ 2 + ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) ^ 2) •
        mk (Manifold.Orientation.euclidean 3) (linkSeries ∅)) := by
    rw [linkSeries_eq_iff.2 Kink.isotopic_kinkInfty]
    exact mk_roundRing
  have hZero : mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.kinkZero) =
      ((HSeries.t : HSeries) ^ 2 + ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) ^ 2) •
        ((HSeries.t : HSeries) ^ 2 + ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) ^ 2) •
          mk (Manifold.Orientation.euclidean 3) (linkSeries ∅) := by
    rw [linkSeries_eq_iff.2 Kink.isotopic_kinkZero, mk_trivialUnion Kink.isTrivialUnion_twoAnnuli,
      mk_trivialUnion Kink.isTrivialUnion_bigAnnulus, smul_neg, neg_neg]
  have hk' := eq_neg_of_add_eq_zero_left
    (show mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.kink) +
      ((HSeries.t : HSeries) • mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.kinkZero) +
      ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) •
        mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.kinkInfty)) = 0 by
      rw [← add_assoc]; exact mk_kink_add)
  rw [hk', mk_roundRing, hZero, hInfty, smul_neg, smul_neg, neg_inj]
  simp only [smul_smul]
  rw [← neg_smul, ← add_smul]
  congr 1
  linear_combination
    (((HSeries.t : HSeries) ^ 2 + ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) ^ 2) *
      ((HSeries.t⁻¹ : HSeriesˣ) : HSeries)) * hinv

/-- **The Kauffman bracket.**  The Kauffman bracket of framed links of `ℝ³`, taken at `A = -t`,
is defined on `K(ℝ³)`: there is a `ℂ[[h]]`-linear form on `K(ℝ³)` whose value at the class of
each framed link is the Kauffman bracket of that link. -/
theorem exists_bracket :
    ∃ Φ : seriesSkeinModule (Manifold.Orientation.euclidean 3) →ₗ[HSeries] HSeries,
      ∀ L, Φ (mk (Manifold.Orientation.euclidean 3) (linkSeries L)) =
        L.bracket (-HSeries.t) := by
  let o := Manifold.Orientation.euclidean 3
  let A : HSeriesˣ := -HSeries.t
  have hA : (A : HSeries) = -(HSeries.t : HSeries) := Units.val_neg _
  have hA' : ((A⁻¹ : HSeriesˣ) : HSeries) = -((HSeries.t⁻¹ : HSeriesˣ) : HSeries) := by
    change (((-HSeries.t)⁻¹ : HSeriesˣ) : HSeries) = _
    rw [inv_neg, Units.val_neg]
  let β : LinkClass _ _ → HSeries := fun c =>
    SkeinModule.bracket (R := HSeries) A (SkeinModule.ofFree o HSeries A (Finsupp.single c 1))
  have hβ : ∀ L, β (SkeinModule.classOf L) = L.bracket A := fun L =>
    SkeinModule.bracket_mk (R := HSeries) A L
  let γ : ℕ → LinkSpace _ _ →ₗ[ℂ] ℂ := fun i =>
    Finsupp.linearCombination ℂ fun c => PowerSeries.coeff i (HSeries.toPowerSeries (β c))
  obtain ⟨Φ₀, hΦ₀⟩ := SeriesModule.exists_linearMap_coeff γ
  have hlink : ∀ L, Φ₀ (linkSeries L) = L.bracket A := fun L => by
    apply HSeries.toPowerSeries_bijective.1
    refine PowerSeries.ext fun m => ?_
    rw [hΦ₀, Finset.sum_eq_single (m, 0)]
    · change γ m (SeriesModule.const (Finsupp.single (SkeinModule.classOf L) 1) 0) = _
      rw [SeriesModule.const_apply_zero]
      change Finsupp.linearCombination ℂ _ (Finsupp.single (SkeinModule.classOf L) 1) = _
      rw [Finsupp.linearCombination_single, one_smul, hβ]
    · rintro ⟨i, n⟩ hp hne
      have hn : n ≠ 0 := fun h0 => hne (by
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        subst h0
        simpa using hp)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      change γ i (SeriesModule.const _ (k + 1)) = 0
      rw [SeriesModule.const_apply_succ, map_zero]
    · intro hm
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero m)) hm
  have hker : seriesSkeinSubmodule o ≤ LinearMap.ker Φ₀ := by
    refine sInf_le ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro v hv
      have hv' : Φ₀ v ≠ 0 := hv
      obtain ⟨m, hm⟩ : ∃ m, PowerSeries.coeff m (HSeries.toPowerSeries (Φ₀ v)) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv' (HSeries.toPowerSeries_bijective.1 (PowerSeries.ext fun m => by
          rw [hall m, map_zero, map_zero]))
      refine (SeriesModule.hasBasis_nhds v).mem_iff.2 ⟨m + 1, trivial, ?_⟩
      rintro w ⟨u, rfl⟩ hw
      have hw' : Φ₀ (v + HSeries.h ^ (m + 1) • u) = 0 := hw
      refine hm ?_
      have e : PowerSeries.coeff m (HSeries.toPowerSeries (Φ₀ (v + HSeries.h ^ (m + 1) • u))) =
          PowerSeries.coeff m (HSeries.toPowerSeries (Φ₀ v)) := by
        rw [map_add, map_smul, smul_eq_mul, map_add, map_mul, map_pow, map_add]
        change _ + PowerSeries.coeff m (PowerSeries.X ^ (m + 1) * _) = _
        rw [PowerSeries.coeff_X_pow_mul', if_neg (Nat.not_succ_le_self m), add_zero]
      rw [← e, hw', map_zero, map_zero]
    · rintro x (⟨L, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
      · change Φ₀ _ = 0
        rw [map_add, map_add, map_smul, map_smul, hlink, hlink, hlink, h.bracket_eq A,
          smul_eq_mul, smul_eq_mul, hA, hA']
        ring
      · change Φ₀ _ = 0
        have e := congrArg (SkeinModule.bracket (R := HSeries) A)
          (SkeinModule.mk_trivialUnion o HSeries A h)
        rw [map_neg, map_smul, SkeinModule.bracket_mk, SkeinModule.bracket_mk, smul_eq_mul] at e
        rw [map_add, map_smul, hlink, hlink, e, smul_eq_mul, hA, hA']
        ring
  exact ⟨(seriesSkeinSubmodule o).liftQ Φ₀ hker, fun L => hlink L⟩

/-- **The module `K(ℝ³)` is spanned by the empty link**: the class of a framed link of `ℝ³` is
its Kauffman bracket at `A = -t` times the class of the empty link. -/
theorem mk_eq_bracket_smul
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    mk (Manifold.Orientation.euclidean 3) (linkSeries L) =
      (L.bracket (-HSeries.t) : HSeries) •
        mk (Manifold.Orientation.euclidean 3) (linkSeries ∅) := by
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_skeinModule (Manifold.Orientation.euclidean 3)
  rw [← hΛ L, ← hΛ ∅, SkeinModule.mk_eq_bracket_smul, map_smul]

/-- **The empty link has no torsion in `K(ℝ³)`**: a multiple of its class vanishes only when the
scalar does.  With the preceding statement, `K(ℝ³)` is free of rank one on the empty link. -/
theorem smul_mk_empty_eq_zero_iff (a : HSeries) :
    a • mk (Manifold.Orientation.euclidean 3) (linkSeries ∅) = 0 ↔ a = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_bracket
  constructor
  · intro h
    have e := congrArg Φ h
    rw [map_smul, hΦ, FramedLink.bracket_empty, map_zero, smul_eq_mul, mul_one] at e
    exact e
  · rintro rfl
    exact zero_smul _ _

/-- **The value of the unknot.**  The class of the trivial framed knot is `-(t² + t⁻²)` times
the class of the empty link, and no other multiple. -/
theorem mk_roundRing_eq_smul_iff (a : HSeries) :
    mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.roundRing) =
        a • mk (Manifold.Orientation.euclidean 3) (linkSeries ∅) ↔
      a = -((HSeries.t : HSeries) ^ 2 + ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) ^ 2) := by
  constructor
  · intro h
    rw [mk_roundRing, ← neg_smul, ← sub_eq_zero, ← sub_smul, smul_mk_empty_eq_zero_iff,
      sub_eq_zero] at h
    exact h.symm
  · rintro rfl
    rw [neg_smul]
    exact mk_roundRing

/-- **The value of the unknot as a power series.**  If the class of the trivial framed knot of
`ℝ³` is `a` times the class of the empty link, then `a` is the series `-(e^{h/2} + e^{-h/2})`:
its coefficient of `hⁿ` is `-((1/2)ⁿ + (-1/2)ⁿ) / n!`.  So `a = -2 - h²/4 - ⋯`. -/
theorem coeff_of_mk_roundRing_eq_smul {a : HSeries}
    (ha : mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.roundRing) =
      a • mk (Manifold.Orientation.euclidean 3) (linkSeries ∅)) (n : ℕ) :
    PowerSeries.coeff n (HSeries.toPowerSeries a) =
      -(((1 / 2 : ℂ) ^ n + (-(1 / 2) : ℂ) ^ n) / (n.factorial : ℂ)) := by
  rw [(mk_roundRing_eq_smul_iff a).1 ha, map_neg, map_add, HSeries.toPowerSeries_t_pow,
    HSeries.toPowerSeries_t_inv_pow, map_neg, map_add, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [map_div₀, map_one, map_natCast, Nat.cast_ofNat]
  norm_num
  ring

/-- **The value of a twist of the framing.**  The class of the kink is `t³` times the class of
the trivial framed knot, and no other multiple. -/
theorem mk_kink_eq_smul_iff (a : HSeries) :
    mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.kink) =
        a • mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.roundRing) ↔
      a = (HSeries.t : HSeries) ^ 3 := by
  constructor
  · intro h
    rw [mk_kink, mk_roundRing, ← sub_eq_zero, ← sub_smul, smul_neg, neg_eq_zero, smul_smul,
      smul_mk_empty_eq_zero_iff] at h
    have h' := congrArg HSeries.toPowerSeries h
    rw [map_mul, map_zero] at h'
    rcases mul_eq_zero.1 h' with h1 | h1
    · rw [map_sub, sub_eq_zero] at h1
      exact (HSeries.toPowerSeries_bijective.1 h1).symm
    · have h2 := congrArg PowerSeries.constantCoeff h1
      rw [map_add, map_add, map_pow, map_pow, map_pow, map_pow, HSeries.constantCoeff_t,
        HSeries.constantCoeff_t_inv, map_zero] at h2
      norm_num at h2
  · rintro rfl
    exact mk_kink

/-- The class of the kink in `K(ℝ³)` is not zero. -/
theorem mk_kink_ne_zero : mk (Manifold.Orientation.euclidean 3) (linkSeries Kink.kink) ≠ 0 := by
  obtain ⟨ρ, -, -, hρ, -⟩ := exists_specialization (Manifold.Orientation.euclidean 3)
  intro h0
  have h1 := hρ Kink.kink
  rw [h0, map_zero, Kink.mk_kink] at h1
  have h2 := congrArg (SkeinModule.bracket (R := ℂ) (-1)) h1
  rw [map_zero, map_smul, SkeinModule.bracket_mk, FramedLink.bracket_empty] at h2
  norm_num at h2

/-- **The real line.**  The real line has no framed link but the empty one and no relation, so
nothing is divided out: different series have different classes. -/
theorem mk_injective_real (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ) : Function.Injective (mk o) := by
  have hbot : seriesSkeinSubmodule o ≤ ⊥ := by
    refine sInf_le ⟨?_, ?_⟩
    · rw [Submodule.bot_coe]
      exact SeriesModule.isClosed_singleton_zero
    · rintro x (⟨L, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
      · have hp := h.nonempty.1
        rw [FramedLink.eq_empty_of_real L, FramedLink.coe_empty] at hp
        exact absurd hp Set.not_nonempty_empty
      · have hp := h.nonempty
        rw [FramedLink.eq_empty_of_real L', FramedLink.coe_empty] at hp
        exact absurd hp Set.not_nonempty_empty
  intro v w hvw
  have h0 : v - w ∈ seriesSkeinSubmodule o := by
    rw [← mk_eq_zero_iff, map_sub, hvw, sub_self]
  exact sub_eq_zero.1 ((Submodule.mem_bot _).1 (hbot h0))

end seriesSkeinModule

end Skein
