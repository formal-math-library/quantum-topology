/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneGerm.Colength
import Canon.Lemmas.SkeinStructure.PlaneGerm.YRegular
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.GermRing
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.RootSystem
import Canon.PlaneCurve.OblomkovShende.Proofs.SingularityLink
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Intersection numbers from roots

Let `q` be regular of order `m` in `y` and let a root system with `m` roots consist of zeros of
`q` over `x = T ^ N`.  A series vanishing along all the roots is a multiple of `q`, and `N` times
the colength of `(q, h)` is the sum of the orders in `T` of `h` along the roots: the Vandermonde
matrix of the roots diagonalises the multiplication by `h` on `1, y, …, y^(m-1)` modulo `q`.

## Main results

* `SkeinStructure.PlaneCurve.RootSystem.IsRootsOf`: the roots are zeros of `q`.
* `SkeinStructure.PlaneCurve.RootSystem.IsRootsOf.dvd`: divisibility by `q`.
* `SkeinStructure.PlaneCurve.RootSystem.IsRootsOf.finrank_mul_eq`: the colength.
-/

open MvPowerSeries Filter
open scoped Topology

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve PlaneGerm

/-- The value of a series in `x`. -/
def xEval (a : xSeries) (x : ℂ) : ℂ := germFun a.1 (x, 0)

/-- The function of a series in `x` depends on `x` alone. -/
theorem germFun_xSeries (a : xSeries) (p : ℂ × ℂ) : germFun a.1 p = xEval a p.1 := by
  refine tsum_congr fun d => ?_
  rcases eq_or_ne (d 1) 0 with h | h
  · simp [h]
  · simp [a.2 d h]

/-- The value of the zero series. -/
theorem xEval_zero (x : ℂ) : xEval 0 x = 0 := by
  simp [xEval, germFun, eval]

/-- The value of the series `1`. -/
theorem xEval_one (x : ℂ) : xEval 1 x = 1 := by
  simpa [xEval] using germFun_algebraMap 1 (x, 0)

/-- The value of a natural multiple. -/
theorem xEval_mul_natCast (a : xSeries) (j : ℕ) (x : ℂ) :
    xEval (a * (j : xSeries)) x = xEval a x * j := by
  rw [show a * (j : xSeries) = (j : ℂ) • a by rw [Algebra.smul_def, map_natCast, mul_comm],
    mul_comm (xEval a x)]
  exact germFun_smul _ _ _

/-- The polynomial in `y` over the point `x`. -/
def slice (p : Polynomial xSeries) (x : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j (xEval (p.coeff j) x)

/-- The coefficients of a slice are the values of the coefficients. -/
theorem coeff_slice (p : Polynomial xSeries) (x : ℂ) (j : ℕ) :
    (slice p x).coeff j = xEval (p.coeff j) x := by
  simp only [slice, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), xEval_zero]

/-- Slices commute with the derivative in `y`. -/
theorem slice_derivative (p : Polynomial xSeries) (x : ℂ) :
    slice (Polynomial.derivative p) x = Polynomial.derivative (slice p x) := by
  ext j
  rw [coeff_slice, Polynomial.coeff_derivative, Polynomial.coeff_derivative, coeff_slice,
    ← Nat.cast_succ, ← Nat.cast_succ, xEval_mul_natCast]

/-- A slice has degree at most that of the polynomial. -/
theorem natDegree_slice_le (p : Polynomial xSeries) (x : ℂ) :
    (slice p x).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [coeff_slice, Polynomial.coeff_eq_zero_of_natDegree_lt hj, xEval_zero]

/-- The slices of a monic polynomial are monic of the same degree. -/
theorem monic_slice {p : Polynomial xSeries} (hp : p.Monic) (x : ℂ) :
    (slice p x).Monic ∧ (slice p x).natDegree = p.natDegree := by
  have h : (slice p x).coeff p.natDegree = 1 := by
    rw [coeff_slice, hp.coeff_natDegree, xEval_one]
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ (natDegree_slice_le p x) h,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_slice_le p x)
      (by rw [h]; exact one_ne_zero)⟩

/-- A monic slice with as many roots as its degree is the product over them. -/
theorem slice_eq_prod {p : Polynomial xSeries} (hp : p.Monic) {n : ℕ} (hdeg : p.natDegree = n)
    {x : ℂ} {r : Fin n → ℂ} (hr : Function.Injective r) (h : ∀ i, (slice p x).eval (r i) = 0) :
    slice p x = ∏ i, (Polynomial.X - Polynomial.C (r i)) := by
  obtain ⟨hmon, hdeg'⟩ := monic_slice hp x
  rw [hdeg] at hdeg'
  have hroots : (slice p x).roots = Finset.univ.val.map r := by
    refine (Multiset.eq_of_le_of_card_le ?_ ?_).symm
    · refine (Multiset.le_iff_subset (Finset.univ.nodup.map hr)).2 fun y hy => ?_
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hy
      exact (Polynomial.mem_roots hmon.ne_zero).2 (h j)
    · simpa [hdeg'] using Polynomial.card_roots' (slice p x)
  rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
    (by rw [hroots, hdeg']; simp), hroots, Multiset.map_map]
  rfl

/-- The function of a power of a coordinate. -/
theorem eventually_germFun_X_pow (i : Fin 2) (j : ℕ) :
    germFun (_root_.PlaneCurve.X i ^ j) =ᶠ[𝓝 0] fun p => ![p.1, p.2] i ^ j := by
  refine (Eventually.mono ?_ fun p h => h)
  filter_upwards [eventually_germFun_prod (Finset.range j) fun _ => _root_.PlaneCurve.X i] with p hp
  simpa [germFun_X] using hp

/-- The function of the series of a polynomial is the value of its slice. -/
theorem eventually_germFun_toSeries (p : Polynomial xSeries) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 0, germFun (toSeries p) q = (slice p q.1).eval q.2 := by
  have e : toSeries p = ∑ j ∈ Finset.range (p.natDegree + 1),
      (p.coeff j).1 * _root_.PlaneCurve.X 1 ^ j := by
    rw [toSeries, Polynomial.aeval_eq_sum_range]
    simp only [Algebra.smul_def]
    rfl
  filter_upwards [eventually_germFun_sum (Finset.range (p.natDegree + 1))
      (fun j => (p.coeff j).1 * _root_.PlaneCurve.X 1 ^ j),
    (eventually_all_finset (Finset.range (p.natDegree + 1))).2 fun j _ =>
      (eventually_germFun_mul (p.coeff j).1 (_root_.PlaneCurve.X 1 ^ j)).and
        (eventually_germFun_X_pow 1 j)] with q hq hterm
  rw [e, hq, Finset.sum_apply, slice, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(hterm j hj).1, Pi.mul_apply, (hterm j hj).2, germFun_xSeries, Polynomial.eval_monomial]
  rfl

/-- The function of a determinant is the determinant of the functions. -/
theorem eventually_germFun_det {m : ℕ} (M : Matrix (Fin m) (Fin m) convergentSeries) :
    germFun M.det =ᶠ[𝓝 0] fun p => (M.map fun g => germFun g p).det := by
  rw [← Germ.coe_eq, ← germHom_apply, RingHom.map_det]
  have e : germHom.mapMatrix M =
      (Germ.coeRingHom (𝓝 (0 : ℂ × ℂ))).mapMatrix (M.map germFun) := rfl
  rw [e, ← RingHom.map_det]
  exact congrArg _ (funext fun p => (Pi.evalRingHom (fun _ => ℂ) p).map_det _)

/-- The order of a finite product of functions of finite order is the sum of their orders. -/
theorem analyticOrderNatAt_finsetProd {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) (hne : ∀ i ∈ s, analyticOrderAt (f i) 0 ≠ ⊤) :
    analyticOrderNatAt (∏ i ∈ s, f i) 0 = ∑ i ∈ s, analyticOrderNatAt (f i) 0 := by
  classical
  suffices h : analyticOrderAt (∏ i ∈ s, f i) 0 =
      ((∑ i ∈ s, analyticOrderNatAt (f i) 0 : ℕ) : ℕ∞) by
    rw [analyticOrderNatAt, h, ENat.toNat_natCast]
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
    exact analyticOrderAt_eq_zero.2 (Or.inr one_ne_zero)
  | insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at hf hne
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      analyticOrderAt_mul hf.1 (Finset.analyticAt_prod _ hf.2), ih hf.2 hne.2, Nat.cast_add,
      Nat.cast_analyticOrderNatAt hne.1]

/-- A function of a series along two analytic functions through the origin is analytic. -/
theorem analyticAt_germFun_comp (g : convergentSeries) {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0)
    (hb : AnalyticAt ℂ b 0) (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    AnalyticAt ℂ (fun T => germFun g (a T, b T)) 0 := by
  obtain ⟨R, hR, hg⟩ := exists_convergesOn g
  have ht : ∀ᶠ T in 𝓝 (0 : ℂ), ‖(a T, b T)‖ < R := by
    have h : ContinuousAt (fun T => ‖(a T, b T)‖) 0 :=
      (ha.continuousAt.prodMk hb.continuousAt).norm
    exact h.eventually_lt continuousAt_const (by simpa [ha0, hb0, Prod.norm_def] using hR)
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [ht, ha.eventually_analyticAt, hb.eventually_analyticAt] with T hT hTa hTb
  exact ((hasFDerivAt_germFun hg hT).differentiableAt).comp T
    (hTa.differentiableAt.prodMk hTb.differentiableAt)

/-- The order of a series in `x` after `x = T ^ N`. -/
theorem analyticOrderNatAt_xEval {N : ℕ} (hN : 0 < N) (k : ℕ) (u : xSeriesˣ) :
    analyticOrderNatAt (fun T => xEval (xVar ^ k * u) (T ^ N)) 0 = N * k ∧
      ∀ᶠ T in 𝓝[≠] 0, xEval (xVar ^ k * u) (T ^ N) ≠ 0 := by
  have hpow0 : (0 : ℂ) ^ N = 0 := zero_pow hN.ne'
  have hg : AnalyticAt ℂ (fun T => xEval u (T ^ N)) 0 :=
    analyticAt_germFun_comp (u : xSeries).1 (analyticAt_id.pow N) analyticAt_const hpow0 rfl
  have hg0 : xEval u ((0 : ℂ) ^ N) ≠ 0 := by
    rw [hpow0, xEval, ← Prod.zero_eq_mk, germFun_apply_zero]
    exact (u.isUnit.map (constantCoeff.comp
      (convergentSeries.val.toRingHom.comp xSeries.val.toRingHom))).ne_zero
  have hpt : Tendsto (fun T : ℂ => ((T ^ N, 0) : ℂ × ℂ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun T : ℂ => ((T ^ N, 0) : ℂ × ℂ)).tendsto' _ _ (by simp [hpow0])
  have heq : ∀ᶠ T in 𝓝 (0 : ℂ),
      xEval (xVar ^ k * u) (T ^ N) = T ^ (N * k) * xEval u (T ^ N) := by
    filter_upwards [hpt.eventually (eventually_germFun_mul
      (_root_.PlaneCurve.X 0 ^ k) (u : xSeries).1), hpt.eventually (eventually_germFun_X_pow 0 k)]
      with T h1 h2
    show germFun _ (T ^ N, 0) = _
    rw [show (xVar ^ k * (u : xSeries) : xSeries).1 =
      _root_.PlaneCurve.X 0 ^ k * (u : xSeries).1 from rfl, h1, Pi.mul_apply, h2, pow_mul]
    rfl
  have han : AnalyticAt ℂ (fun T => xEval (xVar ^ k * u) (T ^ N)) 0 :=
    (((analyticAt_id.pow (N * k)).mul hg)).congr (heq.mono fun _ h => h.symm)
  have hord : analyticOrderAt (fun T => xEval (xVar ^ k * u) (T ^ N)) 0 = ((N * k : ℕ) : ℕ∞) :=
    han.analyticOrderAt_eq_natCast.2
      ⟨_, hg, hg0, heq.mono fun T h => by simpa [sub_zero, smul_eq_mul] using h⟩
  refine ⟨by rw [analyticOrderNatAt, hord, ENat.toNat_natCast], ?_⟩
  filter_upwards [nhdsWithin_le_nhds heq, nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg0),
    self_mem_nhdsWithin] with T h1 h2 h3
  rw [h1]
  exact mul_ne_zero (pow_ne_zero _ h3) h2

/-- A series in `x` which vanishes near the origin is zero. -/
theorem eq_zero_of_eventually_xEval {N : ℕ} (hN : 0 < N) {a : xSeries}
    (h : ∀ᶠ T in 𝓝[≠] 0, xEval a (T ^ N) = 0) : a = 0 := by
  by_contra ha
  obtain ⟨k, u, rfl⟩ := exists_pow_mul_unit ha
  obtain ⟨T, h1, h2⟩ := (h.and (analyticOrderNatAt_xEval hN k u).2).exists
  exact h2 h1

namespace RootSystem

variable {m : ℕ} (S : RootSystem m)

/-- The point of the `i`-th root over `T`. -/
def point (i : Fin m) (T : ℂ) : ℂ × ℂ := (T ^ S.N, S.root i T)

/-- The points on a centred root tend to the origin. -/
theorem tendsto_point (hc : S.IsCentred) (i : Fin m) : Tendsto (S.point i) (𝓝 0) (𝓝 0) :=
  ContinuousAt.tendsto (f := S.point i) ((continuous_pow S.N).continuousAt.prodMk
    (S.analyticAt i).continuousAt) |>.trans (by simp [point, zero_pow S.N_pos.ne', hc i])

/-- The function of a series along a root. -/
def along (g : convergentSeries) (i : Fin m) (T : ℂ) : ℂ := germFun g (S.point i T)

/-- A series is analytic along a centred root. -/
theorem analyticAt_along (hc : S.IsCentred) (g : convergentSeries) (i : Fin m) :
    AnalyticAt ℂ (S.along g i) 0 :=
  analyticAt_germFun_comp g (analyticAt_id.pow S.N) (S.analyticAt i) (zero_pow S.N_pos.ne') (hc i)

/-- The roots are centred zeros of a series regular of order `m` in `y`. -/
structure IsRootsOf (q : convergentSeries) : Prop where
  isYRegular : IsYRegular m q
  isCentred : S.IsCentred
  eq_zero : ∀ i, ∀ᶠ T in 𝓝 0, S.along q i T = 0

/-- A centred system parametrising the zeros of a series consists of roots of it. -/
theorem IsRootsOf.of_parametrizes {q : convergentSeries} (hq : IsYRegular m q)
    (hc : S.IsCentred) (hp : S.Parametrizes (germFun q)) : S.IsRootsOf q := by
  obtain ⟨δ, hδ, hev⟩ := hp
  refine ⟨hq, hc, fun i => ?_⟩
  filter_upwards [(S.tendsto_point hc i).eventually hev, Metric.ball_mem_nhds 0 hδ.pos] with T h hT
  exact h.2 ⟨i, T, hT, rfl⟩

variable {S} {q : convergentSeries} (hS : S.IsRootsOf q)

/-- The roots are distinct over small non-zero `T`. -/
theorem eventually_injective :
    ∀ᶠ T in 𝓝[≠] (0 : ℂ), Function.Injective fun i => S.root i T := by
  have h : ∀ᶠ T in 𝓝[≠] (0 : ℂ), ∀ i j, S.root i T = S.root j T → i = j :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ _ => hij
      · exact (S.distinct i j hij).mono fun _ h e => absurd e h
  exact h.mono fun T hT i j => hT i j

include hS

/-- A combination of `1, …, y^(m-1)` vanishing along all roots is zero. -/
theorem IsRootsOf.eq_zero_of_degree_lt {p : Polynomial xSeries} (hp : p.degree < m)
    (h : ∀ i, ∀ᶠ T in 𝓝[≠] 0, S.along (toSeries p) i T = 0) : p = 0 := by
  by_contra hp0
  have hslice : ∀ᶠ T in 𝓝[≠] (0 : ℂ), slice p (T ^ S.N) = 0 := by
    filter_upwards [eventually_all.2 h, eventually_injective, eventually_all.2 fun i =>
      nhdsWithin_le_nhds ((S.tendsto_point hS.isCentred i).eventually
        (eventually_germFun_toSeries p))] with T h0 hinj hev
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj (fun i => ?_) ?_
    · exact (hev i).symm.trans (h0 i)
    · rw [Fintype.card_fin]
      exact (natDegree_slice_le p _).trans_lt ((Polynomial.natDegree_lt_iff_degree_lt hp0).2 hp)
  refine hp0 (Polynomial.ext fun j => ?_)
  rw [Polynomial.coeff_zero]
  exact eq_zero_of_eventually_xEval S.N_pos (hslice.mono fun T hT => by
    rw [← coeff_slice, hT, Polynomial.coeff_zero])

/-- **A series vanishing along all the roots is a multiple of `q`.** -/
theorem IsRootsOf.dvd {z : convergentSeries} (h : ∀ i, ∀ᶠ T in 𝓝[≠] 0, S.along z i T = 0) :
    q ∣ z := by
  obtain ⟨p, s, hp, rfl⟩ := exists_toSeries_add_mul hS.isYRegular z
  suffices p = 0 by simp [this]
  refine hS.eq_zero_of_degree_lt hp fun i => ?_
  filter_upwards [h i, nhdsWithin_le_nhds (hS.eq_zero i),
    nhdsWithin_le_nhds ((S.tendsto_point hS.isCentred i).eventually
      ((eventually_germFun_add (toSeries p) (s * q)).and (eventually_germFun_mul s q)))]
    with T h1 h2 h3
  simp only [along] at h1 h2 ⊢
  rw [h3.1, Pi.add_apply, h3.2, Pi.mul_apply, h2, mul_zero, add_zero] at h1
  exact h1

/-- A series not vanishing along any root is not a zero divisor modulo `q`. -/
theorem IsRootsOf.dvd_of_dvd_mul {h : convergentSeries}
    (hne : ∀ i, ∀ᶠ T in 𝓝[≠] 0, S.along h i T ≠ 0) {t : convergentSeries} (hdvd : q ∣ t * h) :
    q ∣ t := by
  obtain ⟨s, hs⟩ := hdvd
  refine hS.dvd fun i => ?_
  filter_upwards [hne i, nhdsWithin_le_nhds (hS.eq_zero i),
    nhdsWithin_le_nhds ((S.tendsto_point hS.isCentred i).eventually
      ((eventually_germFun_mul t h).and (eventually_germFun_mul q s)))] with T h1 h2 h3
  simp only [along] at h1 h2 ⊢
  have e := h3.1
  rw [hs, h3.2, Pi.mul_apply, Pi.mul_apply, h2, zero_mul] at e
  exact (mul_eq_zero.1 e.symm).resolve_right h1

/-- **`N` times the colength of `(q, h)`** is the sum of the orders of `h` along the roots. -/
theorem IsRootsOf.finrank_mul_eq {h : convergentSeries}
    (hne : ∀ i, ∀ᶠ T in 𝓝[≠] 0, S.along h i T ≠ 0) :
    Module.Finite ℂ (convergentSeries ⧸ Ideal.span {q, h}) ∧
      S.N * Module.finrank ℂ (convergentSeries ⧸ Ideal.span {q, h}) =
        ∑ i, analyticOrderNatAt (S.along h i) 0 := by
  classical
  choose p s hp hps using fun j : Fin m =>
    exists_toSeries_add_mul hS.isYRegular (h * _root_.PlaneCurve.X 1 ^ (j : ℕ))
  set M : Matrix (Fin m) (Fin m) xSeries := fun i j => (p j).coeff i with hMdef
  have hM : ∀ j, toSeries (p j) = ∑ i, M i j • _root_.PlaneCurve.X 1 ^ (i : ℕ) := fun j =>
    toSeries_eq_sum_smul (hp j)
  set F : ℂ → ℂ := fun T => xEval M.det (T ^ S.N)
  have hpt : Tendsto (fun T : ℂ => ((T ^ S.N, 0) : ℂ × ℂ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun T : ℂ => ((T ^ S.N, 0) : ℂ × ℂ)).tendsto' _ _
      (by simp [zero_pow S.N_pos.ne'])
  have hprod : ∀ᶠ T in 𝓝[≠] 0, F T = ∏ i, S.along h i T := by
    filter_upwards [eventually_injective,
      nhdsWithin_le_nhds (hpt.eventually (eventually_germFun_det (M.map fun a => a.1))),
      eventually_all.2 fun i => nhdsWithin_le_nhds (hS.eq_zero i),
      eventually_all.2 fun i => nhdsWithin_le_nhds
        ((S.tendsto_point hS.isCentred i).eventually (eventually_all.2 fun j : Fin m =>
          (eventually_germFun_mul h (_root_.PlaneCurve.X 1 ^ (j : ℕ))).and
            ((eventually_germFun_X_pow 1 j).and ((eventually_germFun_toSeries (p j)).and
              ((eventually_germFun_add (toSeries (p j)) (s j * q)).and
                (eventually_germFun_mul (s j) q))))))]
      with T hinj hdet h0 hev
    set V : Matrix (Fin m) (Fin m) ℂ := Matrix.vandermonde fun i => S.root i T
    set Mx : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => xEval (M i j) (T ^ S.N)
    have hV : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hinj
    have hmat : V * Mx = Matrix.diagonal (fun k => S.along h k T) * V := by
      ext k j
      obtain ⟨h1, h2, h3, h4, h5⟩ := hev k j
      rw [Matrix.diagonal_mul, Matrix.mul_apply]
      have hlhs : S.along h k T * S.root k T ^ (j : ℕ) =
          (slice (p j) (T ^ S.N)).eval (S.root k T) := by
        have e := h1
        rw [hps j, h4, Pi.add_apply, h5, Pi.mul_apply, Pi.mul_apply,
          show germFun q (S.point k T) = 0 from h0 k, mul_zero, add_zero, h3, h2] at e
        exact e.symm
      have hdeg : (slice (p j) (T ^ S.N)).natDegree < m := by
        rcases eq_or_ne (p j) 0 with h' | h'
        · rw [h']
          simpa [slice, xEval_zero] using j.pos
        · exact (natDegree_slice_le _ _).trans_lt
            ((Polynomial.natDegree_lt_iff_degree_lt h').2 (hp j))
      rw [show V k j = S.root k T ^ (j : ℕ) from rfl, hlhs, Polynomial.eval_eq_sum_range' hdeg,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_slice, mul_comm]
      rfl
    have hd := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm _ V.det] at hd
    rw [← mul_left_cancel₀ hV hd]
    show germFun M.det.1 (T ^ S.N, 0) = _
    rw [show M.det.1 = (M.map fun a => a.1).det from RingHom.map_det xSeries.val.toRingHom M, hdet]
    rfl
  have hdet0 : M.det ≠ 0 := fun h0 => by
    obtain ⟨T, h1, h2⟩ := (hprod.and (eventually_all.2 hne)).exists
    simp only [F, h0, xEval_zero] at h1
    exact Finset.prod_ne_zero_iff.2 (fun i _ => h2 i) h1.symm
  obtain ⟨K, u, hK⟩ := exists_pow_mul_unit hdet0
  have hindep : ∀ c : Fin m → xSeries,
      q ∣ ∑ i, c i • _root_.PlaneCurve.X 1 ^ (i : ℕ) → c = 0 := fun c hc => by
    set r : Polynomial xSeries := ∑ i : Fin m, Polynomial.monomial (i : ℕ) (c i)
    have hr : ∀ i : Fin m, r.coeff i = c i := fun i => by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
      · exact Polynomial.coeff_monomial_same _ _
      · exact fun j _ hji => Polynomial.coeff_monomial_of_ne _ fun h' => hji (Fin.ext h'.symm)
      · simp
    have hdeg : r.degree < m := (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun i _ =>
        (Polynomial.degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.2 i.2))
    obtain ⟨z, hz⟩ := hc
    have hr0 : r = 0 := hS.eq_zero_of_degree_lt hdeg fun i => by
      filter_upwards [nhdsWithin_le_nhds (hS.eq_zero i), nhdsWithin_le_nhds
        ((S.tendsto_point hS.isCentred i).eventually (eventually_germFun_mul q z))] with T h1 h2
      simp only [along] at h1 ⊢
      rw [toSeries_eq_sum_smul hdeg]
      simp only [hr, hz, h2, Pi.mul_apply, h1, zero_mul]
    funext i
    rw [← hr, hr0, Polynomial.coeff_zero, Pi.zero_apply]
  obtain ⟨hfin, hrank⟩ := finrank_quotient_pair_eq hS.isYRegular hindep M
    (fun j => ⟨s j, by rw [← hM, hps j, add_sub_cancel_left, mul_comm]⟩) hK
  refine ⟨hfin, ?_⟩
  rw [hrank]
  have hFan : AnalyticAt ℂ F 0 := analyticAt_germFun_comp M.det.1 (analyticAt_id.pow S.N)
    analyticAt_const (zero_pow S.N_pos.ne') rfl
  have hPan : AnalyticAt ℂ (∏ i, S.along h i) 0 :=
    Finset.analyticAt_prod _ fun i _ => S.analyticAt_along hS.isCentred h i
  have heq : F =ᶠ[𝓝 0] ∏ i, S.along h i :=
    (hFan.frequently_eq_iff_eventually_eq hPan).1
      ((hprod.mono fun T hT => by rw [hT, Finset.prod_apply]).frequently)
  have hF : analyticOrderNatAt F 0 = S.N * K := by
    simp only [F, hK]
    exact (analyticOrderNatAt_xEval S.N_pos K u).1
  rw [← hF, analyticOrderNatAt, analyticOrderAt_congr heq, ← analyticOrderNatAt]
  refine analyticOrderNatAt_finsetProd _ (fun i _ => S.analyticAt_along hS.isCentred h i)
    fun i _ htop => ?_
  obtain ⟨T, h1, h2⟩ := ((hne i).and
    (nhdsWithin_le_nhds (analyticOrderAt_eq_top.1 htop))).exists
  exact h1 h2

end RootSystem

end SkeinStructure.PlaneCurve
