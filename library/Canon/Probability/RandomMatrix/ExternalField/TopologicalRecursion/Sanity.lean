import Canon.Probability.RandomMatrix.ExternalField.TopologicalRecursion

noncomputable section

open Complex Filter Topology Manifold
open scoped ContDiff

namespace RandomMatrix.ExternalFieldModel.TopologicalRecursion.Sanity

/-- Characterisation: the `N⁰` coefficient of a convergent sequence is its limit. -/
theorem largeNCoeff_zero_of_tendsto {f : ℕ → ℂ} {a : ℂ} (hf : Tendsto f atTop (𝓝 a)) :
    largeNCoeff f 0 = a := by
  rw [largeNCoeff, genusExpansionCoeff]
  apply Filter.Tendsto.limUnder_eq
  refine hf.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [Fin.sum_univ_zero, sub_zero, Nat.cast_zero, mul_zero, zero_sub, zpow_neg, zpow_two]
  field_simp

/-- Characterisation: `a + b N⁻²` has `N⁰` coefficient `a`. -/
theorem largeNCoeff_inverseSquare_zero (a b : ℂ) :
    largeNCoeff (fun N => a + b * ((N : ℂ) ^ 2)⁻¹) 0 = a := by
  apply largeNCoeff_zero_of_tendsto
  have h := (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).pow 2).const_mul b).const_add a
  rw [zero_pow two_ne_zero, mul_zero, add_zero] at h
  simpa only [inv_pow] using h

/-- Characterisation: `a + b N⁻²` has `N⁻²` coefficient `b`. -/
theorem largeNCoeff_inverseSquare_one (a b : ℂ) :
    largeNCoeff (fun N => a + b * ((N : ℂ) ^ 2)⁻¹) 1 = b := by
  have h0 := largeNCoeff_inverseSquare_zero a b
  rw [largeNCoeff] at h0 ⊢
  rw [genusExpansionCoeff]
  apply Filter.Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [Fin.sum_univ_one, Fin.val_zero, h0, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
    sub_zero, sub_self, zpow_zero, zpow_two, one_mul]
  field_simp
  ring

namespace Curve

open RandomMatrix.ExternalFieldModel.SpectralCurve

variable {ms : ∀ n, ExternalFieldModel n} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (C : ExternalFieldModel.SpectralCurve ms X)

/-- Characterisation: two points of the physical sheet over the same non-real `x`, at which `y`
is holomorphic, have the same `y`. -/
theorem y_eq_of_mem_physicalSheet {p q : X} (hp : p ∈ C.physicalSheet) (hq : q ∈ C.physicalSheet)
    (hx : C.x p = C.x q) (him : (C.x p).im ≠ 0)
    (hyp : AnalyticAt ℂ (C.y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))
    (hyq : AnalyticAt ℂ (C.y ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q)) :
    C.y p = C.y q := by
  have h := hq.2.self_of_nhds (hx ▸ him) hyq
  rw [← hx] at h
  exact tendsto_nhds_unique (hp.2.self_of_nhds him hyp) h

/-- Instance over a real fibre: a finite point `p` with `x(p)` real, at which `Y_N(x(p))` is the
junk value `V'(x(p)) = v ≠ y(p)` at every size, is in the physical sheet as soon as
`Y_N(x(q)) → y(q)` at every non-real point `q` of a neighbourhood of `p` (the source's points over
real `x` outside the eigenvalue support, where `y = V' - w_1^{(0)} ≠ V'`). -/
theorem mem_physicalSheet_of_real {p : X} (v : ℂ) (_hreal : (C.x p).im = 0)
    (hjunk : ∀ N, (ms N).spectralY (C.x p) = v) (hv : C.y p ≠ v)
    (hx : AnalyticAt ℂ (C.x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))
    (_hy : AnalyticAt ℂ (C.y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))
    {U : Set X} (hU : U ∈ 𝓝 p)
    (hlim : ∀ q ∈ U, (C.x q).im ≠ 0 →
      Tendsto (fun N => (ms N).spectralY (C.x q)) atTop (𝓝 (C.y q))) :
    p ∈ C.physicalSheet ∧ ¬Tendsto (fun N => (ms N).spectralY (C.x p)) atTop (𝓝 (C.y p)) := by
  refine ⟨⟨hx, Filter.mem_of_superset hU fun q hq him _ => hlim q hq him⟩, fun h => hv ?_⟩
  simp only [hjunk, tendsto_const_nhds_iff] at h
  exact h.symm

/-- Instance at a pole of `y` over finite `x` (the source's physical-sheet points over a pole of a
rational `V'`, where `y = V' - W_1^{(0)}` has a pole): a point `p` where `x` is holomorphic and `y`
is not is in the physical sheet as soon as `Y_N(x(q)) → y(q)` at every non-real point `q ≠ p` of a
neighbourhood of `p`. The limit is not tested at `p` itself, where `y(p)` is a junk value. -/
theorem mem_physicalSheet_of_not_analyticAt_y {p : X}
    (hx : AnalyticAt ℂ (C.x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))
    (hy : ¬AnalyticAt ℂ (C.y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))
    {U : Set X} (hU : U ∈ 𝓝 p)
    (hlim : ∀ q ∈ U, q ≠ p → (C.x q).im ≠ 0 →
      Tendsto (fun N => (ms N).spectralY (C.x q)) atTop (𝓝 (C.y q))) :
    p ∈ C.physicalSheet := by
  refine ⟨hx, Filter.mem_of_superset hU fun q hq him hyq => hlim q hq ?_ him⟩
  rintro rfl
  exact hy hyq

/-- Characterisation: the finite fibre of `x` through `p` has exactly `s + 1` points. -/
theorem SheetPoints.ncard_fibre {s : ℕ} {p : X} (σ : C.SheetPoints s p) :
    {q | AnalyticAt ℂ (C.x ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) ∧
      C.x q = C.x p}.ncard = s + 1 := by
  have : {q | AnalyticAt ℂ (C.x ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) ∧
      C.x q = C.x p} = Set.range σ.point := by
    ext q
    refine ⟨fun hq => σ.mem_range q hq.1 hq.2, ?_⟩
    rintro ⟨i, rfl⟩
    exact ⟨σ.analyticAt_point i, σ.x_point i⟩
  rw [this, Set.ncard_range_of_injective σ.injective, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Non-instance: a fibre of `x` with fewer than `deg_y E^{(0)}` finite points (over a branch point)
has no sheet points. -/
theorem isEmpty_sheetPoints_of_ncard_lt {s : ℕ} {p : X}
    (hlt : {q | AnalyticAt ℂ (C.x ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) ∧
      C.x q = C.x p}.ncard < MvPolynomial.degreeOf 1 C.E₀) :
    IsEmpty (C.SheetPoints s p) :=
  ⟨fun σ => by
    rw [SheetPoints.ncard_fibre C σ, ← σ.card_eq] at hlt
    exact lt_irrefl _ hlt⟩

/-- Non-instance: a fibre of `x` missing the physical sheet has no sheet points. -/
theorem isEmpty_sheetPoints {s : ℕ} {p : X} (h : ∀ q ∈ C.physicalSheet, C.x q ≠ C.x p) :
    IsEmpty (C.SheetPoints s p) :=
  ⟨fun σ => h _ σ.point_zero_mem (σ.x_point 0)⟩

/-- Non-instance (double lines): when `x` is injective on the finite points of `Σ` — as on the
normalisation of a double line `E^{(0)} = (c - y) y`, the only spectral curve of a family with
constant `V'` — and `deg_y E^{(0)} ≥ 2`, no fibre has sheet points: the structure counts the
sheets of the non-reduced `E^{(0)}`, which `Σ` does not have. -/
theorem isEmpty_sheetPoints_of_injOn {s : ℕ} {p : X}
    (hinj : Set.InjOn C.x
      {q | AnalyticAt ℂ (C.x ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q)})
    (hdeg : 2 ≤ MvPolynomial.degreeOf 1 C.E₀) : IsEmpty (C.SheetPoints s p) :=
  ⟨fun σ => by
    have hs : 1 ≤ s := by have := σ.card_eq; omega
    have h01 : σ.point 0 ≠ σ.point ⟨1, by omega⟩ := σ.injective.ne (by simp [Fin.ext_iff])
    exact h01 (hinj (σ.analyticAt_point 0) (σ.analyticAt_point ⟨1, by omega⟩)
      ((σ.x_point 0).trans (σ.x_point _).symm))⟩

/-- Characterisation: for a family with `V'(x(p)) = v` at every size, `W_1^{(0)}(p) = v - y(p)`
on the physical sheet with `x` not real and `y` holomorphic at `p` (the loop equation
`y = V' - w̄_1^{(0)}` at leading order). -/
theorem correlationFormCoeff_one_zero (p : {p // p ∈ C.physicalSheet ∧ (C.x p).im ≠ 0}) (v : ℂ)
    (hv : ∀ N, (ms N).potentialDeriv (C.x p) = v)
    (hya : AnalyticAt ℂ (C.y ∘ (extChartAt 𝓘(ℂ) p.1).symm) (extChartAt 𝓘(ℂ) p.1 p.1)) :
    C.correlationFormCoeff 1 0 ![p] = v - C.y p := by
  apply largeNCoeff_zero_of_tendsto
  refine ((p.2.1.2.self_of_nhds p.2.2 hya).const_sub v).congr fun N => ?_
  simp only [correlationForm, spectralY, hv, sub_sub_cancel]
  congr 1
  ext j
  simp only [Matrix.cons_val_fin_one]

/-- Characterisation: `W_1^{(0)}(p)` is not the junk value `0` of a pointwise evaluation at a real
`x(p)`. For a family with `V'(x(p)) = v` at every size, `y` holomorphic at `p` and `y(p) ≠ v`,
`W_1^{(0)}(p) ≠ 0`. At a real `x(p)` the finite-`N` correlator `w̄_1(x(p))` is `0` (the resolvent
is not integrable), so forms evaluated pointwise at real points would fail this. -/
theorem correlationFormCoeff_one_zero_ne_zero
    (p : {p // p ∈ C.physicalSheet ∧ (C.x p).im ≠ 0}) (v : ℂ)
    (hv : ∀ N, (ms N).potentialDeriv (C.x p) = v)
    (hya : AnalyticAt ℂ (C.y ∘ (extChartAt 𝓘(ℂ) p.1).symm) (extChartAt 𝓘(ℂ) p.1 p.1))
    (hy : C.y p ≠ v) :
    C.correlationFormCoeff 1 0 ![p] ≠ 0 := by
  rw [correlationFormCoeff_one_zero C p v hv hya, sub_ne_zero]
  exact hy.symm

/-- Agreement: `W_2` at size `N` is `w_2 + 1/(x(p) - x(q))²`, the renormalised `w̄_2`. -/
theorem correlationForm_two (N : ℕ) (p q : {p // p ∈ C.physicalSheet ∧ (C.x p).im ≠ 0}) :
    C.correlationForm 2 N ![p, q] =
      (ms N).correlator 2 ![C.x p, C.x q] + 1 / (C.x p - C.x q) ^ 2 := by
  simp only [correlationForm, renormalizedCorrelator, dif_pos]
  congr 2
  ext j
  fin_cases j <;> rfl

/-- Agreement: `U_0(p, y)` at size `N` is `u_0(x(p), y) - S(y)`, the renormalised `ū_0`. -/
theorem auxForm_zero (N : ℕ) (p : {p // p ∈ C.physicalSheet ∧ (C.x p).im ≠ 0}) (y : ℂ) :
    C.auxForm 0 N p y ![] =
      (ms N).auxU 0 (C.x p) y ![] - (minpoly ℂ (ms N).source).eval y := by
  simp only [auxForm, renormalizedAuxU, if_pos]
  congr 2
  ext j
  exact j.elim0

/-- Agreement: `U_1(p, y; q)` at size `N` is `u_1(x(p), y; x(q))`, with no shift. -/
theorem auxForm_one (N : ℕ) (p q : {p // p ∈ C.physicalSheet ∧ (C.x p).im ≠ 0}) (y : ℂ) :
    C.auxForm 1 N p y ![q] = (ms N).auxU 1 (C.x p) y ![C.x q] := by
  simp only [auxForm, renormalizedAuxU, one_ne_zero, if_false, sub_zero]
  congr 1
  ext j
  simp only [Matrix.cons_val_fin_one]

/-- Characterisation: if `U_k` converges as `N → ∞`, `U_k^{(0)}` is its limit. -/
theorem auxFormCoeff_zero_of_tendsto {k : ℕ}
    (p : {p // p ∈ C.physicalSheet ∧ (C.x p).im ≠ 0}) (y : ℂ)
    (pK : Fin k → {p // p ∈ C.physicalSheet ∧ (C.x p).im ≠ 0}) {L : ℂ}
    (h : Tendsto (fun N => (ms N).renormalizedAuxU k (C.x p) y fun j => C.x (pK j)) atTop (𝓝 L)) :
    C.auxFormCoeff k 0 p y pK = L :=
  largeNCoeff_zero_of_tendsto h

end Curve

end RandomMatrix.ExternalFieldModel.TopologicalRecursion.Sanity
