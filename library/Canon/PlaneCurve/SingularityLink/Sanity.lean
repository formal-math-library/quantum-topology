/-
Tests for the link of a plane curve singularity.
-/
import Canon.PlaneCurve.SingularityLink
import Canon.Knot.Torus
import Canon.Knot.Torus.Witnesses.Radius
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SphereCarrier

/-!
# Tests for the link of a plane curve singularity

* The node `x² - y²` has the torus link `T(2, 2)` as its link, at every radius, with its two
  great circles running in the complex direction; with one of them run backwards, or both, it is
  no link of the node, at any radius.
* The coordinates are `ℂ`-linear: the point `(i, 1)/√2` lies on the line `x = i y`.
* A series without a zero at the origin, the constant `1`, has the empty link, and this only.
* The link of a line through the origin is its great circle.  Branches away from the origin do not
  count: `x² - x` has the link of the line `x = 0`.
* A germ has at most one link up to equivalence, and the links of `x^p = y^q` are the oriented links
  equivalent to the torus link `T(p, q)`: the cusp `x² = y³` has the trefoil.
-/

namespace PlaneCurve
namespace SingularityLinkSanity

open MvPowerSeries
open scoped Manifold ComplexConjugate

/-- The value of a series with two terms. -/
theorem eval_two_terms {g : convergentSeries} {d₁ d₂ : Fin 2 →₀ ℕ} {c₁ c₂ : ℂ}
    (hne : d₁ ≠ d₂) (h₁ : coeff d₁ g.1 = c₁) (h₂ : coeff d₂ g.1 = c₂)
    (h : ∀ d, d ≠ d₁ → d ≠ d₂ → coeff d g.1 = 0) (a b : ℂ) :
    eval g a b = c₁ * a ^ d₁ 0 * b ^ d₁ 1 + c₂ * a ^ d₂ 0 * b ^ d₂ 1 := by
  classical
  rw [eval, tsum_eq_sum (s := {d₁, d₂}) fun d hd => ?_, Finset.sum_pair hne, h₁, h₂]
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  rw [h d hd.1 hd.2, zero_mul, zero_mul]

/-- The node `x² - y²`. -/
noncomputable def node : convergentSeries := PlaneCurve.X 0 ^ 2 - PlaneCurve.X 1 ^ 2

theorem eval_node (a b : ℂ) : eval node a b = a ^ 2 - b ^ 2 := by
  classical
  have hc : ∀ d, coeff d node.1 = (if d = Finsupp.single 0 2 then (1 : ℂ) else 0) -
      if d = Finsupp.single 1 2 then 1 else 0 := fun d => by
    show coeff d ((MvPowerSeries.X (R := ℂ) (0 : Fin 2)) ^ 2 - MvPowerSeries.X 1 ^ 2) = _
    rw [map_sub, X_pow_eq, X_pow_eq, coeff_monomial, coeff_monomial]
  have hne : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 2 := fun h => by
    simpa using DFunLike.congr_fun h 0
  rw [eval_two_terms hne (c₁ := 1) (c₂ := -1) (by rw [hc]; simp [hne])
    (by rw [hc]; simp [hne.symm]) (fun d h h' => by rw [hc]; simp [h, h'])]
  simp [sub_eq_add_neg]

/-- The complex coordinates of a point with given radii and angles in both lines. -/
theorem complexCoords_torusPoint (r₁ r₂ θ ψ : ℝ) :
    complexCoords (Knot.torusPoint r₁ r₂ θ ψ) =
      ![(r₁ : ℂ) * Complex.exp (θ * Complex.I), (r₂ : ℂ) * Complex.exp (ψ * Complex.I)] := by
  funext j
  fin_cases j <;> simp [complexCoords, Complex.ext_iff, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

/-- The components of `T(2, 2)`: the angles are `t + πk/2` and `t - πk/2`. -/
theorem torusCurve_two_two (k : ℕ) (t : ℝ) :
    Knot.torusCurve 2 2 k t =
      Knot.torusPoint (1 / √2) (1 / √2) (t + Real.pi * k / 2) (t - Real.pi * k / 2) := by
  rw [Knot.torusCurve]
  congr 1 <;> norm_num [Int.gcd] <;> ring

/-- A point of `ℝ⁴` is determined by its complex coordinates. -/
theorem euclidean_of_complexCoords {a b : EuclideanSpace ℝ (Fin 4)}
    (h : complexCoords a = complexCoords b) : a = b := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [complexCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ext_iff] at h0 h1
  exact Knot.euclidean_four_ext_iff.2 ⟨h0.1, h0.2, h1.1, h1.2⟩

theorem zeroLocus_node {ε : ℝ} (hε : ε ≠ 0) :
    (Knot.torusLink 2 2).carrier = zeroLocus node ε := by
  ext p
  have hsq : (√2 : ℝ) ≠ 0 := by positivity
  simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, zeroLocus, Set.mem_ofPred_eq,
    eval_node, mul_pow, ← mul_sub, mul_eq_zero, pow_eq_zero_iff two_ne_zero,
    Complex.ofReal_eq_zero, hε, false_or]
  constructor
  · rintro ⟨i, t, rfl⟩
    show complexCoords (Knot.torusCurve 2 2 i t) 0 ^ 2 -
      complexCoords (Knot.torusCurve 2 2 i t) 1 ^ 2 = 0
    rw [torusCurve_two_two, complexCoords_torusPoint]
    have hi : ((i : ℕ) : ℂ) = 0 ∨ ((i : ℕ) : ℂ) = 1 := by
      have h2 : (i : ℕ) < 2 := by simpa using i.isLt
      interval_cases h : (i : ℕ) <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, ← Complex.exp_nat_mul,
      ← mul_sub, mul_eq_zero, sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    right
    push_cast
    rcases hi with h | h <;> rw [h]
    · exact ⟨0, by simp⟩
    · exact ⟨1, by ring⟩
  · intro hp
    set z := complexCoords (p : EuclideanSpace ℝ (Fin 4)) with hz
    have hnorm : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1 := by
      have hp1 : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
      rw [Complex.sq_norm, Complex.sq_norm, hz]
      have := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 4))
      rw [hp1, Fin.sum_univ_four] at this
      simp [complexCoords, Complex.normSq_apply]
      simp [sq] at this
      linarith
    have hr : ‖z 0‖ = 1 / √2 := by
      have h01 : ‖z 0‖ = ‖z 1‖ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 hp) with h | h <;> simp [h]
      rw [← h01] at hnorm
      rw [eq_div_iff hsq]
      refine (pow_left_inj₀ (by positivity) zero_le_one two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      linarith
    have hexp : z 0 = (1 / √2 : ℝ) * Complex.exp (Complex.arg (z 0) * Complex.I) := by
      rw [← hr, Complex.norm_mul_exp_arg_mul_I]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 hp) with h | h
    · refine ⟨⟨0, by decide⟩, Complex.arg (z 0), Subtype.ext (euclidean_of_complexCoords ?_)⟩
      show complexCoords (Knot.torusCurve 2 2 0 _) = z
      rw [torusCurve_two_two, complexCoords_torusPoint]
      simp only [CharP.cast_eq_zero, mul_zero, zero_div, add_zero, sub_zero]
      funext j
      fin_cases j
      · exact hexp.symm
      · exact hexp.symm.trans h
    · refine ⟨⟨1, by decide⟩, Complex.arg (z 0) - Real.pi / 2,
        Subtype.ext (euclidean_of_complexCoords ?_)⟩
      show complexCoords (Knot.torusCurve 2 2 1 _) = z
      rw [torusCurve_two_two, complexCoords_torusPoint]
      simp only [Nat.cast_one, mul_one, sub_add_cancel, sub_sub, add_halves]
      funext j
      fin_cases j
      · exact hexp.symm
      · show (_ : ℂ) * _ = z 1
        rw [show z 1 = -z 0 by rw [h, neg_neg]]
        conv_rhs => rw [hexp]
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
        ring

/-- The node `x² - y²` has `T(2, 2)` at every radius, with its orientations. -/
theorem isLinkAtRadius_node {ε : ℝ} (hε : ε ≠ 0) : IsLinkAtRadius node ε (Knot.torusLink 2 2) := by
  refine ⟨zeroLocus_node hε, fun i t => ?_⟩
  have hγ : (fun s => (Knot.torusLink 2 2 i s : EuclideanSpace ℝ (Fin 4))) = fun s =>
      Knot.torusPoint (1 / √2) (1 / √2) (s + Real.pi * i / 2) (s - Real.pi * i / 2) :=
    funext fun s => torusCurve_two_two i s
  have hd : deriv (fun s => Knot.torusPoint (1 / √2) (1 / √2) (s + Real.pi * i / 2)
      (s - Real.pi * i / 2)) t = Knot.torusPoint (1 / √2 * 1) (1 / √2 * 1)
      (t + Real.pi * i / 2 + Real.pi / 2) (t - Real.pi * i / 2 + Real.pi / 2) :=
    (Knot.torusPoint.hasDerivAt ((hasDerivAt_id' t).add_const _)
      ((hasDerivAt_id' t).sub_const _)).deriv
  rw [hγ, hd, Fin.sum_univ_two]
  simp [complexCoords, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Complex.mul_im]
  nlinarith [Real.sin_sq_add_cos_sq (t + Real.pi * i / 2),
    Real.sin_sq_add_cos_sq (t - Real.pi * i / 2), sq_nonneg (√2)⁻¹,
    show (0 : ℝ) < (√2)⁻¹ * (√2)⁻¹ by positivity]

/-- The torus link `T(2, 2)` is the link of the node. -/
theorem isSingularityLink_node : IsSingularityLink node (Knot.torusLink 2 2) :=
  ⟨1, one_pos, fun _ hε _ =>
    ⟨_, isLinkAtRadius_node hε.ne', 1, Knot.Link.IsotopicB.refl _⟩⟩

/-- Each component of a link of a germ has its own direction: with some of them run backwards it is
no link of the germ at the same radius. -/
theorem isLinkAtRadius_reorient_iff {f : convergentSeries} {ε : ℝ} {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : IsLinkAtRadius f ε L) (s : Fin n → Bool) :
    IsLinkAtRadius f ε (L.reorient s) ↔ ∀ i, s i = false := by
  refine ⟨fun h i => Bool.eq_false_iff.2 fun hi => ?_, fun h => ?_⟩
  · have h1 := hL.2 i 0
    have h2 := h.2 i 0
    have he : (fun t => (L.reorient s i t : EuclideanSpace ℝ (Fin 4))) =
        fun t => (fun u => (L i u : EuclideanSpace ℝ (Fin 4))) (-t) := by
      funext t
      show ((L i (Knot.Link.flip (s i) t) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = _
      rw [hi]
      rfl
    rw [he, deriv_comp_neg fun u => (L i u : EuclideanSpace ℝ (Fin 4))] at h2
    simp only [neg_zero] at h2
    have : ∀ v, complexCoords (-v) = -complexCoords v := fun v => by
      funext j; fin_cases j <;> simp [complexCoords, Complex.ext_iff]
    rw [this] at h2
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, Complex.neg_im] at h2
    linarith
  · obtain rfl : s = fun _ => false := funext h
    exact hL

/-- Run backwards, a link of a germ is no link of it at the same radius. -/
theorem not_isLinkAtRadius_reverse (f : convergentSeries) (ε : ℝ) {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (hn : 0 < n)
    (hL : IsLinkAtRadius f ε L) : ¬ IsLinkAtRadius f ε L.reverse := fun h =>
  Bool.noConfusion ((isLinkAtRadius_reorient_iff hL fun _ => true).1 h ⟨0, hn⟩)

/-- The point `(i, 1)/√2` is on the line `x = i y`. -/
theorem mem_zeroLocus_line (ε : ℝ) :
    (⟨Knot.torusPoint (1 / √2) (1 / √2) (Real.pi / 2) 0,
        Knot.torusPoint.mem_sphere _ _ (by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num)⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      zeroLocus (PlaneCurve.X 0 - algebraMap ℂ convergentSeries Complex.I * PlaneCurve.X 1) ε := by
  classical
  have hc : ∀ d, coeff d
      (PlaneCurve.X 0 - algebraMap ℂ convergentSeries Complex.I * PlaneCurve.X 1).1 =
      (if d = Finsupp.single 0 1 then (1 : ℂ) else 0) -
        Complex.I * if d = Finsupp.single 1 1 then 1 else 0 := fun d => by
    show coeff d (MvPowerSeries.X (0 : Fin 2) -
      MvPowerSeries.C Complex.I * MvPowerSeries.X 1) = _
    rw [map_sub, coeff_C_mul, coeff_X, coeff_X]
  have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h => by
    simpa using DFunLike.congr_fun h 0
  show eval _ _ _ = 0
  rw [eval_two_terms hne (c₁ := 1) (c₂ := -Complex.I) (by rw [hc]; simp [hne])
    (by rw [hc]; simp [hne.symm]) (fun d h h' => by rw [hc]; simp [h, h'])]
  simp [complexCoords, Complex.ext_iff]

/-- A germ which does not pass through the origin has the empty link only. -/
theorem eq_zero_of_isSingularityLink_one {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsSingularityLink 1 L) : n = 0 := by
  classical
  obtain ⟨ε₀, h₀, h⟩ := h
  obtain ⟨L', ⟨hL', -⟩, -⟩ := h (ε₀ / 2) (by positivity) (by linarith)
  by_contra hn
  have hmem : L' ⟨0, Nat.pos_of_ne_zero hn⟩ 0 ∈ zeroLocus 1 (ε₀ / 2) := by
    rw [← hL']
    exact Set.mem_iUnion.2 ⟨_, 0, rfl⟩
  rw [zeroLocus, Set.mem_ofPred_eq, eval,
    tsum_eq_single 0 fun d hd => by simp [coeff_one, hd]] at hmem
  simp at hmem

/-- A germ which does not pass through the origin does have the empty link. -/
theorem isSingularityLink_one
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsSingularityLink 1 L := by
  classical
  refine ⟨1, one_pos, fun ε _ _ => ⟨L, ⟨?_, fun i => i.elim0⟩, 1, Knot.Link.IsotopicB.refl _⟩⟩
  ext p
  rw [Knot.Link.carrier, Set.iUnion_of_empty, zeroLocus, Set.mem_ofPred_eq, eval,
    tsum_eq_single 0 fun d hd => by simp [coeff_one, hd]]
  simp

/-- A link whose carrier is the range of one continuous closed curve has one component. -/
theorem eq_one_of_carrier_eq_range {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hγ : Continuous γ)
    (h : L.carrier = Set.range γ) : n = 1 := by
  have hclosed : ∀ i, IsClosed (Set.range (L i)) := fun i => by
    have hper : Set.range (L i) = L i '' Set.Icc 0 (2 * Real.pi) :=
      ((L.periodic i).image_Icc (by positivity) 0).symm.trans (by rw [zero_add])
    rw [hper]
    exact (isCompact_Icc.image (L.contMDiff i).continuous).isClosed
  rcases n with _ | _ | m
  · obtain ⟨i, -⟩ := Set.mem_iUnion.1 (h.ge ⟨0, rfl⟩)
    exact i.elim0
  · rfl
  · let B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      ⋃ i : {i : Fin (m + 2) // i ≠ 0}, Set.range (L i)
    have hconn : IsPreconnected L.carrier := h ▸ isPreconnected_range hγ
    obtain ⟨p, -, hp0, hpB⟩ := isPreconnected_closed_iff.1 hconn (Set.range (L 0)) B (hclosed 0)
      (isClosed_iUnion_of_finite fun i => hclosed i)
      (fun p hp => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
        by_cases h0 : i = 0
        · exact Or.inl (h0 ▸ hi)
        · exact Or.inr (Set.mem_iUnion.2 ⟨⟨i, h0⟩, hi⟩))
      ⟨L 0 0, Set.mem_iUnion.2 ⟨0, 0, rfl⟩, 0, rfl⟩
      ⟨L 1 0, Set.mem_iUnion.2 ⟨1, 0, rfl⟩, Set.mem_iUnion.2 ⟨⟨1, by simp⟩, 0, rfl⟩⟩
    obtain ⟨⟨i, hi⟩, t, ht⟩ := Set.mem_iUnion.1 hpB
    obtain ⟨s, hs⟩ := hp0
    exact absurd (L.injective (ht.trans hs.symm)).1 hi

/-- The great circle of the line `x = 0`, run in the complex direction. -/
noncomputable def axisCircle : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Knot.Link.ofSphereCurve (fun _ t => Knot.torusPoint 0 1 0 t)
    (fun _ => Knot.torusPoint.contDiff contDiff_const contDiff_const contDiff_const contDiff_id)
    (fun _ _ => Knot.torusPoint.mem_sphere _ _ (by norm_num))
    (fun _ _ => Knot.torusPoint.eq_iff.2 ⟨Or.inr ⟨0, by simp⟩, Or.inr ⟨1, by push_cast; ring⟩⟩)
    (fun _ t => Knot.torusPoint.deriv_ne_zero (hasDerivAt_const t 0) (hasDerivAt_id t)
      (Or.inr (by norm_num)))
    (fun _ _ _ _ h => ⟨Subsingleton.elim _ _,
      (Knot.torusPoint.eq_iff.1 h).2.resolve_left one_ne_zero⟩)

/-- The value of `x² - x`. -/
theorem eval_sq_sub (a b : ℂ) : eval (PlaneCurve.X 0 ^ 2 - PlaneCurve.X 0) a b = a ^ 2 - a := by
  classical
  have hc : ∀ d, coeff d (PlaneCurve.X 0 ^ 2 - PlaneCurve.X 0).1 =
      (if d = Finsupp.single 0 2 then (1 : ℂ) else 0) -
        if d = Finsupp.single 0 1 then 1 else 0 := fun d => by
    show coeff d ((MvPowerSeries.X (R := ℂ) (0 : Fin 2)) ^ 2 - MvPowerSeries.X 0) = _
    rw [map_sub, X_pow_eq, coeff_monomial, coeff_X]
  have hne : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 1 := fun h => by
    simpa using DFunLike.congr_fun h 0
  rw [eval_two_terms hne (c₁ := 1) (c₂ := -1) (by rw [hc]; simp [hne])
    (by rw [hc]; simp [hne.symm]) (fun d h h' => by rw [hc]; simp [h, h'])]
  simp [sub_eq_add_neg]

/-- A series that vanishes near the origin on the line `x = 0` alone has the circle of this line as
its link at small radii. -/
theorem isLinkAtRadius_axisCircle {f : convergentSeries} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ a b : ℂ, ‖a‖ ≤ ε → (eval f a b = 0 ↔ a = 0)) : IsLinkAtRadius f ε axisCircle := by
  refine ⟨?_, fun i t => ?_⟩
  · ext p
    have hp := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 4))
    rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_four] at hp
    simp only [Real.norm_eq_abs, sq_abs] at hp
    have hle : ‖(ε : ℂ) * complexCoords (p : EuclideanSpace ℝ (Fin 4)) 0‖ ≤ ε := by
      rw [norm_mul, Complex.norm_of_nonneg hε.le]
      refine mul_le_of_le_one_right hε.le ((sq_le_one_iff₀ (norm_nonneg _)).1 ?_)
      rw [Complex.sq_norm]
      simp only [complexCoords, Complex.normSq_apply, Matrix.cons_val_zero]
      nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin 4)) 2),
        sq_nonneg ((p : EuclideanSpace ℝ (Fin 4)) 3)]
    rw [zeroLocus, Set.mem_ofPred_eq, h _ _ hle, mul_eq_zero,
      or_iff_right (Complex.ofReal_ne_zero.2 hε.ne'), Knot.Link.carrier, Set.mem_iUnion]
    constructor
    · rintro ⟨i, t, rfl⟩
      show complexCoords (Knot.torusPoint 0 1 0 t) 0 = 0
      simp [complexCoords, Complex.ext_iff]
    · intro hz
      simp [complexCoords, Complex.ext_iff] at hz
      let w : ℂ := ⟨(p : EuclideanSpace ℝ (Fin 4)) 2, (p : EuclideanSpace ℝ (Fin 4)) 3⟩
      have hw : ‖w‖ = 1 := by
        rw [← pow_left_inj₀ (norm_nonneg w) zero_le_one two_ne_zero, Complex.sq_norm]
        simp [w, Complex.normSq_apply]
        rw [hz.1, hz.2] at hp
        linarith
      refine ⟨0, Complex.arg w, Subtype.ext (Knot.euclidean_four_ext_iff.2 ?_)⟩
      show Knot.torusPoint 0 1 0 (Complex.arg w) 0 = _ ∧
        Knot.torusPoint 0 1 0 (Complex.arg w) 1 = _ ∧
        Knot.torusPoint 0 1 0 (Complex.arg w) 2 = _ ∧ Knot.torusPoint 0 1 0 (Complex.arg w) 3 = _
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hz.1]
      · simp [hz.2]
      · simpa [hw] using Complex.norm_mul_cos_arg w
      · simpa [hw] using Complex.norm_mul_sin_arg w
  · have hd : deriv (fun s => Knot.torusPoint 0 1 0 s) t =
        Knot.torusPoint (0 * 0) (1 * 1) (0 + Real.pi / 2) (t + Real.pi / 2) :=
      (Knot.torusPoint.hasDerivAt (hasDerivAt_const t 0) (hasDerivAt_id' t)).deriv
    show 0 < (∑ j, conj (complexCoords (Knot.torusPoint 0 1 0 t) j) *
      complexCoords (deriv (fun s => Knot.torusPoint 0 1 0 s) t) j).im
    rw [hd, Fin.sum_univ_two]
    simp [complexCoords, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Complex.mul_im]
    nlinarith [Real.sin_sq_add_cos_sq t]

/-- The polynomial `x² - x` vanishes near the origin on the line `x = 0` alone. -/
theorem isLinkAtRadius_sq_sub {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) :
    IsLinkAtRadius (PlaneCurve.X 0 ^ 2 - PlaneCurve.X 0) ε axisCircle := by
  refine isLinkAtRadius_axisCircle h₀ fun a b ha => ?_
  rw [eval_sq_sub]
  refine ⟨fun h => by_contra fun h0 => ?_, fun h => by simp [h]⟩
  have h2 : a = 1 := mul_left_cancel₀ h0 (by linear_combination h)
  rw [h2, norm_one] at ha
  linarith

/-- The link of the line `x = 0` is its great circle, and so is that of `x² - x`: branches away from
the origin do not count. -/
theorem isSingularityLink_axisCircle :
    IsSingularityLink (PlaneCurve.X 0) axisCircle ∧
      IsSingularityLink (PlaneCurve.X 0 ^ 2 - PlaneCurve.X 0) axisCircle := by
  classical
  refine ⟨⟨1, one_pos, fun ε h₀ _ => ⟨_, isLinkAtRadius_axisCircle h₀ fun a b _ => ?_, 1,
    Knot.Link.IsotopicB.refl _⟩⟩,
    1, one_pos, fun ε h₀ h₁ => ⟨_, isLinkAtRadius_sq_sub h₀ h₁, 1, Knot.Link.IsotopicB.refl _⟩⟩
  have hne : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by simp
  rw [eval_two_terms hne (c₁ := 1) (c₂ := 0) ((coeff_X _ 0).trans (if_pos rfl))
    ((coeff_X _ 0).trans (if_neg hne.symm)) fun d hd _ => (coeff_X d 0).trans (if_neg hd)]
  simp

/-- The link of the line `y = c x` is its great circle, run in the complex direction. -/
theorem exists_isSingularityLink_line (c : ℂ) :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ t, (L 0 t : EuclideanSpace ℝ (Fin 4)) = Knot.torusPoint (1 / √(1 + ‖c‖ ^ 2))
        (‖c‖ / √(1 + ‖c‖ ^ 2)) t (t + c.arg)) ∧
      IsSingularityLink (PlaneCurve.X 1 - algebraMap ℂ convergentSeries c * PlaneCurve.X 0) L := by
  classical
  have hpos : 0 < 1 + ‖c‖ ^ 2 := by positivity
  set r : ℝ := 1 / √(1 + ‖c‖ ^ 2) with hr
  set s : ℝ := ‖c‖ / √(1 + ‖c‖ ^ 2) with hs
  have hr0 : 0 < r := by positivity
  have hsr : s = ‖c‖ * r := by rw [hs, hr]; ring
  have hr2 : r ^ 2 * (1 + ‖c‖ ^ 2) = 1 := by
    rw [hr, div_pow, Real.sq_sqrt hpos.le, one_pow, one_div_mul_cancel hpos.ne']
  have hrs : r ^ 2 + s ^ 2 = 1 := by rw [hsr]; linear_combination hr2
  have heval : ∀ a b : ℂ, eval (PlaneCurve.X 1 - algebraMap ℂ convergentSeries c * PlaneCurve.X 0)
      a b = b - c * a := fun a b => by
    have hc : ∀ d, coeff d
        (PlaneCurve.X 1 - algebraMap ℂ convergentSeries c * PlaneCurve.X 0).1 =
        (if d = Finsupp.single 1 1 then (1 : ℂ) else 0) -
          c * if d = Finsupp.single 0 1 then 1 else 0 := fun d => by
      show coeff d (MvPowerSeries.X (1 : Fin 2) - MvPowerSeries.C c * MvPowerSeries.X 0) = _
      rw [map_sub, coeff_C_mul, coeff_X, coeff_X]
    have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h => by
      simpa using DFunLike.congr_fun h 1
    rw [eval_two_terms hne (c₁ := 1) (c₂ := -c) (by rw [hc]; simp [hne])
      (by rw [hc]; simp [hne.symm]) (fun d h h' => by rw [hc]; simp [h, h'])]
    simp [sub_eq_add_neg]
  let L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    Knot.Link.ofSphereCurve (fun _ t => Knot.torusPoint r s t (t + c.arg))
      (fun _ => Knot.torusPoint.contDiff contDiff_const contDiff_const contDiff_id
        (contDiff_id.add contDiff_const))
      (fun _ _ => Knot.torusPoint.mem_sphere _ _ hrs)
      (fun _ _ => Knot.torusPoint.eq_iff.2 ⟨Or.inr ⟨1, by push_cast; ring⟩,
        Or.inr ⟨1, by push_cast; ring⟩⟩)
      (fun _ t => Knot.torusPoint.deriv_ne_zero (hasDerivAt_id t) ((hasDerivAt_id t).add_const _)
        (Or.inl (by simpa using hr0.ne')))
      (fun _ _ _ _ h => ⟨Subsingleton.elim _ _,
        (Knot.torusPoint.eq_iff.1 h).1.resolve_left hr0.ne'⟩)
  refine ⟨L, fun _ => rfl, 1, one_pos,
    fun ε hε _ => ⟨L, ⟨?_, fun i t => ?_⟩, 1, Knot.Link.IsotopicB.refl _⟩⟩
  · ext p
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    set z := complexCoords (p : EuclideanSpace ℝ (Fin 4)) with hz
    have hmem : p ∈ zeroLocus (PlaneCurve.X 1 - algebraMap ℂ convergentSeries c * PlaneCurve.X 0)
        ε ↔ z 1 = c * z 0 := by
      rw [zeroLocus, Set.mem_ofPred_eq, heval, mul_left_comm, ← mul_sub, mul_eq_zero,
        or_iff_right hεC, sub_eq_zero]
    rw [hmem, Knot.Link.carrier, Set.mem_iUnion]
    have hexp : ∀ t : ℝ, (s : ℂ) * Complex.exp ((t + c.arg : ℝ) * Complex.I) =
        c * (r * Complex.exp (t * Complex.I)) := fun t => by
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
      rw [hsr]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
    constructor
    · rintro ⟨i, t, rfl⟩
      have : z = ![(r : ℂ) * Complex.exp (t * Complex.I),
        (s : ℂ) * Complex.exp ((t + c.arg : ℝ) * Complex.I)] := complexCoords_torusPoint _ _ _ _
      rw [this]
      exact hexp t
    · intro h
      have hp := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 4))
      rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_four] at hp
      have hn : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1 := by
        simp only [Complex.sq_norm, hz, complexCoords, Complex.normSq_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        simp only [Real.norm_eq_abs, sq_abs] at hp
        linear_combination -hp
      have hz0 : ‖z 0‖ = r := by
        rw [h, norm_mul, mul_pow] at hn
        refine (pow_left_inj₀ (norm_nonneg _) hr0.le two_ne_zero).1
          (mul_right_cancel₀ hpos.ne' ?_)
        rw [hr2]
        linear_combination hn
      refine ⟨0, Complex.arg (z 0), Subtype.ext (euclidean_of_complexCoords ?_)⟩
      refine (complexCoords_torusPoint _ _ _ _).trans ?_
      have h0 : (r : ℂ) * Complex.exp (Complex.arg (z 0) * Complex.I) = z 0 := by
        rw [← hz0, Complex.norm_mul_exp_arg_mul_I]
      funext j
      fin_cases j
      · exact h0
      · exact (hexp _).trans ((congrArg (c * ·) h0).trans h.symm)
  · have hd : deriv (fun u => Knot.torusPoint r s u (u + c.arg)) t =
        Knot.torusPoint (r * 1) (s * 1) (t + Real.pi / 2) (t + c.arg + Real.pi / 2) :=
      (Knot.torusPoint.hasDerivAt (hasDerivAt_id' t) ((hasDerivAt_id' t).add_const _)).deriv
    show 0 < (∑ j, conj (complexCoords (Knot.torusPoint r s t (t + c.arg)) j) *
      complexCoords (deriv (fun u => Knot.torusPoint r s u (u + c.arg)) t) j).im
    rw [hd, Fin.sum_univ_two]
    simp only [complexCoords, Knot.torusPoint.apply_zero, Knot.torusPoint.apply_one,
      Knot.torusPoint.apply_two, Knot.torusPoint.apply_three, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_im,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    have h1 := Real.cos_sq_add_sin_sq t
    have h2 := Real.cos_sq_add_sin_sq (t + c.arg)
    linear_combination one_pos (α := ℝ) - hrs - r ^ 2 * h1 - s ^ 2 * h2

/-- The link of `x² - x` is connected. -/
theorem eq_one_of_isSingularityLink_sq_sub {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsSingularityLink (PlaneCurve.X 0 ^ 2 - PlaneCurve.X 0) L) : n = 1 := by
  obtain ⟨ε₀, h₀, h⟩ := h
  have hpos : 0 < min ε₀ 1 / 2 := half_pos (lt_min h₀ one_pos)
  have hlt : min ε₀ 1 / 2 < min ε₀ 1 := half_lt_self (lt_min h₀ one_pos)
  obtain ⟨L', ⟨hL', -⟩, -⟩ := h _ hpos (hlt.trans_le (min_le_left _ _))
  exact eq_one_of_carrier_eq_range L' (axisCircle.contMDiff 0).continuous <|
    (hL'.trans (isLinkAtRadius_sq_sub hpos (hlt.trans_le (min_le_right _ _))).1.symm).trans
      (iSup_unique _)

open scoped ContDiff EuclideanSpace in
/-- Two links of a germ at one radius differ by the numbering of the components and a change of
parameter. -/
theorem equivalent_of_isLinkAtRadius {f : convergentSeries} {ε : ℝ} {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsLinkAtRadius f ε L) (h' : IsLinkAtRadius f ε L') : L.Equivalent L' := by
  obtain ⟨σ, hσ⟩ := L.exists_perm_range_subset_of_carrier_eq L' (h.1.trans h'.1.symm)
  have hne : ∀ {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n},
      IsLinkAtRadius f ε K → ∀ i t,
        deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t ≠ 0 := fun hK i t h0 => by
    have := hK.2 i t
    rw [h0] at this
    simp [complexCoords] at this
  have hinj : ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) i s t,
      (K i s : EuclideanSpace ℝ (Fin 4)) = K i t → ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun K i s t hst => (K.injective (Subtype.ext hst)).2
  have hper : ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) i,
      Function.Periodic (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) (2 * Real.pi) :=
    fun K i t => congrArg Subtype.val (K.periodic i t)
  have hrange : ∀ i, Set.range (fun s => (L' i s : EuclideanSpace ℝ (Fin 4))) ⊆
      Set.range fun s => (L (σ i) s : EuclideanSpace ℝ (Fin 4)) := by
    rintro i _ ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := hσ i ⟨s, rfl⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  have key : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
        ∀ t, (L' i t : EuclideanSpace ℝ (Fin 4)) = L (σ i) (φ t) := fun i => by
    obtain ⟨t, c, hv, hc, hd⟩ := Knot.Link.exists_ne_zero_smul_deriv_of_range_subset
      (L.contDiff_coe_sphere (σ i)) (hper L _) (hne h _) (hinj L _) (L'.contDiff_coe_sphere i)
      (hrange i) (hne h' i 0)
    refine Knot.Link.exists_reparam_of_range_subset (L.contDiff_coe_sphere (σ i)) (hper L _)
      (hne h _) (hinj L _) (L'.contDiff_coe_sphere i) (hper L' i) (hne h' i) (hinj L' i) (hrange i)
      ⟨0, t, hv, c, ?_, hd⟩
    have h1 := h.2 (σ i) t
    have h2 := h'.2 i 0
    have hsmul : ∀ v, complexCoords (c • v) = fun j => (c : ℂ) * complexCoords v j := fun v => by
      funext j; fin_cases j <;> simp [complexCoords, Complex.ext_iff]
    dsimp only at h1 h2 hv
    rw [hd, hv, hsmul] at h2
    simp only [mul_left_comm _ (c : ℂ), ← Finset.mul_sum,
      Complex.im_ofReal_mul] at h2
    exact (pos_iff_pos_of_mul_pos h2).2 h1
  choose φ hφ hpos hφper hφL using key
  exact ⟨σ, Knot.Link.isotopic_of_reparam φ hφ hpos hφper fun i t => Subtype.ext (hφL i t)⟩

/-- A germ has at most one link up to equivalence. -/
theorem equivalent_of_isSingularityLink {f : convergentSeries} {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsSingularityLink f L) (h' : IsSingularityLink f L') : L.Equivalent L' := by
  obtain ⟨ε₀, h₀, h⟩ := h
  obtain ⟨ε₁, h₁, h'⟩ := h'
  have hlt : min ε₀ ε₁ / 2 < min ε₀ ε₁ := half_lt_self (lt_min h₀ h₁)
  have hpos : 0 < min ε₀ ε₁ / 2 := half_pos (lt_min h₀ h₁)
  obtain ⟨K, hK, hKL⟩ := h _ hpos (hlt.trans_le (min_le_left _ _))
  obtain ⟨K', hK', hKL'⟩ := h' _ hpos (hlt.trans_le (min_le_right _ _))
  exact (hKL.symm.trans (equivalent_of_isLinkAtRadius hK hK')).trans hKL'

section Torus

open Knot Real

/-- The value of `x^p - y^q`. -/
theorem eval_pow_sub_pow {p : ℕ} (hp : 0 < p) (q : ℕ) (a b : ℂ) :
    eval (PlaneCurve.X 0 ^ p - PlaneCurve.X 1 ^ q) a b = a ^ p - b ^ q := by
  classical
  have hc : ∀ d, coeff d (PlaneCurve.X 0 ^ p - PlaneCurve.X 1 ^ q : convergentSeries).1 =
      (if d = Finsupp.single 0 p then (1 : ℂ) else 0) -
        if d = Finsupp.single 1 q then 1 else 0 := fun d => by
    show coeff d ((MvPowerSeries.X (R := ℂ) (0 : Fin 2)) ^ p - MvPowerSeries.X 1 ^ q) = _
    rw [map_sub, X_pow_eq, X_pow_eq, coeff_monomial, coeff_monomial]
  have hne : Finsupp.single (0 : Fin 2) p ≠ Finsupp.single 1 q := fun h => by
    simpa [hp.ne'] using DFunLike.congr_fun h 0
  rw [eval, tsum_eq_sum (s := {Finsupp.single 0 p, Finsupp.single 1 q}) fun d hd => ?_,
    Finset.sum_pair hne, hc, hc]
  · simp [hne, hne.symm, sub_eq_add_neg]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    rw [hc, if_neg hd.1, if_neg hd.2]
    simp

/-- The sphere of radius `ε` has a torus `|x| = ε cos α`, `|y| = ε sin α` with
`(ε cos α)^p = (ε sin α)^q`. -/
theorem exists_angle {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ α ∈ Set.Ioo 0 (π / 2), (ε * cos α) ^ p = (ε * sin α) ^ q := by
  have hcont : ContinuousOn (fun α : ℝ => (ε * cos α) ^ p - (ε * sin α) ^ q)
      (Set.Icc 0 (π / 2)) := by fun_prop
  have h0 : (0 : ℝ) ∈ Set.Ioo ((fun α : ℝ => (ε * cos α) ^ p - (ε * sin α) ^ q) (π / 2))
      ((fun α : ℝ => (ε * cos α) ^ p - (ε * sin α) ^ q) 0) := by
    simp [hp.ne', hq.ne', hε]
  obtain ⟨α, hα, h⟩ := intermediate_value_Ioo' (by positivity) hcont h0
  exact ⟨α, hα, sub_eq_zero.1 h⟩

/-- Non-negative radii `a`, `b` with `a² + b² = 1` and `(ε a)^p = (ε b)^q` are those of the torus
of angle `α`. -/
theorem eq_cos_of_pow_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 (π / 2)) (h : (ε * cos α) ^ p = (ε * sin α) ^ q) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hpow : (ε * a) ^ p = (ε * b) ^ q) :
    a = cos α ∧ b = sin α := by
  have hc := TorusRadius.cos_pos_of_mem hα
  have hs := TorusRadius.sin_pos_of_mem hα
  have hcs := cos_sq_add_sin_sq α
  have key : ∀ {a b c d : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 →
      (ε * a) ^ p = (ε * b) ^ q → (ε * c) ^ p = (ε * d) ^ q → ¬a < c := by
    intro a b c d ha hb hc hd hsum h1 h2 hac
    have h3 : a ^ 2 < c ^ 2 := pow_lt_pow_left₀ hac ha two_ne_zero
    have h4 : d < b := (pow_lt_pow_iff_left₀ hd hb two_ne_zero).1 (by linarith)
    have h5 : (ε * a) ^ p < (ε * c) ^ p :=
      pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hac hε) (by positivity) hp.ne'
    have h6 : (ε * d) ^ q < (ε * b) ^ q :=
      pow_lt_pow_left₀ (mul_lt_mul_of_pos_left h4 hε) (by positivity) hq.ne'
    linarith
  have ha' : a = cos α :=
    le_antisymm (not_lt.1 (key hc.le hs.le ha hb (by linarith) h hpow))
      (not_lt.1 (key ha hb hc.le hs.le (by linarith) hpow h))
  refine ⟨ha', (pow_left_inj₀ hb hs.le two_ne_zero).1 ?_⟩
  rw [ha'] at hab
  linarith

/-- The torus link on the torus of angle `α` is the intersection of the curve with the sphere of
radius `ε`. -/
theorem carrier_onTorus_eq_zeroLocus {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (π / 2)) (h : (ε * cos α) ^ p = (ε * sin α) ^ q) :
    (TorusRadius.onTorus p q α hα).carrier =
      zeroLocus (PlaneCurve.X 0 ^ p - PlaneCurve.X 1 ^ q) ε := by
  ext x
  have hc := TorusRadius.cos_pos_of_mem hα
  have hs := TorusRadius.sin_pos_of_mem hα
  have hx : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
    have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have h2 := EuclideanSpace.norm_sq_eq x.1
    rw [h1] at h2
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h2
    linarith
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have hz : ∀ a b r : ℝ, (⟨a / r, b / r⟩ : ℂ) = (ε * (⟨a, b⟩ : ℂ)) / ((ε * r : ℝ) : ℂ) := by
    intro a b r
    rw [Complex.ofReal_mul, mul_div_mul_left _ _ hεC]
    apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
  have hpowC : ((ε * cos α : ℝ) : ℂ) ^ p = ((ε * sin α : ℝ) : ℂ) ^ q := by exact_mod_cast h
  have hsC : ((ε * sin α : ℝ) : ℂ) ^ q ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (mul_pos hε hs).ne')
  have hmem : x ∈ zeroLocus (PlaneCurve.X 0 ^ p - PlaneCurve.X 1 ^ q) ε ↔
      (ε * (⟨x.1 0, x.1 1⟩ : ℂ)) ^ p = (ε * (⟨x.1 2, x.1 3⟩ : ℂ)) ^ q := by
    rw [← sub_eq_zero, ← eval_pow_sub_pow hp]
    rfl
  rw [TorusRadius.mem_carrier_onTorus_iff p q (Or.inl (by exact_mod_cast hp.ne')) α hα, hz, hz,
    zpow_natCast, zpow_natCast, div_pow, div_pow, hpowC, hmem]
  constructor
  · rintro ⟨-, -, h₃⟩
    exact (div_left_inj' hsC).1 h₃
  · intro h₃
    have hn : (ε * ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖) ^ p = (ε * ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖) ^ q := by
      have := congrArg (fun z : ℂ => ‖z‖) h₃
      simpa [abs_of_pos hε] using this
    have hn1 : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      ring
    have hn2 : ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      ring
    obtain ⟨ea, eb⟩ := eq_cos_of_pow_eq hp hq hε hα h (norm_nonneg _) (norm_nonneg _)
      (by rw [hn1, hn2]; linarith) hn
    exact ⟨by rw [← hn1, ea], by rw [← hn2, eb], by rw [h₃]⟩

/-- The torus link winds positively in both coordinates, so it runs as the boundary of the curve in
the ball. -/
theorem isPositiveCurve_onTorus {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 (π / 2)) (k : Fin (Int.gcd p q)) :
    IsPositiveCurve fun t => (TorusRadius.onTorus p q α hα k t : EuclideanSpace ℝ (Fin 4)) := by
  intro t
  have hd : 0 < Int.gcd p q := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast hp.ne')
  have hdiv : ∀ n : ℕ, 0 < n → (Int.gcd p q : ℤ) ∣ n →
      0 < (((n : ℤ) / (Int.gcd p q : ℤ) : ℤ) : ℝ) := fun n hn hdvd => by
    exact_mod_cast Int.ediv_pos_of_pos_of_dvd (by exact_mod_cast hn) (by positivity) hdvd
  have ha := hdiv q hq (Int.gcd_dvd_right _ _)
  have hb := hdiv p hp (Int.gcd_dvd_left _ _)
  set a : ℝ := (((q : ℤ) / (Int.gcd p q : ℤ) : ℤ) : ℝ)
  set b : ℝ := (((p : ℤ) / (Int.gcd p q : ℤ) : ℤ) : ℝ)
  set θ : ℝ := 2 * π * (k : ℕ) * (p : ℤ) / (((p : ℤ) : ℝ) ^ 2 + ((q : ℤ) : ℝ) ^ 2)
  set ψ : ℝ := 2 * π * (k : ℕ) * (q : ℤ) / (((p : ℤ) : ℝ) ^ 2 + ((q : ℤ) : ℝ) ^ 2)
  have hγ : (fun t => (TorusRadius.onTorus p q α hα k t : EuclideanSpace ℝ (Fin 4))) =
      fun t => torusPoint (cos α) (sin α) (a * t + θ) (b * t - ψ) := rfl
  have hderiv : deriv (fun t => torusPoint (cos α) (sin α) (a * t + θ) (b * t - ψ)) t =
      torusPoint (cos α * a) (sin α * b) (a * t + θ + π / 2) (b * t - ψ + π / 2) :=
    (torusPoint.hasDerivAt (by simpa using ((hasDerivAt_id t).const_mul a).add_const θ)
      (by simpa using ((hasDerivAt_id t).const_mul b).sub_const ψ)).deriv
  rw [hγ, hderiv, Fin.sum_univ_two]
  simp only [complexCoords, torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
    torusPoint.apply_three, cos_add_pi_div_two, sin_add_pi_div_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  have h1 := cos_sq_add_sin_sq (a * t + θ)
  have h2 := cos_sq_add_sin_sq (b * t - ψ)
  have hc := TorusRadius.cos_pos_of_mem hα
  have hs := TorusRadius.sin_pos_of_mem hα
  have h : 0 < a * cos α ^ 2 + b * sin α ^ 2 := by positivity
  linear_combination h - a * cos α ^ 2 * h1 - b * sin α ^ 2 * h2

/-- **The link of `x^p = y^q` is the torus link `T(p, q)`**, for all positive `p` and `q`. -/
theorem isSingularityLink_torusLink {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    IsSingularityLink (PlaneCurve.X 0 ^ p - PlaneCurve.X 1 ^ q) (torusLink p q) := by
  refine ⟨1, one_pos, fun ε hε _ => ?_⟩
  obtain ⟨α, hα, h⟩ := exists_angle hp hq hε
  exact ⟨TorusRadius.onTorus p q α hα, ⟨carrier_onTorus_eq_zeroLocus hp hq hε hα h,
    isPositiveCurve_onTorus hp hq hα⟩, (TorusRadius.onTorus_isotopic_torusLink p q α hα).equivalent⟩

/-- The links of `x^p = y^q` are the oriented links equivalent to `T(p, q)`; the cusp `x² = y³`
has the trefoil `T(2, 3)`. -/
theorem isSingularityLink_iff_equivalent_torusLink {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Int.gcd p q)) :
    IsSingularityLink (PlaneCurve.X 0 ^ p - PlaneCurve.X 1 ^ q) L ↔
      (torusLink p q).Equivalent L := by
  refine ⟨equivalent_of_isSingularityLink (isSingularityLink_torusLink hp hq), fun h => ?_⟩
  obtain ⟨ε₀, h₀, h'⟩ := isSingularityLink_torusLink hp hq
  refine ⟨ε₀, h₀, fun ε hε hlt => ?_⟩
  obtain ⟨K, hK, hKL⟩ := h' ε hε hlt
  exact ⟨K, hK, hKL.trans h⟩

end Torus

end SingularityLinkSanity
end PlaneCurve
