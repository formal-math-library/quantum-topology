import Canon.Published3.Topology.MoebiusBand
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.UnitInterval

/-!
# Tests of the Möbius band

* the fibres over the circle are real lines that turn by half a turn, with values over `1` and `-1`;
* the band is the strip `[0, 1] × ℝ` with the two ends glued with a flip;
* the band without its core is connected, which fails for an annulus;
* the boundary of the compact band is one curve that goes round the solid torus twice.
-/

namespace Published3

open Complex Topology

/-- The product of a unit complex number and its conjugate. -/
private theorem coe_mul_conj (u : Circle) : (u : ℂ) * starRingEnd ℂ u = 1 := by
  simp [Complex.mul_conj]

/-- Every unit complex number has a square root. -/
private theorem exists_sq_eq (w : Circle) : ∃ u : Circle, u ^ 2 = w := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  exact ⟨Circle.exp (θ / 2), by rw [sq, ← Circle.exp_add, add_halves]⟩

/-- Property. The fibre over the square of `u` is the real line through `u`. -/
theorem mem_moebiusBand_sq_iff (z : ℂ) (u : Circle) :
    (z, u ^ 2) ∈ moebiusBand ↔ ∃ r : ℝ, z = r * u := by
  constructor
  · rintro ⟨⟨r, v⟩, h⟩
    have h1 : (r : ℂ) * v = z := congrArg Prod.fst h
    have h2 : (v : ℂ) ^ 2 = (u : ℂ) ^ 2 := congrArg (fun p : ℂ × Circle => (p.2 : ℂ)) h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact ⟨r, by rw [← h1, h3]⟩
    · exact ⟨-r, by rw [← h1, h3]; push_cast; ring⟩
  · rintro ⟨r, rfl⟩
    exact ⟨(r, u), rfl⟩

/-- Property. The band is given by the equation `z = w * conj z`. -/
theorem mem_moebiusBand_iff (z : ℂ) (w : Circle) :
    (z, w) ∈ moebiusBand ↔ z = w * starRingEnd ℂ z := by
  obtain ⟨u, rfl⟩ := exists_sq_eq w
  rw [mem_moebiusBand_sq_iff, Circle.coe_pow]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [map_mul, conj_ofReal]
    linear_combination -(r : ℂ) * u * coe_mul_conj u
  · intro h
    refine ⟨(z * starRingEnd ℂ u).re, ?_⟩
    have hr : starRingEnd ℂ (z * starRingEnd ℂ u) = z * starRingEnd ℂ u := by
      rw [map_mul, conj_conj]
      linear_combination -starRingEnd ℂ u * h - starRingEnd ℂ z * u * coe_mul_conj u
    rw [conj_eq_iff_re.1 hr]
    linear_combination -z * coe_mul_conj u

/-- Value. Over `1` the band has the real line, over `-1` the imaginary line; so the fibre does not
come back as it was after half the circle. -/
theorem mem_moebiusBand_one_iff (z : ℂ) :
    ((z, 1) ∈ moebiusBand ↔ z.im = 0) ∧
      ((z, Circle.exp Real.pi) ∈ moebiusBand ↔ z.re = 0) := by
  constructor
  · rw [mem_moebiusBand_iff, Circle.coe_one, one_mul, eq_comm, conj_eq_iff_im]
  · rw [mem_moebiusBand_iff, Circle.coe_exp, exp_pi_mul_I, Complex.ext_iff]
    simp only [neg_mul, one_mul, neg_re, conj_re, neg_im, conj_im, neg_neg, and_true]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Non-example. The point `(i, 1)` of the solid torus does not lie on the band, and the point
`(1, 1)` does. -/
theorem I_one_notMem_moebiusBand :
    (I, (1 : Circle)) ∉ moebiusBand ∧ ((1 : ℂ), (1 : Circle)) ∈ moebiusBand := by
  rw [(mem_moebiusBand_one_iff _).1, (mem_moebiusBand_one_iff _).1]
  simp

/-- Property. The core circle `{0} × S¹` lies on the band. -/
theorem zero_mem_moebiusBand (w : Circle) : (0, w) ∈ moebiusBand := by
  simp [mem_moebiusBand_iff]

/-- Property. The band is a closed subset of the solid torus. -/
theorem isClosed_moebiusBand : IsClosed moebiusBand := by
  have h : moebiusBand = {p : ℂ × Circle | p.1 = p.2 * starRingEnd ℂ p.1} :=
    Set.ext fun p => mem_moebiusBand_iff p.1 p.2
  rw [h]
  exact isClosed_eq continuous_fst
    ((continuous_subtype_val.comp continuous_snd).mul (continuous_conj.comp continuous_fst))

/-- Property. **The band is one-sided**: it stays connected when its core circle is taken out. -/
theorem isConnected_moebiusBand_diff_core :
    IsConnected {p : ℂ × Circle | p ∈ moebiusBand ∧ p.1 ≠ 0} := by
  have h : {p : ℂ × Circle | p ∈ moebiusBand ∧ p.1 ≠ 0} =
      (fun p : ℝ × Circle => ((p.1 : ℂ) * p.2, p.2 ^ 2)) '' (Set.Ioi 0 ×ˢ Set.univ) := by
    ext ⟨z, w⟩
    constructor
    · rintro ⟨⟨⟨r, u⟩, h⟩, h0⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      have hr : r ≠ 0 := fun hr => h0 (by simp [hr])
      rcases lt_or_gt_of_ne hr with hr | hr
      · refine ⟨(-r, u * Circle.exp Real.pi), ⟨neg_pos.2 hr, trivial⟩, Prod.ext ?_ ?_⟩
        · simp [exp_pi_mul_I]
        · refine Subtype.ext ?_
          simp [exp_pi_mul_I]
      · exact ⟨(r, u), ⟨hr, trivial⟩, rfl⟩
    · rintro ⟨⟨r, u⟩, ⟨hr, -⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨⟨(r, u), rfl⟩, mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt hr)) (Circle.coe_ne_zero u)⟩
  rw [h]
  refine (isConnected_Ioi.prod isConnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

/-- Property. The boundary of the compact band, which is the part of the band on the torus
`‖z‖ = 1`, is the closed curve `u ↦ (u, u ^ 2)`: it goes round the solid torus twice. -/
theorem moebiusBand_inter_torus :
    {p : ℂ × Circle | p ∈ moebiusBand ∧ ‖p.1‖ = 1} = Set.range fun u : Circle => ((u : ℂ), u ^ 2) := by
  ext ⟨z, w⟩
  constructor
  · rintro ⟨⟨⟨r, u⟩, h⟩, h1⟩
    have hz : (r : ℂ) * u = z := congrArg Prod.fst h
    have hw : u ^ 2 = w := congrArg Prod.snd h
    have hr : |r| = 1 := by
      rwa [← hz, norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_eq_abs] at h1
    rcases eq_or_eq_neg_of_abs_eq hr with rfl | rfl
    · exact ⟨u, Prod.ext (by simpa using hz) hw⟩
    · refine ⟨u * Circle.exp Real.pi, Prod.ext ?_ (Subtype.ext ?_)⟩
      · simpa [exp_pi_mul_I] using hz
      · simpa [exp_pi_mul_I] using congrArg Subtype.val hw
  · rintro ⟨u, h⟩
    have hz : (u : ℂ) = z := congrArg Prod.fst h
    have hw : u ^ 2 = w := congrArg Prod.snd h
    exact ⟨⟨(1, u), Prod.ext (by simpa using hz) hw⟩, hz ▸ Circle.norm_coe u⟩

/-- Property. **The band is a strip whose ends are glued with a flip**: it is the quotient of
`[0, 1] × ℝ` in which `(0, t)` and `(1, -t)` are one point. -/
theorem exists_isQuotientMap_moebiusBand :
    ∃ f : unitInterval × ℝ → moebiusBand, IsQuotientMap f ∧ ∀ x y, f x = f y ↔
      x = y ∨ (x.1 = 0 ∧ y.1 = 1 ∧ y.2 = -x.2) ∨ (x.1 = 1 ∧ y.1 = 0 ∧ y.2 = -x.2) := by
  let g : unitInterval × ℝ → ℂ × Circle := fun x =>
    ((x.2 : ℂ) * Circle.exp (Real.pi * x.1), Circle.exp (Real.pi * x.1) ^ 2)
  have hg : Continuous g := by fun_prop
  have hp : IsProperMap g := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hg, fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_closedBall 0
    refine (isCompact_univ.prod (isCompact_closedBall (0 : ℝ) R)).of_isClosed_subset
      (hK.isClosed.preimage hg) fun x hx => ⟨trivial, ?_⟩
    have h : ‖(x.2 : ℂ) * Circle.exp (Real.pi * x.1)‖ ≤ R := by
      simpa only [mem_closedBall_zero_iff] using hR ⟨_, hx, rfl⟩
    rwa [norm_mul, Circle.norm_coe, mul_one, norm_real, ← mem_closedBall_zero_iff] at h
  have hm : ∀ x, g x ∈ moebiusBand := fun x => ⟨(x.2, Circle.exp (Real.pi * x.1)), rfl⟩
  have hpi : (Circle.exp Real.pi : ℂ) = -1 := by simp [exp_pi_mul_I]
  refine ⟨fun x => ⟨g x, hm x⟩, ?_, fun x y => ?_⟩
  · refine (hp.isClosedMap.subtype_mk hm).isQuotientMap (hg.subtype_mk hm) ?_
    rintro ⟨_, ⟨r, u⟩, rfl⟩
    have h1 := neg_pi_lt_arg (u : ℂ)
    have h2 := arg_le_pi (u : ℂ)
    have hu : Circle.exp (arg (u : ℂ)) = u := Circle.exp_arg u
    rcases le_or_gt 0 (arg (u : ℂ)) with h | h
    · refine ⟨(⟨arg (u : ℂ) / Real.pi, div_nonneg h Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 h2⟩, r), Subtype.ext ?_⟩
      simp only [g, mul_div_cancel₀ _ Real.pi_pos.ne', hu]
    · refine ⟨(⟨(arg (u : ℂ) + Real.pi) / Real.pi, div_nonneg (by linarith) Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (by linarith)⟩, -r), Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))⟩
      · simp only [g, mul_div_cancel₀ _ Real.pi_pos.ne', Circle.exp_add, hu, Circle.coe_mul, hpi]
        push_cast
        ring
      · simp only [g, mul_div_cancel₀ _ Real.pi_pos.ne', Circle.exp_add, hu, Circle.coe_mul, hpi,
          Circle.coe_pow]
        ring
  · rw [Subtype.mk.injEq]
    obtain ⟨⟨s, hs0, hs1⟩, t⟩ := x
    obtain ⟨⟨s', hs0', hs1'⟩, t'⟩ := y
    constructor
    · intro h
      have h1 : (t : ℂ) * Circle.exp (Real.pi * s) = t' * Circle.exp (Real.pi * s') :=
        congrArg Prod.fst h
      have h2 : Circle.exp (Real.pi * s) ^ 2 = Circle.exp (Real.pi * s') ^ 2 := congrArg Prod.snd h
      rw [sq, sq, ← Circle.exp_add, ← Circle.exp_add] at h2
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
      have hm' : s = s' + m := by
        have : 2 * Real.pi * (s - (s' + m)) = 0 := by linear_combination hm
        linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
      have hm1 : m < 2 := by exact_mod_cast (by linarith : (m : ℝ) < 2)
      have hm2 : -2 < m := by exact_mod_cast (by linarith : (-2 : ℝ) < m)
      obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by omega
      · left
        obtain rfl : s = s' := by simpa using hm'
        have h3 := mul_right_cancel₀ (Circle.coe_ne_zero _) h1
        rw [ofReal_inj.1 h3]
      · right; right
        obtain ⟨rfl, rfl⟩ : s' = 0 ∧ s = 1 := by
          push_cast at hm'
          exact ⟨by linarith, by linarith⟩
        refine ⟨rfl, rfl, ?_⟩
        rw [mul_one, hpi, mul_zero, Circle.exp_zero, Circle.coe_one, mul_one] at h1
        exact_mod_cast (by linear_combination -h1 : (t' : ℂ) = -t)
      · right; left
        obtain ⟨rfl, rfl⟩ : s' = 1 ∧ s = 0 := by
          push_cast at hm'
          exact ⟨by linarith, by linarith⟩
        refine ⟨rfl, rfl, ?_⟩
        rw [mul_one, hpi, mul_zero, Circle.exp_zero, Circle.coe_one, mul_one] at h1
        exact_mod_cast (by linear_combination h1 : (t' : ℂ) = -t)
    · have hpi2 : Circle.exp Real.pi ^ 2 = 1 := Subtype.ext (by simp [exp_pi_mul_I])
      rintro (h | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
      · rw [h]
      · obtain rfl : s = 0 := congrArg Subtype.val h0
        obtain rfl : s' = 1 := congrArg Subtype.val h1
        obtain rfl : t' = -t := h2
        simp only [g, mul_zero, mul_one, Circle.exp_zero, hpi, hpi2, Circle.coe_one, one_pow]
        push_cast
        rw [neg_mul_neg, mul_one]
      · obtain rfl : s = 1 := congrArg Subtype.val h0
        obtain rfl : s' = 0 := congrArg Subtype.val h1
        obtain rfl : t' = -t := h2
        simp only [g, mul_zero, mul_one, Circle.exp_zero, hpi, hpi2, Circle.coe_one, one_pow]
        push_cast
        rw [mul_neg_one]

end Published3
