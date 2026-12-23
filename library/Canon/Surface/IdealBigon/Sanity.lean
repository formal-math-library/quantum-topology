/-
Tests for `Surface.idealBigon`.
-/
import Canon.Surface.IdealBigon
import Canon.Skein.Surface.Triangulation.Ideal
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Tests for the ideal bigon

* Points.  The centre of the disc and the open disc lie in every bigon; the two ideal vertices
  and the points outside the closed disc do not; a point of the circle lies in the bigon exactly
  when it is not a vertex.  The bigon does not depend on the order of the vertices, and a
  rotation of the disc carries bigons to bigons.
* Topology.  The interior of the bigon is the open disc and its closure the closed disc; its
  boundary points are the points of the circle other than the vertices.  The bigon is not
  compact, so it is not homeomorphic to the closed disc.
* The strip.  For `p ≠ q` the map `z ↦ log ((p - q) (q - z) / (q (p - z)))` is a homeomorphism
  from the bigon onto the closed strip `|Im u| ≤ π / 2` between two parallel lines
  (`stripHomeomorph`); it and its inverse are restrictions of maps that are smooth at every
  point of the bigon and of the strip.
* The edges.  For `p ≠ q` the boundary of the bigon is the union of two disjoint arcs, the open
  arcs of the circle from `p` to `q` and from `q` to `p` (`sphere_diff_eq_union`); the
  homeomorphism with the strip carries them to the two lines, and each arc is homeomorphic to
  the real line (`arcHomeomorph`).  So the boundary is not connected; for `p = q` it is
  connected, which is why the disc without one boundary point is not a bigon.
* Gluing.  The two parametrised arcs along which the bigon with the vertices `1` and `-1` is
  glued to the triangles of a split ideal triangulation run in its two edges.
-/

noncomputable section

namespace Surface

namespace IdealBigonSanity

open Complex Metric Set
open scoped Real ComplexConjugate ContDiff

/-! ### Points of the bigon -/

/-- The centre of the disc lies in every bigon. -/
theorem zero_mem_idealBigon (p q : Circle) : (0 : ℂ) ∈ idealBigon p q := by
  refine ⟨by simp, ?_⟩
  rintro (h | h)
  · exact p.coe_ne_zero h.symm
  · exact q.coe_ne_zero h.symm

/-- The first ideal vertex is removed. -/
theorem left_notMem_idealBigon (p q : Circle) : (p : ℂ) ∉ idealBigon p q :=
  fun h => h.2 (Or.inl rfl)

/-- The second ideal vertex is removed. -/
theorem right_notMem_idealBigon (p q : Circle) : (q : ℂ) ∉ idealBigon p q :=
  fun h => h.2 (Or.inr rfl)

/-- A point of the unit circle lies in the bigon exactly when it is neither of the two ideal
vertices. -/
theorem coe_mem_idealBigon_iff (p q c : Circle) : (c : ℂ) ∈ idealBigon p q ↔ c ≠ p ∧ c ≠ q := by
  constructor
  · intro h
    exact ⟨fun hc => h.2 (Or.inl (congrArg _ hc)), fun hc => h.2 (Or.inr (congrArg _ hc))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [mem_closedBall_zero_iff, Circle.norm_coe], ?_⟩
    rintro (h | h)
    · exact h1 (Circle.coe_injective h)
    · exact h2 (Circle.coe_injective h)

/-- The points outside the closed unit disc do not lie in the bigon. -/
theorem notMem_idealBigon_of_one_lt_norm (p q : Circle) {z : ℂ} (hz : 1 < ‖z‖) :
    z ∉ idealBigon p q := fun h => by
  have h1 : ‖z‖ ≤ 1 := by simpa using h.1
  exact absurd hz (not_lt.2 h1)

/-- The open unit disc lies in the bigon. -/
theorem ball_subset_idealBigon (p q : Circle) : ball (0 : ℂ) 1 ⊆ idealBigon p q := by
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa using hz
  refine ⟨ball_subset_closedBall hz, ?_⟩
  rintro (h | h)
  · rw [h, Circle.norm_coe] at hz1
    exact lt_irrefl _ hz1
  · rw [h, Circle.norm_coe] at hz1
    exact lt_irrefl _ hz1

/-- The bigon does not depend on the order of its two ideal vertices. -/
theorem idealBigon_comm (p q : Circle) : idealBigon p q = idealBigon q p := by
  unfold idealBigon
  rw [Set.pair_comm]

/-- A rotation of the disc carries the bigon with the vertices `p`, `q` onto the bigon with the
rotated vertices. -/
theorem image_mul_idealBigon (c p q : Circle) :
    (fun z : ℂ => (c : ℂ) * z) '' idealBigon p q = idealBigon (c * p) (c * q) := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    refine ⟨by rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]; exact hw, ?_⟩
    rintro (h | h)
    · exact hw' (Or.inl (mul_left_cancel₀ c.coe_ne_zero (h.trans (Circle.coe_mul c p))))
    · exact hw' (Or.inr (mul_left_cancel₀ c.coe_ne_zero (h.trans (Circle.coe_mul c q))))
  · rintro ⟨hz, hz'⟩
    rw [mem_closedBall_zero_iff] at hz
    have hc : (c : ℂ) * ((c : ℂ)⁻¹ * z) = z := mul_inv_cancel_left₀ c.coe_ne_zero z
    refine ⟨(c : ℂ)⁻¹ * z, ⟨?_, ?_⟩, hc⟩
    · rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
      exact hz
    · rintro (h | h)
      · exact hz' (Or.inl (by rw [← hc, h, Circle.coe_mul]))
      · exact hz' (Or.inr (by rw [← hc, Set.mem_singleton_iff.1 h, Circle.coe_mul]; rfl))

/-- For equal vertices the set is the closed disc without one boundary point. -/
theorem idealBigon_self (p : Circle) : idealBigon p p = closedBall 0 1 \ {(p : ℂ)} := by
  unfold idealBigon
  rw [Set.pair_eq_singleton]

/-! ### Topology of the bigon -/

/-- The interior of the bigon is the open unit disc. -/
theorem interior_idealBigon (p q : Circle) : interior (idealBigon p q) = ball 0 1 := by
  refine subset_antisymm ?_ (interior_maximal (ball_subset_idealBigon p q) isOpen_ball)
  rw [← interior_closedBall (0 : ℂ) one_ne_zero]
  exact interior_mono Set.sdiff_subset

/-- The closure of the bigon is the closed unit disc. -/
theorem closure_idealBigon (p q : Circle) : closure (idealBigon p q) = closedBall 0 1 := by
  refine subset_antisymm (closure_minimal Set.sdiff_subset isClosed_closedBall) ?_
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact closure_mono (ball_subset_idealBigon p q)

/-- The boundary points of the bigon, its points that are not interior points, are the points of
the unit circle other than the two ideal vertices. -/
theorem idealBigon_diff_interior (p q : Circle) :
    idealBigon p q \ interior (idealBigon p q) = sphere 0 1 \ {(p : ℂ), (q : ℂ)} := by
  rw [interior_idealBigon]
  ext z
  simp only [idealBigon, mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, mem_sphere_iff_norm,
    sub_zero, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨le_antisymm h1 h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.le, h2⟩, h1.ge⟩

/-- The bigon is not closed in the plane: the ideal vertices are missing. -/
theorem not_isClosed_idealBigon (p q : Circle) : ¬ IsClosed (idealBigon p q) := fun h => by
  have h1 : (p : ℂ) ∈ closure (idealBigon p q) := by
    rw [closure_idealBigon, mem_closedBall_zero_iff, Circle.norm_coe]
  rw [h.closure_eq] at h1
  exact left_notMem_idealBigon p q h1

/-- The bigon is not compact. -/
theorem not_isCompact_idealBigon (p q : Circle) : ¬ IsCompact (idealBigon p q) :=
  fun h => not_isClosed_idealBigon p q h.isClosed

/-- The bigon is not homeomorphic to the closed disc. -/
theorem isEmpty_homeomorph_closedBall (p q : Circle) :
    IsEmpty (idealBigon p q ≃ₜ closedBall (0 : ℂ) 1) := ⟨fun e => by
  have h1 : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have h2 : CompactSpace (idealBigon p q) := e.symm.compactSpace
  exact not_isCompact_idealBigon p q (isCompact_iff_compactSpace.2 h2)⟩

/-! ### The diffeomorphism with a strip -/

/-- The closed strip of the plane between the two parallel lines `Im u = π / 2` and
`Im u = -π / 2`. -/
def strip : Set ℂ :=
  {u | |u.im| ≤ π / 2}

/-- The Möbius transformation that carries the vertex `q` to `0`, the vertex `p` to `∞` and
the unit disc onto the right half-plane. -/
def toHalfPlane (p q : Circle) (z : ℂ) : ℂ :=
  (p - q) * (q - z) / (q * (p - z))

/-- The map from the bigon to the strip: the logarithm of the Möbius transformation. -/
def toStrip (p q : Circle) (z : ℂ) : ℂ :=
  Complex.log (toHalfPlane p q z)

/-- The map from the strip to the bigon. -/
def ofStrip (p q : Circle) (u : ℂ) : ℂ :=
  q * (p * exp u - (p - q)) / (q * exp u - (p - q))

theorem conj_coe (p : Circle) : conj (p : ℂ) = (p : ℂ)⁻¹ :=
  (Circle.coe_inv_eq_conj p).symm

theorem sub_ne_zero_of_ne {p q : Circle} (hpq : p ≠ q) : (p : ℂ) - q ≠ 0 :=
  sub_ne_zero.2 fun h => hpq (Circle.coe_injective h)

/-- The real part of the Möbius transformation: it is positive inside the unit circle, zero on
it and negative outside. -/
theorem two_re_toHalfPlane (p q : Circle) {z : ℂ} (hz : z ≠ p) :
    2 * (toHalfPlane p q z).re * ‖(p : ℂ) - z‖ ^ 2 = ‖(p : ℂ) - q‖ ^ 2 * (1 - ‖z‖ ^ 2) := by
  have hp : (p : ℂ) ≠ 0 := p.coe_ne_zero
  have hq : (q : ℂ) ≠ 0 := q.coe_ne_zero
  have hpz : (p : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hpz' : (p : ℂ)⁻¹ - conj z ≠ 0 := by
    rw [← conj_coe, ← map_sub]
    exact (map_ne_zero _).2 hpz
  have hpz'' : 1 - (p : ℂ) * conj z ≠ 0 := by
    intro h0
    apply hpz'
    field_simp
    linear_combination h0
  have h1 : (2 : ℂ) * ((toHalfPlane p q z).re : ℂ) =
      toHalfPlane p q z + conj (toHalfPlane p q z) := by
    rw [Complex.add_conj]
    push_cast
    ring
  have h2 : ∀ x : ℂ, ((‖x‖ : ℝ) : ℂ) ^ 2 = x * conj x := fun x => (Complex.mul_conj' x).symm
  apply Complex.ofReal_injective
  push_cast
  rw [h1, h2, h2, h2]
  simp only [toHalfPlane, map_div₀, map_mul, map_sub, conj_coe]
  field_simp
  ring

/-- The imaginary part of the Möbius transformation at a point `c` of the unit circle: its sign
is opposite to that of `Im ((c - p) * conj (q - p))`, which tells on which side of the chord
from `p` to `q` the point lies. -/
theorem im_toHalfPlane (p q c : Circle) (hc : c ≠ p) :
    (toHalfPlane p q c).im * ‖(p : ℂ) - c‖ ^ 2 =
      -2 * (((c : ℂ) - p) * conj ((q : ℂ) - p)).im := by
  have hp : (p : ℂ) ≠ 0 := p.coe_ne_zero
  have hq : (q : ℂ) ≠ 0 := q.coe_ne_zero
  have hc0 : (c : ℂ) ≠ 0 := c.coe_ne_zero
  have hpc : (p : ℂ) - c ≠ 0 := sub_ne_zero_of_ne (Ne.symm hc)
  have hcp : (c : ℂ) - p ≠ 0 := sub_ne_zero_of_ne hc
  have h1 : ∀ x : ℂ, (2 : ℂ) * ((x.im : ℝ) : ℂ) * I = x - conj x := fun x => by
    rw [Complex.sub_conj]
    push_cast
    ring
  have h2 : ∀ x : ℂ, ((‖x‖ : ℝ) : ℂ) ^ 2 = x * conj x := fun x => (Complex.mul_conj' x).symm
  apply Complex.ofReal_injective
  have h3 : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  apply mul_left_cancel₀ h3
  push_cast
  have e1 : (2 : ℂ) * I * (((toHalfPlane p q c).im : ℂ) * ((‖(p : ℂ) - c‖ : ℝ) : ℂ) ^ 2) =
      (2 * (((toHalfPlane p q c).im : ℝ) : ℂ) * I) * ((‖(p : ℂ) - c‖ : ℝ) : ℂ) ^ 2 := by ring
  have e2 : (2 : ℂ) * I * (-2 * ((((c : ℂ) - p) * conj ((q : ℂ) - p)).im : ℂ)) =
      -2 * (2 * (((((c : ℂ) - p) * conj ((q : ℂ) - p)).im : ℝ) : ℂ) * I) := by ring
  rw [e1, e2, h1, h1, h2]
  simp only [toHalfPlane, map_div₀, map_mul, map_sub, conj_coe, map_inv₀, inv_inv]
  field_simp
  ring

/-- The Möbius transformation is purely imaginary on the unit circle. -/
theorem re_toHalfPlane_coe (p q c : Circle) (hc : c ≠ p) : (toHalfPlane p q c).re = 0 := by
  have h := two_re_toHalfPlane p q (z := c) fun h => hc (Circle.coe_injective h)
  rw [Circle.norm_coe, one_pow, sub_self, mul_zero] at h
  have hpc : ‖(p : ℂ) - c‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero_of_ne hc.symm))
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · exact absurd h hpc

theorem toHalfPlane_ne_zero {p q : Circle} (hpq : p ≠ q) {z : ℂ} (hz : z ∈ idealBigon p q) :
    toHalfPlane p q z ≠ 0 := by
  have hzp : z ≠ p := fun h => hz.2 (Or.inl h)
  have hzq : z ≠ q := fun h => hz.2 (Or.inr h)
  exact div_ne_zero (mul_ne_zero (sub_ne_zero_of_ne hpq) (sub_ne_zero.2 (Ne.symm hzq)))
    (mul_ne_zero q.coe_ne_zero (sub_ne_zero.2 (Ne.symm hzp)))

theorem toHalfPlane_re_nonneg (p q : Circle) {z : ℂ} (hz : z ∈ idealBigon p q) :
    0 ≤ (toHalfPlane p q z).re := by
  have hzp : z ≠ p := fun h => hz.2 (Or.inl h)
  have h := two_re_toHalfPlane p q hzp
  have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.1
  have hpos : 0 < ‖(p : ℂ) - z‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzp))
    positivity
  have h2 : 0 ≤ ‖(p : ℂ) - q‖ ^ 2 * (1 - ‖z‖ ^ 2) :=
    mul_nonneg (by positivity) (by nlinarith [norm_nonneg z])
  by_contra hneg
  rw [not_le] at hneg
  nlinarith

theorem toHalfPlane_mem_slitPlane {p q : Circle} (hpq : p ≠ q) {z : ℂ}
    (hz : z ∈ idealBigon p q) : toHalfPlane p q z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases (toHalfPlane_re_nonneg p q hz).lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr fun him => toHalfPlane_ne_zero hpq hz (Complex.ext h.symm him)

/-- The map to the strip takes the bigon into the strip. -/
theorem toStrip_mem {p q : Circle} {z : ℂ} (hz : z ∈ idealBigon p q) : toStrip p q z ∈ strip := by
  change |(Complex.log (toHalfPlane p q z)).im| ≤ π / 2
  rw [Complex.log_im, abs_arg_le_pi_div_two_iff]
  exact toHalfPlane_re_nonneg p q hz

theorem exp_re_nonneg {u : ℂ} (hu : u ∈ strip) : 0 ≤ (exp u).re := by
  rw [Complex.exp_re]
  have h := abs_le.1 (show |u.im| ≤ π / 2 from hu)
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le h.1 h.2)

/-- The distance of two points of the unit circle. -/
theorem norm_sub_sq (p q : Circle) : ‖(p : ℂ) - q‖ ^ 2 = 2 - 2 * ((p : ℂ) / q).re := by
  have hp : (p : ℂ) ≠ 0 := p.coe_ne_zero
  have hq : (q : ℂ) ≠ 0 := q.coe_ne_zero
  have h1 : (2 : ℂ) * ((((p : ℂ) / q).re : ℝ) : ℂ) = (p : ℂ) / q + conj ((p : ℂ) / q) := by
    rw [Complex.add_conj]
    push_cast
    ring
  apply Complex.ofReal_injective
  push_cast
  rw [h1, ← Complex.mul_conj']
  simp only [map_div₀, map_sub, conj_coe]
  field_simp
  ring

theorem ofStrip_denom_ne_zero {p q : Circle} (hpq : p ≠ q) {u : ℂ} (hu : u ∈ strip) :
    (q : ℂ) * exp u - (p - q) ≠ 0 := by
  intro h0
  have hq : (q : ℂ) ≠ 0 := q.coe_ne_zero
  have h1 : exp u = (p : ℂ) / q - 1 := by
    field_simp
    linear_combination h0
  have h2 := exp_re_nonneg hu
  rw [h1, Complex.sub_re, Complex.one_re] at h2
  have h3 := norm_sub_sq p q
  have h4 : 0 < ‖(p : ℂ) - q‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero_of_ne hpq)
    positivity
  linarith

/-- The equation that defines the inverse map: a point `z` with `z * (q W - (p - q)) =
q (p W - (p - q))` is not a vertex and is carried to `W` by the Möbius transformation. -/
theorem toHalfPlane_eq_of_mul_eq {p q : Circle} (hpq : p ≠ q) {z W : ℂ} (hW : W ≠ 0)
    (hD : (q : ℂ) * W - (p - q) ≠ 0)
    (hz : z * ((q : ℂ) * W - (p - q)) = q * (p * W - (p - q))) :
    z ≠ p ∧ z ≠ q ∧ toHalfPlane p q z = W := by
  have hq : (q : ℂ) ≠ 0 := q.coe_ne_zero
  have hκ : (p : ℂ) - q ≠ 0 := sub_ne_zero_of_ne hpq
  have hzp : z ≠ p := by
    rintro rfl
    have h1 : ((p : ℂ) - q) * ((p : ℂ) - q) = 0 := by linear_combination (-1 : ℂ) * hz
    exact hκ (mul_self_eq_zero.1 h1)
  have hzq : z ≠ q := by
    rintro rfl
    have h1 : ((p : ℂ) - q) * (q * W) = 0 := by linear_combination (-1 : ℂ) * hz
    exact (mul_ne_zero hκ (mul_ne_zero hq hW)) h1
  refine ⟨hzp, hzq, ?_⟩
  unfold toHalfPlane
  rw [div_eq_iff (mul_ne_zero hq (sub_ne_zero.2 (Ne.symm hzp)))]
  apply mul_right_cancel₀ hD
  linear_combination (W * q - (p - q)) * hz

/-- The map from the strip takes the strip into the bigon, and the Möbius transformation
carries its value at `u` to `exp u`. -/
theorem ofStrip_mem_and {p q : Circle} (hpq : p ≠ q) {u : ℂ} (hu : u ∈ strip) :
    ofStrip p q u ∈ idealBigon p q ∧ toHalfPlane p q (ofStrip p q u) = exp u := by
  have hD := ofStrip_denom_ne_zero hpq hu
  have hz : ofStrip p q u * ((q : ℂ) * exp u - (p - q)) = q * (p * exp u - (p - q)) :=
    div_mul_cancel₀ _ hD
  obtain ⟨hzp, hzq, hW⟩ := toHalfPlane_eq_of_mul_eq hpq (exp_ne_zero u) hD hz
  refine ⟨⟨?_, ?_⟩, hW⟩
  · rw [mem_closedBall_zero_iff]
    have h := two_re_toHalfPlane p q hzp
    rw [hW] at h
    have h1 : 0 < ‖(p : ℂ) - q‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero_of_ne hpq)
      positivity
    have h2 : 0 ≤ 2 * (exp u).re * ‖(p : ℂ) - ofStrip p q u‖ ^ 2 :=
      mul_nonneg (mul_nonneg zero_le_two (exp_re_nonneg hu)) (by positivity)
    have h3 : 0 ≤ 1 - ‖ofStrip p q u‖ ^ 2 := by
      by_contra hneg
      rw [not_le] at hneg
      nlinarith
    have h4 := norm_nonneg (ofStrip p q u)
    nlinarith
  · rintro (h | h)
    · exact hzp h
    · exact hzq h

theorem ofStrip_mem {p q : Circle} (hpq : p ≠ q) {u : ℂ} (hu : u ∈ strip) :
    ofStrip p q u ∈ idealBigon p q :=
  (ofStrip_mem_and hpq hu).1

/-- The map from the strip inverts the map to the strip on the bigon. -/
theorem ofStrip_toStrip {p q : Circle} (hpq : p ≠ q) {z : ℂ} (hz : z ∈ idealBigon p q) :
    ofStrip p q (toStrip p q z) = z := by
  have hq : (q : ℂ) ≠ 0 := q.coe_ne_zero
  have hκ : (p : ℂ) - q ≠ 0 := sub_ne_zero_of_ne hpq
  have hzp : z ≠ p := fun h => hz.2 (Or.inl h)
  have hpz : (p : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzp)
  have hw : toHalfPlane p q z * (q * (p - z)) = (p - q) * (q - z) :=
    div_mul_cancel₀ _ (mul_ne_zero hq hpz)
  have hD : (q : ℂ) * toHalfPlane p q z - (p - q) ≠ 0 := by
    intro h0
    have h1 : ((p : ℂ) - q) * ((p : ℂ) - q) = 0 := by
      linear_combination (-(p - z)) * h0 + (1 : ℂ) * hw
    exact hκ (mul_self_eq_zero.1 h1)
  unfold ofStrip toStrip
  rw [Complex.exp_log (toHalfPlane_ne_zero hpq hz), div_eq_iff hD]
  linear_combination (1 : ℂ) * hw

/-- The map to the strip inverts the map from the strip on the strip. -/
theorem toStrip_ofStrip {p q : Circle} (hpq : p ≠ q) {u : ℂ} (hu : u ∈ strip) :
    toStrip p q (ofStrip p q u) = u := by
  unfold toStrip
  rw [(ofStrip_mem_and hpq hu).2]
  have h := abs_le.1 (show |u.im| ≤ π / 2 from hu)
  exact Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem continuousOn_toHalfPlane (p q : Circle) :
    ContinuousOn (toHalfPlane p q) {z | z ≠ (p : ℂ)} := by
  unfold toHalfPlane
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  exact mul_ne_zero q.coe_ne_zero (sub_ne_zero.2 (Ne.symm hz))

theorem continuousOn_toStrip {p q : Circle} (hpq : p ≠ q) :
    ContinuousOn (toStrip p q) (idealBigon p q) :=
  ((continuousOn_toHalfPlane p q).mono fun _ hz h => hz.2 (Or.inl h)).clog
    fun _ hz => toHalfPlane_mem_slitPlane hpq hz

theorem continuousOn_ofStrip {p q : Circle} (hpq : p ≠ q) :
    ContinuousOn (ofStrip p q) strip := by
  unfold ofStrip
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ofStrip_denom_ne_zero hpq hu

/-- The bigon with two distinct ideal vertices is homeomorphic to the closed strip between two
parallel lines. -/
def stripHomeomorph {p q : Circle} (hpq : p ≠ q) : idealBigon p q ≃ₜ strip where
  toFun z := ⟨toStrip p q z, toStrip_mem z.2⟩
  invFun u := ⟨ofStrip p q u, ofStrip_mem hpq u.2⟩
  left_inv z := Subtype.ext (ofStrip_toStrip hpq z.2)
  right_inv u := Subtype.ext (toStrip_ofStrip hpq u.2)
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_toStrip hpq)).subtype_mk _
  continuous_invFun :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_ofStrip hpq)).subtype_mk _

/-- The homeomorphism with the strip is the restriction of a map that is smooth at every point
of the bigon. -/
theorem contDiffAt_toStrip {p q : Circle} (hpq : p ≠ q) {z : ℂ} (hz : z ∈ idealBigon p q) :
    ContDiffAt ℝ ∞ (toStrip p q) z := by
  have hzp : z ≠ p := fun h => hz.2 (Or.inl h)
  have h1 : ContDiffAt ℂ ∞ (toHalfPlane p q) z := by
    unfold toHalfPlane
    exact (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).div
      (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id))
      (mul_ne_zero q.coe_ne_zero (sub_ne_zero.2 (Ne.symm hzp)))
  have h2 : ContDiffAt ℂ ∞ (toStrip p q) z :=
    (contDiffAt_log (toHalfPlane_mem_slitPlane hpq hz)).comp z h1
  exact h2.restrict_scalars ℝ

/-- The inverse of the homeomorphism with the strip is the restriction of a map that is smooth
at every point of the strip. -/
theorem contDiffAt_ofStrip {p q : Circle} (hpq : p ≠ q) {u : ℂ} (hu : u ∈ strip) :
    ContDiffAt ℝ ∞ (ofStrip p q) u := by
  have h1 : ContDiffAt ℂ ∞ (ofStrip p q) u := by
    unfold ofStrip
    exact (contDiffAt_const.mul ((contDiffAt_const.mul contDiff_exp.contDiffAt).sub
      contDiffAt_const)).div ((contDiffAt_const.mul contDiff_exp.contDiffAt).sub contDiffAt_const)
      (ofStrip_denom_ne_zero hpq hu)
  exact h1.restrict_scalars ℝ

/-- The bigon with two distinct ideal vertices is connected. -/
theorem isConnected_idealBigon {p q : Circle} (hpq : p ≠ q) : IsConnected (idealBigon p q) := by
  refine ⟨⟨0, zero_mem_idealBigon p q⟩, ?_⟩
  have hconv : Convex ℝ strip := by
    have h : strip = (fun u : ℂ => u.im) ⁻¹' Icc (-(π / 2)) (π / 2) := by
      ext u
      exact abs_le (a := u.im) (b := π / 2)
    rw [h]
    exact (convex_Icc _ _).is_linear_preimage Complex.imLm.isLinear
  have himg : idealBigon p q = ofStrip p q '' strip := by
    ext z
    constructor
    · intro hz
      exact ⟨toStrip p q z, toStrip_mem hz, ofStrip_toStrip hpq hz⟩
    · rintro ⟨u, hu, rfl⟩
      exact ofStrip_mem hpq hu
  rw [himg]
  exact hconv.isPreconnected.image _ (continuousOn_ofStrip hpq)

/-! ### The two edges -/

/-- The open arc of the unit circle that runs counterclockwise from `p` to `q`: the points of
the circle on the right of the chord from `p` to `q`. -/
def arc (p q : Circle) : Set ℂ :=
  {z | ‖z‖ = 1 ∧ ((z - p) * conj ((q : ℂ) - p)).im < 0}

/-- The two arcs lie on the two sides of the chord. -/
theorem mem_arc_symm_iff (p q : Circle) (z : ℂ) :
    z ∈ arc q p ↔ ‖z‖ = 1 ∧ 0 < ((z - p) * conj ((q : ℂ) - p)).im := by
  have h : ((z - q) * conj ((p : ℂ) - q)).im = -((z - p) * conj ((q : ℂ) - p)).im := by
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  change ‖z‖ = 1 ∧ ((z - q) * conj ((p : ℂ) - q)).im < 0 ↔ _
  rw [h, neg_lt_zero]

/-- A point of norm one is a point of the circle. -/
theorem exists_coe_eq {z : ℂ} (hz : ‖z‖ = 1) : ∃ c : Circle, (c : ℂ) = z :=
  ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩

/-- The first arc consists of the boundary points of the bigon at which the Möbius
transformation has a positive imaginary part. -/
theorem mem_arc_iff {p q : Circle} (hpq : p ≠ q) {z : ℂ} (hz : z ∈ idealBigon p q) :
    z ∈ arc p q ↔ (toHalfPlane p q z).re = 0 ∧ 0 < (toHalfPlane p q z).im := by
  have hzp : z ≠ p := fun h => hz.2 (Or.inl h)
  have hpos : 0 < ‖(p : ℂ) - z‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzp))
    positivity
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c, rfl⟩ := exists_coe_eq h1
    have hc : c ≠ p := fun h => hzp (congrArg _ h)
    refine ⟨re_toHalfPlane_coe p q c hc, ?_⟩
    have h3 := im_toHalfPlane p q c hc
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith
  · rintro ⟨h1, h2⟩
    have h3 := two_re_toHalfPlane p q hzp
    rw [h1, mul_zero, zero_mul] at h3
    have hz1 : ‖z‖ = 1 := by
      have h4 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.1
      rcases mul_eq_zero.1 h3.symm with h5 | h5
      · exact absurd h5 (pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero_of_ne hpq)))
      · nlinarith [norm_nonneg z]
    obtain ⟨c, rfl⟩ := exists_coe_eq hz1
    have hc : c ≠ p := fun h => hzp (congrArg _ h)
    refine ⟨hz1, ?_⟩
    have h6 := im_toHalfPlane p q c hc
    nlinarith

/-- The boundary of a bigon with two distinct vertices is the union of the two open arcs of the
circle between the vertices. -/
theorem sphere_diff_eq_union {p q : Circle} (hpq : p ≠ q) :
    sphere (0 : ℂ) 1 \ {(p : ℂ), (q : ℂ)} = arc p q ∪ arc q p := by
  ext z
  constructor
  · rintro ⟨hz1, hz2⟩
    rw [mem_sphere_zero_iff_norm] at hz1
    obtain ⟨c, rfl⟩ := exists_coe_eq hz1
    have hcp : c ≠ p := fun h => hz2 (Or.inl (congrArg _ h))
    have hcq : c ≠ q := fun h => hz2 (Or.inr (congrArg _ h))
    have hmem : (c : ℂ) ∈ idealBigon p q := (coe_mem_idealBigon_iff p q c).2 ⟨hcp, hcq⟩
    have hre := re_toHalfPlane_coe p q c hcp
    have him : (toHalfPlane p q c).im ≠ 0 := fun h =>
      toHalfPlane_ne_zero hpq hmem (Complex.ext hre h)
    have h3 := im_toHalfPlane p q c hcp
    have hpos : 0 < ‖(p : ℂ) - c‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero_of_ne hcp.symm)
      positivity
    rcases lt_or_gt_of_ne him with h | h
    · refine Or.inr ((mem_arc_symm_iff p q _).2 ⟨hz1, ?_⟩)
      nlinarith
    · refine Or.inl ⟨hz1, ?_⟩
      nlinarith
  · have key : ∀ z : ℂ, ‖z‖ = 1 → ((z - p) * conj ((q : ℂ) - p)).im ≠ 0 →
        z ∈ sphere (0 : ℂ) 1 \ {(p : ℂ), (q : ℂ)} := by
      intro z hz1 hz2
      refine ⟨mem_sphere_zero_iff_norm.2 hz1, ?_⟩
      rintro (rfl | rfl)
      · simp at hz2
      · rw [Complex.mul_conj] at hz2
        simp at hz2
    rintro (⟨h1, h2⟩ | h)
    · exact key z h1 h2.ne
    · obtain ⟨h1, h2⟩ := (mem_arc_symm_iff p q z).1 h
      exact key z h1 h2.ne'

/-- The two arcs are disjoint. -/
theorem disjoint_arc (p q : Circle) : Disjoint (arc p q) (arc q p) := by
  rw [Set.disjoint_left]
  rintro z ⟨-, h1⟩ h2
  exact absurd h1 (not_lt.2 ((mem_arc_symm_iff p q z).1 h2).2.le)

/-- The homeomorphism with the strip carries the arc from `p` to `q`, and no other point, to the
line `Im u = π / 2`. -/
theorem stripHomeomorph_im_eq_iff {p q : Circle} (hpq : p ≠ q) (z : idealBigon p q) :
    (stripHomeomorph hpq z : ℂ).im = π / 2 ↔ (z : ℂ) ∈ arc p q := by
  change (Complex.log (toHalfPlane p q z)).im = π / 2 ↔ _
  rw [Complex.log_im, arg_eq_pi_div_two_iff, mem_arc_iff hpq z.2]

/-- The homeomorphism with the strip carries the arc from `q` to `p`, and no other point, to the
line `Im u = -π / 2`. -/
theorem stripHomeomorph_im_eq_neg_iff {p q : Circle} (hpq : p ≠ q) (z : idealBigon p q) :
    (stripHomeomorph hpq z : ℂ).im = -(π / 2) ↔ (z : ℂ) ∈ arc q p := by
  change (Complex.log (toHalfPlane p q z)).im = -(π / 2) ↔ _
  rw [Complex.log_im, arg_eq_neg_pi_div_two_iff]
  have hzp : (z : ℂ) ≠ p := fun h => z.2.2 (Or.inl h)
  have hzq : (z : ℂ) ≠ q := fun h => z.2.2 (Or.inr h)
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := two_re_toHalfPlane p q hzp
    rw [h1, mul_zero, zero_mul] at h3
    have hz1 : ‖(z : ℂ)‖ = 1 := by
      have h4 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2.1
      rcases mul_eq_zero.1 h3.symm with h5 | h5
      · exact absurd h5 (pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero_of_ne hpq)))
      · nlinarith [norm_nonneg (z : ℂ)]
    have hmem : (z : ℂ) ∈ sphere (0 : ℂ) 1 \ {(p : ℂ), (q : ℂ)} :=
      ⟨mem_sphere_zero_iff_norm.2 hz1, z.2.2⟩
    rw [sphere_diff_eq_union hpq] at hmem
    rcases hmem with h | h
    · exact absurd ((mem_arc_iff hpq z.2).1 h).2 (not_lt.2 h2.le)
    · exact h
  · intro h
    have hmem : (z : ℂ) ∈ sphere (0 : ℂ) 1 \ {(p : ℂ), (q : ℂ)} := by
      rw [sphere_diff_eq_union hpq]
      exact Or.inr h
    obtain ⟨c, hc⟩ := exists_coe_eq h.1
    have hcp : c ≠ p := fun h' => hzp (by rw [← hc, h'])
    have hre : (toHalfPlane p q z).re = 0 := by
      rw [← hc]
      exact re_toHalfPlane_coe p q c hcp
    refine ⟨hre, ?_⟩
    have him : (toHalfPlane p q z).im ≠ 0 := fun h0 =>
      toHalfPlane_ne_zero hpq z.2 (Complex.ext hre h0)
    rcases lt_or_gt_of_ne him with h4 | h4
    · exact h4
    · exact absurd ((mem_arc_iff hpq z.2).2 ⟨hre, h4⟩)
        (Set.disjoint_right.1 (disjoint_arc p q) h)

/-- An edge of the bigon is an open arc: the arc from `p` to `q` is homeomorphic to the real
line, by the real part of the map to the strip. -/
def arcHomeomorph {p q : Circle} (hpq : p ≠ q) : arc p q ≃ₜ ℝ where
  toFun z := (toStrip p q z).re
  invFun t := ⟨ofStrip p q (t + (π / 2 : ℝ) * I), by
    have hu : ((t : ℂ) + (π / 2 : ℝ) * I) ∈ strip := by
      change |((t : ℂ) + (π / 2 : ℝ) * I).im| ≤ π / 2
      simp [abs_of_pos Real.pi_div_two_pos]
    have h := stripHomeomorph_im_eq_iff hpq ⟨_, ofStrip_mem hpq hu⟩
    apply h.1
    change (toStrip p q (ofStrip p q _)).im = π / 2
    rw [toStrip_ofStrip hpq hu]
    simp⟩
  left_inv z := by
    have hz : (z : ℂ) ∈ idealBigon p q := by
      have h : (z : ℂ) ∈ sphere (0 : ℂ) 1 \ {(p : ℂ), (q : ℂ)} := by
        rw [sphere_diff_eq_union hpq]
        exact Or.inl z.2
      exact ⟨sphere_subset_closedBall h.1, h.2⟩
    have him : (toStrip p q z).im = π / 2 := (stripHomeomorph_im_eq_iff hpq ⟨_, hz⟩).2 z.2
    refine Subtype.ext ?_
    have h1 : ((toStrip p q z).re : ℂ) + (π / 2 : ℝ) * I = toStrip p q z := by
      apply Complex.ext <;> simp [him]
    change ofStrip p q (((toStrip p q z).re : ℂ) + (π / 2 : ℝ) * I) = z
    rw [h1, ofStrip_toStrip hpq hz]
  right_inv t := by
    have hu : ((t : ℂ) + (π / 2 : ℝ) * I) ∈ strip := by
      change |((t : ℂ) + (π / 2 : ℝ) * I).im| ≤ π / 2
      simp [abs_of_pos Real.pi_div_two_pos]
    change (toStrip p q (ofStrip p q _)).re = t
    rw [toStrip_ofStrip hpq hu]
    simp
  continuous_toFun := by
    have h : ContinuousOn (fun z => (toStrip p q z).re) (arc p q) :=
      Complex.continuous_re.comp_continuousOn ((continuousOn_toStrip hpq).mono fun z hz => by
        have h : z ∈ sphere (0 : ℂ) 1 \ {(p : ℂ), (q : ℂ)} := by
          rw [sphere_diff_eq_union hpq]
          exact Or.inl hz
        exact ⟨sphere_subset_closedBall h.1, h.2⟩)
    exact continuousOn_iff_continuous_domRestrict.1 h
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuousOn_ofStrip hpq).comp_continuous (by fun_prop) fun t => ?_
    change |((t : ℂ) + (π / 2 : ℝ) * I).im| ≤ π / 2
    simp [abs_of_pos Real.pi_div_two_pos]

/-- Each edge of a bigon is connected. -/
theorem isConnected_arc {p q : Circle} (hpq : p ≠ q) : IsConnected (arc p q) := by
  rw [isConnected_iff_connectedSpace]
  exact (arcHomeomorph hpq).symm.surjective.connectedSpace (arcHomeomorph hpq).symm.continuous

/-- The boundary of a bigon with two distinct vertices is not connected: it has two edges. -/
theorem not_isPreconnected_boundary {p q : Circle} (hpq : p ≠ q) :
    ¬ IsPreconnected (sphere (0 : ℂ) 1 \ {(p : ℂ), (q : ℂ)}) := by
  intro hconn
  obtain ⟨a, ha⟩ := (isConnected_arc hpq).nonempty
  obtain ⟨b, hb⟩ := (isConnected_arc hpq.symm).nonempty
  have hmem : ∀ z, z ∈ arc p q ∪ arc q p → z ∈ sphere (0 : ℂ) 1 \ {(p : ℂ), (q : ℂ)} :=
    fun z hz => by rwa [sphere_diff_eq_union hpq]
  have hcont : ContinuousOn (fun z : ℂ => ((z - p) * conj ((q : ℂ) - p)).im)
      (sphere (0 : ℂ) 1 \ {(p : ℂ), (q : ℂ)}) := by fun_prop
  obtain ⟨z, hz, hz0⟩ := hconn.intermediate_value₂ (hmem a (Or.inl ha)) (hmem b (Or.inr hb))
    hcont continuousOn_const ha.2.le ((mem_arc_symm_iff p q b).1 hb).2.le
  rw [sphere_diff_eq_union hpq] at hz
  rcases hz with h | h
  · exact h.2.ne hz0
  · exact ((mem_arc_symm_iff p q z).1 h).2.ne' hz0

/-- For `p = q` the boundary, the circle without one point, is connected: the disc without one
boundary point has one edge only, and it is not an ideal bigon. -/
theorem isConnected_boundary_self (p : Circle) :
    IsConnected (sphere (0 : ℂ) 1 \ {(p : ℂ)}) := by
  have himg : sphere (0 : ℂ) 1 \ {(p : ℂ)} =
      (fun t : ℝ => (p : ℂ) * exp (t * I)) '' Ioo 0 (2 * π) := by
    ext z
    constructor
    · rintro ⟨hz1, hz2⟩
      rw [mem_sphere_zero_iff_norm] at hz1
      have hp : (p : ℂ) ≠ 0 := p.coe_ne_zero
      have hc1 : ‖z / (p : ℂ)‖ = 1 := by rw [norm_div, hz1, Circle.norm_coe, div_one]
      have hc : exp (arg (z / (p : ℂ)) * I) = z / (p : ℂ) := by
        have h := Complex.norm_mul_exp_arg_mul_I (z / (p : ℂ))
        rwa [hc1, ofReal_one, one_mul] at h
      have harg : arg (z / (p : ℂ)) ≠ 0 := by
        intro h0
        rw [h0, ofReal_zero, zero_mul, Complex.exp_zero] at hc
        exact hz2 (by rw [Set.mem_singleton_iff, ← div_eq_one_iff_eq hp]; exact hc.symm)
      rcases lt_or_gt_of_ne harg with h | h
      · refine ⟨arg (z / (p : ℂ)) + 2 * π, ⟨by linarith [neg_pi_lt_arg (z / (p : ℂ))], by linarith⟩,
          ?_⟩
        have h2 : exp (((arg (z / (p : ℂ)) + 2 * π : ℝ) : ℂ) * I) = z / (p : ℂ) := by
          push_cast
          rw [add_mul, Complex.exp_add, hc, Complex.exp_two_pi_mul_I, mul_one]
        change (p : ℂ) * exp (((arg (z / (p : ℂ)) + 2 * π : ℝ) : ℂ) * I) = z
        rw [h2, mul_div_cancel₀ _ hp]
      · refine ⟨arg (z / (p : ℂ)), ⟨h, by linarith [arg_le_pi (z / (p : ℂ)), Real.pi_pos]⟩, ?_⟩
        change (p : ℂ) * exp ((arg (z / (p : ℂ)) : ℂ) * I) = z
        rw [hc, mul_div_cancel₀ _ hp]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, one_mul,
          Complex.norm_exp_ofReal_mul_I]
      · intro h
        have h1 : exp (t * I) = 1 :=
          mul_left_cancel₀ p.coe_ne_zero ((Set.mem_singleton_iff.1 h).trans (mul_one _).symm)
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
        have h2 : t = n * (2 * π) := by
          have h3 : (t : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
            have h4 : (t : ℂ) * I = ((n * (2 * π) : ℝ) : ℂ) * I := by
              rw [hn]
              push_cast
              ring
            exact mul_right_cancel₀ I_ne_zero h4
          exact_mod_cast h3
        rw [h2] at ht0 ht1
        have h5 : (0 : ℝ) < n := by
          by_contra hneg
          rw [not_lt] at hneg
          nlinarith [Real.pi_pos]
        have h6 : (n : ℝ) < 1 := by
          by_contra hneg
          rw [not_lt] at hneg
          nlinarith [Real.pi_pos]
        have h7 : (0 : ℤ) < n := by exact_mod_cast h5
        have h8 : n < (1 : ℤ) := by exact_mod_cast h6
        omega
  rw [himg]
  refine ⟨⟨_, ⟨π, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, rfl⟩⟩, ?_⟩
  exact isPreconnected_Ioo.image _ (by fun_prop)

/-! ### Values in the model with the vertices `1` and `-1` -/

/-- In the bigon with the vertices `1` and `-1` the point `i` lies on the arc from `1` to `-1`
and the point `-i` on the arc from `-1` to `1`: the arcs run counterclockwise. -/
theorem I_mem_arc : I ∈ arc 1 (-1) ∧ -I ∈ arc (-1) 1 := by
  refine ⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩⟩
  · have h : ((-1 : Circle) : ℂ) = -1 := rfl
    rw [h, Circle.coe_one]
    simp [Complex.mul_im]
  · have h : ((-1 : Circle) : ℂ) = -1 := rfl
    rw [h, Circle.coe_one]
    simp [Complex.mul_im]

/-- The map to the strip takes the centre of the disc, in the bigon with the vertices `1` and
`-1`, to the point `log 2` of the real axis. -/
theorem toStrip_one_neg_one_zero : toStrip 1 (-1) 0 = Real.log 2 := by
  have h : ((-1 : Circle) : ℂ) = -1 := rfl
  unfold toStrip toHalfPlane
  rw [h, Circle.coe_one]
  norm_num

/-! ### The bigons of a split ideal triangulation -/

open CombinatorialTriangulation in
/-- A split ideal triangulation glues the bigon with the vertices `1` and `-1` to its triangles
along two parametrised arcs.  Away from its end points the first one runs in the arc from `1` to
`-1`, and the second one in the arc from `-1` to `1`. -/
theorem bigonSideArc_mem_arc (t : unitInterval) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    bigonSideArc 0 t ∈ arc 1 (-1) ∧ bigonSideArc 1 t ∈ arc (-1) 1 := by
  have h : ((-1 : Circle) : ℂ) = -1 := rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [bigonSideArc, Complex.norm_exp_ofReal_mul_I]
  · rw [h, Circle.coe_one, bigonSideArc]
    have hsin : 0 < Real.sin (π * ((t : ℝ) + ((0 : Fin 2) : ℕ))) := by
      simp only [Fin.val_zero, Nat.cast_zero, add_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im]
    nlinarith
  · rw [bigonSideArc, Complex.norm_exp_ofReal_mul_I]
  · rw [h, Circle.coe_one, bigonSideArc]
    have hsin : Real.sin (π * ((t : ℝ) + ((1 : Fin 2) : ℕ))) < 0 := by
      simp only [Fin.val_one, Nat.cast_one]
      rw [mul_add, mul_one, Real.sin_add_pi]
      exact neg_lt_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by nlinarith [Real.pi_pos]))
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im]
    nlinarith

end IdealBigonSanity

end Surface

end
