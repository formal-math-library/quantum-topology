/-
Coordinates around the middle thirds of the edges of a truncated tetrahedron.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.BlowUp
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LinkCircles

/-!
# Coordinates around an edge

Near a vertex the octahedron is parametrised by the place `s` between the two faces at the corners
and the two coordinates `a`, `c` that vanish at the vertex.  Composed with the blow up this extends
continuously to `a = c = 0`, where it runs along the middle third of the edge.  The two layers,
glued along `a = 0` and `c = 0`, turn the quadrant `(a, c)` into a disc: `a - c` is the real part
and `a + c` the absolute value.

## Main definitions

* `FundamentalShadowLink.TubeDisc`, `FundamentalShadowLink.tubeBlock`.

## Main results

* `FundamentalShadowLink.tubeBlock_eq_blowUp`, `tubeBlock_of_eq_zero`.
* `FundamentalShadowLink.tubeBlock_small`: the coordinates across the edge are the small ones.
-/

noncomputable section

open Set Topology Equiv Metric
open scoped unitInterval

namespace FundamentalShadowLink

/-- The point of the octahedron near the vertex between the corners `0` and `1`. -/
def octTube (s a c : ℝ) : Fin 4 → ℝ :=
  ![1 / 2 - s * (a + c), 1 / 2 - (1 - s) * (a + c), a, c]

/-- The weights of its blow up, divided by `a + c`. -/
def tubeWeight (s a c : ℝ) : Fin 4 → ℝ :=
  ![(1 / 2 - s * (a + c)) * (1 - s) * ((1 / 2 - a) * (1 / 2 - c)),
    (1 / 2 - (1 - s) * (a + c)) * s * ((1 / 2 - a) * (1 / 2 - c)),
    a * (s * (1 - s) * (a + c)) * (1 / 2 - c), c * (s * (1 - s) * (a + c)) * (1 / 2 - a)]

/-- Its blown up coordinates, which make sense for `a + c = 0` also. -/
def tubeCoord (s a c : ℝ) (m : Fin 4) : ℝ :=
  (2 * octTube s a c m + tubeWeight s a c m / ∑ j, tubeWeight s a c j) / 3

variable {s a c : ℝ}

/-- The weights of a point near a vertex have the factor `a + c`. -/
theorem blowWeight_octTube (m : Fin 4) :
    blowWeight (octTube s a c) m = (a + c) * tubeWeight s a c m := by
  have h : ∀ i : Fin 4, Finset.univ.erase i =
      (![{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}] : Fin 4 → Finset (Fin 4)) i := by decide
  unfold blowWeight
  rw [h]
  fin_cases m <;> simp [octTube, tubeWeight] <;> ring

/-- A point near a vertex but not equal to it lies in the octahedron without its vertices. -/
theorem octTube_mem (hs : s ∈ I) (ha : 0 ≤ a) (hc : 0 ≤ c) (hρ : a + c ≤ 1 / 5)
    (h0 : 0 < a + c) : octTube s a c ∈ octBelow 1 := by
  have h1 : 0 ≤ s * (a + c) ∧ s * (a + c) ≤ a + c :=
    ⟨mul_nonneg hs.1 h0.le, mul_le_of_le_one_left h0.le hs.2⟩
  refine ⟨⟨fun i => ?_, by simp [octTube, Fin.sum_univ_four]; ring⟩, fun i j hij => ?_⟩
  · fin_cases i <;> simp [octTube] <;> constructor <;> nlinarith
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [octTube]; nlinarith)

/-- The blow up of a point near a vertex. -/
theorem blowUp_octTube (h0 : 0 < a + c) (m : Fin 4) :
    blowUp (octTube s a c) m = tubeCoord s a c m := by
  simp only [blowUp, tubeCoord, blowWeight_octTube, ← Finset.mul_sum, mul_div_mul_left _ _ h0.ne']

/-- The bounds on the weights. -/
theorem tubeWeight_bounds (hs : s ∈ I) (ha : 0 ≤ a) (hc : 0 ≤ c) (hρ : a + c ≤ 1 / 5) :
    (∀ m, 0 ≤ tubeWeight s a c m) ∧ 27 / 1000 ≤ ∑ j, tubeWeight s a c j ∧
      tubeWeight s a c 2 ≤ 1 / 200 ∧ tubeWeight s a c 3 ≤ 1 / 200 := by
  obtain ⟨s0, s1⟩ := hs
  have hq : 0 ≤ s * (a + c) ∧ s * (a + c) ≤ 1 / 5 ∧ (1 - s) * (a + c) ≤ 1 / 5 ∧
      0 ≤ (1 - s) * (a + c) := by
    refine ⟨by positivity, ?_, ?_, mul_nonneg (by linarith) (by linarith)⟩ <;> nlinarith
  have hA : 9 / 100 ≤ (1 / 2 - a) * (1 / 2 - c) := by
    have := mul_le_mul (show (3 : ℝ) / 10 ≤ 1 / 2 - a by linarith)
      (show (3 : ℝ) / 10 ≤ 1 / 2 - c by linarith) (by norm_num) (by linarith)
    linarith
  have hm : 0 ≤ s * (1 - s) * (a + c) ∧ s * (1 - s) * (a + c) ≤ 1 / 20 := by
    have : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have h2 : 0 ≤ s * (1 - s) := mul_nonneg s0 (by linarith)
    exact ⟨by positivity, by nlinarith⟩
  have hle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 / 5 → 0 ≤ y → y ≤ 1 / 5 →
      x * (s * (1 - s) * (a + c)) * (1 / 2 - y) ≤ 1 / 200 := fun {x y} hx hx' hy hy' => by
    have := mul_le_mul (mul_le_mul hx' hm.2 hm.1 (by norm_num))
      (show (1 : ℝ) / 2 - y ≤ 1 / 2 by linarith) (by linarith) (by norm_num)
    linarith
  have hnn : ∀ m, 0 ≤ tubeWeight s a c m := fun m => by
    fin_cases m <;> simp [tubeWeight]
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    · exact mul_nonneg (mul_nonneg (by linarith) s0) (by linarith)
    · exact mul_nonneg (mul_nonneg ha hm.1) (by linarith)
    · exact mul_nonneg (mul_nonneg hc hm.1) (by linarith)
  refine ⟨hnn, ?_, ?_, ?_⟩
  · have h01 : 27 / 1000 ≤ tubeWeight s a c 0 + tubeWeight s a c 1 := by
      simp [tubeWeight]
      nlinarith
    rw [Fin.sum_univ_four]
    linarith [hnn 2, hnn 3]
  · simpa [tubeWeight] using hle ha (by linarith) hc (by linarith)
  · simpa [tubeWeight] using hle hc (by linarith) ha (by linarith)

/-- The disc around a point of the link. -/
abbrev TubeDisc : Type := ↥(closedBall (0 : ℂ) (1 / 5))

/-- The first coordinate across the edge. -/
def discA (z : TubeDisc) : ℝ := (‖z.1‖ + z.1.re) / 2

/-- The second coordinate across the edge. -/
def discC (z : TubeDisc) : ℝ := (‖z.1‖ - z.1.re) / 2

/-- The coordinates across the edge are nonnegative with sum the absolute value. -/
theorem discA_discC (z : TubeDisc) :
    0 ≤ discA z ∧ 0 ≤ discC z ∧ discA z + discC z = ‖z.1‖ ∧ ‖z.1‖ ≤ 1 / 5 := by
  have h := abs_le.1 (Complex.abs_re_le_norm z.1)
  refine ⟨?_, ?_, by simp only [discA, discC]; ring, mem_closedBall_zero_iff.1 z.2⟩ <;>
    simp only [discA, discC] <;> linarith

/-- On the real axis one of the two coordinates across the edge vanishes, and only there. -/
theorem discA_mul_discC_eq_zero_iff (z : TubeDisc) :
    discA z = 0 ∨ discC z = 0 ↔ z.1.im = 0 := by
  have h := Complex.sq_norm z.1
  rw [Complex.normSq_apply] at h
  constructor
  · rintro (e | e) <;> simp only [discA, discC] at e <;>
      exact mul_self_eq_zero.1 (by nlinarith [norm_nonneg z.1])
  · intro e
    rw [e] at h
    have : (‖z.1‖ + z.1.re) * (‖z.1‖ - z.1.re) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with e | e
    · exact Or.inl (by unfold discA; linarith)
    · exact Or.inr (by unfold discC; linarith)

/-- The point of the block at the place `s` along the edge between the corners `0` and `1` and
the place `z` across it. -/
def tubeBlock (s : I) (z : TubeDisc) : Block :=
  ⟨fun m => tubeCoord s (discA z) (discC z) m, by
    obtain ⟨ha, hc, hac, hz⟩ := discA_discC z
    rcases (norm_nonneg z.1).lt_or_eq with h | h
    · rw [show (fun m => tubeCoord s (discA z) (discC z) m) = blowUp (octTube s (discA z) (discC z))
        from funext fun m => (blowUp_octTube (by linarith) m).symm]
      exact (blowUp_mem (octTube_mem s.2 ha hc (by linarith) (by linarith))).1
    · have ea : discA z = 0 := by linarith
      have ec : discC z = 0 := by linarith
      rw [show (fun m => tubeCoord s (discA z) (discC z) m) = (edgeBase s).1 from funext fun m => by
        fin_cases m <;> simp [tubeCoord, tubeWeight, octTube, edgeBase, ea, ec, Fin.sum_univ_four]
          <;> field_simp <;> ring]
      exact (edgeBase s).2⟩

/-- Off the centre the point is the blow up of a point near the vertex. -/
theorem tubeBlock_eq_blowUp (s : I) {z : TubeDisc} (hz : z.1 ≠ 0) :
    (tubeBlock s z).1 = blowUp (octTube s (discA z) (discC z)) ∧
      octTube s (discA z) (discC z) ∈ octBelow 1 := by
  obtain ⟨ha, hc, hac, hz'⟩ := discA_discC z
  have h := norm_pos_iff.2 hz
  exact ⟨funext fun m => (blowUp_octTube (by linarith) m).symm,
    octTube_mem s.2 ha hc (by linarith) (by linarith)⟩

/-- At the centre it is the point of the edge. -/
theorem tubeBlock_of_eq_zero (s : I) {z : TubeDisc} (hz : z.1 = 0) :
    tubeBlock s z = edgeBase s := by
  refine Subtype.ext (funext fun m => ?_)
  fin_cases m <;>
    simp [tubeBlock, tubeCoord, tubeWeight, octTube, edgeBase, discA, discC, hz, Fin.sum_univ_four]
      <;> field_simp <;> ring

/-- The point is continuous in both places. -/
theorem continuous_tubeBlock : Continuous fun x : I × TubeDisc => tubeBlock x.1 x.2 := by
  have hA : Continuous fun x : I × TubeDisc => discA x.2 := by unfold discA; fun_prop
  have hC : Continuous fun x : I × TubeDisc => discC x.2 := by unfold discC; fun_prop
  have hw : ∀ m, Continuous fun x : I × TubeDisc => tubeWeight x.1 (discA x.2) (discC x.2) m :=
    fun m => by fin_cases m <;> simp [tubeWeight] <;> fun_prop
  have hq : ∀ m, Continuous fun x : I × TubeDisc => octTube x.1 (discA x.2) (discC x.2) m :=
    fun m => by fin_cases m <;> simp [octTube] <;> fun_prop
  refine Continuous.subtype_mk (continuous_pi fun m => ?_) _
  refine ((continuous_const.mul (hq m)).add ((hw m).div (continuous_finsetSum _ fun j _ => hw j)
    fun x => ?_)).div_const 3
  obtain ⟨ha, hc, hac, hz⟩ := discA_discC x.2
  linarith [(tubeWeight_bounds x.1.2 ha hc (by linarith)).2.1]

/-- The coordinates along the edge are the big ones. -/
theorem tubeBlock_small (s : I) (z : TubeDisc) (m : Fin 4) :
    1 / 5 ≤ (tubeBlock s z).1 m ↔ m = 0 ∨ m = 1 := by
  obtain ⟨ha, hc, hac, hz⟩ := discA_discC z
  obtain ⟨hn, hS, h2, h3⟩ := tubeWeight_bounds s.2 ha hc (by linarith)
  have hSpos : 0 < ∑ j, tubeWeight s.1 (discA z) (discC z) j := by linarith
  have hE : ∀ j, 0 ≤ tubeWeight s.1 (discA z) (discC z) j /
      ∑ j, tubeWeight s.1 (discA z) (discC z) j := fun j => div_nonneg (hn j) hSpos.le
  have hsmall : ∀ j, tubeWeight s.1 (discA z) (discC z) j ≤ 1 / 200 →
      tubeWeight s.1 (discA z) (discC z) j / ∑ j, tubeWeight s.1 (discA z) (discC z) j
        ≤ 5 / 27 := fun j hj => by
    rw [div_le_iff₀ hSpos]
    linarith
  have hb := s.2.1
  have hb' := s.2.2
  show 1 / 5 ≤ tubeCoord _ _ _ m ↔ _
  unfold tubeCoord
  fin_cases m <;> simp [octTube]
  · nlinarith [hE 0]
  · nlinarith [hE 1]
  · linarith [hsmall 2 h2]
  · linarith [hsmall 3 h3]

/-- A coordinate across the edge vanishes with its parameter. -/
theorem tubeBlock_eq_zero_iff (s : I) (z : TubeDisc) :
    ((tubeBlock s z).1 2 = 0 ↔ discA z = 0) ∧ ((tubeBlock s z).1 3 = 0 ↔ discC z = 0) := by
  obtain ⟨ha, hc, hac, hz⟩ := discA_discC z
  obtain ⟨hn, hS, -, -⟩ := tubeWeight_bounds s.2 ha hc (by linarith)
  have hE : ∀ j, 0 ≤ tubeWeight s.1 (discA z) (discC z) j /
      ∑ j, tubeWeight s.1 (discA z) (discC z) j := fun j => div_nonneg (hn j) (by linarith)
  constructor <;> constructor <;> intro h
  · have h' : tubeCoord s.1 (discA z) (discC z) 2 = 0 := h
    have := hE 2
    simp [tubeCoord, octTube] at h' this
    linarith
  · simp [tubeBlock, tubeCoord, tubeWeight, octTube, h]
  · have h' : tubeCoord s.1 (discA z) (discC z) 3 = 0 := h
    have := hE 3
    simp [tubeCoord, octTube] at h' this
    linarith
  · simp [tubeBlock, tubeCoord, tubeWeight, octTube, h]

/-- Running the edge backwards exchanges its ends. -/
theorem tubeBlock_symm (s : I) (z : TubeDisc) :
    tubeBlock (σ s) z = permBlock (swap 0 1) (tubeBlock s z) := by
  refine Subtype.ext (funext fun m => ?_)
  have hS : ∑ j, tubeWeight (σ s).1 (discA z) (discC z) j =
      ∑ j, tubeWeight s.1 (discA z) (discC z) j := by
    simp [tubeWeight, Fin.sum_univ_four]; ring
  show tubeCoord _ _ _ m = tubeCoord _ _ _ ((swap 0 1).symm m)
  simp only [tubeCoord, hS]
  fin_cases m <;> simp [octTube, tubeWeight, swap_apply_def] <;> ring

/-- Exchanging the coordinates across the edge exchanges the faces. -/
theorem tubeBlock_exchange (s : I) {z z' : TubeDisc} (ha : discA z' = discC z)
    (hc : discC z' = discA z) : tubeBlock s z' = permBlock (swap 2 3) (tubeBlock s z) := by
  refine Subtype.ext (funext fun m => ?_)
  have hS : ∑ j, tubeWeight s.1 (discA z') (discC z') j =
      ∑ j, tubeWeight s.1 (discA z) (discC z) j := by
    simp [tubeWeight, Fin.sum_univ_four, ha, hc]; ring
  show tubeCoord _ _ _ m = tubeCoord _ _ _ ((swap 2 3).symm m)
  simp only [tubeCoord, hS]
  fin_cases m <;> simp [octTube, tubeWeight, swap_apply_def, ha, hc] <;> ring

/-- The reflection of the disc in the imaginary axis. -/
def reflectDisc (z : TubeDisc) : TubeDisc :=
  ⟨-(starRingEnd ℂ) z.1, by simpa using z.2⟩

/-- The opposite point of the disc. -/
def negDisc (z : TubeDisc) : TubeDisc :=
  ⟨-z.1, by simpa using z.2⟩

theorem tubeBlock_reflectDisc (s : I) (z : TubeDisc) :
    tubeBlock s (reflectDisc z) = permBlock (swap 2 3) (tubeBlock s z) :=
  tubeBlock_exchange s (by simp [discA, discC, reflectDisc]; ring)
    (by simp [discA, discC, reflectDisc])

theorem tubeBlock_negDisc (s : I) (z : TubeDisc) :
    tubeBlock s (negDisc z) = permBlock (swap 2 3) (tubeBlock s z) :=
  tubeBlock_exchange s (by simp [discA, discC, negDisc]; ring)
    (by simp [discA, discC, negDisc])

/-- An end of the edge is met only on the corresponding face. -/
theorem eq_zero_of_tubeBlock_eq_two_thirds (s : I) (z : TubeDisc)
    (h : (tubeBlock s z).1 0 = 2 / 3) : s = 0 := by
  refine Subtype.ext ?_
  by_cases hz : z.1 = 0
  · rw [tubeBlock_of_eq_zero s hz] at h
    simp [edgeBase] at h
    exact congrArg Subtype.val h
  · obtain ⟨e, hm⟩ := tubeBlock_eq_blowUp s hz
    rw [e, blowUp_eq_two_thirds_iff hm] at h
    obtain ⟨-, -, hac, -⟩ := discA_discC z
    simp [octTube, hac, hz] at h
    exact congrArg Subtype.val h

/-- The point determines both places, up to the side of the real axis. -/
theorem tubeBlock_inj {s s' : I} {z z' : TubeDisc} (h : tubeBlock s z = tubeBlock s' z') :
    s = s' ∧ discA z = discA z' ∧ discC z = discC z' := by
  obtain ⟨ha, hc, hac, -⟩ := discA_discC z
  obtain ⟨ha', hc', hac', -⟩ := discA_discC z'
  obtain ⟨z2, z3⟩ := tubeBlock_eq_zero_iff s z
  obtain ⟨z2', z3'⟩ := tubeBlock_eq_zero_iff s' z'
  rw [h] at z2 z3
  have hiffA : discA z = 0 ↔ discA z' = 0 := z2.symm.trans z2'
  have hiffC : discC z = 0 ↔ discC z' = 0 := z3.symm.trans z3'
  by_cases hz : z.1 = 0
  · have e : discA z = 0 ∧ discC z = 0 := by simp [discA, discC, hz]
    have e' : discA z' = 0 ∧ discC z' = 0 := ⟨hiffA.1 e.1, hiffC.1 e.2⟩
    have hz' : z'.1 = 0 := norm_eq_zero.1 (by linarith [e'.1, e'.2])
    rw [tubeBlock_of_eq_zero s hz, tubeBlock_of_eq_zero s' hz'] at h
    have := congrArg (fun p : Block => p.1 1) h
    simp [edgeBase] at this
    exact ⟨Subtype.ext this, e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩
  · have hz' : z'.1 ≠ 0 := fun hz' => by
      have e' : discA z' = 0 ∧ discC z' = 0 := by simp [discA, discC, hz']
      exact hz (norm_eq_zero.1 (by linarith [hiffA.2 e'.1, hiffC.2 e'.2]))
    obtain ⟨e, hm⟩ := tubeBlock_eq_blowUp s hz
    obtain ⟨e', hm'⟩ := tubeBlock_eq_blowUp s' hz'
    have hq := blowUp_injOn hm hm' (by rw [← e, ← e', h])
    have h2 := congrFun hq 2
    have h3 := congrFun hq 3
    have h0 := congrFun hq 0
    simp [octTube] at h0 h2 h3
    refine ⟨Subtype.ext ?_, h2, h3⟩
    rw [← h2, ← h3, hac] at h0
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hz) h0

end FundamentalShadowLink

end
