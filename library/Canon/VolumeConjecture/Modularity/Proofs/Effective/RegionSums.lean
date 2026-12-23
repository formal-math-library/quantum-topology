/-
The sum and the twist from levels of the potential over one region.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.InteriorTermBound
import Canon.VolumeConjecture.Modularity.Proofs.Effective.LatticeHypotheses
import Canon.VolumeConjecture.Modularity.Proofs.Effective.TwistSum
import Canon.VolumeConjecture.Modularity.Proofs.Effective.TermBound

/-!
# The sum and the twist from one set of levels

Levels of the potential over a region `R`, with an inner region `R'` that keeps `1 / N₀` from the
edge, serve both the sum at `exp (2πi / N)` and the twist at `-1 / c`: the twist is the sum on the
lattice translated by the saddle over `c`.  The terms off the region are bounded by the exponent
where all arguments keep a distance `δ` from the ends, and with the crude constants only nearer to
them, where a lower level `ℓ₁` holds.  With the integral near the saddle neither vanishes from the
level of the budget on.

## Main definitions

* `VolumeConjecture.ModularityAux.RegionLevels`: the levels and the geometry of the region.
* `VolumeConjecture.ModularityAux.EdgeLevels`: the levels off the inner region.

## Main results

* `VolumeConjecture.Expansion.DilogTerm.slack_eq`: the cost of a symbol, affine in `log N`.
* `VolumeConjecture.ModularityAux.RegionLevels.facetBound`: the bound on the lines, sides and
  segments.
* `VolumeConjecture.ModularityAux.RegionLevels.sumAt_root_ne_zero`: the sum.
* `VolumeConjecture.ModularityAux.RegionLevels.cuspTwist_root_ne_zero`: the twist.
-/

noncomputable section

open Complex MeasureTheory Metric Set Matrix Canon Canon.QuantumDilog
open VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.Expansion

variable {n : ℕ}

/-- The cost of a displacement grows with the logarithm of the level where it is a gain. -/
theorem DilogTerm.slack_eq (T : DilogTerm n) {N : ℕ} (hN : 0 < N) :
    T.slack N = T.slack 1 + max 0 (-((T.sign : ℝ) * T.shift.re)) * Real.log N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rcases le_or_gt 0 ((T.sign : ℝ) * T.shift.re) with h | h
  · rw [DilogTerm.slack, DilogTerm.slack, if_pos h, if_pos h, max_eq_left (by linarith)]
    ring
  · have hs : 2 * |T.shift.re| ≠ 0 := by
      simpa using (right_ne_zero_of_mul h.ne)
    rw [DilogTerm.slack, DilogTerm.slack, if_neg h.not_ge, if_neg h.not_ge,
      max_eq_right (by linarith), Nat.cast_one, Real.log_div hN' hs, one_div, Real.log_inv]
    ring

/-- The costs of all symbols grow with the sum of the gains. -/
theorem DilogData.sum_slack_eq (D : DilogData n) {N : ℕ} (hN : 0 < N) :
    ∑ j, (D.term j).slack N = ∑ j, (D.term j).slack 1 +
      (∑ j, max 0 (-(((D.term j).sign : ℝ) * (D.term j).shift.re))) * Real.log N := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (D.term j).slack_eq hN

/-- The cost of a summand of the twist grows in the same way. -/
theorem DilogData.twistCost_eq (D : DilogData n) (x₀ v : Fin n → ℝ) {c : ℕ} (hc : 0 < c) :
    D.twistCost x₀ v c = D.twistCost x₀ v 1 +
      (∑ j, max 0 (-(((D.term j).sign : ℝ) * (D.term j).shift.re))) * Real.log c := by
  simp only [DilogData.twistCost, Finset.sum_add_distrib, D.sum_slack_eq hc]
  ring

end VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

variable {n : ℕ}

/-- A translate of a point by `ρ / N`. -/
def moved (ρ : Fin n → ℝ) (N : ℕ) (x : Fin n → ℝ) : Fin n → ℝ := fun i => x i + ρ i / N

/-- The levels of the potential and the geometry over a region `R` with the inner region `R'`:
`ℓ` on the lines and, off `R'`, on the sides and segments, `ς - μ` on the plane off `G`. -/
structure RegionLevels (D : DilogData n) (P : LatticeBudget) (x₀ v : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (R R' G : Set (Fin n → ℝ)) (Y L : Fin D.numTerms → ℝ)
    (H : Fin n → ℝ) (Yl ℓ ς μ : ℝ) : Prop where
  thirtyTwo_le : 32 ≤ P.level
  region_le : ∀ x ∈ R, ∀ i, x i ∈ Icc (1 / (P.level : ℝ)) 1
  volume_le : volume.real R ≤ P.volume
  inner : ∀ x ∈ R', ∀ y, dist y x ≤ 1 / (P.level : ℝ) → y ∈ R
  saddle_mem : x₀ ∈ R'
  range : ∀ x ∈ R, ∀ j, (D.term j).realArg x ∈
    Icc ((|(D.term j).shift.re| + 1 / 2) / P.level) (1 - (|(D.term j).shift.re| + 1 / 2) / P.level)
  args : ∀ N, P.level ≤ N → ∀ x ∈ R, D.HasArgBounds N L x
  log_two_le : ∀ j, Real.log 2 ≤ L j
  height_pos : 0 < Yl
  height_le : Yl ≤ P.height
  height_ge : 1 ≤ 6 * P.level * Yl
  tube_line : ∀ (j : Fin n) (y r : ℝ), |y| ≤ Yl → r ∈ Icc 0 (1 / (P.level : ℝ)) →
    D.IsTube Y H (Pi.single j y + r • v)
  tube_plane : ∀ x ∈ R, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc 0 (1 / (P.level : ℝ)),
    D.IsTube Y H (s • (v + A *ᵥ (x - x₀)) + r • v)
  flux : ∀ x ∈ R, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc 0 (1 / (P.level : ℝ)), ∀ j,
    ‖((1 + ((s : ℂ) * Complex.I) • A.map Complex.ofReal).adjugate *ᵥ
      fun i => Complex.I * (((v + A *ᵥ (x - x₀)) i - r * v i : ℝ) : ℂ)) j‖ ≤ P.flux
  line : ∀ x ∈ R, ∀ j y, |y| = Yl →
    (D.potential (complexPoint x (Pi.single j y))).re - 2 * π * Yl ≤ ℓ
  side : ∀ x ∈ R, x ∉ R' → ∀ j y, |y| ≤ Yl →
    (D.potential (complexPoint x (Pi.single j y))).re - 2 * π * |y| ≤ ℓ
  segment : ∀ x ∈ R, x ∉ R' → ∀ s ∈ Icc (0 : ℝ) 1,
    (D.potential (complexPoint x (s • (v + A *ᵥ (x - x₀))))).re ≤ ℓ
  far : ∀ x ∈ R, x ∉ G → (D.potential (complexPoint x (v + A *ᵥ (x - x₀)))).re ≤ ς - μ
  core_subset : G ⊆ R'
  core_measurable : MeasurableSet G
  det_le : (P.det : ℝ) ≤ ‖(1 + Complex.I • A.map Complex.ofReal).det‖

/-- The points of the cube with coordinates and arguments at least `δ` from `0`, and arguments as
far from `1`. -/
def awayFromEnds (D : DilogData n) (δ : ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ Icc 0 1 ∧ (∀ i, δ ≤ x i) ∧ ∀ j, (D.term j).realArg x ∈ Icc δ (1 - δ)}

/-- The levels of the periodic real value off the inner region: `ℓ₀` everywhere and `ℓ₁` nearer
than `δ` to the ends, with logarithmic bounds `L` of the sines at that distance. -/
structure EdgeLevels (D : DilogData n) (P : LatticeBudget) (R' : Set (Fin n → ℝ))
    (L : Fin D.numTerms → ℝ) (δ ℓ₀ ℓ₁ : ℝ) : Prop where
  level : ∀ x : Fin n → ℝ, x ∈ Icc 0 1 → x ∉ R' → D.realValue x ≤ ℓ₀
  edge : ∀ x : Fin n → ℝ, x ∈ Icc 0 1 → x ∉ R' → x ∉ awayFromEnds D δ → D.realValue x ≤ ℓ₁
  edge_le : ℓ₁ ≤ ℓ₀
  margin : ∀ j, |(D.term j).shift.re| + 1 / 2 ≤ δ * P.level
  step : 1 ≤ δ * P.level
  args : ∀ N, P.level ≤ N → ∀ x ∈ awayFromEnds D δ, D.HasArgBounds N L x
  log_two_le : ∀ j, Real.log 2 ≤ L j

/-- The bound of the terms off the cubes: outside the budget, less the constant at the saddle. -/
def outsideExponent (P : LatticeBudget) (ℓ₀ C₀ : ℝ) (N : ℕ) : ℝ :=
  N * ℓ₀ + (P.outside.slack + P.outside.order / 2 * Real.log N - C₀)

namespace EdgeLevels

variable {D : DilogData n} {P : LatticeBudget} {R' : Set (Fin n → ℝ)} {L : Fin D.numTerms → ℝ}
  {δ ℓ₀ ℓ₁ C₀ : ℝ} (h : EdgeLevels D P R' L δ ℓ₀ ℓ₁)
include h

/-- Nearer to the ends the crude constant `K + w log N` fits under the bound. -/
theorem edge_exponent_le {N : ℕ} (hN : P.level ≤ N) {K w r : ℝ}
    (hK : K + C₀ ≤ P.outside.slack + P.level * (ℓ₀ - ℓ₁)) (hw : w ≤ (P.outside.order : ℝ) / 2)
    (hr : r ≤ ℓ₁) : N * r + (K + w * Real.log N) ≤ outsideExponent P ℓ₀ C₀ N := by
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hgap := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hN) (sub_nonneg.2 h.edge_le)
  rw [outsideExponent]
  nlinarith [mul_le_mul_of_nonneg_right hw hlog, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) N)]

omit h in
/-- Away from the ends the constant `K` fits under the bound. -/
theorem interior_exponent_le {N : ℕ} {K r : ℝ} (hK : K + C₀ ≤ P.outside.slack) (hr : r ≤ ℓ₀) :
    N * r + K ≤ outsideExponent P ℓ₀ C₀ N := by
  have hlog : 0 ≤ (P.outside.order : ℝ) / 2 * Real.log N :=
    mul_nonneg (by positivity) (Real.log_natCast_nonneg N)
  rw [outsideExponent]
  nlinarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) N)]

/-- Away from the ends the displaced arguments are in range. -/
theorem range_le {N : ℕ} (h0 : 0 < P.level) (hN : P.level ≤ N) {x : Fin n → ℝ}
    (hx : x ∈ awayFromEnds D δ) (j) : (D.term j).realArg x + (D.term j).shift.re / N ∈
      Icc (1 / (2 * (N : ℝ))) (1 - 1 / (2 * (N : ℝ))) := by
  have h0' : (0 : ℝ) < P.level := Nat.cast_pos.2 h0
  have hle : (|(D.term j).shift.re| + 1 / 2) / N ≤ δ :=
    (div_le_div_of_nonneg_left (by positivity) h0' (Nat.cast_le.2 hN)).trans
      ((div_le_iff₀ h0').2 (h.margin j))
  have hs := abs_le.1 (le_refl |(D.term j).shift.re / N|)
  rw [abs_div, Nat.abs_cast] at hs
  rw [add_div, div_div] at hle
  obtain ⟨a0, a1⟩ := hx.2.2 j
  constructor <;> linarith

end EdgeLevels

namespace RegionLevels

variable {D : DilogData n} {P : LatticeBudget} {x₀ v : Fin n → ℝ}
  {A : Matrix (Fin n) (Fin n) ℝ} {R R' G : Set (Fin n → ℝ)} {Y L : Fin D.numTerms → ℝ}
  {H : Fin n → ℝ} {Yl ℓ ς μ C₀ : ℝ} {Le : Fin D.numTerms → ℝ} {δ ℓ₀ ℓ₁ : ℝ}

/-- The bound of the terms off the cubes is within the budget. -/
theorem outside_le {N : ℕ} (hrate : (P.outside.rate : ℝ) ≤ ς - ℓ₀) :
    outsideExponent P ℓ₀ C₀ N - (N * ς - C₀) ≤ P.outside.exponent N := by
  have := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg (α := ℝ) N)
  rw [DecayBound.exponent, outsideExponent]
  linarith

variable (h : RegionLevels D P x₀ v A R R' G Y L H Yl ℓ ς μ)
include h

theorem zero_lt_level : (0 : ℝ) < P.level :=
  Nat.cast_pos.2 (by linarith [h.thirtyTwo_le])

theorem one_div_le {N : ℕ} (hN : P.level ≤ N) : 1 / (N : ℝ) ≤ 1 / P.level :=
  one_div_le_one_div_of_le h.zero_lt_level (Nat.cast_le.2 hN)

/-- The translated region lies in the unit cube. -/
theorem preimage_subset {N : ℕ} (hN : P.level ≤ N) {ρ : Fin n → ℝ} (hρ : ρ ∈ Icc 0 1) :
    moved ρ N ⁻¹' R ⊆ Icc 0 1 := fun x hx => by
  have key : ∀ i, x i ∈ Icc (0 : ℝ) 1 := fun i => by
    obtain ⟨h0, h1⟩ := h.region_le _ hx i
    have hr0 : 0 ≤ ρ i / N := div_nonneg (hρ.1 i) (Nat.cast_nonneg N)
    have hr1 : ρ i / N ≤ 1 / P.level :=
      (div_le_div_of_nonneg_right (hρ.2 i) (Nat.cast_nonneg N)).trans (h.one_div_le hN)
    simp only [moved] at h0 h1
    exact ⟨by linarith, by linarith⟩
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

/-- A point near one off the translated region is moved off the inner region. -/
theorem moved_notMem {N : ℕ} (hN : P.level ≤ N) {ρ x y : Fin n → ℝ}
    (hy : y ∉ moved ρ N ⁻¹' R) (hd : dist y x ≤ (N : ℝ)⁻¹) : moved ρ N x ∉ R' := fun hx => by
  refine hy (h.inner _ hx (moved ρ N y) ?_)
  refine le_trans ?_ (h.one_div_le hN)
  rw [one_div]
  refine le_trans (le_of_eq ?_) hd
  rw [dist_eq_norm, dist_eq_norm]
  exact congrArg _ (funext fun i => by simp [moved])

/-- The heights without a point: a multiple of the imaginary part of the saddle. -/
theorem tube_smul {r : ℝ} (hr : r ∈ Icc 0 (1 / (P.level : ℝ))) : D.IsTube Y H (r • v) := by
  have hxR : x₀ ∈ R :=
    h.inner _ h.saddle_mem _ (by rw [dist_self]; exact (one_div_nonneg.2 (Nat.cast_nonneg _)))
  simpa using h.tube_plane x₀ hxR 0 (by simp) r hr

/-- The multiples of the saddle's heights on the lines and segments at the level `N`. -/
theorem step_mem {N : ℕ} (hN : P.level ≤ N) {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) : s * r / N ∈ Icc 0 (1 / (P.level : ℝ)) :=
  ⟨div_nonneg (mul_nonneg hs.1 hr.1) (Nat.cast_nonneg N),
    (div_le_div_of_nonneg_right (mul_le_one₀ hs.2 hr.1 hr.2) (Nat.cast_nonneg N)).trans
      (h.one_div_le hN)⟩

/-- The lines stay in the tube, displaced by a part of the saddle's heights. -/
theorem isTube_line {N : ℕ} (hN : P.level ≤ N) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (j : Fin n)
    {y : ℝ} (hy : |y| ≤ Yl) :
    D.IsTube Y H fun i => (Pi.single j y : Fin n → ℝ) i + (r • v) i / N := by
  convert h.tube_line j y (1 * r / N) hy (h.step_mem hN ⟨zero_le_one, le_rfl⟩ hr) using 2 with i
  simp
  ring

/-- The segments stay in the tube, displaced by a part of the saddle's heights. -/
theorem isTube_segment {N : ℕ} (hN : P.level ≤ N) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    {x : Fin n → ℝ} (hx : x ∈ R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.IsTube Y H fun i => (s • (v + A *ᵥ (x - x₀))) i + ((1 - s) • r • v) i / N := by
  convert h.tube_plane x hx s hs ((1 - s) * r / N)
    (h.step_mem hN ⟨by linarith [hs.2], by linarith [hs.1]⟩ hr) using 2 with i
  simp
  ring

/-- The bound on the lines, sides and segments with the crude constant. -/
theorem facetBound {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    FacetBound D P.level x₀ v A R R' Yl ℓ (r • v) (D.tubeSlack P.level Y L H (r • v)) := by
  have hcmp : ∀ {N : ℕ}, P.level ≤ N → ∀ {x y δ : Fin n → ℝ} {B : ℝ}, x ∈ R →
      D.IsTube Y H (fun i => y i + δ i / N) → (D.potential (complexPoint x y)).re ≤ B →
      (D.exponent N (complexPoint x fun i => y i + δ i / N)).re ≤
        N * B + D.tubeSlack P.level Y L H δ := fun {N} hN {x y δ B} hx hy hB => by
    have h' := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) N)
    linarith [(abs_le.1 (DilogData.abs_re_exponent_sub_le_tubeSlack h.thirtyTwo_le hN
      h.log_two_le (h.args N hN x hx) hy)).2]
  refine ⟨fun N hN x hx j y hy => hcmp hN hx (h.isTube_line hN hr j hy.le)
      (by linarith [h.line x hx j y hy]),
    fun N hN x hx hx' j y hy => hcmp hN hx (h.isTube_line hN hr j hy)
      (by linarith [h.side x hx hx' j y hy]), fun N hN x hx hx' s hs => ?_⟩
  refine le_trans (le_of_eq ?_) ((hcmp hN hx (h.isTube_segment hN hr hx hs)
    (h.segment x hx hx' s hs)).trans (add_le_add le_rfl
      (DilogData.tubeSlack_smul_le _ Y L H _ (abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩))))
  simp

/-- The range of the arguments at a point of the region. -/
theorem range_le {N : ℕ} (hN : P.level ≤ N) {x : Fin n → ℝ} (hx : x ∈ R) (j) :
    (D.term j).realArg x + (D.term j).shift.re / N ∈
      Icc (1 / (2 * (N : ℝ))) (1 - 1 / (2 * (N : ℝ))) := by
  have hle : (|(D.term j).shift.re| + 1 / 2) / N ≤ (|(D.term j).shift.re| + 1 / 2) / P.level :=
    div_le_div_of_nonneg_left (by positivity) h.zero_lt_level (Nat.cast_le.2 hN)
  have hs := abs_le.1 (le_refl |(D.term j).shift.re / N|)
  rw [abs_div, Nat.abs_cast] at hs
  rw [add_div, div_div] at hle
  obtain ⟨h0, h1⟩ := h.range x hx j
  constructor <;> linarith

/-- **The criterion over the region**, for the displacement `ρ + i r v`, `r ∈ {0, 1}`, and a family
of terms with the values of the exponent inside and small elsewhere. -/
theorem sum_ne_zero (hP : P.check n = true) {N : ℕ} (hN : P.level ≤ N) {ρ : Fin n → ℝ} {r : ℝ}
    (hρ : ρ ∈ Icc 0 1) (hr : r ∈ Icc (0 : ℝ) 1) {T : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    {c : ℂ} {b₀ : ℝ} (hT : (T.card : ℝ) ≤ (N : ℝ) ^ n)
    (hST : innerCells N (moved ρ N ⁻¹' R) ⊆ T) (hc : c ≠ 0)
    (ha : ∀ k ∈ innerCells N (moved ρ N ⁻¹' R), a k = c * Complex.exp (D.exponent N
      (complexPoint (cellCenter N k) 0 + fun i => complexPoint ρ (r • v) i / (N : ℂ))))
    (hrest : ∀ k ∈ T, k ∉ innerCells N (moved ρ N ⁻¹' R) → ‖a k‖ ≤ ‖c‖ * Real.exp b₀)
    (hb₀ : b₀ - (N * ς - C₀) ≤ P.outside.exponent N)
    (hsaddle : N * ς - C₀ ≤ (D.exponent N (complexPoint x₀ v)).re)
    {C : ℝ} (hfacets : FacetBound D P.level x₀ v A R R' Yl ℓ (r • v) C)
    (hslack : C + C₀ ≤ P.facets.slack)
    (hrate : (P.facets.rate : ℝ) ≤ ς - ℓ)
    (hslack₁ : D.tubeSlack P.level Y L H 0 + C₀ ≤ P.plane.slack)
    (hrate₁ : (P.plane.rate : ℝ) ≤ μ)
    (hI : (P.core : ℝ) * √(2 * π / N) ^ n ≤
      (∫ x in G, Complex.exp (D.exponent N (complexPoint x (v + A *ᵥ (x - x₀))) -
        D.exponent N (complexPoint x₀ v))).re) :
    ∑ k ∈ T, a k ≠ 0 := by
  have hN0 : 0 < N := by linarith [h.thirtyTwo_le]
  set η := complexPoint ρ (r • v) with hη
  have hre : ∀ i, (η i).re = ρ i := fun i => by simp [η, complexPoint_apply]
  have him : ∀ i, (η i).im = r * v i := fun i => by simp [η, complexPoint_apply]
  have him' : (fun i => (η i).im) = r • v := funext fun i => by simp [him]
  have hmv : (fun x i => x i + (η i).re / N) = moved ρ N := by
    funext x i; simp [moved, hre]
  have hmp : MeasurePreserving (moved ρ N) (volume : Measure (Fin n → ℝ)) volume :=
    measurePreserving_add_right volume fun i => ρ i / (N : ℝ)
  have hme : MeasurableEmbedding (moved ρ N) :=
    measurableEmbedding_addRight fun i => ρ i / (N : ℝ)
  refine sum_ne_zero_of_levels D hP h.thirtyTwo_le hN η (x₀ := x₀) (v := v) (A := A)
    (K := moved ρ N ⁻¹' R) (R := R) (R' := R') (G := moved ρ N ⁻¹' G) (Y := Y) (L := L) (H := H)
    (Yl := Yl) (ℓ := ℓ) (ς := ς) (μ := μ) hT hST hc ha hrest (h.preimage_subset hN hρ) ?_ ?_ ?_
    (h.args N hN) h.log_two_le h.height_pos h.height_le h.height_ge ?_ (him' ▸ hfacets) ?_ ?_
    hsaddle ?_ (hmp.measurable h.core_measurable) h.det_le ?_ hb₀ hslack hrate hslack₁ hrate₁
  · rw [measureReal_def, hmp.measure_preimage_emb hme, ← measureReal_def]
    exact h.volume_le
  · exact fun x hx => congrFun hmv x ▸ hx
  · rintro x - ⟨y, hy, hd⟩
    exact congrFun hmv x ▸ h.moved_notMem hN hy hd
  · intro x hx
    simpa using h.tube_plane x hx 1 (by simp) 0
      ⟨le_rfl, one_div_nonneg.2 (Nat.cast_nonneg _)⟩
  · intro x hx s hs j
    convert h.flux x hx s hs (1 * r / N) (h.step_mem hN ⟨zero_le_one, le_rfl⟩ hr) j using 8 with i
    simp [him]
    ring
  · intro x hx hxG
    refine h.far x hx fun hG => hxG ?_
    rwa [mem_preimage, show moved ρ N (fun i => x i - (η i).re / N) = x from
      funext fun i => by simp [moved, hre]]
  · intro x hx
    refine mem_biUnion_innerCells hN0 (h.preimage_subset hN hρ) fun y hy => ?_
    by_contra hyK
    exact h.moved_notMem hN hyK (mem_closedBall.1 hy) (h.core_subset hx)
  · refine hI.trans_eq (congrArg Complex.re ?_)
    rw [← hmp.setIntegral_preimage_emb hme]
    refine setIntegral_congr_fun (hmp.measurable h.core_measurable) fun x _ => ?_
    rw [congrFun hmv x, show x - (fun i => x₀ i - (η i).re / N) = moved ρ N x - x₀ from
      funext fun i => by simp [moved, hre]; ring]

/-- **The sum at `exp (2πi / N)` does not vanish.** -/
theorem sumAt_root_ne_zero (hP : P.check n = true)
    (hE : EdgeLevels D P R' Le δ ℓ₀ ℓ₁)
    (hcost : D.tiltSlack P.level Y Le 0 + C₀ ≤ P.outside.slack)
    (hcost₁ : ∑ j, (D.term j).slack 1 + C₀ ≤ P.outside.slack + P.level * (ℓ₀ - ℓ₁))
    (horder : ∑ j, max 0 (-(((D.term j).sign : ℝ) * (D.term j).shift.re)) ≤
      (P.outside.order : ℝ) / 2)
    (hrate₀ : (P.outside.rate : ℝ) ≤ ς - ℓ₀)
    {C : ℝ} (hfacets : FacetBound D P.level x₀ v A R R' Yl ℓ 0 C)
    (hslack : C + C₀ ≤ P.facets.slack)
    (hrate : (P.facets.rate : ℝ) ≤ ς - ℓ)
    (hslack₁ : D.tubeSlack P.level Y L H 0 + C₀ ≤ P.plane.slack)
    (hrate₁ : (P.plane.rate : ℝ) ≤ μ) (hD : HasRootPhase D)
    (hshift : ∀ j, |(D.term j).shift.re| ≤ P.level)
    (hsaddle : ∀ N : ℕ, P.level ≤ N → N * ς - C₀ ≤ (D.exponent N (complexPoint x₀ v)).re)
    (hI : ∀ N : ℕ, P.level ≤ N → (P.core : ℝ) * √(2 * π / N) ^ n ≤
      (∫ x in G, Complex.exp (D.exponent N (complexPoint x (v + A *ᵥ (x - x₀))) -
        D.exponent N (complexPoint x₀ v))).re)
    {N : ℕ} (hN : P.level ≤ N) : sumAt D N (root N) ≠ 0 := by
  have hN0 : 0 < N := by linarith [h.thirtyTwo_le]
  have h32 : 32 ≤ N := h.thirtyTwo_le.trans hN
  have hmv : moved (0 : Fin n → ℝ) N = id := by funext x i; simp [moved]
  have hρ : (0 : Fin n → ℝ) ∈ Icc 0 1 := ⟨le_rfl, fun i => zero_le_one⟩
  have hsub : innerCells N (moved 0 N ⁻¹' R) ⊆ D.indices N := by
    rw [hmv, preimage_id]
    refine innerCells_subset_indices D hN0 fun x hx j => ?_
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    obtain ⟨h0, h1⟩ := h.range_le hN hx j
    have h3 : (0 : ℝ) < 1 / (2 * N) := by positivity
    have e : (N : ℝ) * (D.term j).realArg x + (D.term j).shift.re =
        N * ((D.term j).realArg x + (D.term j).shift.re / N) := by field_simp
    rw [e]
    exact ⟨mul_pos hN' (by linarith), mul_lt_of_lt_one_right hN' (by linarith)⟩
  rw [sumAt]
  refine h.sum_ne_zero (b₀ := outsideExponent P ℓ₀ C₀ N) hP hN (ρ := 0) (r := 0)
    (c := D.prefactor N) hρ (by simp) (card_indices_le D N) hsub ?_ (fun k hk => ?_)
    (fun k hk hkS => ?_) ?_ (hsaddle N hN) (by rwa [zero_smul]) hslack hrate hslack₁ hrate₁
    (hI N hN)
  · exact Complex.exp_ne_zero _
  · rw [summandAt_root D hD hN0.ne', DilogData.summand_eq D (hsub hk)]
    congr 2
    refine congrArg _ (funext fun i => ?_)
    simp [complexPoint_apply]
  · have hcell : cellCenter N k ∈ Icc (0 : Fin n → ℝ) 1 := by
      have hcoord : ∀ i, cellCenter N k i ∈ Icc (0 : ℝ) 1 := fun i => by
        have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hk).1 i)
        have h0 : (0 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast this.1
        have h1 : (k i : ℝ) + 1 ≤ N := by exact_mod_cast this.2
        rw [cellCenter, mem_Icc, div_le_one (by positivity)]
        exact ⟨by positivity, by linarith⟩
      exact ⟨fun i => (hcoord i).1, fun i => (hcoord i).2⟩
    have hout : cellCenter N k ∉ R' := by
      rw [hmv, preimage_id] at hkS
      obtain ⟨y, hy, hd⟩ := exists_notMem_cellCenter hN0
        (fun x hx => h.preimage_subset hN hρ (by rwa [hmv, preimage_id])) hkS
      simpa [hmv] using h.moved_notMem hN (ρ := 0) (by rwa [hmv, preimage_id]) hd
    by_cases hin : cellCenter N k ∈ awayFromEnds D δ
    · refine (norm_summandAt_root_le_of_argBounds hD h.thirtyTwo_le hN hE.log_two_le hk
        (hE.args N hN _ hin)
        fun j => (abs_nonneg _).trans ((h.tube_smul (r := 0) (by simp)).2 j)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (EdgeLevels.interior_exponent_le hcost (hE.level _ hcell hout))) (norm_nonneg _))
    · refine (norm_summandAt_root_le h32 (fun j => (hshift j).trans (Nat.cast_le.2 hN)) hk).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
      rw [D.sum_slack_eq hN0]
      exact hE.edge_exponent_le hN hcost₁ horder (hE.edge _ hcell hout hin)
  · exact outside_le hrate₀

/-- The moved centre of a cube that is not inside is off the inner region, modulo one. -/
theorem fract_notMem {c : ℕ} (hc : P.level ≤ c) {ξ : Fin n → ℝ} (hξ : ξ ∈ Icc 0 1) {k : Fin n → ℤ}
    (hk : k ∈ Fintype.piFinset fun _ : Fin n => Finset.Ico (0 : ℤ) c)
    (hkS : k ∉ innerCells c (moved ξ c ⁻¹' R)) :
    (fun i => Int.fract (((k i : ℝ) + 1 / 2 + ξ i) / c)) ∉ R' := by
  have hc0 : 0 < c := by linarith [h.thirtyTwo_le]
  have hc' : (0 : ℝ) < c := Nat.cast_pos.2 hc0
  have hk0 : ∀ i, (0 : ℝ) ≤ k i ∧ (k i : ℝ) + 1 ≤ c := fun i => by
    obtain ⟨h0, h1⟩ := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hk i)
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  by_cases hwrap : ∃ i, 1 ≤ ((k i : ℝ) + 1 / 2 + ξ i) / c
  · obtain ⟨i, hi⟩ := hwrap
    intro hmem
    have hR := h.inner _ hmem _ (by rw [dist_self]; exact (one_div_nonneg.2 (Nat.cast_nonneg _)))
    have h0 := (h.region_le _ hR i).1
    have hlt : ((k i : ℝ) + 1 / 2 + ξ i) / c ≤ 1 + 1 / (2 * c) := by
      rw [div_le_iff₀ hc']
      field_simp
      have : ξ i ≤ 1 := hξ.2 i
      linarith [(hk0 i).2]
    have hsmall : (1 : ℝ) / (2 * c) < 1 / P.level := by
      refine one_div_lt_one_div_of_lt h.zero_lt_level ?_
      have : (P.level : ℝ) ≤ c := Nat.cast_le.2 hc
      linarith
    have hlev : (1 : ℝ) / P.level ≤ 1 := by
      rw [div_le_one h.zero_lt_level]
      exact Nat.one_le_cast.2 (by linarith [h.thirtyTwo_le])
    have hf : Int.fract (((k i : ℝ) + 1 / 2 + ξ i) / c) = ((k i : ℝ) + 1 / 2 + ξ i) / c - 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, 1, by simp⟩
    rw [hf] at h0
    linarith
  · push Not at hwrap
    have hp : (fun i => Int.fract (((k i : ℝ) + 1 / 2 + ξ i) / c)) =
        moved ξ c (cellCenter c k) := funext fun i => by
      have h0 : (0 : ℝ) ≤ ξ i := hξ.1 i
      rw [Int.fract_eq_self.2 ⟨div_nonneg (by linarith [(hk0 i).1]) hc'.le, hwrap i⟩]
      simp only [moved, cellCenter]
      field_simp
    obtain ⟨y, hy, hd⟩ := exists_notMem_cellCenter hc0 (h.preimage_subset hc hξ) hkS
    rw [hp]
    exact h.moved_notMem hc hy hd

/-- **The twist at `-1 / c` does not vanish.** -/
theorem cuspTwist_root_ne_zero (hP : P.check n = true)
    (hE : EdgeLevels D P R' Le δ ℓ₀ ℓ₁)
    {T₀ : ℝ} (htilt : ∀ x : Fin n → ℝ, x ∈ Icc 0 1 → D.tilt x 0 v ≤ T₀)
    (hcost : D.tiltSlack P.level Y Le v + T₀ + C₀ ≤ P.outside.slack)
    (hcost₁ : D.twistCost x₀ v 1 + C₀ ≤ P.outside.slack + P.level * (ℓ₀ - ℓ₁))
    (horder : ∑ j, max 0 (-(((D.term j).sign : ℝ) * (D.term j).shift.re)) ≤
      (P.outside.order : ℝ) / 2)
    (hrate₀ : (P.outside.rate : ℝ) ≤ ς - ℓ₀)
    {C : ℝ} (hfacets : FacetBound D P.level x₀ v A R R' Yl ℓ v C)
    (hslack : C + C₀ ≤ P.facets.slack)
    (hrate : (P.facets.rate : ℝ) ≤ ς - ℓ)
    (hslack₁ : D.tubeSlack P.level Y L H 0 + C₀ ≤ P.plane.slack)
    (hrate₁ : (P.plane.rate : ℝ) ≤ μ) (hD : HasRootPhase D)
    (hshift : ∀ j, |(D.term j).shift.re| ≤ P.level)
    (hoff : ∀ j, |(D.term j).offset - (D.term j).atN| < (P.level : ℤ))
    (hsaddle : ∀ N : ℕ, P.level ≤ N → N * ς - C₀ ≤ (D.exponent N (complexPoint x₀ v)).re)
    (hI : ∀ N : ℕ, P.level ≤ N → (P.core : ℝ) * √(2 * π / N) ^ n ≤
      (∫ x in G, Complex.exp (D.exponent N (complexPoint x (v + A *ᵥ (x - x₀))) -
        D.exponent N (complexPoint x₀ v))).re)
    {c : ℕ} (hc : P.level ≤ c) :
    cuspTwist D c (exp (2 * π * I / c)) (fun i => exp (2 * π * I * complexPoint x₀ v i / c)) ≠ 0
      := by
  have hc0 : 0 < c := by linarith [h.thirtyTwo_le]
  have h32 : 32 ≤ c := h.thirtyTwo_le.trans hc
  have hxR : x₀ ∈ R :=
    h.inner _ h.saddle_mem _ (by rw [dist_self]; exact (one_div_nonneg.2 (Nat.cast_nonneg _)))
  have hξ : x₀ ∈ Icc 0 1 :=
    ⟨fun i => (one_div_nonneg.2 (Nat.cast_nonneg _)).trans (h.region_le _ hxR i).1,
      fun i => (h.region_le _ hxR i).2⟩
  have hx : ∀ j, (D.term j).realArg x₀ ∈ Set.Ioo (0 : ℝ) 1 := fun j =>
    ((h.args c hc _ hxR).2 j).1
  rw [show exp (2 * π * I / c) = root c from rfl, cuspTwist_eq_sum_cells]
  refine h.sum_ne_zero (b₀ := outsideExponent P ℓ₀ C₀ c) hP hc (ρ := x₀) (r := 1)
    (c := D.twistPrefactor c (complexPoint x₀ v)) hξ (by simp) ?_
    (fun k hk => (mem_innerCells_iff.1 hk).1) (twistPrefactor_ne_zero hc0 hx) (fun k hk => ?_)
    (fun k hk hkS => ?_) (outside_le hrate₀) (hsaddle c hc) (by rwa [one_smul])
    hslack hrate hslack₁ hrate₁
    (hI c hc)
  · simp [Fintype.card_piFinset]
  · rw [one_smul]
    refine twistSummand_eq hD hc0 (fun j => ?_) fun j => ?_
    · rw [DilogTerm.arg_complexPoint]
      simpa using hx j
    · have := h.range_le hc (cell_subset_of_mem_innerCells hk (cellCenter_mem_cell c k)) j
      have e : (fun i => ((k i : ℝ) + 1 / 2 + (complexPoint x₀ v i).re) / c) =
          moved x₀ c (cellCenter c k) := funext fun i => by
        simp [moved, cellCenter]
        field_simp
      rwa [e]
  · set p : Fin n → ℝ := fun i => ((k i : ℝ) + 1 / 2 + x₀ i) / c with hp
    have hcube : (fun i => Int.fract (p i)) ∈ Icc (0 : Fin n → ℝ) 1 :=
      ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
    have hout := h.fract_notMem hc hξ hk hkS
    by_cases hin : (fun i => Int.fract (p i)) ∈ awayFromEnds D δ
    · have h0 : (0 : ℝ) < c := Nat.cast_pos.2 hc0
      have heq := fract_twist_eq_self hc0 hξ hk fun i => le_trans (by
        rw [div_le_iff₀ h0]
        exact hE.step.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hc)
          ((mul_pos_iff_of_pos_right h.zero_lt_level).1 (zero_lt_one.trans_le hE.step)).le))
        (hin.2.1 i)
      rw [heq] at hin
      have hT := htilt _ hin.1
      have hp₀ : D.realValue p ≤ ℓ₀ := by
        have := hE.level _ hcube hout
        rwa [heq] at this
      refine (norm_twistSummand_le_of_argBounds hD h.thirtyTwo_le hc hE.log_two_le hx
        (hE.args c hc _ hin) (hE.range_le (Nat.cast_pos.1 h.zero_lt_level) hc hin)
        fun j => ?_).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          ((add_le_add le_rfl (add_le_add hT le_rfl)).trans
            (EdgeLevels.interior_exponent_le (K := T₀ + D.tiltSlack P.level Y Le v) (by linarith)
              hp₀))) (norm_nonneg _))
      convert (h.tube_smul (r := 1 / (c : ℝ)) ⟨by positivity, h.one_div_le hc⟩).2 j using 2
      refine congrArg _ (funext fun i => ?_)
      simp [div_eq_inv_mul]
    · refine (norm_twistSummand_le_prefactor hD h32 hx
        (fun j => (hshift j).trans (Nat.cast_le.2 hc))
        (fun j => (hoff j).trans_le (Nat.cast_le.2 hc)) (Fintype.mem_piFinset.1 hk)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
      rw [D.twistCost_eq x₀ v hc0]
      exact hE.edge_exponent_le hc hcost₁ horder (hE.edge _ hcube hout hin)

end RegionLevels

end VolumeConjecture.ModularityAux

end
