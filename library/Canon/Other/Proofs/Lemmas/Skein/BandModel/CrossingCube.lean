import Canon.Other.Proofs.Lemmas.Skein.BandModel.CrossingPoint
import Canon.Other.Proofs.Lemmas.Skein.BandModel.HeightRouting
import Canon.Other.Proofs.Lemmas.Skein.Layers.PatchCrossing

/-!
# The crossing of two neighbouring chords as a model crossing

Two neighbouring chords that cross are lifted to be, over a small square at their meeting point,
the model crossing. So the skein of the diagram is a combination with unit coefficients of two
vertically framed links over the two smoothings.
-/

noncomputable section

open Set Real Canon.ChordCalculus
open scoped ContDiff Manifold

namespace Canon.Skein.BandModel

/-- The share of its level of a chord that is at its full level within the radius `r`. -/
def flatShare (r : ℝ) (x : Plane) : ℝ := smoothTransition ((9 / 16 - ‖x‖ ^ 2) / (9 / 16 - r ^ 2))

/-- At the circle and outside a chord has none of its level. -/
lemma flatShare_of_le {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 3 / 4) {x : Plane} (h : 3 / 4 ≤ ‖x‖) :
    flatShare r x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith))

/-- Inside the circle a chord has a positive share of its level. -/
lemma flatShare_pos {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 3 / 4) {x : Plane} (h : ‖x‖ < 3 / 4) :
    0 < flatShare r x :=
  smoothTransition.pos_of_pos (div_pos (by nlinarith [norm_nonneg x]) (by nlinarith))

/-- Up to the radius a chord has its full level. -/
lemma flatShare_eq_one {r : ℝ} (hr : r < 3 / 4) {x : Plane} (h : ‖x‖ ≤ r) :
    flatShare r x = 1 := by
  refine smoothTransition.one_of_one_le ((one_le_div ?_).2 ?_) <;> nlinarith [norm_nonneg x]

/-- A share of a level is at most all of it and not negative. -/
lemma flatShare_mem (r : ℝ) (x : Plane) : 0 ≤ flatShare r x ∧ flatShare r x ≤ 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The share is smooth. -/
lemma contDiff_flatShare (r : ℝ) : ContDiff ℝ ∞ (flatShare r) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

/-- A small square about the meeting point of two chords, with the radius up to which chords are
at their levels. -/
structure CrossingBox where
  /-- The meeting point. -/
  centre : Plane
  /-- The direction of the first chord. -/
  dir : Plane
  /-- The direction of the second chord. -/
  dir' : Plane
  /-- Half the side of the square. -/
  size : ℝ
  /-- The radius up to which the chords are at their levels. -/
  flat : ℝ

namespace CrossingBox

variable (B : CrossingBox)

/-- The coordinates along the two chords from their meeting point. -/
def chart (q : Plane) : Plane := B.centre + q 0 • B.dir + q 1 • B.dir'

/-- The square of the crossing. -/
def square : Set Plane := B.chart '' {q | ∀ i, |q i| < B.size}

/-- The curves in the square under a model of the cube. -/
def arcs (S : Set (EuclideanSpace ℝ (Fin 3))) : Set Plane :=
  (fun p => B.chart !₂[B.size * p 0, B.size * p 1]) '' (S ∩ modelBox)

/-- A point is an end of an arm of the crossing in a direction, well outside the square. -/
def IsArm (P w : Plane) : Prop :=
  P = B.centre + ‖P - B.centre‖ • w ∧ 2 * B.size ≤ ‖P - B.centre‖

/-- The square lies where the chords are at their levels, on the chords from `P` to `P'` and from
`Q` to `Q'`. -/
structure IsValid (P P' Q Q' : Plane) : Prop where
  norm_dir : ‖B.dir‖ = 1
  norm_dir' : ‖B.dir'‖ = 1
  indep : area B.dir B.dir' ≠ 0
  size_pos : 0 < B.size
  near : ‖B.centre‖ + 4 * B.size ≤ B.flat
  flat_lt : B.flat < 3 / 4
  arm_start : B.IsArm P (-B.dir)
  arm_finish : B.IsArm P' B.dir
  arm_start' : B.IsArm Q (-B.dir')
  arm_finish' : B.IsArm Q' B.dir'

/-- The chart is smooth. -/
lemma contDiff_chart : ContDiff ℝ ∞ B.chart := by
  unfold chart
  fun_prop

/-- The derivative of the chart. -/
lemma hasFDerivAt_chart (q : Plane) :
    HasFDerivAt B.chart ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight B.dir +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight B.dir') q := by
  have h := ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := q)).smul_const
    B.dir).add (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := q)).smul_const
    B.dir')).const_add B.centre
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp [chart, add_assoc]

/-- Two independent directions have no other combination zero. -/
lemma eq_zero_of_combination {u v : Plane} (h : area u v ≠ 0) {s t : ℝ}
    (e : s • u + t • v = 0) : s = 0 ∧ t = 0 := by
  have h0 := congrArg (fun w : Plane => w 0) e
  have h1 := congrArg (fun w : Plane => w 1) e
  simp at h0 h1
  constructor <;> refine (mul_eq_zero.1 ?_).resolve_right h <;> simp only [area]
  · linear_combination v 1 * h0 - v 0 * h1
  · linear_combination u 0 * h1 - u 1 * h0

/-- A point at some distance in a unit direction is an end of an arm. -/
lemma isArm_of {P w : Plane} {k : ℝ} (hw : ‖w‖ = 1) (hk : 2 * B.size ≤ k) (hs : 0 < B.size)
    (hP : P = B.centre + k • w) : B.IsArm P w := by
  have e : ‖P - B.centre‖ = k := by
    rw [hP, add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_of_nonneg (by linarith)]
  exact ⟨e.symm ▸ hP, e.symm ▸ hk⟩

namespace IsValid

variable {B} {P P' Q Q' : Plane} (h : B.IsValid P P' Q Q')
include h

/-- The chart is injective. -/
lemma chart_injective : Function.Injective B.chart := by
  intro p q e
  obtain ⟨e₀, e₁⟩ := eq_zero_of_combination h.indep
    (show (p 0 - q 0) • B.dir + (p 1 - q 1) • B.dir' = 0 by
      simp only [chart] at e
      rw [← sub_eq_zero.2 e]
      module)
  ext i
  fin_cases i
  exacts [sub_eq_zero.1 e₀, sub_eq_zero.1 e₁]

/-- The chart is no further from the middle than the coordinates. -/
lemma norm_chart_le (q : Plane) : ‖B.chart q‖ ≤ ‖B.centre‖ + |q 0| + |q 1| := by
  refine (norm_add₃_le).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, h.norm_dir, h.norm_dir', mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- The radius is not negative. -/
lemma flat_nonneg : 0 ≤ B.flat := by
  linarith [h.near, h.size_pos, norm_nonneg B.centre]

/-- Around the square the chords are at their levels. -/
lemma flatShare_chart {q : Plane} (hq : ∀ i, |q i| ≤ 2 * B.size) :
    flatShare B.flat (B.chart q) = 1 :=
  flatShare_eq_one h.flat_lt ((h.norm_chart_le q).trans (by linarith [hq 0, hq 1, h.near]))

/-- Near the meeting point the chords are at their levels. -/
lemma flatShare_of_dist {x : Plane} (hx : ‖x - B.centre‖ ≤ B.size) :
    flatShare B.flat x = 1 :=
  flatShare_eq_one h.flat_lt (by linarith [norm_le_norm_add_norm_sub' x B.centre, h.near,
    h.size_pos])

/-- Three times the square lies in the box of a vertex. -/
lemma chart_mem_vertexBox {q : Plane} (hq : ∀ i, |q i| < 3 * B.size) : B.chart q ∈ vertexBox :=
  fun i => by
    have h₁ : |B.chart q i| ≤ ‖B.chart q‖ := PiLp.norm_apply_le (B.chart q) i
    linarith [h.norm_chart_le q, hq 0, hq 1, h.near, h.flat_lt, norm_nonneg B.centre]

/-- The points of the first chord are the chart at points of the first axis. -/
lemma segment_eq (t : ℝ) : P + t • (P' - P) =
    B.chart !₂[-‖P - B.centre‖ + t * (‖P - B.centre‖ + ‖P' - B.centre‖), 0] := by
  obtain ⟨hP, -⟩ := h.arm_start
  obtain ⟨hP', -⟩ := h.arm_finish
  conv_lhs => rw [hP, hP']
  simp [chart]
  module

/-- The points of the second chord are the chart at points of the second axis. -/
lemma segment_eq' (t : ℝ) : Q + t • (Q' - Q) =
    B.chart !₂[0, -‖Q - B.centre‖ + t * (‖Q - B.centre‖ + ‖Q' - B.centre‖)] := by
  obtain ⟨hQ, -⟩ := h.arm_start'
  obtain ⟨hQ', -⟩ := h.arm_finish'
  conv_lhs => rw [hQ, hQ']
  simp [chart]
  module

/-- The directions turn as the two chords do. -/
lemma area_dir_pos (ha : 0 < area (P' - P) (Q' - Q)) : 0 < area B.dir B.dir' := by
  obtain ⟨eP, kP⟩ := h.arm_start
  obtain ⟨eP', kP'⟩ := h.arm_finish
  obtain ⟨eQ, kQ⟩ := h.arm_start'
  obtain ⟨eQ', kQ'⟩ := h.arm_finish'
  have hδ := h.size_pos
  have e : area (P' - P) (Q' - Q) = ((‖P - B.centre‖ + ‖P' - B.centre‖) *
      (‖Q - B.centre‖ + ‖Q' - B.centre‖)) * area B.dir B.dir' := by
    conv_lhs => rw [eP, eP', eQ, eQ']
    simp [area]
    ring
  rw [e] at ha
  exact pos_of_mul_pos_right ha (mul_nonneg (by linarith) (by linarith))

end IsValid

end CrossingBox


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

namespace BandData

variable (G : BandData F)

/-- The height of a chord at the share of its level up to the radius `r`, the chords at the ports
in `X` being at the level `z`. -/
def flatHeight (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)))
    (X : List (Port (Fin G.numEdges))) (z r : ℝ) (p : Port (Fin G.numEdges)) (x : Plane) : ℝ :=
  1 / 2 + flatShare r x * (if p ∈ X then z else (G.rankLayout l).level p)

end BandData

open BandData



/-- Chords whose ends alternate in the order of the places turn anticlockwise from the first into
the second, the first starting at the least place. -/
lemma BandData.IsAdmissible.area_chords_pos {o : ManifoldOrientation I F} {G : BandData F}
    {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))} {Λ : Layout (Fin G.numEdges)}
    (hΛ : G.IsAdmissible Λ l) (hG : IsBandGraph o G) {a b c d : Port (Fin G.numEdges)}
    (hmem : ∀ u ∈ [a, b, c, d], u ∈ ends l)
    (hv : ∀ u ∈ [a, b, c, d], G.sideSquare (side u) = G.sideSquare (side a))
    (hab : key G.sidePos a < key G.sidePos b) (hbc : key G.sidePos b < key G.sidePos c)
    (hcd : key G.sidePos c < key G.sidePos d) :
    0 < area (G.foot Λ c - G.foot Λ a) (G.foot Λ d - G.foot Λ b) := by
  have h₁ := hΛ.area_feet_pos hG (hmem a (by simp)) (hmem c (by simp)) (hmem d (by simp))
    (hv c (by simp)).symm ((hv c (by simp)).trans (hv d (by simp)).symm) (hab.trans hbc) hcd
  have h₂ := hΛ.area_feet_pos hG (hmem a (by simp)) (hmem b (by simp)) (hmem c (by simp))
    (hv b (by simp)).symm ((hv b (by simp)).trans (hv c (by simp)).symm) hab hbc
  simp only [area, PiLp.sub_apply] at h₁ h₂ ⊢
  linarith

variable {G : BandData F}

/-- Straight chords with an upper and a lower end at the crossing square exist where neighbouring
chords cross. -/
theorem IsBandGraph.exists_crossingBox {o : ManifoldOrientation I F} (hG : IsBandGraph o G)
    {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))} {Λ : Layout (Fin G.numEdges)}
    (hΛ : G.IsAdmissible Λ l) {a c b d : Port (Fin G.numEdges)} (hne : [a, c, b, d].Nodup)
    (hmem : ∀ u ∈ [a, c, b, d], u ∈ ends l)
    (hv : ∀ u ∈ [a, c, b, d], G.sideSquare (side u) = G.sideSquare (side a))
    (hx : Cross G.sidePos (a, c) (b, d)) :
    ∃ B : CrossingBox, B.IsValid (G.foot Λ a) (G.foot Λ c) (G.foot Λ b) (G.foot Λ d) := by
  have : Nonempty (Port (Fin G.numEdges)) := ⟨a⟩
  have hinj := key_injective hG.sidePos_injective
  let P := fun k => G.foot Λ (Function.invFun (key G.sidePos) k)
  have hP : ∀ u, P (key G.sidePos u) = G.foot Λ u := fun u => by
    simp only [P, Function.leftInverse_invFun hinj u]
  have hset : ∀ k ∈ ({key G.sidePos a, key G.sidePos b, key G.sidePos c, key G.sidePos d} :
      Set (ℕ ×ₗ ℤ)), ∃ u ∈ [a, c, b, d], key G.sidePos u = k := by
    rintro k (rfl | rfl | rfl | rfl) <;> [use a; use b; use c; use d] <;> simp
  obtain ⟨s, hs, t, ht, hmeet, harea⟩ := exists_meeting_of_crosses (P := P)
    (by simpa using hne.map hinj) (fun x hx' y hy z hz hxy hyz => by
      obtain ⟨u, hu, rfl⟩ := hset x hx'
      obtain ⟨v, hv', rfl⟩ := hset y hy
      obtain ⟨w, hw, rfl⟩ := hset z hz
      rw [hP, hP, hP]
      exact hΛ.area_feet_pos hG (hmem u hu) (hmem v hv') (hmem w hw)
        ((hv u hu).trans (hv v hv').symm) ((hv v hv').trans (hv w hw).symm) hxy hyz) hx
  simp only [hP] at hmeet harea
  set e := G.foot Λ c - G.foot Λ a with he
  set f := G.foot Λ d - G.foot Λ b with hf
  have hD : 0 < ‖e‖ := norm_pos_iff.2 fun h0 => harea (by simp [area, h0])
  have hD' : 0 < ‖f‖ := norm_pos_iff.2 fun h0 => harea (by simp [area, h0])
  set O := G.foot Λ a + s • e
  have hlt : ‖O‖ < 3 / 4 := by
    have hd : ∀ u ∈ [a, c, b, d], ‖G.foot Λ u‖ = 3 / 4 := fun u hu =>
      norm_footPoint (hΛ.abs_portHeight_le hG (hmem u hu))
    have h2 := norm_add_sq_real (G.foot Λ a) e
    rw [he, add_sub_cancel, hd c (by simp), hd a (by simp), ← he] at h2
    have h3 := norm_add_sq_real (G.foot Λ a) (s • e)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs.1.le, hd a (by simp),
      mul_pow] at h3
    by_contra hle
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 hle) 2
    have h4 : s * ((3 / 4 : ℝ) ^ 2) = s * ((3 / 4) ^ 2 + 2 * inner ℝ (G.foot Λ a) e + ‖e‖ ^ 2) :=
      congrArg (s * ·) h2
    nlinarith [mul_pos (mul_pos hs.1 (sub_pos.2 hs.2)) (pow_pos hD 2)]
  set δ := min (min ((3 / 4 - ‖O‖) / 8) (min (s * ‖e‖ / 2) ((1 - s) * ‖e‖ / 2)))
    (min (t * ‖f‖ / 2) ((1 - t) * ‖f‖ / 2))
  have hδ : δ ≤ (3 / 4 - ‖O‖) / 8 ∧ 2 * δ ≤ s * ‖e‖ ∧ 2 * δ ≤ (1 - s) * ‖e‖ ∧
      2 * δ ≤ t * ‖f‖ ∧ 2 * δ ≤ (1 - t) * ‖f‖ := by
    refine ⟨(min_le_left _ _).trans (min_le_left _ _), ?_, ?_, ?_, ?_⟩
    · linarith [show δ ≤ s * ‖e‖ / 2 from
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))]
    · linarith [show δ ≤ (1 - s) * ‖e‖ / 2 from
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))]
    · linarith [show δ ≤ t * ‖f‖ / 2 from (min_le_right _ _).trans (min_le_left _ _)]
    · linarith [show δ ≤ (1 - t) * ‖f‖ / 2 from (min_le_right _ _).trans (min_le_right _ _)]
  have hδ0 : 0 < δ := by
    have := hs.1; have := sub_pos.2 hs.2; have := ht.1; have := sub_pos.2 ht.2
    exact lt_min (lt_min (by linarith) (lt_min (by positivity) (by positivity)))
      (lt_min (by positivity) (by positivity))
  let B : CrossingBox := ⟨O, ‖e‖⁻¹ • e, ‖f‖⁻¹ • f, δ, ‖O‖ + 4 * δ⟩
  have hu : ∀ w : Plane, 0 < ‖w‖ → ‖‖w‖⁻¹ • w‖ = 1 := fun w hw => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw.ne']
  refine ⟨B, hu e hD, hu f hD', ?_, hδ0, le_rfl, by simp only [B]; linarith [hδ.1],
    B.isArm_of (by simpa [B] using hu e hD) hδ.2.1 hδ0 ?_,
    B.isArm_of (hu e hD) hδ.2.2.1 hδ0 ?_,
    B.isArm_of (by simpa [B] using hu f hD') hδ.2.2.2.1 hδ0 ?_,
    B.isArm_of (hu f hD') hδ.2.2.2.2 hδ0 ?_⟩
  · have e' : area (‖e‖⁻¹ • e) (‖f‖⁻¹ • f) = ‖e‖⁻¹ * ‖f‖⁻¹ * area e f := by
      simp [area]; ring
    rw [e']
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hD.ne') (inv_ne_zero hD'.ne')) harea
  all_goals simp only [B, smul_neg, smul_smul, mul_assoc, mul_inv_cancel₀ hD.ne',
    mul_inv_cancel₀ hD'.ne', mul_one]
  · simp only [O]; module
  · simp only [O, he]; module
  · rw [hmeet]; module
  · rw [hmeet, hf]; module

omit [TopologicalSpace F] in
/-- The two ends of a chord have one level in the standard layout. -/
lemma BandData.rankLayout_level_eq (G : BandData F)
    {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))} (hl : IsState G.sideDisc l)
    {e : Port (Fin G.numEdges) × Port (Fin G.numEdges)} (he : e ∈ l) :
    (G.rankLayout l).level e.1 = (G.rankLayout l).level e.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  obtain ⟨h₁, h₂⟩ := BandData.chordIndex_getElem (G := G) hl.nodup i hi
  simp only [BandData.rankLayout, h₁, h₂]

omit [TopologicalSpace F] in
/-- The levels of the standard layout leave room round the lower one of two neighbouring chords. -/
lemma exists_level_gap {pre post : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
    {a c b d : Port (Fin G.numEdges)}
    (hl : IsState G.sideDisc (pre ++ (a, c) :: (b, d) :: post)) :
    let lev := (G.rankLayout (pre ++ (a, c) :: (b, d) :: post)).level
    ∃ μ : ℝ, 0 < μ ∧ 4 * μ ≤ lev b ∧ lev b + 4 * μ ≤ lev a ∧ lev c = lev a ∧ lev d = lev b ∧
      (∀ p ∈ ends (pre ++ (a, c) :: (b, d) :: post), 0 < lev p ∧ lev p ≤ 1 / 4) ∧
      ∀ p ∈ ends (pre ++ (a, c) :: (b, d) :: post), p ∉ [a, c, b, d] →
        lev a < lev p ∨ lev p + 4 * μ ≤ lev b := by
  intro lev
  set l := pre ++ (a, c) :: (b, d) :: post with hl'
  set k := pre.length with hk
  let f : ℕ → ℝ := fun i => 1 / (4 * ((i : ℝ) + 1))
  have hlev : ∀ p, lev p = f (G.chordIndex l p) := fun p => rfl
  have hf : ∀ i j, i < j → f j < f i := fun i j hij => by
    have : (i : ℝ) < j := by exact_mod_cast hij
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h₁ : k < l.length := by simp [hl', hk]
  have h₂ : k + 1 < l.length := by simp [hl', hk]
  have e₁ : l[k] = (a, c) := by simp [hl', hk]
  have e₂ : l[k + 1] = (b, d) := by simp [hl', hk]
  obtain ⟨ia, ic⟩ := BandData.chordIndex_getElem (G := G) hl.nodup k h₁
  obtain ⟨ib, id⟩ := BandData.chordIndex_getElem (G := G) hl.nodup (k + 1) h₂
  simp only [e₁] at ia ic
  simp only [e₂] at ib id
  have hstep := hf (k + 1) (k + 2) (by omega)
  have hstep' := hf k (k + 1) (by omega)
  have hpos : ∀ i, 0 < f i := fun i => by positivity
  refine ⟨min (f (k + 1) - f (k + 2)) (f k - f (k + 1)) / 4,
    div_pos (lt_min (by linarith) (by linarith)) four_pos, ?_, ?_, ?_, ?_, fun p _ => ?_,
    fun p hp hX => ?_⟩
  all_goals
    have m₁ := min_le_left (f (k + 1) - f (k + 2)) (f k - f (k + 1))
    have m₂ := min_le_right (f (k + 1) - f (k + 2)) (f k - f (k + 1))
  · rw [hlev, ib]; linarith [hpos (k + 2)]
  · rw [hlev, hlev, ib, ia]; linarith
  · rw [hlev, hlev, ic, ia]
  · rw [hlev, hlev, id, ib]
  · rw [hlev]
    exact ⟨hpos _, one_div_le_one_div_of_le four_pos (by
      linarith [(Nat.cast_nonneg (G.chordIndex l p) : (0 : ℝ) ≤ _)])⟩
  · obtain ⟨x, hxl, hpx⟩ := List.mem_flatMap.1 hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hxl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    have hip : G.chordIndex l p = i := by
      obtain ⟨j₁, j₂⟩ := BandData.chordIndex_getElem (G := G) hl.nodup i hi
      rcases hpx with rfl | rfl
      exacts [j₁, j₂]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hX
    rw [hlev, hlev, hlev, ia, ib, hip]
    rcases lt_trichotomy i k with h | rfl | h
    · exact .inl (hf i k h)
    · rw [e₁] at hpx; tauto
    rcases lt_trichotomy i (k + 1) with h' | rfl | h'
    · omega
    · rw [e₂] at hpx; tauto
    right
    rcases eq_or_lt_of_le (show k + 2 ≤ i by omega) with rfl | h''
    · linarith
    · linarith [hf (k + 2) i h'']

variable {o : ManifoldOrientation I F} (hG : IsBandGraph o G)
  {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))} (hl : IsState G.sideDisc l)
  {Λ : Layout (Fin G.numEdges)} (hΛ : G.IsAdmissible Λ l) {p : Port (Fin G.numEdges)}
  (hp : p ∈ ends l)
include hG hl hΛ hp

/-- A chord is inside the circle on its segment only. -/
lemma mem_segment_of_norm_lt {τ : ℝ} (h : ‖G.chordCurve Λ p (mate l p) τ‖ < 3 / 4) :
    ∃ s ∈ Icc (0 : ℝ) 1, G.chordCurve Λ p (mate l p) τ =
      G.foot Λ p + s • (G.foot Λ (mate l p) - G.foot Λ p) := by
  have hd := hΛ.chordData hl hG hp
  have hδ := hΛ.radius_pos p hp
  have hε := hΛ.radius_pos _ (hl.mate_spec hp).1
  simp only [BandData.chordCurve] at h ⊢
  set s := pieceTime (-Λ.radius p) (1 + Λ.radius (mate l p)) (Λ.radius p)
    (Λ.radius (mate l p)) τ
  rcases lt_or_ge s 0 with hs | hs
  · linarith [(hd.norm_gt_of_neg (δ := Λ.radius p) hε hs).1]
  rcases lt_or_ge 1 s with hs' | hs'
  · linarith [(hd.norm_gt_of_one_lt (ε := Λ.radius (mate l p)) hδ hs').1]
  exact ⟨s, ⟨hs, hs'⟩, chordPath_segment hδ hε ⟨hs, hs'⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [TopologicalSpace F] hG in
/-- A chord passes every point of its segment. -/
lemma segment_mem_chordCurve {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    G.foot Λ p + s • (G.foot Λ (mate l p) - G.foot Λ p) ∈
      G.chordCurve Λ p (mate l p) '' Icc 0 1 := by
  have hδ := hΛ.radius_pos p hp
  have hε := hΛ.radius_pos _ (hl.mate_spec hp).1
  have hc : Continuous fun τ => pieceTime (-Λ.radius p) (1 + Λ.radius (mate l p)) (Λ.radius p)
      (Λ.radius (mate l p)) τ := by
    have h := contDiff_pieceTime.continuous.comp (f := fun τ : ℝ => (-Λ.radius p,
      1 + Λ.radius (mate l p), Λ.radius p, Λ.radius (mate l p), τ)) (by fun_prop)
    exact h
  obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show s ∈ Icc _ _ by
      rw [pieceTime_start _ _ _ _ (by norm_num), pieceTime_end _ _ _ _ (by norm_num)]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  refine ⟨τ, hτ, ?_⟩
  rw [BandData.chordCurve, show pieceTime (-Λ.radius p) (1 + Λ.radius (mate l p)) (Λ.radius p)
    (Λ.radius (mate l p)) τ = s from e, chordPath_segment hδ hε hs]

end Canon.Skein.BandModel
