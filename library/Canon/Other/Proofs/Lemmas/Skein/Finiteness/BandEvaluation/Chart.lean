import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.Coord
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.BoxMoves
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.GraphModels
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StatePieces
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece

/-!
# The box of a band in a graph model

The box of a band is the slab composed with the bent coordinates. It lies in the open thickening,
meets the drawings of two diagrams, one on each side of the pillow, in a row of vertically framed
straight strands, and carries the standard circles round the row to the meridians of the slab.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open LineKink (Space framed)
open Encircling (lineSet inBox meridianAt circlePt)

variable {width c : ℝ} {n : ℕ}

/-- The bent coordinates are injective. -/
theorem bandCoord_injective (hw : 0 < width) (hc : 0 < c) (hc8 : c ≤ 1 / 8) (n : ℕ) :
    Injective (bandCoord width c n) := fun p q h => by
  have hs : (8 * c / width) ≠ 0 := by positivity
  have e : ∀ i : Fin 3, bandCoord width c n p i = bandCoord width c n q i := fun i => by rw [h]
  have h0 : p 0 = q 0 := by simpa [bandCoord, hs] using e 2
  have h1 : p 1 = q 1 := by simpa [bandCoord] using e 0
  have h2 : p 2 = q 2 := by
    refine (bandHeight_strictMono hc hc8 n (p 0)).injective ?_
    have := e 1
    simp only [bandCoord, h0] at this ⊢
    simpa [hs] using this
  ext i
  fin_cases i
  exacts [h0, h1, h2]

/-- The point and the image of the vertical vector at a place of the middle plane near the row. -/
theorem bandCoord_row (width : ℝ) (hc : c ≠ 0) {u : ℝ} (hu : |u| ≤ rowBound n) (τ : ℝ) :
    bandCoord width c n !₂[u, τ, 0] =
        !₂[3 / 4 + τ / 4, c * √(1 - 256 * u ^ 2) / width, c / (2 * width) + 8 * c / width * u] ∧
      fderiv ℝ (bandCoord width c n) !₂[u, τ, 0] vertical = !₂[0, 1 / width, 0] := by
  constructor
  · ext i
    fin_cases i <;> simp [bandCoord, bandHeight_zero c hu]
    ring
  · rw [fderiv_bandCoord, fderiv_bandHeight_vertical]
    have hu' : |u| ≤ 1 / 16 := hu.trans (rowBound_mem n).2.le
    ext i
    fin_cases i <;> simp [vertical]
    rw [deriv_bandHeight_zero c n hu']
    field_simp

/-- Far from the row the bent coordinates are affine. -/
theorem bandCoord_far (width c : ℝ) (n : ℕ) {p : Space} (h : 1 / 10 < |p 0| ∨ 7 / 10 < |p 2|)
    (v : Space) :
    bandCoord width c n p =
        !₂[3 / 4 + p 1 / 4, 8 * c / width * p 2, c / (2 * width) + 8 * c / width * p 0] ∧
      fderiv ℝ (bandCoord width c n) p v =
        !₂[v 1 / 4, 8 * c / width * v 2, 8 * c / width * v 0] := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> simp [bandCoord, bandHeight_of_far c n (h.imp le_of_lt le_of_lt)]
  · rw [fderiv_bandCoord]
    have he : (fun q : Space => bandHeight c n (q 0) (q 2)) =ᶠ[𝓝 p]
        (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ) := by
      have ho : IsOpen {q : Space | 1 / 10 < |q 0| ∨ 7 / 10 < |q 2|} :=
        (isOpen_lt continuous_const (by fun_prop : Continuous fun q : Space => |q 0|)).union
          (isOpen_lt continuous_const (by fun_prop : Continuous fun q : Space => |q 2|))
      filter_upwards [ho.mem_nhds h] with q hq
      simp [bandHeight_of_far c n (hq.imp le_of_lt le_of_lt)]
    rw [he.fderiv_eq, ContinuousLinearMap.fderiv]
    rfl

/-- The coordinates of space reach no further than three in the box. -/
theorem abs_bandCoord_boxMap (hw : 0 < width) (hc : 0 < c) (hc8 : c ≤ 1 / 8) (n : ℕ) (p : Space) :
    |bandCoord width c n (boxMap 1 1 p) 0 - 3 / 4| < 3 / 4 ∧
      |bandCoord width c n (boxMap 1 1 p) 1| < 24 * c / width ∧
      |bandCoord width c n (boxMap 1 1 p) 2 - c / (2 * width)| < 24 * c / width := by
  obtain ⟨h0, h1, h2⟩ := abs_boxMap_lt (δ := (1 : ℝ)) (μ := 1) one_ne_zero one_ne_zero p
  rw [abs_one, mul_one] at h0 h1 h2
  have hs : 0 < 8 * c / width := by positivity
  set q := boxMap 1 1 p
  have hH : |bandHeight c n (q 0) (q 2)| < 3 := by
    have h3 : bandHeight c n (q 0) 3 = 3 ∧ bandHeight c n (q 0) (-3) = -3 :=
      ⟨bandHeight_of_far c n (.inr (by norm_num)), bandHeight_of_far c n (.inr (by norm_num))⟩
    obtain ⟨hl, hr⟩ := abs_lt.1 h2
    refine abs_lt.2 ⟨?_, ?_⟩
    · rw [← h3.2]; exact bandHeight_strictMono hc hc8 n _ hl
    · rw [← h3.1]; exact bandHeight_strictMono hc hc8 n _ hr
  have e : 24 * c / width = 8 * c / width * 3 := by ring
  refine ⟨?_, ?_, ?_⟩ <;> simp [bandCoord]
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  · rw [abs_of_pos hs, e]
    exact mul_lt_mul_of_pos_left hH hs
  · rw [abs_of_pos hs, e]
    exact mul_lt_mul_of_pos_left h0 hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o) {a a' : Γ.Edge → ℕ}

/-- The box of a band that carries a row of at most `n` strands. -/
def rowChart (c : ℝ) (n : ℕ) (e : Γ.Edge) : Space → M :=
  Γ.tube e ∘ bandCoord Γ.width c n ∘ boxMap 1 1

variable {Γ}

/-- The box of a band is a positive embedding. -/
theorem isPositiveEmbedding_rowChart (hc : 0 < c) (hc8 : c ≤ 1 / 8) (n : ℕ) (e : Γ.Edge) :
    IsPositiveEmbedding o (Γ.rowChart c n e) := by
  have hw := Γ.width_pos
  have h₁ : IsPositiveEmbedding o (Γ.tube e ∘ bandCoord Γ.width c n) :=
    (Γ.isPositiveEmbedding_tube e).comp_of_det_pos (contDiff_bandCoord _ _ _)
      (bandCoord_injective hw hc hc8 n) fun q => by
      have hd := deriv_bandHeight_pos hc hc8 n (q 0) (q 2)
      have hv := fderiv_bandHeight_vertical c n q
      simp only [vertical] at hv
      rw [Matrix.det_fin_three]
      simp [Matrix.of_apply, fderiv_bandCoord, hv]
      positivity
  refine h₁.comp_of_det_pos (contDiff_boxMap 1 1) (injective_boxMap one_ne_zero one_ne_zero)
    fun q => ?_
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply, fderiv_boxMap_apply]
  have := Torus.deriv_squash_pos
  exact mul_pos (mul_pos (this _) (this _)) (this _)

/-- The box of a band lies in the open slab. -/
theorem range_rowChart_subset (hc : 0 < c) (hcw : 32 * c ≤ Γ.width) (n : ℕ) (e : Γ.Edge) :
    range (Γ.rowChart c n e) ⊆ Γ.tube e '' openSlab := by
  rintro _ ⟨p, rfl⟩
  have hw := Γ.width_pos
  have hc8 : c ≤ 1 / 8 := by linarith [Γ.width_le]
  obtain ⟨h0, h1, h2⟩ := abs_bandCoord_boxMap hw hc hc8 n p
  refine mem_image_of_mem _ ⟨?_, ?_, ?_⟩ <;> simp only [comp_apply]
  · linarith [abs_sub_abs_le_abs_sub (bandCoord Γ.width c n (boxMap 1 1 p) 0) (3 / 4),
      abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)]
  · refine h1.trans_le ?_
    rw [div_le_one hw]
    linarith
  · have hsum : c / (2 * Γ.width) + 24 * c / Γ.width < 1 := by
      rw [show c / (2 * Γ.width) + 24 * c / Γ.width = 49 * c / (2 * Γ.width) by field_simp; ring,
        div_lt_one (by positivity)]
      linarith
    linarith [abs_sub_abs_le_abs_sub (bandCoord Γ.width c n (boxMap 1 1 p) 2) (c / (2 * Γ.width)),
      abs_of_pos (show (0 : ℝ) < c / (2 * Γ.width) by positivity)]

/-- The box of a band lifts to the open thickening. -/
theorem exists_rowChart_lift (hc : 0 < c) (hcw : 32 * c ≤ Γ.width) (n : ℕ) (e : Γ.Edge) :
    ∃ φ : Space → Γ.regionOpens, IsPositiveEmbedding (o.restrict Γ.regionOpens) φ ∧
      Subtype.val ∘ φ = Γ.rowChart c n e := by
  have hφ := Γ.isPositiveEmbedding_rowChart hc (by linarith [Γ.width_le, Γ.width_pos]) n e
  have hmem : ∀ p, Γ.rowChart c n e p ∈ Γ.regionOpens := fun p =>
    .inr (mem_iUnion.2 ⟨e, range_rowChart_subset hc hcw n e ⟨p, rfl⟩⟩)
  let φ : Space → Γ.regionOpens := fun p => ⟨_, hmem p⟩
  exact ⟨φ, hφ.of_comp (f := Subtype.val) (φ := φ) (fun p =>
      (ContMDiffWithinAt.subtypeVal_comp_iff _ φ univ p).1 (hφ.2.1 p))
    contMDiff_subtype_val Subtype.val_injective (o.isOrientationPreserving_restrict _), rfl⟩

/-- A framed point of the box, as a framed point of the slab. -/
theorem framed_rowChart {p : Space} (hp : p ∈ modelBox) (c : ℝ) (n : ℕ) (e : Γ.Edge) (v : Space) :
    framed I (Γ.rowChart c n e) (p, v) =
      framed I (Γ.tube e) (bandCoord Γ.width c n p, fderiv ℝ (bandCoord Γ.width c n) p v) := by
  have hB : boxMap 1 1 p = p := by
    rw [boxMap_of_mem hp]; ext i; fin_cases i <;> simp
  have hdB : fderiv ℝ (boxMap 1 1) p v = v := by
    rw [fderiv_boxMap_apply]
    ext i
    fin_cases i <;> simp [Torus.deriv_squash_eq_one (hp _)]
  have hg : ContDiff ℝ ∞ (bandCoord Γ.width c n ∘ boxMap 1 1) :=
    (contDiff_bandCoord _ _ _).comp (contDiff_boxMap 1 1)
  rw [framed, rowChart, tangentMap_comp_at _
    ((Γ.isPositiveEmbedding_tube e).2.1.mdifferentiableAt (by simp))
    (hg.contMDiff.mdifferentiableAt (by simp))]
  refine congrArg (tangentMap (𝓡 3) I (Γ.tube e))
    (TotalSpace.ext (congrArg (bandCoord Γ.width c n) hB) (heq_of_eq ?_))
  show differential (𝓡 3) (𝓡 3) (bandCoord Γ.width c n ∘ boxMap 1 1) p v = _
  rw [Closure.differential_eq_fderiv, fderiv_comp p
    ((contDiff_bandCoord _ _ _).differentiable (by simp) _)
    ((contDiff_boxMap 1 1).differentiable (by simp) _), hB]
  simp [hdB]

/-- The image of the cube is a box of the slab. -/
theorem rowChart_image_modelBox (hc : 0 < c) (hc8 : c ≤ 1 / 8) (n : ℕ) (e : Γ.Edge) :
    Γ.rowChart c n e '' modelBox = Γ.tube e '' {q | |q 0 - 3 / 4| < 1 / 4 ∧
      |q 1| < 8 * c / Γ.width ∧ |q 2 - c / (2 * Γ.width)| < 8 * c / Γ.width} := by
  rw [← bandCoord_image_modelBox Γ.width_pos hc hc8 n, image_image]
  refine image_congr fun p hp => ?_
  have : boxMap 1 1 p = p := by rw [boxMap_of_mem hp]; ext i; fin_cases i <;> simp
  simp [rowChart, this]

/-- A strand in the slab runs over its place of the middle plane of the box. -/
theorem strandPoint_eq_bandCoord (hc : 0 < c) {ν : ℝ} (hν : ν = 1 ∨ ν = -1) {m : ℕ}
    (x : Γ.StrandEnd a) (hm : a x.1.1 ≤ m) (t : ℝ) :
    Γ.strandPoint c ν 1 x t = bandCoord Γ.width c m
      !₂[ν * sidePos (a x.1.1) (if x.1.2 then x.2.rev else x.2),
        4 * (-(endSign x.1.2 * slabProgress t) - 3 / 4), 0] ∧
      |ν * sidePos (a x.1.1) (if x.1.2 then x.2.rev else x.2)| ≤ rowBound m := by
  set i := if x.1.2 then x.2.rev else x.2 with hi
  obtain ⟨hu0, hu⟩ := sidePos_mem hm i
  replace hu := hu.le
  have hν2 : ν ^ 2 = 1 := by rcases hν with rfl | rfl <;> norm_num
  have hub : |ν * sidePos (a x.1.1) i| ≤ rowBound m := by
    rw [abs_mul, abs_of_pos hu0]
    rcases hν with rfl | rfl <;> simpa using hu
  refine ⟨?_, hub⟩
  set q := (((i : ℕ) : ℝ) + 1) / (a x.1.1 + 1) / 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have := (share_mem i).2
    rw [hq]; linarith
  have hoff : -(endSign x.1.2 * strandOffset c x.1.2 x.2) = c * q := by
    rw [hq, hi]
    cases x.1.2 with
    | false => simp [strandOffset, endSign]; ring
    | true => simp [strandOffset, endSign]; field_simp; ring
  have hsq : (strandOffset c x.1.2 x.2 / c) ^ 2 = q ^ 2 := by
    have : (-(endSign x.1.2 * strandOffset c x.1.2 x.2)) ^ 2 = (c * q) ^ 2 := by rw [hoff]
    rw [neg_sq, mul_pow, mul_pow, sq (endSign x.1.2), (endSign_sq _).1, one_mul] at this
    rw [div_pow, this]
    field_simp
  have hlevel : legLevel 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hroot : √(1 - 256 * (ν * sidePos (a x.1.1) i) ^ 2) = q := by
    rw [mul_pow, hν2, one_mul, sidePos, div_pow, Real.sq_sqrt (by nlinarith)]
    rw [show 1 - 256 * ((1 - q ^ 2) / 16 ^ 2) = q ^ 2 by ring, Real.sqrt_sq hq0]
  rw [(bandCoord_row Γ.width hc.ne' hub _).1, hroot]
  have hw := Γ.width_pos
  ext j
  fin_cases j
  · simp [strandPoint]
  · simp [strandPoint, ← hoff, neg_div]
  · simp [strandPoint, pillowHeight, pillowHalfHeight, hlevel, hsq, sidePos, ← hq]
    field_simp
    ring

/-- Over the box the two diagrams are the row of straight strands. -/
theorem diagramSupport_inBox (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) (e : Γ.Edge)
    (D : Γ.Diagram a) (D' : Γ.Diagram a') :
    {z ∈ Γ.diagramSupport c (-1) 1 D ∪ Γ.diagramSupport c 1 1 D' |
        z.proj ∈ Γ.rowChart c (a e + a' e) e '' modelBox} =
      framed I (Γ.rowChart c (a e + a' e) e) '' inBox (lineSet (rowSet (a e) (a' e))) := by
  have hw := Γ.width_pos
  have hc8 : c ≤ 1 / 8 := by linarith [hc.le_one]
  set n := a e + a' e
  have hbox : ∀ p ∈ modelBox, bandCoord Γ.width c n p ∈ closedSlab ∧
      |bandCoord Γ.width c n p 0 - 3 / 4| < 1 / 4 := by
    intro p hp
    obtain ⟨h0, h1, h2⟩ := (bandCoord_image_modelBox hw hc.pos hc8 n).subset (mem_image_of_mem _ hp)
    have hs : 8 * c / Γ.width ≤ 1 / 4 := by rw [div_le_iff₀ hw]; linarith
    have hh : c / (2 * Γ.width) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith [hc.pos]
    refine ⟨⟨?_, by linarith, ?_⟩, h0⟩
    · linarith [abs_sub_abs_le_abs_sub (bandCoord Γ.width c n p 0) (3 / 4),
        abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)]
    · linarith [abs_sub_abs_le_abs_sub (bandCoord Γ.width c n p 2) (c / (2 * Γ.width)),
        abs_of_pos (show (0 : ℝ) < c / (2 * Γ.width) by have := hc.pos; positivity)]
  have hBid : ∀ p ∈ modelBox, Γ.rowChart c n e p = Γ.tube e (bandCoord Γ.width c n p) :=
    fun p hp => congrArg (fun z : TangentBundle I M => z.proj) (Γ.framed_rowChart hp c n e 0)
  -- one strand
  have hstrand : ∀ {b : Γ.Edge → ℕ} (ν : ℝ), (ν = 1 ∨ ν = -1) → ∀ (x : Γ.StrandEnd b), x.1.1 = e →
      b x.1.1 ≤ n → ∀ t, ∀ p ∈ modelBox, Γ.strandPoint c ν 1 x t = bandCoord Γ.width c n p →
      Γ.strandPiece c ν 1 x t = framed I (Γ.rowChart c n e) (p, vertical) ∧
        p 0 = ν * sidePos (b x.1.1) (if x.1.2 then x.2.rev else x.2) ∧ p 2 = 0 := by
    intro b ν hν x hxe hm t p hp he
    obtain ⟨hx, hu⟩ := Γ.strandPoint_eq_bandCoord hc.pos hν x hm t
    obtain rfl := bandCoord_injective hw hc.pos hc8 n (he.symm.trans hx)
    refine ⟨?_, rfl, rfl⟩
    rw [Γ.framed_rowChart hp, (bandCoord_row Γ.width hc.pos.ne' hu _).2, ← hx,
      Γ.strandPiece_eq, hxe]
  -- no arc comes into the box
  have harc : ∀ {b : Γ.Edge → ℕ} (ν : ℝ), |ν| ≤ 1 → ∀ (G : Γ.Diagram b)
      (y : Σ v, Fin (∑ j, Γ.portSizes b v j)), ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ modelBox,
      (Γ.arcPiece c ν 1 G y t).proj ≠ Γ.rowChart c n e p := by
    intro b ν hν G y t ht p hp he
    set q := pillowArc c ν 1 (Γ.endLeg c (Γ.endAt y.1 y.2))
      (Γ.endLeg c (Γ.endAt y.1 ((G y.1).rowMap y.2))) (rowDepth y.2 ((G y.1).rowMap y.2))
      (rowGap (∑ l, Γ.portSizes b y.1 l)) t with hq
    have hn := (Γ.pillowArc_row_spec hc hν ⟨zero_le_one, le_rfl⟩ y.1 y.2 _ ht hq rfl).2.2.2.2.2.2
    obtain ⟨hsl, h0⟩ := hbox p hp
    have heq : Γ.ball y.1 q = Γ.tube e (bandCoord Γ.width c n p) := (hBid p hp) ▸ he
    obtain ⟨s, -, -, hA, -, -⟩ := coord_of_ball_eq_tube hn hsl heq
    have : endSign s * bandCoord Γ.width c n p 0 < 1 := by
      refine (le_abs_self _).trans_lt ?_
      rw [abs_mul, (endSign_sq s).2, one_mul]
      linarith [abs_sub_abs_le_abs_sub (bandCoord Γ.width c n p 0) (3 / 4),
        abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)]
    linarith [sq_coord_le (Γ.angle (e, s)) q]
  -- the points of one diagram
  have hside : ∀ {b : Γ.Edge → ℕ} (ν : ℝ), (ν = 1 ∨ ν = -1) → b e ≤ n → ∀ (G : Γ.Diagram b) z,
      z ∈ Γ.diagramSupport c ν 1 G → z.proj ∈ Γ.rowChart c n e '' modelBox →
      ∃ p ∈ modelBox, z = framed I (Γ.rowChart c n e) (p, vertical) ∧
        (∃ i, p 0 = ν * sidePos (b e) i) ∧ p 2 = 0 := by
    intro b ν hν hm G z hz hzb
    obtain ⟨p, hp, hpz⟩ := hzb
    have hν1 : |ν| ≤ 1 := by rcases hν with rfl | rfl <;> simp
    rcases hz with hz | hz
    · obtain ⟨⟨⟨e', s⟩, k⟩, t, ht, rfl⟩ := mem_iUnion.1 hz
      have he : Γ.tube e' (Γ.strandPoint c ν 1 ⟨(e', s), k⟩ t) =
          Γ.tube e (bandCoord Γ.width c n p) := (hBid p hp).symm.trans hpz ▸ rfl
      obtain rfl : e' = e := by
        by_contra hne
        exact (Γ.disjoint_tube e' e hne).le_bot ⟨⟨_, (Γ.strandPoint_spec hc hν1
          ⟨zero_le_one, le_rfl⟩ _ ht).1, he⟩, _, (hbox p hp).1, rfl⟩
      obtain ⟨h₁, h₂, h₃⟩ := hstrand ν hν ⟨(e', s), k⟩ rfl hm t p hp
        ((Γ.isPositiveEmbedding_tube e').1.injective he)
      exact ⟨p, hp, h₁, ⟨_, h₂⟩, h₃⟩
    · obtain ⟨y, t, ht, rfl⟩ := mem_iUnion.1 hz
      exact absurd hpz.symm (harc ν hν1 G y t ht p hp)
  -- every point of a strand of the row
  have hback : ∀ {b : Γ.Edge → ℕ} (ν : ℝ), (ν = 1 ∨ ν = -1) → b e ≤ n → ∀ (G : Γ.Diagram b)
      (i : Fin (b e)), ∀ p ∈ modelBox, p 0 = ν * sidePos (b e) i → p 2 = 0 →
      framed I (Γ.rowChart c n e) (p, vertical) ∈ Γ.diagramSupport c ν 1 G := by
    intro b ν hν hm G i p hp h0 h2
    obtain ⟨hmono, hsym, hstart⟩ := slabProgress_spec
    have hcont : Continuous slabProgress := by unfold slabProgress; fun_prop
    have hp1 := abs_lt.1 (hp 1)
    have hs0 : slabProgress 0 = -(3 / 2) := by rw [hstart 0 (by norm_num)]; ring
    have hs1 : slabProgress 1 = 3 / 2 := by
      rw [show (1 : ℝ) = 1 - 0 by ring, hsym, hs0, neg_neg]
    obtain ⟨t, ht, htv⟩ : 3 / 4 + p 1 / 4 ∈ slabProgress '' Icc 0 1 :=
      intermediate_value_Icc zero_le_one hcont.continuousOn
        ⟨by rw [hs0]; linarith, by rw [hs1]; linarith⟩
    refine .inl (mem_iUnion.2 ⟨⟨(e, false), i⟩, t, ht, ?_⟩)
    have hpe : p = !₂[ν * sidePos (b e) i, 4 * (-(endSign false * slabProgress t) - 3 / 4), 0] := by
      ext j
      fin_cases j
      · simpa using h0
      · simp [endSign, htv]
        ring
      · simpa using h2
    refine (hstrand ν hν ⟨(e, false), i⟩ rfl hm t p hp ?_).1
    rw [(Γ.strandPoint_eq_bandCoord hc.pos hν ⟨(e, false), i⟩ hm t).1, hpe]
    rfl
  ext z
  constructor
  · rintro ⟨hz, hzb⟩
    obtain ⟨ν, hz⟩ : ∃ ν : ℝ, (ν = -1 ∧ z ∈ Γ.diagramSupport c (-1) 1 D) ∨
        (ν = 1 ∧ z ∈ Γ.diagramSupport c 1 1 D') :=
      hz.elim (fun h => ⟨-1, .inl ⟨rfl, h⟩⟩) fun h => ⟨1, .inr ⟨rfl, h⟩⟩
    rcases hz with ⟨-, hz⟩ | ⟨-, hz⟩
    · obtain ⟨p, hp, rfl, ⟨i, hi⟩, h2⟩ := hside (-1) (.inr rfl) (Nat.le_add_right _ _) D z hz hzb
      refine mem_image_of_mem _ ⟨⟨?_, h2, rfl⟩, hp⟩
      exact Finset.mem_image.2 ⟨Fin.castAdd _ i, Finset.mem_univ _, by simp [rowPos, hi]⟩
    · obtain ⟨p, hp, rfl, ⟨i, hi⟩, h2⟩ := hside 1 (.inl rfl) (Nat.le_add_left _ _) D' z hz hzb
      refine mem_image_of_mem _ ⟨⟨?_, h2, rfl⟩, hp⟩
      exact Finset.mem_image.2 ⟨Fin.natAdd _ i.rev, Finset.mem_univ _, by simp [rowPos, hi]⟩
  · rintro ⟨⟨p, v⟩, ⟨⟨hX, h2, hv⟩, hp⟩, rfl⟩
    obtain rfl : v = vertical := hv
    refine ⟨?_, p, hp, rfl⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hX
    induction i using Fin.addCases with
    | left i => exact .inl (hback (-1) (.inr rfl) (Nat.le_add_right _ _) D i p hp
        (by simpa [rowPos, eq_comm] using hi) h2)
    | right i => exact .inr (hback 1 (.inl rfl) (Nat.le_add_left _ _) D' i.rev p hp
        (by simpa [rowPos, eq_comm] using hi) h2)

/-- The level in the box of one of `m` meridians. -/
def bandLevel {m : ℕ} (j : Fin m) : ℝ :=
  4 * (meridianLevel j - 3 / 4)

/-- The circles round the row go to the meridians of the slab. -/
theorem meridianPiece_image (c : ℝ) (n : ℕ) (m : Γ.Edge → ℕ) (x : Σ e, Fin (m e)) :
    Γ.meridianPiece c m x '' Icc 0 1 =
      framed I (Γ.rowChart c n x.1) '' meridianAt (bandLevel x.2) := by
  have hlev : |bandLevel x.2| < 1 := by
    have h₁ : ((x.2 : ℝ) + 1) / ((m x.1 : ℝ) + 1) < 1 := (share_mem x.2).2
    have h₂ : (0 : ℝ) < ((x.2 : ℝ) + 1) / ((m x.1 : ℝ) + 1) := by positivity
    rw [bandLevel, meridianLevel, abs_lt]
    constructor <;> linarith
  have key : ∀ θ, framed I (Γ.rowChart c n x.1)
      (!₂[3 / 4 * Real.cos θ, bandLevel x.2, -(3 / 4 * Real.sin θ)], circlePt 1 θ) =
      tangentMap (𝓡 3) I (Γ.tube x.1)
        ⟨!₂[meridianLevel x.2, -(3 / 4 * (8 * c / Γ.width) * Real.sin θ),
            c / (2 * Γ.width) + 3 / 4 * (8 * c / Γ.width) * Real.cos θ],
          !₂[0, -(8 * c / Γ.width * Real.sin θ), 8 * c / Γ.width * Real.cos θ]⟩ := by
    intro θ
    set p : Space := !₂[3 / 4 * Real.cos θ, bandLevel x.2, -(3 / 4 * Real.sin θ)]
    have hp : p ∈ modelBox := fun i => by
      have := Real.abs_cos_le_one θ
      have := Real.abs_sin_le_one θ
      fin_cases i <;> simp [p, abs_mul] <;> linarith
    have hfar : 1 / 10 < |p 0| ∨ 7 / 10 < |p 2| := by
      by_contra! hcon
      simp [p, abs_mul] at hcon
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_abs (Real.sin θ), sq_abs (Real.cos θ),
        abs_nonneg (Real.sin θ), abs_nonneg (Real.cos θ)]
    obtain ⟨h₁, h₂⟩ := bandCoord_far Γ.width c n hfar (circlePt 1 θ)
    rw [Γ.framed_rowChart hp, framed, h₁, h₂]
    refine congrArg (tangentMap (𝓡 3) I (Γ.tube x.1)) (TotalSpace.ext ?_ (heq_of_eq ?_))
    · ext i
      fin_cases i <;> simp [p, bandLevel] <;> ring
    · show (!₂[circlePt 1 θ 1 / 4, _, _] : Space) = _
      ext i
      fin_cases i <;> simp [circlePt]
  ext z
  constructor
  · rintro ⟨t, -, rfl⟩
    exact ⟨_, ⟨2 * Real.pi * t, rfl⟩, key _⟩
  · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
    refine ⟨Int.fract (θ / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have hθ : 2 * Real.pi * Int.fract (θ / (2 * Real.pi)) =
        θ - ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi) := by
      have := Real.pi_ne_zero
      rw [Int.fract]; field_simp
    rw [meridianPiece, hθ, ← key]
    simp only [circlePt, Real.sin_sub_int_mul_two_pi, Real.cos_sub_int_mul_two_pi]

end GraphModel

end Canon.Skein
