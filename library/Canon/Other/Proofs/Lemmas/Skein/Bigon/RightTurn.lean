import Canon.Other.Proofs.Lemmas.Skein.Bigon.ArcExchange

/-!
# Turnbacks at the right edge and the commutation of two arcs

The half turn of the bigon carries the window at the left edge to a window at the right edge,
where a turnback is a cap extension. With the Kauffman relation this gives the commutation of
the two arcs that end in equal signs on the right, and the quantum determinant relation.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Bigon

open SmoothDisc StatedSkeinAlgebra
open BigonSkeinAlgebra (mk_eq_of_isIsotopic)

/-- The window at the right edge: the half turn of the window at the left edge. -/
def rightChart (m b : ℝ) (w : EuclideanHalfSpace 2) : bigon.punctured :=
  stripPoint (1 - (windowCoord 0 m 0 0 b w.1).1) (-(windowCoord 0 m 0 0 b w.1).2)

/-- The coordinates of the half turn. -/
def halfTurn : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (1 - q.1, -q.2.1, q.2.2)

lemma stripPlane_halfTurn (x y : ℝ) : stripPlane (1 - x) (-y) = -stripPlane x y := by
  refine plane_ext ?_ ?_ <;> simp [stripPlane, stripScale]; ring

lemma isPositiveHalfPlaneChart_rightChart {m b : ℝ} (hm : 48 ≤ m) (hb : 0 < b) :
    IsPositiveHalfPlaneChart bigon.puncturedOrientation (rightChart m b) := by
  have hm' : 0 < m := by linarith
  have hdet : 0 < b - 0 * 0 := by simpa
  have hI : ∀ w : EuclideanHalfSpace 2, 1 - (windowCoord 0 m 0 0 b w.1).1 ∈ Icc (0 : ℝ) 1 :=
    fun w => by
      have h := windowCoord_edge_mem (b := b) hm w.2
      constructor <;> linarith [h.1, h.2]
  have hv : ∀ w : EuclideanHalfSpace 2,
      SmoothDisc.val (rightChart m b w).1 = -windowPlane 0 m 0 0 b w.1 := fun w =>
    (val_stripPoint (hI w) _).trans (stripPlane_halfTurn _ _)
  have hP : ContDiff ℝ ∞ fun v => -windowPlane 0 m 0 0 b v := contDiff_windowPlane.neg
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (rightChart m b) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_halfPlane hP hv)
  refine ⟨?_, hsm, fun w => ?_⟩
  · have hr : Topology.IsEmbedding fun q : ℝ × ℝ => ((1 : ℝ) - q.1, -q.2) :=
      Function.LeftInverse.isEmbedding (f := fun q : ℝ × ℝ => ((1 : ℝ) - q.1, -q.2))
        (fun q => by simp) (by fun_prop) (by fun_prop)
    refine isOpenEmbedding_stripPoint_comp
      (g := fun w : EuclideanHalfSpace 2 =>
        (1 - (windowCoord 0 m 0 0 b w.1).1, -(windowCoord 0 m 0 0 b w.1).2))
      (hr.comp ((isEmbedding_windowCoord hm' hdet).comp Topology.IsEmbedding.subtypeVal)) hI
      ((((isOpen_range_windowRamp (c := 0) hm').preimage continuous_fst)).preimage hr.continuous)
      fun q hq => ⟨?_, ?_⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(w.1 0 + 0 * w.1 1), by simp [windowCoord]⟩
    · intro h
      obtain ⟨v, hv'⟩ := (mem_range_windowCoord (c := 0) hdet).2 h
      refine ⟨⟨v, ?_⟩, Prod.ext ?_ ?_⟩
      · by_contra hn
        push Not at hn
        have h1 := strictMono_wideRamp hn
        rw [wideRamp_zero] at h1
        have h2 : (windowCoord 0 m 0 0 b v).1 = 1 - q.1 := congrArg Prod.fst hv'
        simp only [windowCoord, zero_mul, add_zero, zero_add] at h2
        linarith [div_neg_of_neg_of_pos h1 hm', hq.2]
      · show 1 - (windowCoord 0 m 0 0 b v).1 = q.1
        rw [show (windowCoord 0 m 0 0 b v).1 = 1 - q.1 from congrArg Prod.fst hv']; ring
      · show -(windowCoord 0 m 0 0 b v).2 = q.2
        rw [show (windowCoord 0 m 0 0 b v).2 = -q.2 from congrArg Prod.snd hv']; ring
  · refine isPositiveFrame_bigon hsm w
      (D := fderiv ℝ (fun v => -windowPlane 0 m 0 0 b v) w.1) (fun u => ?_) ?_
    · exact differential_halfPlane (f := fun w => ((rightChart m b w).1 : SmoothDisc)) hP hv w u
    · have h := cross_fderiv_windowPlane_pos (c := 0) hm' hdet w.1
      rw [fderiv_fun_neg]
      simpa [cross] using h

lemma column_rightChart {m b : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ halfBox) :
    column (rightChart m b ∘ halfPlanePoint) (1 / 2) (1 / 4) p =
      pointAt (halfTurn (windowPoint 0 m 0 0 b p)) := by
  simp only [column, Function.comp_apply, rightChart, halfPlanePoint_val h.1]
  rfl

/-- A turnback at the right edge over the half turn of the round cap. -/
def roundTurn : StripCurve :=
  uCurve (fun s => 1 - roundCapX s) roundCapY fun s => 1 / 2 + roundCapY s / 4

lemma isUShape_roundTurn :
    IsUShape (1 / 192) 1 1 (fun s => 1 - roundCapX s) roundCapY fun s =>
      1 / 2 + roundCapY s / 4 := by
  have h := isCap_round.shape
  have hY : ∀ s, roundCapY s ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := fun s => by
    have := Real.neg_one_le_sin (Real.pi / 2 * s)
    have := Real.sin_le_one (Real.pi / 2 * s)
    constructor <;> simp only [roundCapY] <;> linarith
  refine ⟨⟨contDiff_const.sub h.smooth.1, h.smooth.2.1,
    contDiff_const.add (h.smooth.2.1.div_const 4)⟩, ⟨by simp [h.ends.1], by simp [h.ends.2]⟩,
    fun s hs => ?_, fun s _ => ?_, h.deriv_nonneg, fun s hs =>
        h.deriv_pos s (hs.trans (by norm_num)),
    fun s hs hs' => ?_⟩
  · obtain ⟨h1, h2⟩ := h.interior s hs
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := hY s
    constructor <;> linarith
  · have hd : ∀ t, deriv (fun t => 1 - roundCapX t) t = -deriv roundCapX t := fun t =>
      ((h.smooth.1.differentiable (by simp) t).hasDerivAt.const_sub 1).deriv
    have hd' : deriv roundCapX s = -(Real.pi / 1024 * Real.sin (Real.pi / 2 * s)) :=
      ((((Real.hasDerivAt_cos _).comp s ((hasDerivAt_id' s).const_mul (Real.pi / 2))).div_const
        512).congr_deriv (by ring)).deriv
    rw [hd, hd', neg_neg, one_mul]
    have hp := Real.pi_pos
    rcases lt_or_gt_of_ne (show s ≠ 0 by rintro rfl; norm_num at hs') with h0 | h0
    · have h3 := Real.sin_neg_of_neg_of_neg_pi_lt (x := Real.pi / 2 * s) (by nlinarith)
        (by nlinarith [hs.1])
      nlinarith [mul_pos (mul_pos hp (neg_pos.2 h0)) (neg_pos.2 h3)]
    · have h3 := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 2 * s) (by positivity)
        (by nlinarith [hs.2])
      nlinarith [mul_pos (mul_pos hp h0) h3]

/-- One arc forms a strip tangle. -/
lemma isStripTangle_single {c : StripCurve} (h : c.IsArc) :
    IsStripTangle (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => c where
  loops i := i.elim0
  arcs _ := h
  loops_ne i := i.elim0
  loop_arc_ne i := i.elim0
  arcs_disjoint i j hij := absurd (Subsingleton.elim i j) hij

lemma isArc_roundTurn : roundTurn.IsArc :=
  isUShape_roundTurn.isArc ⟨by norm_num, by norm_num⟩ (.inr rfl)
    (by norm_num [roundCapY, Real.sin_neg])

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- The turnback at the right edge is a cap next to nothing: the start is the lower end. -/
lemma isCapExtension_roundTurn (ν μ : ℤˣ) :
    IsCapExtension bigon.puncturedOrientation μ ν (StatedTangle.empty bigon.punctured)
      ((isStripTangle_single isArc_roundTurn).stated quarter_pos (fun _ => ν) fun _ => μ) := by
  have hβ : (StatedTangle.empty bigon.punctured).support = ∅ ∧
      (StatedTangle.empty bigon.punctured).statedEnds = ∅ :=
    ⟨by simp [Tangle.support, StatedTangle.empty, Tangle.empty],
      Set.range_eq_empty_iff.2 ⟨fun p => p.1.elim0⟩⟩
  have hflip : ∀ t, roundTurn.coord t =
      halfTurn ((uCurve roundCapX roundCapY fun s => 1 / 2 - roundCapY s / 4).coord (1 - t)) :=
    fun t => by
      simp only [roundTurn, halfTurn, StripCurve.coord, uCurve, roundCapX, roundCapY]
      rw [show Real.pi / 2 * (2 * (1 - t) - 1) = -(Real.pi / 2 * (2 * t - 1)) by ring,
        Real.cos_neg, Real.sin_neg]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring
  have hcap : ∀ q, (∃ t ∈ Icc (0 : ℝ) 1,
      (uCurve roundCapX roundCapY fun s => 1 / 2 - roundCapY s / 4).coord t = q) ↔
      q ∈ edgePoint (1 / 2) '' (capModel ∩ halfBox) := fun q => by
    have h := Set.ext_iff.1 (coordSet_roundCap (bl := 7 / 16) (bt := 9 / 16)) q
    rw [mem_coordSet_arcs, mem_union, Fin.exists_fin_two] at h
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine (h.1 (.inl ⟨t, ht, rfl⟩)).resolve_left fun hq => ?_
      have h1 := lt_of_mem_turnedArc hq
      have h2 := (isCap_round.near _ (two_mul_sub_one_mem ht)).1
      simp only [StripCurve.coord, uCurve] at h1
      linarith
    · intro hq
      refine (h.2 (.inr hq)).resolve_right ?_
      rintro ⟨t, ht, rfl⟩
      obtain ⟨p, ⟨-, hp⟩, e⟩ := hq
      have h1 : 1 / 4 ≤ (edgePoint (1 / 2) p).1 := by rw [e]; exact turned_ge _
      rw [edgePoint_eq hp] at h1
      linarith [(abs_lt.1 (hp.2 0)).2]
  have hset : coordSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => roundTurn) =
      (∅ : Set _) ∪ (fun p => halfTurn (edgePoint (1 / 2) p)) '' (capModel ∩ halfBox) := by
    refine Set.ext fun q => ?_
    rw [empty_union, mem_coordSet_arcs, Fin.exists_fin_one, ← image_image, mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, (hcap _).1 ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩, (hflip t).symm⟩
    · rintro ⟨q', hq', rfl⟩
      obtain ⟨t, ht, rfl⟩ := (hcap q').2 hq'
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [hflip, sub_sub_cancel]⟩
  refine ⟨rightChart 256 (1 / 2), 1 / 2, 1 / 4,
      isPositiveHalfPlaneChart_rightChart (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · rw [hβ.1]
    exact ⟨quarter_pos, by norm_num, by norm_num, by simp⟩
  · rw [hβ.1]
    exact fun k hk => hk.elim
  · rw [hβ.1, hβ.2]
    have hA := agreesInColumn_of_coordSet (π := rightChart 256 (1 / 2) ∘ halfPlanePoint)
      (box := halfBox) (G := fun p => halfTurn (edgePoint (1 / 2) p))
      (ν := fun _ => ν) (μ := fun _ => μ) (S := capModel) (O := ∅) (E := ∅)
      (e := {(capHighEnd, μ), (capLowEnd, ν)}) (isStripTangle_single isArc_roundTurn)
      (fun p hp => column_rightChart hp) ?_ hset ?_
    · simpa using hA
    · rintro q (rfl | rfl) <;> refine ⟨le_rfl, fun i => ?_⟩ <;>
        fin_cases i <;> norm_num [capHighEnd, capLowEnd]
    · rw [endSet_one, image_pair, edgePoint_capEnds.1, edgePoint_capEnds.2, empty_union,
        Set.pair_comm]
      norm_num [roundTurn, halfTurn, StripCurve.coord, uCurve, roundCapX, roundCapY, Real.sin_neg]

section Turn

variable {bl bt : ℝ}

/-- Next to no other arc, every turnback to the right edge is the round one. -/
lemma mk_turnback (K : Bystanders 0 bl bt) (hl : bl ∈ Ioo (0 : ℝ) 1)
    (ht : bt ∈ Ioo (0 : ℝ) 1) (hlt : bl < bt) (ν μ : ℤˣ) :
    mk bigon.puncturedOrientation u
        (K.stated ((isTurn_smoothing hl ht).isPairPart hlt.ne) (fun _ => ν) fun _ => μ) =
      mk bigon.puncturedOrientation u
        ((isStripTangle_single isArc_roundTurn).stated quarter_pos (fun _ => ν) fun _ => μ) := by
  have hT := (isTurn_smoothing (bl := bl) (bt := bt) hl ht)
  have h1 : IsStripTangle (fun i : Fin 0 => i.elim0) (turnedArc bl bt) :=
    (hT.isPairPart hlt.ne).isStripTangle
  refine mk_eq_of_isIsotopic (.trans _ _ _
    ((K.isStripTangle_arcs (hT.isPairPart hlt.ne)).isIsotopic_of_eqOn h1 quarter_pos
      (Equiv.refl _) (Equiv.refl (Fin 1)) (fun i => i.elim0)
      (fun i t _ => (congrArg (fun c : StripCurve => c.coord t)
        (Fin.append_left (turnedArc bl bt) K.curve i)).symm) _ _ (fun _ => ν) (fun _ => μ)
      (fun i => (Fin.append_left (fun _ => ν) K.ν i).symm)
      fun i => (Fin.append_left (fun _ => μ) K.μ i).symm)
    (h1.isIsotopic (isStripTangle_single isArc_roundTurn) quarter_pos quarter_pos _ _
      fun p hp => ?_))
  · have hs := hT.shape.mix isUShape_roundTurn hp
    have ha := hs.isArc ⟨by norm_num, by norm_num⟩ (.inr rfl) (ne_of_lt (convex_lt hp
      (by rw [hT.finish.1, hT.finish.2]; exact hlt)
      (by norm_num [roundCapY, Real.sin_neg])))
    convert isStripTangle_single ha using 1
    funext i; rfl

end Turn

section Commute

/-- The empty family of bystanders. -/
def Bystanders.none : Bystanders 0 (endHeight 2 0 true) (endHeight 2 1 true) where
  y i := i.elim0
  a i := i.elim0
  b i := i.elim0
  ν i := i.elim0
  μ i := i.elim0
  data := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩
  y_ne i := i.elim0
  a_ne i := i.elim0
  b_ne i := i.elim0

/-- Two parallel arcs with left signs `+`, `-` from the bottom: exchanging these signs costs `u⁴`
and a turnback at the right edge, whose lower end has the sign of the lower arc. -/
theorem mk_parallelTangle_left (μ μ' : ℤˣ) :
    mk bigon.puncturedOrientation u (parallelTangle ![1, -1] ![μ, μ']) =
      (u : R) ^ 4 • mk bigon.puncturedOrientation u (parallelTangle ![-1, 1] ![μ, μ']) -
        (u : R) ^ 5 • mk bigon.puncturedOrientation u
          ((isStripTangle_single isArc_roundTurn).stated quarter_pos (fun _ => μ) fun _ => μ') := by
  have h01 : (0 : Fin 2) < 1 := Fin.zero_lt_one
  have hl : endHeight 2 0 true ∈ Ioo (0 : ℝ) 1 := endHeight_mem _ _ _
  have ht : endHeight 2 1 true ∈ Ioo (0 : ℝ) 1 := endHeight_mem _ _ _
  have hlt : endHeight 2 0 true < endHeight 2 1 true := endHeight_strictMono 2 true h01
  have hrise : ∀ η : Fin 2 → ℤˣ, mk bigon.puncturedOrientation u (parallelTangle η ![μ, μ']) =
      mk bigon.puncturedOrientation u
        (Bystanders.none.stated (isPairPart_risingChords hl ht hlt.ne) η ![μ, μ']) := fun η => by
    have harc : ∀ x, risingChords (endHeight 2 0 true) (endHeight 2 1 true) x =
        chordCurve lateRamp (pinnedPos 0 1 x) (pinnedHeight 2 0 x) (endHeight 2 x true) :=
      fun x => by
        fin_cases x <;> simp [risingChords, pinnedPos, pinnedHeight, graphCurve, chordCurve] <;>
          norm_num <;> rfl
    unfold parallelTangle
    rw [mk_eq_of_isIsotopic (horizontalArcs_isIsotopic_pinned h01 0 (Equiv.refl _) η ![μ, μ'])]
    refine (mk_eq_of_isIsotopic ?_).symm
    refine (Bystanders.none.isStripTangle_arcs
      (isPairPart_risingChords hl ht hlt.ne)).isIsotopic_of_eqOn
      (isStripTangle_chords isProfile_lateRamp (isChordData_pinned h01 0 (Equiv.refl (Fin 2))))
      quarter_pos
      (Equiv.refl (Fin 0)) (Equiv.refl (Fin 2)) (fun x => x.elim0)
      (fun x t _ => congrArg (fun c : StripCurve => c.coord t)
        ((harc x).symm.trans (Fin.append_left _ Bystanders.none.curve x).symm)) _ _ _ _
      (fun x => (Fin.append_left η Bystanders.none.ν x).symm)
      fun x => (Fin.append_left ![μ, μ'] Bystanders.none.μ x).symm
  rw [hrise, hrise, mk_exchange _ hl ht hlt.ne _ _ _ _ (by decide),
    mk_risingChords _ hl ht hlt.ne (-1) 1, mk_turned _ hl ht hlt.ne,
    mk_capExtension (Bystanders.none.isCapExtension hl ht hlt.ne μ μ' 1 (-1)),
    mk_turnback _ hl ht hlt μ μ', if_neg (by decide), zpow_one]
  have hu : (u : R) * (↑u⁻¹ : R) = 1 := by simp
  set x := (u : R)
  set y := (↑u⁻¹ : R)
  have e1 : ((u ^ 2 : Rˣ) : R) = x ^ 2 := Units.val_pow_eq_pow_val u 2
  have e2 : (↑(u ^ 2)⁻¹ : R) = y ^ 2 := by rw [← inv_pow, Units.val_pow_eq_pow_val]
  rw [e1, e2]
  match_scalars
  · linear_combination (-(x ^ 2) * (x * y + 1)) * hu
  · linear_combination (-(x ^ 5)) * hu

/-- Two parallel arcs with equal signs on the right: the signs on the left are exchanged at the
price of `u⁴`. -/
theorem mk_parallelTangle_comm (μ : ℤˣ) :
    mk bigon.puncturedOrientation u (parallelTangle ![1, -1] ![μ, μ]) =
      (u : R) ^ 4 • mk bigon.puncturedOrientation u (parallelTangle ![-1, 1] ![μ, μ]) := by
  rw [mk_parallelTangle_left, mk_capExtension_self (isCapExtension_roundTurn μ μ), smul_zero,
    sub_zero]

/-- The quantum determinant relation among the arcs: with all left signs read from the bottom,
`α_{(+,-),(-,+)} = u⁴ α_{(-,+),(-,+)} - u⁴`. -/
theorem mk_parallelTangle_det :
    mk bigon.puncturedOrientation u (parallelTangle ![1, -1] ![-1, 1]) =
      (u : R) ^ 4 • mk bigon.puncturedOrientation u (parallelTangle ![-1, 1] ![-1, 1]) -
        (u : R) ^ 4 • (1 : StatedSkeinAlgebra bigon.puncturedOrientation u) := by
  rw [mk_parallelTangle_left, mk_capExtension (isCapExtension_roundTurn (-1) 1), smul_smul,
    pow_succ _ 4, mul_assoc, Units.mul_inv, mul_one]
  rfl

end Commute

end Canon.Skein.Bigon

end
