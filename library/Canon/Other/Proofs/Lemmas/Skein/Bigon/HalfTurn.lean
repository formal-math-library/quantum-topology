import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Map
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Circle
import Canon.Other.Proofs.Lemmas.Skein.Bigon.EntryHom
import Canon.Other.Proofs.Lemmas.Skein.Bigon.RightTurn
import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap

/-!
# The half turn of the bigon and the relations among the four arcs

The half turn exchanges the two edges of the bigon and carries the arc with states `ν`, `μ` to
the arc with states `μ`, `ν`. So the commutation of two entries of a column gives that of two
entries of a row, and the four arcs satisfy all seven relations of `O_{q²}(SL(2))`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Bigon

open SmoothDisc

/-- The half turn of the plane. -/
def planeHalfTurn : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  -ContinuousLinearMap.id ℝ _

/-- The half turn of the disc. -/
def discHalfTurn : SmoothDisc ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ SmoothDisc :=
  linearDiffeomorph planeHalfTurn planeHalfTurn norm_neg norm_neg neg_neg neg_neg

lemma val_discHalfTurn (z : SmoothDisc) : (discHalfTurn z).val = -z.val := rfl

lemma discHalfTurn_mem_marked_iff (z : SmoothDisc) :
    discHalfTurn z ∈ bigon.marked ↔ z ∈ bigon.marked := by
  classical
  have key : ∀ w : SmoothDisc, w ∈ bigon.marked ↔
      w.val = Canon.planePoint 0 1 ∨ w.val = Canon.planePoint 0 (-1) := fun w => by
    refine ⟨fun h => ?_, clamp_mem_marked⟩
    change w ∈ ({clamp (Canon.planePoint 0 1), clamp (Canon.planePoint 0 (-1))} :
      Finset SmoothDisc) at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    exacts [.inl (val_clamp_planePoint (by norm_num)), .inr (val_clamp_planePoint (by norm_num))]
  have e : -Canon.planePoint 0 1 = Canon.planePoint 0 (-1) :=
    plane_ext (by simp) (by simp)
  rw [key, key, val_discHalfTurn, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, e, ← e, neg_neg, or_comm]

/-- The half turn of the bigon. -/
def halfTurnDiffeo : bigon.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ bigon.punctured where
  toFun := MarkedSurface.puncturedMap (S := bigon) (T := bigon) (f := discHalfTurn)
    discHalfTurn_mem_marked_iff
  invFun := MarkedSurface.puncturedMap (S := bigon) (T := bigon) (f := discHalfTurn)
    discHalfTurn_mem_marked_iff
  left_inv _ := Subtype.ext (val_injective (neg_neg _))
  right_inv _ := Subtype.ext (val_injective (neg_neg _))
  contMDiff_toFun := MarkedSurface.contMDiff_puncturedMap (S := bigon) (T := bigon)
    (f := discHalfTurn) discHalfTurn_mem_marked_iff fun _ _ => discHalfTurn.contMDiff.contMDiffAt
  contMDiff_invFun := MarkedSurface.contMDiff_puncturedMap (S := bigon) (T := bigon)
    (f := discHalfTurn) discHalfTurn_mem_marked_iff fun _ _ => discHalfTurn.contMDiff.contMDiffAt

lemma det_planeHalfTurn_pos :
    0 < LinearMap.det (planeHalfTurn : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
        by
  rw [show (planeHalfTurn : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (-1 : ℝ) • LinearMap.id from LinearMap.ext fun v => (neg_one_smul ℝ v).symm,
    LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

lemma isOrientationPreserving_discHalfTurn :
    IsOrientationPreserving SmoothDisc.orientation SmoothDisc.orientation discHalfTurn :=
  isOrientationPreserving_linearDiffeomorph.2 det_planeHalfTurn_pos

lemma isOrientationPreserving_halfTurnDiffeo :
    IsOrientationPreserving bigon.puncturedOrientation bigon.puncturedOrientation
      halfTurnDiffeo :=
  MarkedSurface.isOrientationPreserving_puncturedMap (S := bigon) (T := bigon)
    (f := discHalfTurn) discHalfTurn_mem_marked_iff
    (fun _ _ => discHalfTurn.contMDiff.contMDiffAt) fun z _ =>
      isOrientationPreserving_discHalfTurn z

lemma halfTurnDiffeo_stripPoint {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    halfTurnDiffeo (stripPoint x y) = stripPoint (1 - x) (-y) := by
  refine Subtype.ext (val_injective ?_)
  show -SmoothDisc.val (stripPoint x y).1 = SmoothDisc.val (stripPoint (1 - x) (-y)).1
  rw [val_stripPoint hx, val_stripPoint ⟨sub_nonneg.2 hx.2, by linarith [hx.1]⟩,
    stripPlane_halfTurn]

/-- The curve after a half turn, run backwards. -/
def StripCurve.turnBack (c : StripCurve) : StripCurve :=
  ⟨fun t => 1 - c.x (1 - t), fun t => -c.y (1 - t), fun t => c.z (1 - t)⟩

/-- The half turn carries a tangle of one arc to the turned arc with the two signs exchanged. -/
lemma isIsotopic_map_halfTurn {c d : StripCurve}
    (h : IsStripTangle (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => c)
    (h' : IsStripTangle (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => d)
    (hd : d.coord = c.turnBack.coord) {r : ℝ} (hr : 0 < r) (ν μ : ℤˣ) :
    ((h.stated hr (fun _ => ν) fun _ => μ).map halfTurnDiffeo).IsIsotopic
      (h'.stated hr (fun _ => μ) fun _ => ν) := by
  set α := (h.stated hr (fun _ => ν) fun _ => μ).map halfTurnDiffeo
  refine .rel _ _ ⟨Equiv.refl _, fun _ => true, ⟨Equiv.refl _, fun _ => false,
    fun i p => α.loop i p.2, fun i p => α.arc i p.2,
    fun i => (α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff,
    fun i => (α.isTangleBand.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2,
    fun _ => α.isTangleBand, fun _ _ => rfl, fun _ _ _ => rfl, fun i => i.elim0,
    fun i t ht => ?_⟩, fun i b => ?_⟩
  · rw [if_pos rfl]
    show framedMap halfTurnDiffeo (c.band r t) = d.band r (1 - t)
    rw [band_eq_of_coord_eq (congrFun hd (1 - t))]
    have hx : c.x t ∈ Icc (0 : ℝ) 1 := (h.arcs 0).x_mem ht
    refine framedPoint_ext ?_ ?_
    · rw [proj_framedMap]
      simp only [StripCurve.band, StripCurve.turnBack, sub_sub_cancel, stripFrame,
        halfTurnDiffeo_stripPoint hx]
    · rw [vector_framedMap]
      exact Prod.ext (map_zero _) rfl
  · cases b <;> rfl

open BigonSkeinAlgebra (mk_eq_of_isIsotopic)
open StatedSkeinAlgebra

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- The half turn as an endomorphism of the bigon algebra. -/
def halfTurnHom (u : Rˣ) : BigonSkeinAlgebra u →ₐ[R] BigonSkeinAlgebra u :=
  mapHom isOrientationPreserving_halfTurnDiffeo u

/-- The half turn exchanges the two states of an arc. -/
lemma halfTurnHom_arc (ν μ : ℤˣ) :
    halfTurnHom u (BigonSkeinAlgebra.arc u ν μ) = BigonSkeinAlgebra.arc u μ ν := by
  have hd := isChordData_horizontal 1 (Equiv.refl (Fin 1))
  have hs : ∀ (i : Fin 1), stripPos (arcPos 1 i) = 0 := fun i => by
    fin_cases i; norm_num [arcPos, stripPos]
  have hd' : IsChordData (fun _ : Fin 1 => (0 : ℝ)) (fun i => endHeight 1 i true)
      fun i => endHeight 1 i false :=
    ⟨fun _ => endHeight_mem _ _ _, fun _ => endHeight_mem _ _ _,
      Function.injective_of_subsingleton _, Function.injective_of_subsingleton _,
      fun i j h => absurd (Subsingleton.elim i j) h⟩
  have h₁ := isStripTangle_single (isArc_chordCurve isProfile_id (y := stripPos (arcPos 1 0))
    (hd.left_mem 0) (hd.right_mem 0))
  have h₂ := isStripTangle_single (isArc_chordCurve isProfile_id (y := 0) (hd'.left_mem 0)
    (hd'.right_mem 0))
  have start : ∀ ν μ : ℤˣ, (parallelTangle (fun _ : Fin 1 => ν) fun _ => μ).IsIsotopic
      (h₁.stated one_pos (fun _ => ν) fun _ => μ) := fun ν μ =>
    .trans _ _ _ (horizontalArcs_isIsotopic _ _ _)
      (StatedTangle.isIsotopic_of_arcs rfl rfl (Equiv.refl _)
        (fun i t _ => by fin_cases i; rfl) fun _ b => by cases b <;> rfl)
  show halfTurnHom u (mk _ u (parallelTangle _ _)) = mk _ u (parallelTangle _ _)
  rw [halfTurnHom, mapHom_mk, mk_eq_of_isIsotopic ((start ν μ).map halfTurnDiffeo),
    mk_eq_of_isIsotopic (isIsotopic_map_halfTurn h₁ h₂ ?_ one_pos ν μ),
    mk_eq_of_isIsotopic (start μ ν)]
  · refine mk_eq_of_isIsotopic (h₂.isIsotopic h₁ one_pos one_pos _ _ fun p hp => ?_)
    rw [show (fun i : Fin 0 => StripCurve.mix p i.elim0 i.elim0) = fun i : Fin 0 => i.elim0 from
      funext fun i => i.elim0]
    simp only [mix_chordCurve, hs, mul_zero, add_zero]
    exact isStripTangle_single (isArc_chordCurve isProfile_id
      (convex_mem hp (hd'.left_mem 0) (hd.left_mem 0))
      (convex_mem hp (hd'.right_mem 0) (hd.right_mem 0)))
  · funext t
    simp only [StripCurve.coord, StripCurve.turnBack, chordCurve, id_eq, hs, neg_zero,
      sub_sub_cancel, Equiv.refl_apply, Prod.mk.injEq, true_and]
    ring

/-! ### The cap with the negative end higher -/

/-- The curve with its height changed by `z ↦ a * z + b`. -/
def StripCurve.rescale (c : StripCurve) (a b : ℝ) : StripCurve :=
  ⟨c.x, c.y, fun t => a * c.z t + b⟩

lemma StripCurve.IsArc.rescale {c : StripCurve} (h : c.IsArc) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) : (c.rescale a b).IsArc where
  smooth := ⟨h.smooth.1, h.smooth.2.1, (contDiff_const.mul h.smooth.2.2).add contDiff_const⟩
  ends := h.ends
  interior := h.interior
  height t ht := by
    obtain ⟨h0, h1⟩ := h.height t ht
    show a * c.z t + b ∈ Ioo (0 : ℝ) 1
    constructor <;> nlinarith [mul_pos ha h0, mul_lt_mul_of_pos_left h1 ha]
  transverse := h.transverse
  regular := h.regular
  injective s hs t ht e := by
    refine h.injective s hs t ht ?_
    simpa [StripCurve.coord, StripCurve.rescale, ha.ne'] using e
  ends_ne e e' := h.ends_ne e (by simpa [StripCurve.rescale, ha.ne'] using e')

lemma isStripTangle_two {c d : StripCurve} (hc : c.IsArc) (hd : d.IsArc)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c.x s ≠ d.x t) :
    IsStripTangle (fun i : Fin 0 => i.elim0) ![c, d] where
  loops i := i.elim0
  arcs i := by fin_cases i; exacts [hc, hd]
  loops_ne i := i.elim0
  loop_arc_ne i := i.elim0
  arcs_disjoint i j hij := by
    have hcd : StripCurve.AreDisjoint c d :=
      ⟨fun s hs t ht e => hsep s hs t ht (congrArg Prod.fst e),
        fun b b' e => absurd e (hsep _ (endTime_mem b) _ (endTime_mem b'))⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hcd | exact hcd.symm

/-- Two arcs that use different parts of the strip are the product of the two. -/
lemma isIsotopic_stack_single {c d : StripCurve} (hc : c.IsArc) (hd : d.IsArc)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c.x s ≠ d.x t) {r : ℝ} (hr : 0 < r)
    (ν μ : Fin 2 → ℤˣ) :
    (((isStripTangle_single hc).stated hr (fun _ => ν 0) fun _ => μ 0).stack
        ((isStripTangle_single hd).stated hr (fun _ => ν 1) fun _ => μ 1)).IsIsotopic
      ((isStripTangle_two hc hd hsep).stated hr ν μ) := by
  have hlow := isStripTangle_two (hc.rescale one_half_pos one_half_pos.le (by norm_num))
    (hd.rescale one_half_pos le_rfl (by norm_num)) hsep
  refine .trans _ (hlow.stated (mul_pos one_half_pos hr) ν μ) _
    (StatedTangle.isIsotopic_of_arcs rfl rfl (Equiv.refl (Fin 2)) (fun i t _ => ?_) fun i b => ?_)
    (hlow.isIsotopic (isStripTangle_two hc hd hsep) (mul_pos one_half_pos hr) hr ν μ
      fun p hp => ?_)
  · fin_cases i <;> rfl
  · fin_cases i <;> cases b <;> rfl
  · have e : ∀ (c : StripCurve) (a b : ℝ), StripCurve.mix p (c.rescale a b) c =
        c.rescale ((1 - p) * a + p) ((1 - p) * b) := fun c a b => by
      simp only [StripCurve.mix, StripCurve.rescale, StripCurve.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> funext t <;> ring
    have hpos : 0 < (1 - p) * (1 / 2) + p := by linarith [hp.1, hp.2]
    convert isStripTangle_two (hc.rescale hpos (b := (1 - p) * (1 / 2))
      (mul_nonneg (sub_nonneg.2 hp.2.le) one_half_pos.le) (by linarith))
      (hd.rescale hpos (b := (1 - p) * 0) (by simp) (by linarith [hp.2])) hsep using 1
    funext i; fin_cases i <;> exact e _ _ _

/-- The round cap at the left edge, by itself. -/
def loneCap : StripCurve := uCurve roundCapX roundCapY fun s => 1 / 2 - roundCapY s / 4

lemma isArc_loneCap : loneCap.IsArc :=
  isCap_round.shape.isArc ⟨by norm_num, by norm_num⟩ (.inl rfl)
    isCap_round.falls.ne'

lemma mk_loneCap :
    mk bigon.puncturedOrientation u
        ((isStripTangle_single isArc_loneCap).stated quarter_pos (fun _ => -1) fun _ => 1) =
      -(↑u⁻¹ : R) ^ 5 • (1 : StatedSkeinAlgebra bigon.puncturedOrientation u) := by
  have hl : endHeight 2 0 true ∈ Ioo (0 : ℝ) 1 := endHeight_mem _ _ _
  have ht : endHeight 2 1 true ∈ Ioo (0 : ℝ) 1 := endHeight_mem _ _ _
  have hlt : endHeight 2 0 true < endHeight 2 1 true := endHeight_strictMono 2 true Fin.zero_lt_one
  set K := Bystanders.none
  set hT := (isTurn_smoothing hl ht).isPairPart hlt.ne
  have hr : mk bigon.puncturedOrientation u (K.stated hT (fun _ => -1) fun _ => 1) =
      (↑u⁻¹ : R) • (1 : StatedSkeinAlgebra bigon.puncturedOrientation u) :=
    (mk_turnback K hl ht hlt (-1) 1).trans (mk_capExtension (isCapExtension_roundTurn (-1) 1))
  -- the pair of the cap and the turnback is the product of the two
  set hP := isPairPart_roundCap hl ht hlt.ne
  have hpair : mk bigon.puncturedOrientation u
      ((isStripTangle_single isArc_loneCap).stated quarter_pos (fun _ => -1) fun _ => 1) *
        mk bigon.puncturedOrientation u (K.stated hT (fun _ => -1) fun _ => 1) =
      mk bigon.puncturedOrientation u (K.stated hP ![-1, -1] ![1, 1]) := by
    have hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        loneCap.x s ≠ (turnedArc (endHeight 2 0 true) (endHeight 2 1 true) 0).x t :=
      fun s hs t _ => ((isCap_round.near _ (two_mul_sub_one_mem hs)).1.trans_le (turned_ge _)).ne
    rw [StatedSkeinAlgebra.mk_mul_mk]
    refine mk_eq_of_isIsotopic (.trans _ _ _ (StatedTangle.isIsotopic_stack
      (.refl _) (StatedTangle.isIsotopic_of_arcs rfl rfl (Equiv.refl (Fin 1))
        (β := (isStripTangle_single (hT.isStripTangle.arcs 0)).stated quarter_pos (fun _ => -1)
          fun _ => 1) (fun i t _ => ?_) fun i b => ?_)) (.trans _ _ _
      (isIsotopic_stack_single isArc_loneCap (hT.isStripTangle.arcs 0) hsep quarter_pos
        ![-1, -1] ![1, 1])
      (StatedTangle.isIsotopic_of_arcs rfl rfl (Equiv.refl (Fin 2)) (fun i t _ => ?_)
        fun i b => ?_)))
    · fin_cases i; rfl
    · fin_cases i; cases b <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> cases b <;> rfl
  rw [hr, mul_smul_comm, mul_one, ← mk_strandCap K hl ht hlt.ne (-1) 1 (-1) 1,
    mk_boundaryTriple (K.isBoundaryTriple_cap hl ht hlt.ne (-1) 1), mk_strandCap K hl ht hlt.ne,
    mk_capExtension (K.isCapExtension hl ht hlt.ne (-1) 1 1 (-1)), mk_strandOval K hl ht hlt.ne,
    hr] at hpair
  have key := congrArg ((u : R) • ·) hpair
  simp only [smul_smul, Units.mul_inv, one_smul] at key
  rw [key]
  have hu : (u : R) * (↑u⁻¹ : R) = 1 := by simp
  have e1 : ((u ^ 2 : Rˣ) : R) = (u : R) ^ 2 := Units.val_pow_eq_pow_val u 2
  have e2 : (↑(u ^ 2)⁻¹ : R) = (↑u⁻¹ : R) ^ 2 := by rw [← inv_pow, Units.val_pow_eq_pow_val]
  rw [e1, e2]
  set x := (u : R)
  set y := (↑u⁻¹ : R)
  match_scalars
  linear_combination (-y ^ 5) * hu

/-- A turnback at the right edge with the negative end higher is `-u⁻⁵`. -/
lemma mk_roundTurn_reversed :
    mk bigon.puncturedOrientation u
        ((isStripTangle_single isArc_roundTurn).stated quarter_pos (fun _ => 1) fun _ => -1) =
      -(↑u⁻¹ : R) ^ 5 • (1 : StatedSkeinAlgebra bigon.puncturedOrientation u) := by
  have hd : roundTurn.coord = loneCap.turnBack.coord := by
    funext t
    simp only [roundTurn, loneCap, StripCurve.turnBack, StripCurve.coord, uCurve, roundCapX,
      roundCapY]
    rw [show Real.pi / 2 * (2 * (1 - t) - 1) = -(Real.pi / 2 * (2 * t - 1)) by ring,
      Real.cos_neg, Real.sin_neg]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring
  have h := congrArg (halfTurnHom u) (mk_loneCap (u := u))
  rw [map_smul, map_one, halfTurnHom, mapHom_mk, mk_eq_of_isIsotopic
    (isIsotopic_map_halfTurn _ (isStripTangle_single isArc_roundTurn) hd quarter_pos _ _)] at h
  exact h

end Bigon

namespace BigonSkeinAlgebra

open CoordinateSL2 (gen eq_of_rel Rel)
open StatedSkeinAlgebra

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- The relations of `O_{q²}(SL(2))` hold for the four arcs. -/
lemma arc_rel ⦃x y : BigonSkeinAlgebra u⦄
    (h : Rel (u ^ 4) (arc u 1 1) (arc u 1 (-1)) (arc u (-1) 1) (arc u (-1) (-1)) x y) : x = y := by
  have hu : ((u ^ 4 : Rˣ) : R) = (u : R) ^ 4 := Units.val_pow_eq_pow_val u 4
  have col : ∀ μ, arc u (-1) μ * arc u 1 μ = (u : R) ^ 4 • (arc u 1 μ * arc u (-1) μ) := fun μ => by
    rw [← parallelArcs_two, ← parallelArcs_two]
    exact Bigon.mk_parallelTangle_comm μ
  have row : ∀ μ, arc u μ (-1) * arc u μ 1 = (u : R) ^ 4 • (arc u μ 1 * arc u μ (-1)) := fun μ => by
    simpa only [map_mul, map_smul, Bigon.halfTurnHom_arc] using
      congrArg (Bigon.halfTurnHom u) (col μ)
  have ad : arc u 1 1 * arc u (-1) (-1) =
      1 + ((u ^ 4)⁻¹ : Rˣ) • (arc u (-1) 1 * arc u 1 (-1)) := by
    have h : arc u (-1) 1 * arc u 1 (-1) = (u : R) ^ 4 • (arc u 1 1 * arc u (-1) (-1)) -
        (u : R) ^ 4 • (1 : BigonSkeinAlgebra u) := by
      rw [← parallelArcs_two, ← parallelArcs_two]
      exact Bigon.mk_parallelTangle_det
    rw [h, Units.smul_def, smul_sub, smul_smul, smul_smul, ← hu, Units.inv_mul, one_smul,
      one_smul, add_sub_cancel]
  have ad' : arc u 1 1 * arc u (-1) (-1) =
      1 + ((u ^ 4)⁻¹ : Rˣ) • (arc u 1 (-1) * arc u (-1) 1) := by
    simpa only [Units.smul_def, map_mul, map_smul, map_add, map_one, Bigon.halfTurnHom_arc] using
      congrArg (Bigon.halfTurnHom u) ad
  have cb : arc u (-1) 1 * arc u 1 (-1) = arc u 1 (-1) * arc u (-1) 1 := by
    have := add_left_cancel (ad.symm.trans ad')
    exact MulAction.injective (u ^ 4)⁻¹ this
  have da : arc u (-1) (-1) * arc u 1 1 =
      1 + (u : R) ^ 4 • (arc u 1 (-1) * arc u (-1) 1) := by
    have h := Bigon.mk_parallelTangle_left (u := u) 1 (-1)
    rw [Bigon.mk_roundTurn_reversed, smul_smul] at h
    have e : (u : R) ^ 5 * -(↑u⁻¹ : R) ^ 5 = -1 := by
      rw [mul_neg, ← mul_pow, Units.mul_inv, one_pow]
    rw [e, neg_smul, one_smul, sub_neg_eq_add, add_comm] at h
    rw [← parallelArcs_two, ← parallelArcs_two]
    exact h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · rw [hu, col]
  · rw [hu, col]
  · rw [hu, row]
  · rw [hu, row]
  · exact cb
  · rw [ad', Units.smul_def]
  · rw [hu, da]

/-- The homomorphism from `O_{q²}(SL(2))` sending the four entries to the four arcs. -/
def fromEntries (u : Rˣ) : CoordinateSL2 (u ^ 4) →ₐ[R] BigonSkeinAlgebra u :=
  CoordinateSL2.lift (arc u 1 1) (arc u 1 (-1)) (arc u (-1) 1) (arc u (-1) (-1)) arc_rel

lemma fromEntries_standardEntry (ν μ : ℤˣ) :
    fromEntries u (standardEntry (u ^ 4) ν μ) = arc u ν μ := by
  rcases Int.units_eq_one_or ν with rfl | rfl <;> rcases Int.units_eq_one_or μ with rfl | rfl <;>
    simp [standardEntry, fromEntries, CoordinateSL2.values]

end BigonSkeinAlgebra

end Canon.Skein
