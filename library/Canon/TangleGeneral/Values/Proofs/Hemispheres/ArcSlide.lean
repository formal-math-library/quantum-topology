import Canon.TangleGeneral.DimensionZero.Proofs.Sections
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandEnds
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandTriangleHomotopy
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandTriangleZero

/-!
# Arcs of the circle slide to lines

A short edge of the doubly split middle face of the circle is an arc.  Moving the window of the last
direction and straightening the circle over it joins the arc to the straight line through a point of
the equator, and moving this point to the origin, over intervals that move to the standard ones,
joins that line to the labelled point, all among the tangles labelled between the poles.

## Main definitions

* `TangleGeneral.Values.bandArc c b`: the short edge on the side `b`.
* `TangleGeneral.Values.arcStageEdge c b`, `slideEdge c b`: the two moves.
* `TangleGeneral.Values.pointElement c b`: the line through the origin.

## Main results

* `TangleGeneral.Values.arcStage_one`, `arcStage_zero`: the ends of the straightening.
* `TangleGeneral.Values.val_pointElement`: the line is the labelled point.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open TangleGeneral.DimensionZero
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable (c : ℕ)

/-- The short edge of the triangle on the side `b`. -/
abbrev sideEdge (b : Bool) : op (DualPart.cellIndex 2 0) ⟶ op (DualPart.cellIndex 1 0) :=
  triangleEdge (cond b 0 2)

/-- The numbers of windows less one over a short edge. -/
abbrev arcCount (i : Fin (c + 1 + (0 + 1))) : ℕ :=
  ((planeIndex c).obj (DualPart.cellIndex 1 0) i).len

/-- The numbers of windows less one over the triangle. -/
abbrev triangleCountZero (i : Fin (c + 1 + (0 + 1))) : ℕ :=
  ((planeIndex c).obj (DualPart.cellIndex 2 0) i).len

/-- They are one, then none. -/
theorem arcCount_eq (i : Fin (c + 1 + (0 + 1))) :
    arcCount c i = if (i : ℕ) ≤ c then 1 else 0 := by
  refine (len_planeIndex c (DualPart.cellIndex 1 0) i).trans ?_
  change (if (i : ℕ) < c then 1 else if (i : ℕ) = c then 1 else 0) = _
  split_ifs <;> omega

/-- The short edge selects its windows. -/
abbrev arcFace (b : Bool) (i : Fin (c + 1 + (0 + 1))) :
    Fin (arcCount c i + 1) →o Fin (triangleCountZero c i + 1) :=
  ((planeIndex c).map (sideEdge b).unop i).toOrderHom

/-- Their numbers. -/
theorem val_arcFace (b : Bool) (i : Fin (c + 1 + (0 + 1))) (y : Fin (arcCount c i + 1)) :
    (arcFace c b i y : ℕ) = if (i : ℕ) = c then (y : ℕ) + b.toNat else (y : ℕ) :=
  planeIndex_map_first c (sideEdge b).unop (· + b.toNat) (fun z => by
    cases b <;> fin_cases z <;> rfl) i y

/-- The windows of a short edge before the last direction. -/
abbrev arcWindows (b : Bool) (l : ℕ) (i : Fin (c + 1 + 0)) : IntSimplex (arcCount c i.castSucc) l :=
  (centredIntervals (triangleCountZero c) l i.castSucc).reindex (arcFace c b i.castSucc)

/-- The middle of a window of a short edge. -/
theorem centredMark_arcFace (b : Bool) (i : Fin (c + 1 + 0))
    (y : Fin (arcCount c i.castSucc + 1)) :
    centredMark (triangleCountZero c i.castSucc) (arcFace c b i.castSucc y) =
      if (i : ℕ) = c then (y : ℝ) + (b.toNat : ℝ) - 1 else 2 * (y : ℝ) - 1 := by
  have hi := i.is_lt
  have hk := isTriangleCount_zero c i.castSucc
  have hy := y.is_lt
  have ha := arcCount_eq c i.castSucc
  rw [Fin.val_castSucc, if_pos (by omega)] at ha
  change triangleCountZero c i.castSucc = _ at hk
  simp only [Fin.val_castSucc, Nat.add_zero] at hk
  rw [centredMark, val_arcFace, Fin.val_castSucc, hk]
  by_cases h : (i : ℕ) = c
  · rw [if_pos h, if_pos h, if_neg (by omega), if_pos (by omega)]
    push_cast
    norm_num
    ring
  · rw [if_neg h, if_neg h, if_pos (by omega)]
    norm_num [h]

/-- The window positions. -/
theorem arcWindows_a (b : Bool) (l : ℕ) (i : Fin (c + 1 + 0))
    (y : Fin (arcCount c i.castSucc + 1)) (s : ExtSimplex l) :
    (arcWindows c b l i).a y s =
      (if (i : ℕ) = c then (y : ℝ) + (b.toNat : ℝ) - 1 else 2 * (y : ℝ) - 1) - 1 / 4 :=
  congrArg (· - (1 / 4 : ℝ)) (centredMark_arcFace c b i y)

/-- The window positions. -/
theorem arcWindows_b (b : Bool) (l : ℕ) (i : Fin (c + 1 + 0))
    (y : Fin (arcCount c i.castSucc + 1)) (s : ExtSimplex l) :
    (arcWindows c b l i).b y s =
      (if (i : ℕ) = c then (y : ℝ) + (b.toNat : ℝ) - 1 else 2 * (y : ℝ) - 1) + 1 / 4 :=
  congrArg (· + (1 / 4 : ℝ)) (centredMark_arcFace c b i y)

/-- A window of a short edge has index zero or one. -/
theorem arcCount_cases (i : Fin (c + 1 + 0)) (y : Fin (arcCount c i.castSucc + 1)) :
    (y : ℕ) = 0 ∨ (y : ℕ) = 1 := by
  have hi := i.is_lt
  have hy := y.is_lt
  have ha := arcCount_eq c i.castSucc
  rw [Fin.val_castSucc, if_pos (by omega)] at ha
  omega

/-- The windows of the bands over a short edge are placed. -/
theorem isPlacedBand_arc (b : Bool) {l : ℕ} {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    IsPlacedBand (K := arcCount c) (stageBend τ) (arcWindows c b l) (windowShift _ τ hτ) := by
  refine ⟨Real.smoothTransition.contDiff.comp ((contDiff_const.mul hτ).sub contDiff_const),
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun i t s => ?_, fun t s => ?_⟩
  · rw [arcWindows_a, arcWindows_b]
    by_cases hc : (i : ℕ) = c
    · rcases arcCount_cases c i t with h | h <;> cases b <;> norm_num [hc, h]
    · rcases arcCount_cases c i t with h | h <;> norm_num [hc, h]
  · rcases le_or_gt (2 * τ s.1 - 1) 0 with h | h
    · have e : stageBend τ s.1 = 0 := Real.smoothTransition.zero_of_nonpos h
      simp [e]
    · have e : Real.smoothTransition (2 * τ s.1) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have := Real.smoothTransition.le_one (2 * τ s.1 - 1)
      constructor <;> simp only [windowShift, e, stageBend] <;> linarith

/-- The tangles labelled between the poles, at the index of an edge. -/
abbrev bandEdgeLevel : SSet.{0} :=
  (labelSub (pathStart (spherePlane c (0 + 1))) (bandLabels c (0 + 1))).toDiagram.obj
    (op ((planeIndex c).obj (DualPart.cellIndex 1 0)))

/-- **The short edge of the doubly split middle face on the side `b`.** -/
def bandArc (b : Bool) : bandEdgeLevel c _⦋0⦌ :=
  ((labelSub (pathStart (spherePlane c (0 + 1))) (bandLabels c (0 + 1))).toDiagram.map
    ((planeIndex c).map (sideEdge b).unop).op).app (op ⦋0⦌) (triangleElementZero c)

/-- **The bands** between the arc and the straight line. -/
def arcStage (b : Bool) (l : ℕ) (τ : (Fin (l + 1) → ℝ) → ℝ) (hτ : ContDiff ℝ ∞ τ) :
    bandEdgeLevel c _⦋l⦌ :=
  ⟨bandSimplex (K := arcCount c) _ _ _ (isPlacedBand_arc c b hτ),
    label_bandSimplex_mem (isPlacedBand_arc c b hτ)⟩

/-- Pulled back along a map of vertices they are the bands of the pulled back stage. -/
theorem arcStage_map (b : Bool) {l l' : ℕ} (f : ⦋l'⦌ ⟶ (⦋l⦌ : SimplexCategory))
    {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ) {τ' : (Fin (l' + 1) → ℝ) → ℝ}
    (hτ' : ContDiff ℝ ∞ τ')
    (h : ∀ s : ExtSimplex l', τ' s.1 = τ (ExtSimplex.map f.toOrderHom s).1) :
    (bandEdgeLevel c).map f.op (arcStage c b l τ hτ) = arcStage c b l' τ' hτ' := by
  have hJ : (windowShift (arcCount c (Fin.last (c + 1 + 0))) τ hτ).spatial
      f.toOrderHom = windowShift _ τ' hτ' := by
    refine IntSimplex.ext ?_ ?_ <;> funext j s <;>
      simp [windowShift, IntSimplex.spatial, h]
  have h' : IsPlacedBand (K := arcCount c) (stageBend τ')
      (fun i => (arcWindows c b l i).spatial f.toOrderHom)
      ((windowShift _ τ hτ).spatial f.toOrderHom) :=
    hJ.symm ▸ (isPlacedBand_arc c b hτ' :)
  refine Subtype.ext ((spatial_bandSimplex (isPlacedBand_arc c b hτ) f.toOrderHom
    (fun s => congrArg (fun a => Real.smoothTransition (2 * a - 1)) (h s)) h').trans ?_)
  exact bandSimplex_congr hJ h' (isPlacedBand_arc c b hτ')

/-- **The straightening.** -/
def arcStageEdge (b : Bool) :
    SSet.Edge (arcStage c b 0 (fun _ => 1) contDiff_const)
      (arcStage c b 0 (fun _ => 0) contDiff_const) :=
  SSet.Edge.mk (arcStage c b 1 (fun v => v 0) (contDiff_apply ℝ ℝ 0))
    (arcStage_map c b (SimplexCategory.δ 1) _ _ fun s => by
      have := s.2
      simp [ExtSimplex.map, ExtSimplex.pushforward, SimplexCategory.δ, Finset.sum_filter] at this ⊢
      linarith)
    (arcStage_map c b (SimplexCategory.δ 0) _ _ fun s => by
      simp [ExtSimplex.map, ExtSimplex.pushforward, SimplexCategory.δ, Finset.sum_filter])

/-- **It starts at the short edge.** -/
theorem arcStage_one (b : Bool) :
    arcStage c b 0 (fun _ => 1) contDiff_const = bandArc c b := by
  have e : bandWindows (K := arcCount c) (arcWindows c b 0)
      (windowShift _ (fun _ => (1 : ℝ)) contDiff_const) =
      fun i => (centredIntervals (triangleCountZero c) 0 i).reindex (arcFace c b i) := by
    funext i
    refine Fin.lastCases (n := c + 1 + 0) ?_ (fun i => ?_) i
    · refine (IntSimplex.snocFamily_last _ _).trans ?_
      have h := isTriangleCount_zero c (Fin.last (c + 1 + 0))
      rw [if_neg (by simp), if_neg (by simp)] at h
      dsimp only at h
      have h1 : Real.smoothTransition ((2 : ℝ) * 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by norm_num)
      refine IntSimplex.ext ?_ ?_ <;> funext y s <;>
        have hy : (arcFace c b (Fin.last (c + 1 + 0)) y : ℕ) = 0 :=
          Nat.lt_one_iff.1 (lt_of_lt_of_eq (arcFace c b _ y).is_lt (congrArg (· + 1) h))
      all_goals
        simp only [windowShift, h1, IntSimplex.reindex, centredIntervals, centredMark, h, hy]
        norm_num
    · exact IntSimplex.snocFamily_castSucc _ _ i
  refine Subtype.ext ((bandSimplex_eq_sphereSimplex _ (stageBend_one fun _ => rfl)
    (e ▸ ((isTriangleCount_zero c).isPlacedSphere 0).reindex (arcFace c b))).trans ?_)
  exact (sphereSimplex_congr e _ _).trans
    (reindex_sphereSimplex ((isTriangleCount_zero c).isPlacedSphere 0) (arcFace c b)).symm

/-- The windows of a short edge cut the two points. -/
theorem isPlacedSphere_arcWindows (b : Bool) (l : ℕ) : IsPlacedSphere (arcWindows c b l) := by
  intro i t s
  rw [arcWindows_a, arcWindows_b]
  by_cases hc : (i : ℕ) = c
  · rcases arcCount_cases c i t with h | h <;> cases b <;> norm_num [hc, h]
  · rcases arcCount_cases c i t with h | h <;> norm_num [hc, h]

/-- A configuration of points times the interval of the framed point, between the poles. -/
def arcProduct {l : ℕ}
    (σ : LabelledSimplex (pathStart (spherePlane c 0))
      (fun i : Fin (c + 1 + 0) => arcCount c i.castSucc) l) :
    bandEdgeLevel c _⦋l⦌ :=
  ⟨productLabelledSimplex (K := arcCount c) (equatorPathLabel c 0) (pathStart_equatorPathLabel c 0)
    σ (pointTime _ l), fun _ => equatorPathLabel_mem_bandLabels c 0 _⟩

/-- Products commute with maps of parameters. -/
theorem arcProduct_map {l l' : ℕ} (f : ⦋l'⦌ ⟶ (⦋l⦌ : SimplexCategory))
    (σ : LabelledSimplex (pathStart (spherePlane c 0))
      (fun i : Fin (c + 1 + 0) => arcCount c i.castSucc) l) :
    (bandEdgeLevel c).map f.op (arcProduct c σ) = arcProduct c (σ.spatial f.toOrderHom) :=
  Subtype.ext (productLabelledSimplex_spatial (r := 0) (e := c + 1) (n := 0) (K := arcCount c)
    (equatorPathLabel c 0) (pathStart_equatorPathLabel c 0) σ (pointTime _ l) f.toOrderHom)

/-- **The straightening ends at the product of the point.** -/
theorem arcStage_zero (b : Bool) :
    arcStage c b 0 (fun _ => 0) contDiff_const =
      arcProduct c (sphereSimplex _ (isPlacedSphere_arcWindows c b 0)) := by
  refine Subtype.ext ((bandSimplex_eq_productLabelledSimplex _ (fun _ => stageBend_zero rfl)
    (isPlacedSphere_arcWindows c b 0)).trans ?_)
  exact congrArg (productLabelledSimplex (K := arcCount c) (equatorPathLabel c 0)
    (pathStart_equatorPathLabel c 0) (sphereSimplex _ (isPlacedSphere_arcWindows c b 0)))
      (windowShift_zero _ _ fun _ => rfl)

/-- The weight of the slide, from zero to one. -/
def zeroSlideWeight (s : ExtSimplex 1) : ℝ :=
  Real.smoothTransition (ExtSimplex.affine ![0, 1] s)

/-- The point of the equator on its way to the origin. -/
def zeroSlideCurve (b : Bool) : ExtCurve (c + 1 + 0) 1 where
  toFun s i := if (i : ℕ) = c then (1 - zeroSlideWeight s) * (boolSign b / 2) else 0
  smooth := by
    obtain ⟨F, hF, hF'⟩ : ExtSimplex.IsSmooth zeroSlideWeight :=
      (ExtSimplex.isSmooth_affine ![0, 1]).comp_contDiff Real.smoothTransition.contDiff
    refine ⟨fun y i => if (i : ℕ) = c then (1 - F y) * (boolSign b / 2) else 0,
      contDiff_pi.2 fun i => ?_, fun p => funext fun i => by simp only [hF' p]⟩
    split_ifs
    exacts [(contDiff_const.sub hF).mul contDiff_const, contDiff_const]

/-- The intervals moving to the standard ones. -/
def zeroSlideIntervals (b : Bool) (i : Fin (c + 1 + 0)) :
    IntSimplex (arcCount c i.castSucc) 1 :=
  IntSimplex.conv ![0, 1] (arcWindows c b 1 i) (standardIntervals _ 1)

/-- The moving point avoids the moving intervals. -/
theorem zeroSlideIntervals_avoid (b : Bool) (i : Fin (c + 1 + 0))
    (y : Fin (arcCount c i.castSucc + 1)) (p : ExtSimplex 1) :
    (zeroSlideCurve c b).toFun p i < (zeroSlideIntervals c b i).a y p ∧ (y : ℕ) = 1 ∨
      (zeroSlideIntervals c b i).b y p < (zeroSlideCurve c b).toFun p i ∧ (y : ℕ) = 0 := by
  have h0 : 0 ≤ zeroSlideWeight p := Real.smoothTransition.nonneg _
  have h1 : zeroSlideWeight p ≤ 1 := Real.smoothTransition.le_one _
  simp only [zeroSlideIntervals, IntSimplex.conv, arcWindows_a, arcWindows_b, standardIntervals,
    zeroSlideCurve, ← zeroSlideWeight.eq_def]
  obtain h | h := arcCount_cases c i y
  · refine Or.inr ⟨?_, h⟩
    by_cases hc : (i : ℕ) = c <;> cases b <;> norm_num [h, hc] <;> linarith
  · refine Or.inl ⟨?_, h⟩
    by_cases hc : (i : ℕ) = c <;> cases b <;> norm_num [h, hc] <;> linarith

/-- The moving point stays in the box. -/
theorem zeroSlideCurve_mem (b : Bool) (p : ExtSimplex 1) :
    ((zeroSlideCurve c b).toFun p, p) ∈ boxFamily (zeroSlideIntervals c b) := fun i => by
  have ha := arcCount_eq c i.castSucc
  have hi := i.is_lt
  rw [Fin.val_castSucc, if_pos (by omega)] at ha
  refine ⟨?_, ?_⟩
  · rcases zeroSlideIntervals_avoid c b i 0 p with h | h
    · simp at h
    · exact ((zeroSlideIntervals c b i).lt 0 p).trans h.1
  · rcases zeroSlideIntervals_avoid c b i (Fin.last _) p with h | h
    · exact h.1.trans ((zeroSlideIntervals c b i).lt _ p)
    · simp [ha] at h

/-- The moving point as a tangle of dimension zero. -/
def zeroSlideTangle (b : Bool) :
    TangSimplex 0 (c + 1) 0 (fun i : Fin (c + 1 + 0) => arcCount c i.castSucc) 1 :=
  ofSections (T := {zeroSlideCurve c b}) (zeroSlideIntervals c b)
    (fun q hq p => by
      rw [Finset.mem_singleton.1 hq]
      exact zeroSlideCurve_mem c b p)
    (fun q hq i x p => by
      rw [Finset.mem_singleton.1 hq]
      exact (zeroSlideIntervals_avoid c b i x p).imp And.left And.left)
    fun q hq q' hq' _ _ => (Finset.mem_singleton.1 hq).trans (Finset.mem_singleton.1 hq').symm

/-- The moving point with the constant label of its point of the equator. -/
def zeroSlide (b : Bool) :
    LabelledSimplex (pathStart (spherePlane c 0))
      (fun i : Fin (c + 1 + 0) => arcCount c i.castSucc) 1 where
  toPBordSimplex := (zeroSlideTangle c b).toPBordSimplex
  isSubmanifold p := ((zeroSlideTangle c b).framing p).isSubmanifold
  label := ContinuousMap.const _ (sphereLabel c 0 (sphereZeroPoint b))
  toSubmodule_label q :=
    (congrArg RealGrassmannian.toSubmodule (spherePlane_sphereZeroPoint c b)).trans
      (((zeroSlideTangle c b).framing q.1.2).map_zero ⟨q.1.1, q.2⟩)

/-- The weight at the two vertices. -/
theorem zeroSlideWeight_map (v : Fin 2) (p : ExtSimplex 0) :
    zeroSlideWeight (ExtSimplex.map (fun _ : Fin 1 => v) p) = (v : ℕ) := by
  rw [zeroSlideWeight, ExtSimplex.affine_map]
  fin_cases v
  · exact (congrArg Real.smoothTransition (ExtSimplex.affine_zero p)).trans (by simp)
  · exact (congrArg Real.smoothTransition (ExtSimplex.affine_one p)).trans (by simp)

/-- **The slide starts at the point of the equator.** -/
theorem zeroSlide_zero (b : Bool) :
    (zeroSlide c b).spatial (fun _ : Fin 1 => (0 : Fin 2)) =
      sphereSimplex _ (isPlacedSphere_arcWindows c b 0) := by
  have hI : ∀ i, (zeroSlideIntervals c b i).spatial (fun _ : Fin 1 => (0 : Fin 2)) =
      arcWindows c b 0 i := fun i =>
    (IntSimplex.conv_spatial _ _ _ _).trans (IntSimplex.conv_eq_left (fun _ => rfl) _ _)
  have e : ∀ (p : ExtSimplex 0) (i : Fin (c + 1 + 0)),
      (zeroSlideCurve c b).toFun (ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) p) i =
        if (i : ℕ) = c then boolSign b / 2 else 0 := fun p i => by
    simp [zeroSlideCurve, zeroSlideWeight_map]
  refine LabelledSimplex.ext_label (PBordSimplex.ext (funext hI) (Set.ext fun x => ?_))
    fun q hq hq' => ?_
  · change (∃ p ∈ ({zeroSlideCurve c b} : Finset _), x.2.1 = p.toFun (ExtSimplex.map _ x.2.2)) ↔
      IsZero (arcWindows c b 0) (sphereEqn c) x.2
    simp only [Finset.mem_singleton, exists_eq_left]
    constructor
    · intro h
      have hx : ∀ i, x.2.1 i = if (i : ℕ) = c then boolSign b / 2 else 0 := fun i =>
        (congrFun h i).trans (e _ i)
      refine ⟨fun i => ?_, ?_, fun i => ?_⟩
      · rw [hx]
        exact if_neg (by simp [fixedAxis]; omega)
      · simp only [sphereEqn, hx, sphereAxis]
        cases b <;> norm_num
      · have hi := i.is_lt
        have ha := arcCount_eq c i.castSucc
        rw [Fin.val_castSucc, if_pos (by omega)] at ha
        rw [hx, arcWindows_a, arcWindows_b, Fin.val_last, Fin.val_zero]
        dsimp only
        rw [ha]
        by_cases hc : (i : ℕ) = c <;> cases b <;> norm_num [hc]
    · rintro ⟨h₀, h₁, h₂⟩
      funext i
      rw [e]
      have hi := i.is_lt
      by_cases hc : (i : ℕ) = c
      · have ha := arcCount_eq c i.castSucc
        rw [Fin.val_castSucc, if_pos (by omega)] at ha
        obtain ⟨h₃, h₄⟩ := h₂ i
        rw [arcWindows_a, Fin.val_zero] at h₃
        rw [arcWindows_b, Fin.val_last] at h₄
        dsimp only at h₄
        rw [ha] at h₄
        have hi' : sphereAxis c (0 : Fin (0 + 1)) = i := Fin.ext (by simp [sphereAxis, hc])
        rw [sphereEqn, Fintype.sum_eq_single (0 : Fin (0 + 1))
          fun k hk => absurd (Subsingleton.elim (α := Fin 1) k 0) hk, hi'] at h₁
        rw [if_pos hc] at h₃ h₄ ⊢
        have h₅ : (x.2.1 i - 1 / 2) * (x.2.1 i + 1 / 2) = 0 := by linarith
        rcases mul_eq_zero.1 h₅ with h | h <;> cases b <;> norm_num at h₃ h₄ ⊢ <;> linarith
      · rw [if_neg hc, ← h₀ ⟨i, by omega⟩]
        exact congrArg x.2.1 (Fin.ext rfl)
  · refine congrArg (sphereLabel c 0) (Subtype.ext (PiLp.ext fun k => ?_))
    obtain ⟨p, hp, hq'⟩ := hq
    rw [Finset.mem_singleton.1 hp] at hq'
    fin_cases k
    have h := (congrFun hq' (sphereAxis c (0 : Fin (0 + 1)))).trans (e _ _)
    rw [if_pos (by simp [sphereAxis])] at h
    change q.1 (Sum.inr (sphereAxis c (0 : Fin (0 + 1)))) = _ at h
    simp [sphereDirection, sphereZeroPoint, radiusIndex, sphereAxis] at h ⊢
    linarith

/-- **The slide ends at the framed point.** -/
theorem zeroSlide_one (b : Bool) :
    (zeroSlide c b).spatial (fun _ : Fin 1 => (1 : Fin 2)) =
      LabelledSimplex.point _ (sphereLabel c 0 (sphereZeroPoint b))
        (spherePlane_sphereZeroPoint c b) _ 0 := by
  have hI : ∀ i, (zeroSlideIntervals c b i).spatial (fun _ : Fin 1 => (1 : Fin 2)) =
      standardIntervals _ 0 := fun i =>
    (IntSimplex.conv_spatial _ _ _ _).trans
      ((IntSimplex.conv_eq_right (fun _ => rfl) _ _).trans rfl)
  refine LabelledSimplex.ext_label (PBordSimplex.ext (funext hI) (Set.ext fun x => ?_))
    fun q hq hq' => rfl
  change (∃ p ∈ ({zeroSlideCurve c b} : Finset _), x.2.1 = p.toFun (ExtSimplex.map _ x.2.2)) ↔
    (x.1 = 0 ∧ (∀ i : Fin (c + 1), x.2.1 (Fin.castAdd 0 i) = 0) ∧
      x.2 ∈ boxFamily fun i : Fin (c + 1 + 0) => standardIntervals (arcCount c i.castSucc) 0)
  simp only [Finset.mem_singleton, exists_eq_left]
  have e : (zeroSlideCurve c b).toFun (ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) x.2.2) = 0 :=
    funext fun i => by simp [zeroSlideCurve, zeroSlideWeight_map]
  rw [e]
  constructor
  · intro h
    refine ⟨funext fun i => i.elim0, fun i => congrFun h _, fun i => ?_⟩
    have hi := i.is_lt
    have ha := arcCount_eq c i.castSucc
    rw [Fin.val_castSucc, if_pos (by omega)] at ha
    rw [h]
    simp [standardIntervals, ha]
  · rintro ⟨-, h, -⟩
    exact funext fun i => h i

/-- **The line through the origin** with the label of a point of the equator. -/
def pointElement (b : Bool) : bandEdgeLevel c _⦋0⦌ :=
  arcProduct c (LabelledSimplex.point _ (sphereLabel c 0 (sphereZeroPoint b))
    (spherePlane_sphereZeroPoint c b) _ 0)

/-- It is the labelled point with the constant label of the point of the equator. -/
theorem val_pointElement (b : Bool) :
    (pointElement c b).1 =
      LabelledSimplex.point _ (arcLabel c b) (pathStart_arcLabel c b) (arcCount c) 0 :=
  productLabelledSimplex_point (equatorPathLabel c 0) (pathStart_equatorPathLabel c 0)
    (spherePlane_sphereZeroPoint c b) (K := arcCount c)
    (by rw [arcCount_eq, if_neg (by simp)]) 0

/-- **The slide.** -/
def slideEdge (b : Bool) :
    SSet.Edge (arcProduct c (sphereSimplex _ (isPlacedSphere_arcWindows c b 0)))
      (pointElement c b) :=
  SSet.Edge.mk (arcProduct c (zeroSlide c b))
    ((arcProduct_map c (SimplexCategory.δ 1) (zeroSlide c b)).trans
      (congrArg (arcProduct c) ((congrArg (fun f => (zeroSlide c b).spatial f)
        (funext fun k => by fin_cases k; rfl)).trans (zeroSlide_zero c b))))
    ((arcProduct_map c (SimplexCategory.δ 0) (zeroSlide c b)).trans
      (congrArg (arcProduct c) ((congrArg (fun f => (zeroSlide c b).spatial f)
        (funext fun k => by fin_cases k; rfl)).trans (zeroSlide_one c b))))

end TangleGeneral.Values
