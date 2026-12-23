import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenSqueezedStage
import Canon.TangleGeneral.Higher.Proofs.Birth.LegWidth
import Canon.TangleGeneral.Higher.Proofs.Birth.ShrinkRoom

/-!
# Flattening and shrinking the span after the squeeze

With the width and the magnification of a new leg the shift which shrinks the span is natural in
the families and has room in their squeezed boxes.  So flattening about the shifted profiles
deforms any data of a part from the end of the squeeze, and at the end the fold is nearer to the
inflection than the width.

## Main definitions

* `TangleGeneral.Higher.legShift`, `legProfile`: the shift and the profile at its end.
* `TangleGeneral.Higher.shrinkStage`: **the deformation.**

## Main results

* `TangleGeneral.Higher.isShiftRoom_legShift`: there is room.
* `TangleGeneral.Higher.legShift_map`: the shift is natural.
* `TangleGeneral.Higher.exists_descends_legShift`: the moved profiles descend in the window.
* `TangleGeneral.Higher.abs_sub_inflection_lt_shrinkStage`: **the end is within the width.**
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral (spanInflection)
open TangleGeneral.Generation (vertexRamp)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section Congr

variable {l m : ℕ} {q : Fin 2 → ℕ}
  {D : CobordismLow.MovingGrid (ExtSimplex l) q} {D' : CobordismLow.MovingGrid (ExtSimplex m) q}
  (C : StarProfile D) (C' : StarProfile D') {S : (Fin (l + 1) → ℝ) → ℝ}
  {S' : (Fin (m + 1) → ℝ) → ℝ} {s : ExtSimplex m} {t : ExtSimplex l}
  (hprofile : ∀ W ∈ C.foldSet t, C'.profile (W, s) = C.profile (W, t))
  (hgrid : ∀ j, D'.lo 1 j s = D.lo 1 j t ∧ D'.hi 1 j s = D.hi 1 j t)
  (hx : spanInflection (profileFunction C') s.1 = spanInflection (profileFunction C) t.1)
  (hS : S' s.1 = S t.1) (hS₀ : 0 ≤ S t.1)
  (hmid : Icc (spanInflection (profileFunction C) t.1 - S t.1)
    (spanInflection (profileFunction C) t.1 + S t.1) ⊆ C.foldSet t)
include hprofile hgrid hx hS hS₀ hmid

/-- The end of the shrink by a gap depends only on the fold, its levels, the inflection and the
width. -/
theorem shrinkEnd_congr (Y : ℝ) :
    shrinkEnd (profileFunction C') S' (levelReach D') (shrinkGap (profileFunction C') S') s.1 Y =
      shrinkEnd (profileFunction C) S (levelReach D) (shrinkGap (profileFunction C) S) t.1 Y := by
  have hopen : IsOpen (C.foldSet t) := C.star.isOpen.preimage (Continuous.prodMk_left t)
  have hev : ∀ a ∈ C.foldSet t,
      (fun W ↦ profileFunction C' (W, s.1)) =ᶠ[𝓝 a] fun W ↦ profileFunction C (W, t.1) :=
    fun a ha ↦ (hopen.eventually_mem ha).mono fun W hW ↦ by
      simpa [profileFunction, simplexPoint_val] using hprofile W hW
  have h₀ := hev _ (hmid ⟨sub_le_self _ hS₀, le_add_of_nonneg_right hS₀⟩)
  have h₁ := hev _ (hmid (right_mem_Icc.2 (by linarith)))
  have h₂ := hev _ (hmid (left_mem_Icc.2 (by linarith)))
  simp only [shrinkEnd, shrinkGap, levelReach, pointValue_val,
    (hgrid 0).1, (hgrid (Fin.last _)).2, hS, hx,
    h₀.eq_of_nhds, h₀.deriv_eq, h₁.deriv.deriv_eq, h₂.deriv.deriv_eq]

end Congr

variable {k n : ℕ} {p : Fin (n + 1)} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)
  (flat : SmoothMargins (Z : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ})

/-- The magnification is natural. -/
theorem legMagnification_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len) :
    legMagnification r hfold hn hcharts hdown flat hflat ((Z : SSet).map f z) s.1 =
      legMagnification r hfold hn hcharts hdown flat hflat z
        (ExtSimplex.map f.unop.toOrderHom s).1 :=
  legFlattening_map r hfold hn hcharts _ _ f z s

/-- The magnification is smooth and positive. -/
theorem legMagnification_contDiff_pos {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    ContDiff ℝ ∞ (legMagnification r hfold hn hcharts hdown flat hflat z) ∧
      ∀ y, 0 < legMagnification r hfold hn hcharts hdown flat hflat z y :=
  ⟨contDiff_legFlattening r hfold hn hcharts _ _ z,
    fun y ↦ (legMagnification_spec r hfold hn hcharts hdown flat hflat z y).1⟩

/-- **The shift of the new leg**: the shrink by the width over the magnification. -/
def legShift {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ :=
  shrinkShift (reachedProfile r hfold z)
    (pointValue ((legWidth r hfold hn hcharts hdown).value z))
    (legGap r hfold hn hcharts hdown z) (legMagnification r hfold hn hcharts hdown flat hflat z)

/-- **There is room for it.** -/
theorem isShiftRoom_legShift {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    IsShiftRoom (hfold z).some (legShift r hfold hn hcharts hdown flat hflat z)
      (legMagnification r hfold hn hcharts hdown flat hflat z) := by
  have hspec := legMagnification_spec r hfold hn hcharts hdown flat hflat z
  refine (hfold z).some.isShiftRoom_shrinkShift hn
    (isShrinkRoom_legWidth r hfold hn hcharts hdown z)
    (fun w ↦ (hspec w).1) (legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).1
    (fun s ↦ (hspec s.1).2.1)
    fun s Y hY ↦ ?_
  simpa [profileFunction, simplexPoint_val] using
    (hspec s.1).2.2.1 Y (by simpa using hY) Y right_mem_uIcc

/-- **The profile at the end of the shrink**: the cubic of the width and the gap. -/
def legProfile {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (q : ℝ × (Fin (L.unop.len + 1) → ℝ)) : ℝ :=
  shrinkEnd (profileFunction (reachedProfile r hfold z))
    (pointValue ((legWidth r hfold hn hcharts hdown).value z))
    (levelReach (lastTwoIntervals (reachedFamily r z).I)) (legGap r hfold hn hcharts hdown z)
    q.2 q.1

omit flat hflat in
/-- It is natural, at all times. -/
theorem legProfile_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len) (Y : ℝ) :
    legProfile r hfold hn hcharts hdown ((Z : SSet).map f z) (Y, s.1) =
      legProfile r hfold hn hcharts hdown z (Y, (ExtSimplex.map f.unop.toOrderHom s).1) := by
  obtain ⟨-, hval, hlev⟩ := reachedProfile_map r hfold f z s
  have hx := (inflection_spec r hfold hn hcharts hdown ((Z : SSet).map f z) s).1.symm.trans
    (((legInflection r hfold hn hcharts hdown).value_map f z s).trans
      (inflection_spec r hfold hn hcharts hdown z (ExtSimplex.map f.unop.toOrderHom s)).1)
  have hW := (legWidth r hfold hn hcharts hdown).value_map f z s
  have hroom := (isShrinkRoom_legWidth r hfold hn hcharts hdown z).width_le
    (ExtSimplex.map f.unop.toOrderHom s).1
  have hpos := (legWidth_pos_contDiff r hfold hn hcharts hdown z).1
    (ExtSimplex.map f.unop.toOrderHom s).1
  simp only [pointValue_val] at hroom
  have hC := (reachedProfile r hfold z).points_lt (ExtSimplex.map f.unop.toOrderHom s)
  simp only [legProfile, legGap]
  refine shrinkEnd_congr (reachedProfile r hfold z) _ hval hlev hx ?_ hpos.le (fun W hW' ↦ ?_) Y
  · simpa only [pointValue_val] using hW
  · simp only [pointValue_val] at hW'
    exact (profile_span _ ⟨hC.1.le.trans (hroom.1.trans hW'.1),
      (hW'.2.trans hroom.2).trans hC.2.2.le⟩).1

/-- **The shift is natural** on the fold. -/
theorem legShift_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len) {Y : ℝ}
    (hY : Y ∈ (reachedProfile r hfold ((Z : SSet).map f z)).foldSet s) :
    legShift r hfold hn hcharts hdown flat hflat ((Z : SSet).map f z) (Y, s.1) =
      legShift r hfold hn hcharts hdown flat hflat z
        (Y, (ExtSimplex.map f.unop.toOrderHom s).1) := by
  obtain ⟨hset, hval, -⟩ := reachedProfile_map r hfold f z s
  have hg : profileFunction (reachedProfile r hfold ((Z : SSet).map f z)) (Y, s.1) =
      profileFunction (reachedProfile r hfold z) (Y, (ExtSimplex.map f.unop.toOrderHom s).1) := by
    simpa [profileFunction, simplexPoint_val] using hval Y (hset ▸ hY)
  have he := legProfile_map r hfold hn hcharts hdown f z s Y
  simp only [legProfile] at he
  simp only [legShift, shrinkShift, shrunkProfile, he, hg,
    legMagnification_map r hfold hn hcharts hdown flat hflat f z s]

/-- **At every magnification up to the full one the moved profile descends in the window.** -/
theorem exists_descends_legShift {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) {a : ℝ}
    (ha : a ∈ Icc 0 (legMagnification r hfold hn hcharts hdown flat hflat z s.1)) :
    ∃ Y ∈ Ioo ((reachedEnd r hfold z (axisDir k n)).a 0 s)
        ((reachedEnd r hfold z (axisDir k n)).b (Fin.last _) s),
      (hfold z).some.shiftedProfile (legShift r hfold hn hcharts hdown flat hflat z) a s Y ∈
        Ioo ((reachedEnd r hfold z (Fin.last (k + n))).a 0 s)
          ((reachedEnd r hfold z (Fin.last (k + n))).b (Fin.last _) s) ∧
      deriv ((hfold z).some.shiftedProfile (legShift r hfold hn hcharts hdown flat hflat z) a s) Y
        < 0 :=
  (hfold z).some.exists_descends_shrinkShift hn (isShrinkRoom_legWidth r hfold hn hcharts hdown z)
    (fun w ↦ (legMagnification_spec r hfold hn hcharts hdown flat hflat z w).1) s ha

/-- At the full magnification the moved profile is in the window only within the width of the
inflection. -/
theorem abs_sub_inflection_lt_legShift {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) {Y : ℝ}
    (hY : (hfold z).some.shiftedProfile (legShift r hfold hn hcharts hdown flat hflat z)
        (legMagnification r hfold hn hcharts hdown flat hflat z s.1) s Y ∈
      Ioo ((reachedEnd r hfold z (Fin.last (k + n))).a 0 s)
        ((reachedEnd r hfold z (Fin.last (k + n))).b (Fin.last _) s)) :
    |Y - (legInflection r hfold hn hcharts hdown).value z s| <
      (legWidth r hfold hn hcharts hdown).value z s := by
  have hroom := isShrinkRoom_legWidth r hfold hn hcharts hdown z
  have hΛ := (legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).2 s.1
  have e := (inflection_spec r hfold hn hcharts hdown z s).1
  let D := lastTwoIntervals (reachedFamily r z).I
  obtain ⟨h₀, -⟩ := foldIntervals_one (hfold z).some.toProfile (hfold z).some.isSmooth hn 1 0 s
  obtain ⟨-, h₁⟩ :=
    foldIntervals_one (hfold z).some.toProfile (hfold z).some.isSmooth hn 1 (Fin.last _) s
  rw [legShift, FoldStar.shiftedProfile_shrinkShift, div_self hΛ.ne'] at hY
  have hmem := abs_sub_lt_width_of_window (reachedProfile r hfold z) _ _ (hfold z).some.isSmooth
    ((reachedFamily r z).I (Fin.last (k + n))).smooth_a
    ((reachedFamily r z).I (Fin.last (k + n))).smooth_b hroom (τ := fun _ ↦ (1 : ℝ)) (s := s)
    (X := Y) rfl
  rw [pointValue_val, ← e] at hmem
  refine hmem ⟨lt_of_le_of_lt ?_ hY.1, lt_of_lt_of_le hY.2 ?_⟩
  · refine le_of_le_of_eq ?_ h₀.symm
    rw [show (reachedProfile r hfold z).squeezedGrid.lo 1 0 s = D.lo 1 0 s +
      (1 / 3) * (D.hi 1 0 s - D.lo 1 0 s) from rfl]
    linarith [D.lo_lt_hi 1 0 s]
  · refine le_of_eq_of_le h₁ ?_
    rw [show (reachedProfile r hfold z).squeezedGrid.hi 1 (Fin.last _) s =
      D.hi 1 (Fin.last _) s - (1 / 3) * (D.hi 1 (Fin.last _) s - D.lo 1 (Fin.last _) s) from rfl]
    linarith [D.lo_lt_hi 1 (Fin.last _) s]

variable (α : TwistAction k (n + 1) V)

/-- The image of a family flattened and shrunk with the times at the vertices. -/
abbrev shrinkImage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
  flattenedImage r hfold hn hcharts
    (fun {_} z ↦ legMagnification r hfold hn hcharts hdown flat hflat z)
    (fun {_} z ↦ (legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).1)
    (fun {_} z y ↦ ((legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).2 y).le)
    (fun {_} z ↦ legShift r hfold hn hcharts hdown flat hflat z)
    (fun {_} z ↦ isShiftRoom_legShift r hfold hn hcharts hdown flat hflat z) α w z

variable (S : SimplexData (Z : SSet))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    shrinkImage r hfold hn hcharts hdown flat hflat α w z ∈ Z.obj L)

/-- **Flattening and shrinking the span after the squeeze.** -/
def shrinkStage : S.Stage :=
  flattenSqueezedStage S r hfold hn hcharts
    (fun {_} z ↦ legMagnification r hfold hn hcharts hdown flat hflat z)
    (fun {_} z ↦ (legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).1)
    (fun {_} z y ↦ ((legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).2 y).le)
    (fun {_} z ↦ legShift r hfold hn hcharts hdown flat hflat z)
    (fun {_} z ↦ isShiftRoom_legShift r hfold hn hcharts hdown flat hflat z) α
    (fun {_ _} f z s ↦ legMagnification_map r hfold hn hcharts hdown flat hflat f z s)
    (fun {_ _} f z s _ hY ↦ legShift_map r hfold hn hcharts hdown flat hflat f z s hY) hmem

/-- **Its values are the flattened and shrunk images.** -/
theorem toSimplex_shrinkStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) :
    (S.toSimplex ((shrinkStage r hfold hn hcharts hdown flat hflat α S hmem).deform w D)).1 =
      shrinkImage r hfold hn hcharts hdown flat hflat α w (S.toSimplex D) :=
  congrArg Subtype.val (S.toSimplex_choose _)

/-- **It starts where the squeeze ends.** -/
theorem toSimplex_shrinkStage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex D)))) :
    (S.toSimplex ((shrinkStage r hfold hn hcharts hdown flat hflat α S hmem).deform
      (fun _ ↦ 0) D)).1 =
      squeezeFold (r.app L (S.toSimplex D) : LabelledSimplex (r := 0) (e := k) (n := n + 1)
        (pathStart (markProj π V)) _ _) C.toProfile C.isFold C.isSmooth hn (fun _ ↦ 1) :=
  (toSimplex_shrinkStage r hfold hn hcharts hdown flat hflat α S hmem _ D).trans
    ((flattenSqueezed_zero _ _ hn _ _ _ _ α fun _ ↦ by simp).trans
      (squeezeFold_eq_of_eq hn rfl C _ _))

section Mark

variable {π' : C(X, Plane k (n + 1))}
  {Z' : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π' (Mark k n)))).obj d).Subcomplex}
  (r' : (Z' : SSet) ⟶
    (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π' (Mark k n)))).obj d)
  (hfold' : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z' : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r'.app L z))))
  (hcharts' : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z' : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r'.app L z)) p)
  (hdown' : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z' : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r' hfold').value z s) ((innerEnd r' hfold').value z s),
      deriv (fun W ↦ foldValue (reachedFamily r' z).toPBordSimplex (W, s)) Y < 0)
  (flat' : SmoothMargins (Z' : SSet) ℝ)
  (hflat' : ∀ ⦃L⦄ (z : (Z' : SSet).obj L) s, IsUpperSet {Λ | flat'.Allows z s Λ})

/-- **At the end the fold is within the width of the inflection.** -/
theorem abs_sub_inflection_lt_shrinkStage {L : SimplexCategoryᵒᵖ} (z : (Z' : SSet).obj L)
    {s : ExtSimplex L.unop.len} {Y : ℝ}
    (hY : Y ∈ foldSet (shrinkImage r' hfold' hn hcharts' hdown' flat' hflat'
      (markTwistAction k n) (fun _ ↦ 1) z).toPBordSimplex s) :
    |Y - (legInflection r' hfold' hn hcharts' hdown').value z s| <
      (legWidth r' hfold' hn hcharts' hdown').value z s := by
  obtain ⟨y, hy⟩ := hY
  obtain ⟨y₀, -, rfl, hbox⟩ :=
    (mem_foldPoints_flattenSqueezed_iff _ _ hn _ _ _ _).1 hy
  have hlast := mem_Ioo.2 (hbox (Fin.last (k + n)))
  simp only [Function.update_self, Generation.vertexRamp_one, one_mul] at hlast
  exact abs_sub_inflection_lt_legShift r' hfold' hn hcharts' hdown' flat' hflat' z s hlast

end Mark

end TangleGeneral.Higher
