import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnNearWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.RowLevel
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ShowsDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.WordFamily

/-!
# The words at the ends of a turning family

A turning family begins and, at the separate time, stands at drawings between rows. Its fine
polygons there have near regular layouts with the words of these drawings.

## Main statements

* `Canon.Skein.RibbonLevel.TurningFamily.exists_isNear_start`,
  `Canon.Skein.RibbonLevel.TurningFamily.exists_isNear_straight`
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold

namespace Canon.Skein.RibbonLevel

open SlicedTangle RibbonGraphCategory

universe u v

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane} {T T' : SkeinDiagram X Y}

namespace TurningFamily

variable (F : TurningFamily T T') (S : F.graph.Shelling) {g : ℝ → TurningTime} (hg : Continuous g)
  {s : ℝ} {d : SlicedTangle V (CouponColour V) (rowEnds X) (rowEnds Y)}
  (hX : IsRow X) (hY : IsRow Y)
include hX hY

/-- Where a turning family shows a drawing between rows, fine polygons have its word. -/
theorem exists_isNear_of_shows {P : SpacePicture V (CouponColour V)}
    (hP : (S.family g hg).Shows s P) (hd : IsDrawing P d) :
    ∀ᶠ N in atTop, ∀ η > 0, ∃ L, ((S.family g hg).polygon N s).IsNear L η ∧ L.IsRegular ∧
      WordIsotopic (rowEnds X) (rowEnds Y) L.word d.slices := by
  have hadm := Strands.Family.eventually_isAdmissible
    (F := S.family (fun _ => g s) continuous_const) fun u _ => S.isRibbon_family continuous_const u
  have h := Strands.Family.exists_isNear_word (S.isRibbon_family hg s)
    (hadm.mono fun N ⟨η, hη, hA⟩ =>
      ⟨η, hη, fun L hL => (hA 0 (left_mem_Icc.2 zero_le_one) L hL).1⟩)
    hP hd.2.1 hX.1.injective hY.1.injective
  filter_upwards [h] with N hN η hη
  obtain ⟨L, hL, hreg, hw⟩ := hN η hη
  exact ⟨L, hL, hreg, hw.cast (levelEnds_objectLevel hX) (levelEnds_objectLevel hY)⟩

/-- At its beginning fine polygons have the word of the first drawing. -/
theorem exists_isNear_start (hs : g s = .inl 0) (hd : IsDrawing (T.picture.map cubePoint) d) :
    ∀ᶠ N in atTop, ∀ η > 0, ∃ L, ((S.family g hg).polygon N s).IsNear L η ∧ L.IsRegular ∧
      WordIsotopic (rowEnds X) (rowEnds Y) L.word d.slices :=
  exists_isNear_of_shows F S hg hX hY (shows_start F S hg hs hd) hd

/-- At the separate time fine polygons have the word of the second drawing. -/
theorem exists_isNear_straight (hs : g s = .inr ())
    (hd : IsDrawing (T'.picture.map cubePoint) d) :
    ∀ᶠ N in atTop, ∀ η > 0, ∃ L, ((S.family g hg).polygon N s).IsNear L η ∧ L.IsRegular ∧
      WordIsotopic (rowEnds X) (rowEnds Y) L.word d.slices :=
  exists_isNear_of_shows F S hg hX hY (shows_straight F S hg hs hd) hd

end TurningFamily

end Canon.Skein.RibbonLevel

end
