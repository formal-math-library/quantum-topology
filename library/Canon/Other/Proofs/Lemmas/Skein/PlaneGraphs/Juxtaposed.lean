import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.JuxtaposedColumn
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.LineSlide

/-!
# Juxtaposition of classes of ribbon graphs over the plane

Juxtaposed objects are placed by the two squeezes, juxtaposed diagrams exist, and their class
depends only on the classes of the two diagrams. This gives the juxtaposition of morphisms, which
of slid diagrams is the slide with one more summand.

## Main definitions

* `Canon.RibbonIsotopyCategory.juxtaposeHom`: the juxtaposition of two morphisms.
* `Canon.SkeinObject.noPoints`: the object without points.

## Main results

* `Canon.RibbonIsotopyCategory.juxtaposeHom_mk`: the class of any juxtaposed diagram.
* `Canon.RibbonIsotopyCategory.juxtaposeHom_slide_right`,
  `Canon.RibbonIsotopyCategory.juxtaposeHom_slide_left`.
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff
open Canon.Skein Canon.Skein.PlaneGraphs

namespace Canon

universe u v

namespace Skein.RibbonPicture

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The last picture and the others. -/
lemma iUnion_fin_last {n : ℕ} (P : Fin (n + 1) → RibbonPicture κ Coupon I M) :
    iUnion P = (iUnion fun j : Fin n => P j.castSucc).union (P (Fin.last n)) := by
  refine Prod.ext ?_ ?_ <;> ext d <;>
    simp only [iUnion, RibbonPicture.union, ribbons, coupons, mem_iUnion, mem_union,
      Fin.exists_fin_succ']

end Skein.RibbonPicture

variable {V : Type u}

/-- The object without points. -/
def SkeinObject.noPoints (V : Type u) : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2)) where
  size := 0
  point := Fin.elim0
  injective_proj i := i.elim0
  framing_ne_zero i := i.elim0
  colour := Fin.elim0
  upward := Fin.elim0

/-- There is nothing over no points. -/
lemma SkeinObject.column_noPoints {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type v}
    (J : Set ℝ) : (SkeinObject.noPoints V).column Coupon J = (∅, ∅) :=
  Prod.ext (eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0) rfl

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The lines over two juxtaposed objects are those over each, squeezed. -/
lemma SkeinObject.column_juxtapose_squeeze
    (X Y : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (J : Set ℝ) :
    (X.juxtapose Y).column (CouponColour V) J =
      ((X.column (CouponColour V) J).map (Prod.map (squeezePlane false) id)).union
        ((Y.column (CouponColour V) J).map (Prod.map (squeezePlane true) id)) :=
  let hM := fun b => (LineConfiguration.arrangement (fun _ : ℝ => LineConfiguration.half b)
    (LineConfiguration.isSmoothFamily_const _)).isImmersionFamily 0
  X.column_juxtapose Y (hM false) (hM true) (q := (0 : ℝ)) rfl rfl J

namespace Skein.PlaneGraphs.LineConfiguration

variable {n : ℕ} {c d : LineConfiguration n}

/-- Two juxtaposed objects are placed by the squeezes. -/
lemma isArranged_halves (X : Fin 2 → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    halves.IsArranged X ((X 0).juxtapose (X 1)) := fun J => by
  rw [SkeinObject.column_juxtapose_squeeze, RibbonPicture.iUnion_two]
  rfl

/-- A placed object next to one on its right. -/
lemma IsArranged.appendRight {X : Fin (n + 1) → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
    {Z : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
    (h : c.IsArranged (fun j => X j.castSucc) Z) :
    c.appendRight.IsArranged X (Z.juxtapose (X (Fin.last n))) := fun J => by
  rw [SkeinObject.column_juxtapose_squeeze, h J, RibbonPicture.map_iUnion,
    RibbonPicture.iUnion_fin_last]
  refine congrArg₂ RibbonPicture.union (congrArg _ (funext fun j => ?_)) ?_
  · rw [squeezePlane_eq_productMap, map_map_productMap _ (contDiff_halfLine _) (c.contDiff_line j)]
    simp [map, LineConfiguration.appendRight]
  · simp [map, LineConfiguration.appendRight, squeezePlane_eq_productMap]

/-- A placed object next to one on its left. -/
lemma IsArranged.prependLeft {X : Fin (n + 1) → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
    {Z : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
    (h : c.IsArranged (fun j => X j.succ) Z) :
    c.prependLeft.IsArranged X ((X 0).juxtapose Z) := fun J => by
  rw [SkeinObject.column_juxtapose_squeeze, h J, RibbonPicture.map_iUnion,
    RibbonPicture.iUnion_fin_succ]
  refine congrArg₂ RibbonPicture.union ?_ (congrArg _ (funext fun j => ?_))
  · simp [map, LineConfiguration.prependLeft, squeezePlane_eq_productMap]
  · rw [squeezePlane_eq_productMap, map_map_productMap _ (contDiff_halfLine _) (c.contDiff_line j)]
    simp [map, LineConfiguration.prependLeft]

end Skein.PlaneGraphs.LineConfiguration

open Skein.PlaneGraphs.LineConfiguration

variable {X Y Z X' Y' Z' : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}

/-- Any two diagrams can be juxtaposed. -/
theorem SkeinDiagram.exists_isJuxtaposed (T : SkeinDiagram X Y) (T' : SkeinDiagram X' Y') :
    ∃ U, T.IsJuxtaposed T' U := by
  obtain ⟨U, hU⟩ := exists_picture (isArranged_halves ![X, X']) (isArranged_halves ![Y, Y'])
    (Fin.cases T (Fin.cases T' fun i => i.elim0))
  exact ⟨U, hU.trans (RibbonPicture.iUnion_two _)⟩


namespace RibbonIsotopyCategory

/-- A functor on words of diagrams takes the word of one diagram to the value of the diagram. -/
lemma lift_map_pathOf {C : Type*} [Category C]
    (φ : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ⥤q C) (T : SkeinDiagram X Y) :
    (Paths.lift φ).map (SkeinDiagram.pathOf T) = φ.map T :=
  Category.id_comp _

/-- A juxtaposed diagram has the class of the two diagrams placed by the squeezes. -/
lemma mk_eq_slide_of_isJuxtaposed {T : SkeinDiagram X Y} {T' : SkeinDiagram X' Y'}
    {U : SkeinDiagram (X.juxtapose X') (Y.juxtapose Y')} (hU : T.IsJuxtaposed T' U) :
    mk U = slide halves halves (isArranged_halves ![X, X']) (isArranged_halves ![Y, Y'])
      (Fin.cases T (Fin.cases T' fun i => i.elim0)) := by
  refine mk_eq_slide_self _ _ (hU.trans ?_)
  exact Eq.symm ((RibbonPicture.iUnion_two _).trans rfl)

variable (X') in
/-- Juxtaposition with the lines over `X'` on the right. -/
def juxtaposeRight : RibbonIsotopyCategory V (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ⥤
    RibbonIsotopyCategory V (𝓡 2) (EuclideanSpace ℝ (Fin 2)) :=
  CategoryTheory.Quotient.lift _ (Paths.lift
    { obj := fun X => obj (X.juxtapose X')
      map := fun {X Y} T => slide halves halves (isArranged_halves ![X, X'])
        (isArranged_halves ![Y, X']) (Fin.cases T (Fin.cases (.lines X') fun i => i.elim0)) }) (by
    rintro _ _ _ _ h
    cases h with
    | isotopy h =>
      simp only [lift_map_pathOf]
      exact slide_congr _ _ (Fin.cases h (Fin.cases (.refl _) fun i => i.elim0))
    | stack h =>
      simp only [lift_map_pathOf, Functor.map_comp]
      exact slide_comp _ _ _ (Fin.cases h
        (Fin.cases (SkeinDiagram.isStack_lines X') fun i => i.elim0))
    | identity h =>
      simp only [lift_map_pathOf, CategoryTheory.Functor.map_id]
      exact slide_eq_id _
        (Fin.cases h (Fin.cases (SkeinDiagram.isVerticalLines_lines X') fun i => i.elim0)))

variable (X) in
/-- Juxtaposition with the lines over `X` on the left. -/
def juxtaposeLeft : RibbonIsotopyCategory V (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ⥤
    RibbonIsotopyCategory V (𝓡 2) (EuclideanSpace ℝ (Fin 2)) :=
  CategoryTheory.Quotient.lift _ (Paths.lift
    { obj := fun X' => obj (X.juxtapose X')
      map := fun {X' Y'} T => slide halves halves (isArranged_halves ![X, X'])
        (isArranged_halves ![X, Y']) (Fin.cases (.lines X) (Fin.cases T fun i => i.elim0)) }) (by
    rintro _ _ _ _ h
    cases h with
    | isotopy h =>
      simp only [lift_map_pathOf]
      exact slide_congr _ _ (Fin.cases (.refl _) (Fin.cases h fun i => i.elim0))
    | stack h =>
      simp only [lift_map_pathOf, Functor.map_comp]
      exact slide_comp _ _ _ (Fin.cases (SkeinDiagram.isStack_lines X)
        (Fin.cases h fun i => i.elim0))
    | identity h =>
      simp only [lift_map_pathOf, CategoryTheory.Functor.map_id]
      exact slide_eq_id _
        (Fin.cases (SkeinDiagram.isVerticalLines_lines X) (Fin.cases h fun i => i.elim0)))

/-- Two diagrams side by side are the first beside lines followed by lines beside the second. -/
lemma slide_halves_eq_comp (T : SkeinDiagram X Y) (T' : SkeinDiagram X' Y') :
    slide halves halves (isArranged_halves ![X, X']) (isArranged_halves ![Y, Y'])
        (Fin.cases T (Fin.cases T' fun i => i.elim0)) =
      (juxtaposeRight X').map (mk T) ≫ (juxtaposeLeft Y).map (mk T') := by
  obtain ⟨U, hU, hst⟩ := T.exists_isIsotopic_isStack_lines
  obtain ⟨U', hU', hst'⟩ := T'.exists_isIsotopic_lines_isStack
  have h := slide_comp (c := halves) (d := halves) (e := halves)
    (isArranged_halves ![X, X']) (isArranged_halves ![Y, X']) (isArranged_halves ![Y, Y'])
    (T := Fin.cases T (Fin.cases (.lines X') fun i => i.elim0))
    (T' := Fin.cases (.lines Y) (Fin.cases T' fun i => i.elim0))
    (U := Fin.cases U (Fin.cases U' fun i => i.elim0))
    (Fin.cases hst (Fin.cases hst' fun i => i.elim0))
  refine (slide_congr _ _ ?_).trans h.symm |>.trans ?_
  · exact Fin.cases hU (Fin.cases hU' fun i => i.elim0)
  · exact congrArg₂ CategoryStruct.comp (Category.id_comp _).symm (Category.id_comp _).symm

/-- Two morphisms side by side: the class of diagrams of theirs squeezed onto the two halves. -/
def juxtaposeHom (f : obj X ⟶ obj Y) (g : obj X' ⟶ obj Y') :
    obj (X.juxtapose X') ⟶ obj (Y.juxtapose Y') :=
  mk (SkeinDiagram.exists_isJuxtaposed
      (exists_mk_eq f : ∃ T : SkeinDiagram X Y, mk T = f).choose
      (exists_mk_eq g : ∃ T' : SkeinDiagram X' Y', mk T' = g).choose :
    ∃ U, (exists_mk_eq f).choose.IsJuxtaposed (exists_mk_eq g).choose U).choose

/-- The class of any juxtaposed diagram is the juxtaposition of the classes. -/
theorem juxtaposeHom_mk {T : SkeinDiagram X Y} {T' : SkeinDiagram X' Y'}
    {U : SkeinDiagram (X.juxtapose X') (Y.juxtapose Y')} (hU : T.IsJuxtaposed T' U) :
    juxtaposeHom (mk T) (mk T') = mk U := by
  rw [mk_eq_slide_of_isJuxtaposed hU, juxtaposeHom, mk_eq_slide_of_isJuxtaposed
      (SkeinDiagram.exists_isJuxtaposed _ _).choose_spec, slide_halves_eq_comp,
    slide_halves_eq_comp, (exists_mk_eq (mk T)).choose_spec, (exists_mk_eq (mk T')).choose_spec]

/-- Placed diagrams are juxtaposed classes. -/
theorem juxtaposeHom_slide_halves {A B : Fin 2 → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
    (T : ∀ j, SkeinDiagram (A j) (B j)) :
    juxtaposeHom (mk (T 0)) (mk (T 1)) =
      slide halves halves (isArranged_halves A) (isArranged_halves B) T := by
  obtain ⟨U, hU⟩ := exists_picture (isArranged_halves A) (isArranged_halves B) T
  rw [juxtaposeHom_mk (U := U) (hU.trans (RibbonPicture.iUnion_two _)), mk_eq_slide_self _ _ hU]

variable {n : ℕ} {c d : LineConfiguration n}
  {A B : Fin (n + 1) → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
  {P W : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}

/-- A slide beside a diagram on its right is a slide of one more summand. -/
theorem juxtaposeHom_slide_right (hP : c.IsArranged (fun j => A j.castSucc) P)
    (hW : d.IsArranged (fun j => B j.castSucc) W) (T : ∀ j, SkeinDiagram (A j) (B j)) :
    juxtaposeHom (slide c d hP hW fun j => T j.castSucc) (mk (T (Fin.last n))) =
      slide c.appendRight d.appendRight hP.appendRight hW.appendRight T := by
  obtain ⟨U, hU⟩ := Arrangement.exists_isMoved
    (isPath_arrangement (hu := (isSmoothFamily_const c).mix (isSmoothFamily_const d) contDiff_id)
      isHeightPath_riseTime) (hP.at_eq (mix_zero c d)) (hW.at_eq (mix_one c d))
      fun j => T j.castSucc
  obtain ⟨J, hJ⟩ := U.exists_isJuxtaposed (T (Fin.last n))
  let u : ℝ → LineConfiguration (n + 1) := fun s => (c.mix d s).appendRight
  have hu : IsSmoothFamily u :=
    ((isSmoothFamily_const c).mix (isSmoothFamily_const d) contDiff_id).appendRight
  have hP' : (arrangement u hu).IsArranged 0 A (P.juxtapose (A (Fin.last n))) :=
    hP.appendRight.at_eq (by simp [u])
  have hW' : (arrangement u hu).IsArranged 1 B (W.juxtapose (B (Fin.last n))) :=
    hW.appendRight.at_eq (by simp [u])
  rw [slide, ← Arrangement.mk_eq_move _ _ _ hU, juxtaposeHom_mk hJ,
    ← move_eq_slide (isPath_arrangement (hu := hu) isHeightPath_riseTime) (by simp [u])
      (by simp [u]) hP.appendRight hW.appendRight hP' hW']
  refine Arrangement.mk_eq_move _ _ _ (hJ.trans ?_)
  rw [hU, RibbonPicture.map_iUnion, RibbonPicture.iUnion_fin_last]
  refine congrArg₂ RibbonPicture.union (congrArg _ (funext fun j => ?_)) ?_
  · refine (RibbonPicture.map_map _ ((contMDiff_heightMap ((arrangement _ _).isImmersionFamily _)
      isHeightPath_riseTime.smooth).mdifferentiable (by simp))
      (mdifferentiable_prodMap_productMap (contDiff_halfLine false))).trans
      (congrArg (fun g => RibbonPicture.map g (T j.castSucc).picture) (funext fun z => ?_))
    refine Prod.ext (PiLp.ext fun l => ?_) rfl
    fin_cases l <;> simp [heightMap, arrangement, u, LineConfiguration.appendRight,
      Function.comp_def]
  · refine congrArg (fun g => RibbonPicture.map g (T (Fin.last n)).picture) (funext fun z => ?_)
    refine Prod.ext (PiLp.ext fun l => ?_) rfl
    fin_cases l <;> simp [heightMap, arrangement, u, LineConfiguration.appendRight,
      squeezePlane_eq_productMap]

/-- A slide beside a diagram on its left is a slide of one more summand. -/
theorem juxtaposeHom_slide_left (hP : c.IsArranged (fun j => A j.succ) P)
    (hW : d.IsArranged (fun j => B j.succ) W) (T : ∀ j, SkeinDiagram (A j) (B j)) :
    juxtaposeHom (mk (T 0)) (slide c d hP hW fun j => T j.succ) =
      slide c.prependLeft d.prependLeft hP.prependLeft hW.prependLeft T := by
  obtain ⟨U, hU⟩ := Arrangement.exists_isMoved
    (isPath_arrangement (hu := (isSmoothFamily_const c).mix (isSmoothFamily_const d) contDiff_id)
      isHeightPath_riseTime) (hP.at_eq (mix_zero c d)) (hW.at_eq (mix_one c d))
      fun j => T j.succ
  obtain ⟨J, hJ⟩ := (T 0).exists_isJuxtaposed U
  let u : ℝ → LineConfiguration (n + 1) := fun s => (c.mix d s).prependLeft
  have hu : IsSmoothFamily u :=
    ((isSmoothFamily_const c).mix (isSmoothFamily_const d) contDiff_id).prependLeft
  have hP' : (arrangement u hu).IsArranged 0 A ((A 0).juxtapose P) :=
    hP.prependLeft.at_eq (by simp [u])
  have hW' : (arrangement u hu).IsArranged 1 B ((B 0).juxtapose W) :=
    hW.prependLeft.at_eq (by simp [u])
  rw [slide, ← Arrangement.mk_eq_move _ _ _ hU, juxtaposeHom_mk hJ,
    ← move_eq_slide (isPath_arrangement (hu := hu) isHeightPath_riseTime) (by simp [u])
      (by simp [u]) hP.prependLeft hW.prependLeft hP' hW']
  refine Arrangement.mk_eq_move _ _ _ (hJ.trans ?_)
  rw [hU, RibbonPicture.map_iUnion, RibbonPicture.iUnion_fin_succ]
  refine congrArg₂ RibbonPicture.union ?_ (congrArg _ (funext fun j => ?_))
  · refine congrArg (fun g => RibbonPicture.map g (T 0).picture) (funext fun z => ?_)
    refine Prod.ext (PiLp.ext fun l => ?_) rfl
    fin_cases l <;> simp [heightMap, arrangement, u, LineConfiguration.prependLeft,
      squeezePlane_eq_productMap]
  · refine (RibbonPicture.map_map _ ((contMDiff_heightMap ((arrangement _ _).isImmersionFamily _)
      isHeightPath_riseTime.smooth).mdifferentiable (by simp))
      (mdifferentiable_prodMap_productMap (contDiff_halfLine true))).trans
      (congrArg (fun g => RibbonPicture.map g (T j.succ).picture) (funext fun z => ?_))
    refine Prod.ext (PiLp.ext fun l => ?_) rfl
    fin_cases l <;> simp [heightMap, arrangement, u, LineConfiguration.prependLeft,
      Function.comp_def]

end RibbonIsotopyCategory

end Canon

end
