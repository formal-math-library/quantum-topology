/-
Labelled pins as marked spaces over the pinned space.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.MapFunctor
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.LabelledPins
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedFaithful

/-!
# Pins along a family of objects

The pins with labels in a family `o` of objects are marked by the labels, and forgetting the
labels is a map of marked spaces with the map `o` of marks. Over fixed labels it is an inclusion
of path components, so it is bijective on cells between two arrows with the same labels.

## Main definitions and results

* `BraidedDualizability.FramedPart.labelMark`, `isMarked_labelledPins`, `labelsMarkMap`
* `BraidedDualizability.FramedPart.bijective_mapπ₀_labelsToMarks`,
  `bijective_cell_labelsMarkMap`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismProgram.Noncompact

noncomputable section

namespace BraidedDualizability.FramedPart

section Restrict

variable {A B B' C : SimplicialObject SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {g' : B' ⟶ C}
  {β : B' ⟶ B}

/-- The map of homotopy fibre products along a map of the second spaces over the base. -/
abbrev restrictSnd (f : A ⟶ C) (e : g' ≫ 𝟙 C = β ≫ g) :
    hoPullbackFunctor f g' ⟶ hoPullbackFunctor f g :=
  hoPullbackFunctor.map (𝟙 A) β (𝟙 C) ((Category.comp_id f).trans (Category.id_comp f).symm) e

/-- A point over the image of a component inclusion lies in the image. -/
theorem mem_range_restrictSnd (hβ : ∀ l, IsComponentInclusion (β.app l))
    (e : g' ≫ 𝟙 C = β ≫ g) {l : SimplexCategoryᵒᵖ}
    (w : ((hoPullbackFunctor f g).obj l) _⦋0⦌)
    (hw : ((hoPullbackFunctor.snd f g).app l).app (op ⦋0⦌) w ∈
      Set.range ((β.app l).app (op ⦋0⦌))) :
    w ∈ Set.range (((restrictSnd f e).app l).app (op ⦋0⦌)) := by
  obtain ⟨k, hk⟩ := IsComponentInclusion.exists_lift_hoPullback
    (.of_isIso (𝟙 (A.obj l))) (hβ l) (.of_isIso (𝟙 (C.obj l)))
    (congrArg (fun t => t.app l) ((Category.comp_id f).trans (Category.id_comp f).symm))
    (congrArg (fun t => t.app l) e) (SSet.yonedaEquiv.symm w) (fun t => ⟨_, rfl⟩)
    (fun t => by
      erw [symm_comp_eq_const]
      exact (const_app_vertex _ t).symm ▸ hw)
  exact ⟨SSet.yonedaEquiv k, (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hk).trans (Equiv.apply_symm_apply _ _))⟩

/-- **Restriction to one value.** Where the image is cut out by a map to a constant discrete
space, restriction is bijective on classes of arrows. -/
theorem bijective_mapπ₀_restrictSnd (sA : IsSegalSpace A) (sB : IsSegalSpace B)
    (sC : IsSegalSpace C) (hβ : ∀ l, IsComponentInclusion (β.app l))
    (e : g' ≫ 𝟙 C = β ≫ g) {T : Type u} (ρ : B ⟶ discreteSpace T) {t : T}
    (hρ : ∀ w : (B _⦋1⦌) _⦋0⦌, (ρ.app (op ⦋1⦌)).app (op ⦋0⦌) w = t →
      w ∈ Set.range ((β.app (op ⦋1⦌)).app (op ⦋0⦌)))
    (x y : ((hoPullbackFunctor f g') _⦋0⦌) _⦋0⦌)
    (hx : ((hoPullbackFunctor.snd f g ≫ ρ).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((restrictSnd f e).app (op ⦋0⦌)).app (op ⦋0⦌) x) = t) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map (restrictSnd f e) x y)) := by
  have hu : ∀ l, IsComponentInclusion ((restrictSnd f e).app l) := fun l =>
    (IsComponentInclusion.of_isIso (𝟙 (A.obj l))).hoPullback_map (hβ l)
      (.of_isIso (𝟙 (C.obj l)))
      (congrArg (fun s => s.app l) ((Category.comp_id f).trans (Category.id_comp f).symm))
      (congrArg (fun s => s.app l) e)
  have sX := isSegalSpace_hoPullbackFunctor f g sA sC sB
  have := kanComplex_mapSpace (fun n => sX.kanComplex_obj (op ⦋n⦌))
    (((restrictSnd f e).app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (((restrictSnd f e).app (op ⦋0⦌)).app (op ⦋0⦌) y)
  refine ⟨injective_mapπ₀_of_componentInclusion (isComponentInclusion_mapSpace_map hu x y),
    fun c => ?_⟩
  obtain ⟨s, rfl⟩ := c.mk_surjective
  refine exists_mapπ₀_eq hu s (mem_range_restrictSnd hβ e _ (hρ _ ?_))
  let ρ' := hoPullbackFunctor.snd f g ≫ ρ
  let w := (hoPullback.fst _ _).app (op ⦋0⦌) s
  have hs : SSet.π₀.mk (edgeSource (hoPullbackFunctor f g) w) =
      SSet.π₀.mk (((restrictSnd f e).app (op ⦋0⦌)).app (op ⦋0⦌) x) := by
    refine (π₀_mk_app_eq (fst _ _) (π₀_fst_eq_π₀_snd s)).trans ?_
    rw [← NatTrans.comp_app_apply, lift_fst]
    exact congrArg SSet.π₀.mk (const_app_vertex _ _)
  obtain ⟨d⟩ : Nonempty (SSet.Edge (X := (discreteSpace T).obj (op ⦋0⦌))
      ((ρ'.app (op ⦋0⦌)).app (op ⦋0⦌) (edgeSource (hoPullbackFunctor f g) w))
      ((ρ'.app (op ⦋0⦌)).app (op ⦋0⦌) (((restrictSnd f e).app (op ⦋0⦌)).app (op ⦋0⦌) x))) :=
    have : SSet.KanComplex ((discreteSpace T).obj (op ⦋0⦌)) := discrete_kanComplex T
    nonempty_edge_of_π₀_mk_eq _ (π₀_mk_app_eq (ρ'.app (op ⦋0⦌)) hs)
  have hw : (ρ'.app (op ⦋0⦌)).app (op ⦋0⦌) (edgeSource (hoPullbackFunctor f g) w) =
      (ρ'.app (op ⦋1⦌)).app (op ⦋0⦌) w :=
    congrArg (fun k => k.app (op ⦋0⦌) w)
      (ρ'.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
  exact hw.symm.trans ((d.src_eq.symm.trans d.tgt_eq).trans hx)

end Restrict

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u} {o : S → levelPoint Y 0}

variable (o) in
/-- The marks of labelled pins are their labels. -/
def labelMark : (labelledPins o) _⦋0⦌ ⟶ discreteSpace S where
  app _ := hoPullback.snd _ _ ≫ vertexPower.π (op ⦋0⦌) _ (0 : Fin 1)
  naturality _ _ θ := (congrArg (· ≫ vertexPower.π (op ⦋0⦌) _ (0 : Fin 1))
    (hoPullback.map_snd _ _ _ (((vertexLeg Y).app (op ⦋0⦌)).naturality θ).symm
      (((labelLeg o).app (op ⦋0⦌)).naturality θ).symm)).trans rfl

variable (hr : ∀ a, IsSegalSpace (Y.obj a))
  (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hr hc in
/-- **Labelled pins of a Segal space in both directions are marked by their labels.** -/
theorem isMarked_labelledPins : IsMarked (labelMark o) where
  row a := isSegalSpace_labelledPins_row hr a
  column b :=
    have : SSet.KanComplex ((Y _⦋0⦌).obj b) := (hr (op ⦋0⦌)).kanComplex_obj b
    have : SSet.KanComplex (discrete.obj S) := discrete_kanComplex _
    isSegalSpace_hoPullbackFunctor (Functor.whiskerRight (vertexLeg Y) ((evaluation _ _).obj b))
      (Functor.whiskerRight (labelLeg o) ((evaluation _ _).obj b)) (hc b)
      (isSegalSpace_vertexPower_flip_obj ((Y _⦋0⦌).obj b))
      (isSegalSpace_vertexPower_flip_obj (discrete.obj S))
  mark b := by
    have : SSet.KanComplex ((Y _⦋0⦌).obj b) := (hr (op ⦋0⦌)).kanComplex_obj b
    have : SSet.KanComplex (discrete.obj S) := discrete_kanComplex _
    have := kanComplex_vertexPower (op ⦋0⦌) ((Y _⦋0⦌).obj b)
    have := kanComplex_vertexPower (op ⦋0⦌) (discrete.obj S)
    have : IsIso (((vertexLeg Y).app (op ⦋0⦌)).app b) := by
      have h : (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app b = 𝟙 _ := by
        rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
        rfl
      refine ⟨vertexPower.π (op ⦋0⦌) _ (0 : Fin 1), h, vertexPower.hom_ext fun v => ?_⟩
      obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact ((congrArg (vertexPower.π (op ⦋0⦌) _ (0 : Fin 1) ≫ ·) h).trans
        (Category.comp_id _)).trans (Category.id_comp _).symm
    refine (isWeakEquivalence_hoPullback_snd_of_isIso _ _).comp ?_
    have : IsIso (vertexPower.π (op ⦋0⦌) ((discreteSpace S).obj b) (0 : Fin 1)) :=
      ⟨vertexPower.lift _ fun _ => 𝟙 _, vertexPower.hom_ext fun v => by
        obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl, rfl⟩
    exact isWeakEquivalence_of_isIso _

variable (o) in
/-- **Labels give marks, as a map of marked spaces.** -/
def labelsMarkMap :
    MarkMap (isMarked_labelledPins (o := o) hr hc) (isMarked_pinned hr hc) where
  space := labelsToMarks o
  marks := o
  markOf_mapPoint x := congrFun (congrArg (fun t => t.app (op ⦋0⦌) x) (hoPullback.map_snd _ _ _
    (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌))
      (by simp : vertexLeg Y ≫ 𝟙 _ = 𝟙 _ ≫ vertexLeg Y))
    (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌))
      (Category.comp_id (labelLeg o))))) (0 : Fin 1)

include hr in
/-- **Forgetting labels is bijective on classes of arrows between points with the same
labels.** -/
theorem bijective_mapπ₀_labelsToMarks (a : SimplexCategoryᵒᵖ)
    (x y : (((labelledPins o).obj a).obj (op ⦋0⦌)) _⦋0⦌) (h : labelsOf x = labelsOf y) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map ((labelsToMarks o).app a) x y)) := by
  let f := (vertexLeg Y).app a
  let G := (labelLeg o).app a
  let M := (markLeg Y).app a
  let l := labelsOf x
  -- the family with the one value `l`
  let β : discreteSpace PUnit.{u + 1} ⟶ (vertexRows (discreteSpace S)).obj a :=
    { app := fun _ => { app := fun _ => ↾fun _ => l } }
  let β' := β ≫ (labelRows o).app a
  have hβ : ∀ b, IsComponentInclusion (β.app b) := fun _ =>
    { injective := fun _ _ _ _ => rfl, mem_range := fun _ _ ⟨p, hp⟩ => ⟨p, hp⟩ }
  have hβ' : ∀ b, IsComponentInclusion (β'.app b) := fun _ =>
    { injective := fun _ _ _ _ => rfl, mem_range := fun _ _ ⟨p, hp⟩ => ⟨p, hp⟩ }
  have e : (β ≫ G) ≫ 𝟙 _ = β ≫ G := Category.comp_id _
  have e' : (β ≫ G) ≫ 𝟙 _ = β' ≫ M := (Category.comp_id _).trans rfl
  have hS := fun T : Type u => isSegalSpace_comp_vertexPower_obj (isSegalSpace_discreteSpace T) a
  have hY := isSegalSpace_comp_vertexPower_obj (hr (op ⦋0⦌)) a
  obtain ⟨x₀, hx₀⟩ : x ∈ Set.range (((restrictSnd f e).app (op ⦋0⦌)).app (op ⦋0⦌)) :=
    mem_range_restrictSnd hβ e x ⟨PUnit.unit, rfl⟩
  obtain ⟨y₀, hy₀⟩ : y ∈ Set.range (((restrictSnd f e).app (op ⦋0⦌)).app (op ⦋0⦌)) :=
    mem_range_restrictSnd hβ e y ⟨PUnit.unit, h⟩
  let ρ (T : Type u) : (vertexRows (discreteSpace T)).obj a ⟶
      discreteSpace (Fin (a.unop.len + 1) → T) :=
    { app := fun _ => { app := fun _ => ↾fun p => p } }
  let v : hoPullbackFunctor f G ⟶ hoPullbackFunctor f M := (labelsToMarks o).app a
  have hv : restrictSnd f e ≫ v = restrictSnd f e' := by
    refine (hoPullbackFunctor.map_comp (𝟙 (Y.obj a)) β (𝟙 _) _ e (𝟙 _) ((labelRows o).app a)
      (𝟙 _) ((Category.comp_id f).trans (Category.id_comp f).symm) (Category.comp_id G)).trans ?_
    exact hoPullbackFunctor.map_congr _ _ (Category.id_comp _) rfl (Category.id_comp _)
  have h₁ := bijective_mapπ₀_restrictSnd (hr a) (hS S) hY hβ e (ρ S) (t := l)
    (fun w hw => ⟨PUnit.unit, hw.symm⟩) x₀ y₀ (congrArg labelsOf hx₀)
  have h₂ := bijective_mapπ₀_restrictSnd (hr a) (hS _) hY hβ' e' (ρ (levelPoint Y 0))
    (t := fun v => o (l v)) (fun w hw => ⟨PUnit.unit, hw.symm⟩) x₀ y₀
    (congrArg (fun t => t.app (op ⦋0⦌) x₀) (hoPullback.map_snd _ _ _
      (congrArg (fun t => t.app (op ⦋0⦌)) ((Category.comp_id f).trans (Category.id_comp f).symm))
      (congrArg (fun t => t.app (op ⦋0⦌)) e')))
  replace h₂ := (congrArg (fun u => Function.Bijective (SSet.mapπ₀ (mapSpace.map u x₀ y₀))) hv).mpr
    h₂
  rw [← mapSpace.map_comp] at h₂
  have h₃ := (Function.Bijective.of_comp_iff _ h₁).1
    ((congrArg Function.Bijective (funext fun c => (SSet.mapπ₀_comp_apply _ _ c).symm)).mpr h₂)
  rw [← hx₀, ← hy₀]
  exact h₃

/-- The labels of an arrow between two marks. -/
theorem labelsOf_edge {s t : MarkedBicat (isMarked_labelledPins (o := o) hr hc)}
    (k : MarkedArr (isMarked_labelledPins (o := o) hr hc) s t) :
    labelsOf k.edge = ![s.mark, t.mark] := by
  have key : ∀ θ : ⦋0⦌ ⟶ ⦋1⦌, markOf (labelMark o) (levelMap θ k.edge) =
      labelsOf k.edge (θ.toOrderHom 0) := fun θ =>
    congrFun (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) k.edge)
      ((labelsLeg o).naturality θ.op)) (0 : Fin 1)
  funext v
  fin_cases v
  · exact (key (SimplexCategory.δ 1)).symm.trans k.start_eq
  · exact (key (SimplexCategory.δ 0)).symm.trans k.end_eq

/-- **Forgetting labels is bijective on cells between any two arrows.** -/
theorem bijective_cell_labelsMarkMap {s t : MarkedBicat (isMarked_labelledPins (o := o) hr hc)}
    (p q : MarkedArr (isMarked_labelledPins (o := o) hr hc) s t) :
    Function.Bijective fun α : p.point ⟶ q.point => (labelsMarkMap o hr hc).cell α :=
  bijective_mapπ₀_labelsToMarks hr (op ⦋1⦌) p.edge q.edge
    ((labelsOf_edge hr hc p).trans (labelsOf_edge hr hc q).symm)

end BraidedDualizability.FramedPart
