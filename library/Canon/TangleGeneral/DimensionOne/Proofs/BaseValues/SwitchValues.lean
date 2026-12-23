import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.SimplexValues
import Canon.TangleGeneral.Values.Proofs.Pointed.EndPlane

/-!
# A configuration switched on at one time

A configuration at a multi-index gives, on the faces which stay at the second index of time, stay
away from it or are constant in a direction of space, the map which is the configuration on the
first and empty on the others.  So the maps out of configurations constant at an object on the
empty ones restrict to maps out of these faces constant at the object on those where it is empty.

## Main definitions

* `TangleGeneral.DimensionOne.switchPart R`, `switchEmpty R`: the faces and the empty ones.
* `TangleGeneral.DimensionOne.switchMap z`: **the switched configuration.**
* `TangleGeneral.DimensionOne.switchValue`: the restriction along it.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherBord HigherTangle
open Canon (mapSpace)
open TangleGeneral.Values (IsConstant)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}
  {R : Fin (k + (0 + 1)) → SimplexCategory} {J J' : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ}

/-- A face stays at the second index of time. -/
def IsOn (f : op R ⟶ J) : Prop :=
  ∀ q, ((f.unop (Fin.last (k + 0))).toOrderHom q : ℕ) = 1

/-- A face is constant in a direction of space. -/
def IsSpaceConstant (f : op R ⟶ J) : Prop :=
  ∃ i : Fin (k + 0), IsConstant (f.unop i.castSucc)

/-- A face avoids the second index of time. -/
def IsOff (f : op R ⟶ J) : Prop :=
  ∀ q, ((f.unop (Fin.last (k + 0))).toOrderHom q : ℕ) ≠ 1

/-- Faces of faces at the second index of time are there. -/
theorem IsOn.comp {f : op R ⟶ J} (h : IsOn f) (g : J ⟶ J') : IsOn (f ≫ g) :=
  fun q ↦ h ((g.unop (Fin.last (k + 0))).toOrderHom q)

/-- Faces of faces away from the second index of time are away from it. -/
theorem IsOff.comp {f : op R ⟶ J} (h : IsOff f) (g : J ⟶ J') : IsOff (f ≫ g) :=
  fun q ↦ h ((g.unop (Fin.last (k + 0))).toOrderHom q)

/-- Faces of faces constant in a direction of space are constant there. -/
theorem IsSpaceConstant.comp {f : op R ⟶ J} (h : IsSpaceConstant f) (g : J ⟶ J') :
    IsSpaceConstant (f ≫ g) :=
  h.imp fun i hi p q ↦ hi ((g.unop i.castSucc).toOrderHom p) ((g.unop i.castSucc).toOrderHom q)

variable (R)

/-- The faces at or away from the second index of time, or constant in a direction of space. -/
def switchPart : Local.Sub (mapSpace.corep (op R)) :=
  Local.Sub.ofMem (fun {_ _} f ↦ IsOn f ∨ IsOff f ∨ IsSpaceConstant f) (fun _ _ h ↦ h)
    fun g _ _ h ↦ h.imp (·.comp g) (Or.imp (·.comp g) (·.comp g))

/-- The faces of them away from that index or constant in a direction of space. -/
def switchEmpty : Local.Sub (switchPart R).toDiagram :=
  Local.Sub.ofMem (fun {_ _} f ↦ IsOff f.1 ∨ IsSpaceConstant f.1) (fun _ _ h ↦ h)
    fun g _ _ h ↦ h.imp (·.comp g) (·.comp g)

variable {R} (z : ((timedLabelled a).obj (op R)) _⦋0⦌)

/-- The configuration on the switched faces. -/
def onMap : (switchPart R).toDiagram ⟶ timedLabelled a :=
  (switchPart R).ι ≫ elementPointMap z

/-- The empty configuration on the switched faces. -/
def offMap : (switchPart R).toDiagram ⟶ timedLabelled a :=
  (onMap z ≫ timedIntervals) ≫ timedEmpty a

/-- On a face constant in a direction of space the configuration is empty. -/
theorem onMap_eq_offMap {l : SimplexCategoryᵒᵖ} (f : ((switchPart R).toDiagram.obj J).obj l)
    (h : IsSpaceConstant f.1) :
    ((onMap z).app J).app l f = ((offMap z).app J).app l f := by
  obtain ⟨i, hi⟩ := h
  exact (timedEmpty_timedIntervals _ (reindex_M_eq_empty _ _ i hi)).symm

open scoped Classical in
/-- The value of the switched configuration. -/
def switchAt {l : SimplexCategoryᵒᵖ} (f : ((switchPart R).toDiagram.obj J).obj l) :
    ((timedLabelled a).obj J).obj l :=
  if IsOn f.1 then ((onMap z).app J).app l f else ((offMap z).app J).app l f

/-- At the second index of time the switched configuration is the configuration. -/
theorem switchAt_of_isOn {l : SimplexCategoryᵒᵖ} (f : ((switchPart R).toDiagram.obj J).obj l)
    (h : IsOn f.1) : switchAt z f = ((onMap z).app J).app l f :=
  if_pos h

/-- Away from the second index of time the switched configuration is empty. -/
theorem switchAt_of_empty {l : SimplexCategoryᵒᵖ} (f : ((switchPart R).toDiagram.obj J).obj l)
    (h : IsOff f.1 ∨ IsSpaceConstant f.1) : switchAt z f = ((offMap z).app J).app l f := by
  by_cases hf : IsOn f.1
  · rcases h with h | h
    · exact absurd (hf 0) (h 0)
    · rw [switchAt_of_isOn z f hf, onMap_eq_offMap z f h]
  · exact if_neg hf

/-- The switched configuration is natural in the simplices. -/
theorem switchAt_map {l l' : SimplexCategoryᵒᵖ} (g : l ⟶ l')
    (f : ((switchPart R).toDiagram.obj J).obj l) :
    switchAt z (((switchPart R).toDiagram.obj J).map g f) =
      ((timedLabelled a).obj J).map g (switchAt z f) := by
  have key : ∀ m : (switchPart R).toDiagram ⟶ timedLabelled a,
      (m.app J).app l' (((switchPart R).toDiagram.obj J).map g f) =
        ((timedLabelled a).obj J).map g ((m.app J).app l f) := fun m ↦
    NatTrans.naturality_apply (m.app J) g f
  by_cases h : IsOn f.1
  · refine (switchAt_of_isOn z (((switchPart R).toDiagram.obj J).map g f) h).trans ?_
    rw [switchAt_of_isOn z f h]
    exact key (onMap z)
  · have h' : IsOff f.1 ∨ IsSpaceConstant f.1 := f.2.resolve_left h
    refine (switchAt_of_empty z (((switchPart R).toDiagram.obj J).map g f) h').trans ?_
    rw [switchAt_of_empty z f h']
    exact key (offMap z)

/-- The switched configuration is natural in the faces. -/
theorem switchAt_face {l : SimplexCategoryᵒᵖ} (g : J ⟶ J')
    (f : ((switchPart R).toDiagram.obj J).obj l) :
    switchAt z (((switchPart R).toDiagram.map g).app l f) =
      ((timedLabelled a).map g).app l (switchAt z f) := by
  have key : ∀ m : (switchPart R).toDiagram ⟶ timedLabelled a,
      (m.app J').app l (((switchPart R).toDiagram.map g).app l f) =
        ((timedLabelled a).map g).app l ((m.app J).app l f) := fun m ↦ by
    rw [← NatTrans.comp_app_apply, m.naturality g, NatTrans.comp_app_apply]
  rcases f.2 with h | h
  · refine (switchAt_of_isOn z _ (h.comp g)).trans ((key (onMap z)).trans ?_)
    rw [switchAt_of_isOn z f h]
  · refine (switchAt_of_empty z _ (h.imp (·.comp g) (·.comp g))).trans
      ((key (offMap z)).trans ?_)
    rw [switchAt_of_empty z f h]

/-- **The switched configuration.** -/
def switchMap : (switchPart R).toDiagram ⟶ timedLabelled a where
  app _ :=
    { app := fun _ ↦ TypeCat.ofHom fun f ↦ switchAt z f
      naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _ fun f ↦ switchAt_map z g f }
  naturality _ _ g := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    switchAt_face z g f

/-- The switched configuration is empty on the empty faces. -/
theorem switchEmpty_switchMap :
    (switchEmpty R).ι ≫ switchMap z =
      ((switchEmpty R).ι ≫ onMap z ≫ timedIntervals) ≫ timedEmpty a :=
  diagram_hom_ext fun _ _ f ↦ switchAt_of_empty z f.1 f.2

variable {C : HigherCat.NUpleSimplicialSpace.{0} (k + (0 + 1))} (x : C.Obj)

/-- **Restriction along the switched configuration** of maps constant at an object on the empty
ones. -/
abbrev switchValue : constFibre (timedEmpty a) x ⟶ constFibre (switchEmpty R).ι x :=
  constFibreMap _ (switchMap z) (switchEmpty_switchMap z) x

end TangleGeneral.DimensionOne
