import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen.Parametrized

namespace SSet.HochschildCochainMapSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u w

noncomputable section

attribute [local instance] quasicategory₂_truncation

variable {X : SSet.{u}} [Quasicategory X]

open Truncated HomotopyCategory₂

/-- In a quasicategory, composites are read in the homotopy category. -/
theorem isComposite_iff {x y z : X _⦋0⦌} (f : Edge x y) (g : Edge y z) (h : Edge x z) :
    IsComposite f.edge g.edge h.edge ↔
      homMk f.toTruncated ≫ homMk g.toTruncated = homMk h.toTruncated := by
  refine ⟨fun ⟨s, h₂, h₀, h₁⟩ => ?_, fun e => ?_⟩
  · exact (Edge.CompStruct.mk (e₀₁ := f) (e₁₂ := g) s h₂ h₀ h₁).toTruncated.homotopyCategory₂_fac
  · let s : Edge.CompStruct f g h := .ofTruncated (.ofHomotopyCategory₂Fac e)
    exact ⟨s.simplex, s.d₂, s.d₀, s.d₁⟩

omit [Quasicategory X] in
/-- A composite of two edges is an edge. -/
theorem exists_edge {x y z : X _⦋0⦌} (f : Edge x y) (g : Edge y z) {h : X _⦋1⦌}
    (H : IsComposite f.edge g.edge h) : ∃ h' : Edge x z, h'.edge = h := by
  obtain ⟨s, h₂, h₀, h₁⟩ := H
  refine ⟨Edge.mk h ?_ ?_, rfl⟩
  · rw [← h₁, ← f.src_eq, ← h₂]
    exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl s).symm
  · rw [← h₁, ← g.tgt_eq, ← h₀]
    exact δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl s

omit [Quasicategory X] in
/-- The action of a vertex on a vertex. -/
theorem const_act_app {N : SSet.{u}} (a : N ⊗ X ⟶ X) (e : N _⦋0⦌) (c : X _⦋0⦌) :
    (lift (const e) (𝟙 X) ≫ a).app _ c = a.app _ (e, c) := by
  change a.app _ (N.map _ e, c) = _
  congr 2
  exact congrArg (fun f => N.map f e) (Subsingleton.elim _ (𝟙 _)) |>.trans (by rw [N.map_id]; rfl)

variable {V : SSet.{u}} {μ : MonoidalData V} {σ : μ.SymmetricData}

omit [Quasicategory X] in
/-- The action of a vertex on a vertex. -/
theorem actOn_app (A : μ.LeftAction X) (c : X _⦋0⦌) (v : V _⦋0⦌) :
    (A.actOn c).app _ v = A.act.app _ (v, c) := by
  change A.act.app _ (v, X.map _ c) = _
  congr 2
  exact congrArg (fun f => X.map f c) (Subsingleton.elim _ (𝟙 _)) |>.trans (by rw [X.map_id]; rfl)


variable {C : DGCat.{w} V μ} (c : C.carrier _⦋0⦌)

local instance : Quasicategory C.carrier := C.isStable.1

/-- The class of an invertible edge is an isomorphism. -/
theorem isIso_of_invStruct {x y : X _⦋0⦌} {e : Edge x y} (I : Nonempty e.InvStruct) :
    IsIso (homMk e.toTruncated) := by
  obtain ⟨I⟩ := I
  exact ⟨homMk I.inv.toTruncated, I.homInvId.toTruncated.homotopyCategory₂_fac,
    I.invHomId.toTruncated.homotopyCategory₂_fac⟩

/-- The map of `HC(C) · c` from an endomorphism of `HC(C)`. -/
def actEdge {v v' : V _⦋0⦌} (m : Edge v v') :
    Edge (C.action.act.app _ (v, c)) (C.action.act.app _ (v', c)) :=
  (m.map (C.action.actOn c)).ofEq (actOn_app _ _ _) (actOn_app _ _ _)

/-- The constant homotopy between equal maps. -/
def constHomotopy {Y Z : SSet.{u}} {f g : Y ⟶ Z} (h : f = g) : Homotopy f g :=
  RelativeMorphism.Homotopy.ofEq (congrArg RelativeMorphism.botEquiv.symm h)

/-- The components of the constant homotopy are degenerate. -/
theorem constHomotopy_component {Y Z : SSet.{u}} {f g : Y ⟶ Z} (h : f = g) (x : Y _⦋0⦌) :
    ((constHomotopy h).component x).edge = Z.σ 0 (f.app _ x) := by
  subst h
  rw [← σ_naturality_apply]
  change f.app _ ((yonedaEquiv.symm x).app _ _) = _
  congr 1

/-- Composition with a degenerate edge. -/
theorem isComposite_id_left {Y : SSet.{u}} {x y : Y _⦋0⦌} (e : Edge x y) :
    IsComposite (Edge.id x).edge e.edge e.edge :=
  ⟨(Edge.CompStruct.idComp e).simplex, (Edge.CompStruct.idComp e).d₂,
    (Edge.CompStruct.idComp e).d₀, (Edge.CompStruct.idComp e).d₁⟩

/-- Composition with a degenerate edge. -/
theorem isComposite_id_right {Y : SSet.{u}} {x y : Y _⦋0⦌} (e : Edge x y) :
    IsComposite e.edge (Edge.id y).edge e.edge :=
  ⟨(Edge.CompStruct.compId e).simplex, (Edge.CompStruct.compId e).d₂,
    (Edge.CompStruct.compId e).d₀, (Edge.CompStruct.compId e).d₁⟩

end

end SSet.HochschildCochainMapSanity
