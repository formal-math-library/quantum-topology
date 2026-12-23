import Canon.TangleGeneral.Values.Proofs.Bridge.Cells
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Slide
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes

/-!
# Maps out of shapes by models of three directions

A model of three directions read in a plane, over the intervals of a multi-index of the plane, has
values at the faces over whose intervals it is an allowed model.  So for a set of such faces it
gives a map out of their shape into the plane of the values at each parameter.  Two parameters
give homotopic maps, and agreeing models equal ones.

## Main definitions

* `TangleGeneral.Values.IsShapeModel`: allowed models on the faces of a set.
* `TangleGeneral.Values.IsShapeModel.memberMap`: the map out of the shape at a parameter.

## Main results

* `TangleGeneral.Values.IsShapeModel.π₀_mk_memberMap`: parameters give one component.
* `TangleGeneral.Values.IsShapeModel.memberMap_congr`: agreeing models give equal maps.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3} (τ : ModelTheory Z) {E F : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The simplex of a map out of parameters at a tuple. -/
theorem yonedaEquiv_codiscSimplex_comp {S : Type} {n : ℕ} (v : Fin (n + 1) → S) {X : SSet.{0}}
    (γ : SSet.codisc S ⟶ X) :
    SSet.yonedaEquiv (SSet.codiscSimplex v ≫ γ) = γ.app (op ⦋n⦌) v :=
  congrArg (γ.app (op ⦋n⦌)) (funext fun i ↦ congrArg v (Fin.ext rfl))

/-- Values of two allowed models which agree along an affine map of parameters, on tuples. -/
theorem ModelTheory.value_app_congr {K : Fin 3 → SimplexCategory} {G : SolidGrid E K}
    {q : (Fin 2 → ℝ) × E → ℝ} {G' : SolidGrid F K} {q' : (Fin 2 → ℝ) × F → ℝ}
    (h : IsSolidModel G q) (ha : τ.Allowed G q) (h' : IsSolidModel G' q') (ha' : τ.Allowed G' q')
    (φ : F →ᴬ[ℝ] E) (hlo : ∀ r y x, G.lo r y (φ x) = G'.lo r y x)
    (hhi : ∀ r y x, G.hi r y (φ x) = G'.hi r y x) (hq : ∀ z x, q (z, φ x) = q' (z, x)) {n : ℕ}
    (v : Fin (n + 1) → F) :
    (τ.value h ha).app (op ⦋n⦌) (φ ∘ v) = (τ.value h' ha').app (op ⦋n⦌) v := by
  rw [← yonedaEquiv_codiscSimplex_comp, ← yonedaEquiv_codiscSimplex_comp,
    τ.value_congr h ha h' ha' φ hlo hhi hq v]

variable {P : Fin 2 → SimplexCategory}
  (Φ : (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)) (s : Faces P)

/-- **Allowed models on the faces of a set**, read in a plane. -/
def IsShapeModel (G : SolidGrid E (Φ.obj P)) (q : (Fin 2 → ℝ) × E → ℝ) : Prop :=
  ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op P ⟶ J), labelledFace f ∈ s →
    IsSolidModel (G.reindex (Φ.map f.unop)) q ∧ τ.Allowed (G.reindex (Φ.map f.unop)) q

namespace IsShapeModel

variable {τ Φ s} {G : SolidGrid E (Φ.obj P)} {q : (Fin 2 → ℝ) × E → ℝ}
  (h : IsShapeModel τ Φ s G q)

include h in
/-- Fewer faces. -/
theorem mono {t : Faces P} (hts : t ≤ s) : IsShapeModel τ Φ t G q := fun f hf ↦ h f (hts hf)

/-- The value at a face. -/
def faceValues {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op P ⟶ J) (hf : labelledFace f ∈ s) :
    SSet.codisc E ⟶ (Φ.op ⋙ Z).obj J :=
  τ.value (h f hf).1 (h f hf).2

/-- The values are natural in the face. -/
theorem faceValues_app_comp {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op P ⟶ J)
    (hf : labelledFace f ∈ s) (a : J ⟶ J') (L : SimplexCategoryᵒᵖ)
    (v : (SSet.codisc E).obj L) :
    (h.faceValues (f ≫ a) (s.lower (labelledFace_comp_le f a) hf)).app L v =
      ((Φ.op ⋙ Z).map a).app L ((h.faceValues f hf).app L v) := by
  obtain ⟨⟨n⟩⟩ := L
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (τ.value_map (h f hf).1 (h f hf).2 (Φ.map a.unop)) (op ⦋n⦌)) v).symm
  refine τ.value_app_congr _ _ _ _ (ContinuousAffineMap.id ℝ E) (fun r y x ↦ ?_) (fun r y x ↦ ?_)
    (fun _ _ ↦ rfl) v
  all_goals simp [SolidGrid.reindex]

variable {n : ℕ}

/-- **The family of maps out of the shape** on a tuple of parameters. -/
def familyMap (v : Fin (n + 1) → E) :
    (shape s).toDiagram ⋙ tensorRight (Δ[n] : SSet.{0}) ⟶ Φ.op ⋙ Z where
  app J :=
    { app := fun L ↦ ↾fun y ↦ (h.faceValues y.1.1 y.1.2).app L
        (v ∘ (SSet.stdSimplex.objEquiv y.2).toOrderHom)
      naturality := fun L L' u ↦ by
        ext y
        exact ConcreteCategory.congr_hom ((h.faceValues y.1.1 y.1.2).naturality u)
          (v ∘ (SSet.stdSimplex.objEquiv y.2).toOrderHom) }
  naturality J J' a := by
    ext L y
    exact h.faceValues_app_comp y.1.1 y.1.2 a L _

/-- **The map out of the shape at a parameter.** -/
def memberMap (p : E) : (shape s).toDiagram ⟶ Φ.op ⋙ Z :=
  { app := fun J ↦
      { app := fun _ ↦ ↾fun x ↦ (x, SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.const _ ⦋0⦌ 0))
        naturality := fun a b u ↦ by
          ext x
          exact Prod.ext rfl ((SSet.stdSimplex.objEquiv (n := ⦋0⦌) (m := b)).injective
            (SimplexCategory.isTerminalZero.hom_ext _ _)) }
    naturality := fun _ _ _ ↦ rfl } ≫ h.familyMap fun _ : Fin 1 ↦ p

/-- Its values. -/
theorem memberMap_app (p : E) {J : (Fin 2 → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (x : (((shape s).toDiagram).obj J).obj L) :
    ((h.memberMap p).app J).app L x = (h.faceValues x.1 x.2).app L fun _ ↦ p :=
  rfl

/-- **Two parameters give maps in one component.** -/
theorem π₀_mk_memberMap (p₀ p₁ : E) :
    SSet.π₀.mk (mapSpace.ofHom (h.memberMap p₀)) =
      SSet.π₀.mk (mapSpace.ofHom (h.memberMap p₁)) := by
  refine Canon.mapSpace.π₀_mk_ofHom_of_homotopy (h.familyMap ![p₀, p₁]) (fun J ↦ ?_) fun J ↦ ?_
  all_goals
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact congrArg ((h.faceValues x.1 x.2).app L) (funext fun i ↦ rfl)

/-- **Agreeing models give equal maps.** -/
theorem memberMap_congr {G' : SolidGrid F (Φ.obj P)} {q' : (Fin 2 → ℝ) × F → ℝ}
    (h' : IsShapeModel τ Φ s G' q') (p : E) (p' : F)
    (hlo : ∀ r y, G.lo r y p = G'.lo r y p') (hhi : ∀ r y, G.hi r y p = G'.hi r y p')
    (hq : ∀ z, q (z, p) = q' (z, p')) : h.memberMap p = h'.memberMap p' := by
  ext J L x
  obtain ⟨⟨n⟩⟩ := L
  have e := τ.value_congr_along (h x.1 x.2).1 (h x.1 x.2).2 (h' x.1 x.2).1 (h' x.1 x.2).2
    (ContinuousAffineMap.const ℝ ℝ p) (ContinuousAffineMap.const ℝ ℝ p')
    (fun r y _ ↦ hlo r _) (fun r y _ ↦ hhi r _) (fun z _ ↦ hq z)
    fun _ : Fin (n + 1) ↦ (0 : ℝ)
  have := congrArg SSet.yonedaEquiv e
  rw [yonedaEquiv_codiscSimplex_comp, yonedaEquiv_codiscSimplex_comp] at this
  exact this

end IsShapeModel

end TangleGeneral.Values

end
