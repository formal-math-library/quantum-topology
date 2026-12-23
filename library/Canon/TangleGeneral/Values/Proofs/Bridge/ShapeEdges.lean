import Canon.TangleGeneral.Local.Proofs.PointedTensor
import Canon.TangleGeneral.Values.Proofs.Bridge.Cells

/-!
# Maps out of shapes joined by edges of values

An edge of the target at every face of a shape, natural in the face, is a homotopy of maps out of
the shape.  So two maps whose values are the two ends of the edges lie in one component.  Points
natural in the face are the values of one map.

## Main definitions

* `TangleGeneral.Values.ofFaceValues`: the map with given values.

## Main results

* `TangleGeneral.Values.π₀_mk_eq_of_edges`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} {K : Fin N → SimplexCategory} {Y : Local.Diagram N} {s : Faces K}

/-- **The map out of a shape with given values**, natural in the faces. -/
def ofFaceValues
    (e : ∀ {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J), labelledFace f ∈ s → (Y.obj J) _⦋0⦌)
    (he : ∀ {J J' : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (a : J ⟶ J')
      (hf : labelledFace f ∈ s) (hf' : labelledFace (f ≫ a) ∈ s),
      e (f ≫ a) hf' = (Y.map a).app (op ⦋0⦌) (e f hf)) :
    (shape s).toDiagram ⟶ Y where
  app J :=
    { app := fun L ↦ ↾fun x ↦ (Y.obj J).map (SimplexCategory.const L.unop ⦋0⦌ 0).op (e x.1 x.2)
      naturality := fun L L' θ ↦ by
        ext x
        refine Eq.trans ?_ (ConcreteCategory.congr_hom
          ((Y.obj J).map_comp (SimplexCategory.const L.unop ⦋0⦌ 0).op θ) (e x.1 x.2))
        exact congrArg (fun φ : L'.unop ⟶ ⦋0⦌ ↦ (Y.obj J).map φ.op (e x.1 x.2))
          (SimplexCategory.isTerminalZero.hom_ext _ _) }
  naturality J J' a := by
    ext L x
    show (Y.obj J').map (SimplexCategory.const L.unop ⦋0⦌ 0).op (e (x.1 ≫ a) _) =
      (Y.map a).app L ((Y.obj J).map (SimplexCategory.const L.unop ⦋0⦌ 0).op (e x.1 x.2))
    refine (congrArg ((Y.obj J').map _) (he x.1 a x.2 _)).trans ?_
    exact (NatTrans.naturality_apply (Y.map a) _ _).symm

/-- Its values are the given ones. -/
theorem faceValue_ofFaceValues
    {e : ∀ {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J), labelledFace f ∈ s → (Y.obj J) _⦋0⦌}
    (he : ∀ {J J' : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (a : J ⟶ J')
      (hf : labelledFace f ∈ s) (hf' : labelledFace (f ≫ a) ∈ s),
      e (f ≫ a) hf' = (Y.map a).app (op ⦋0⦌) (e f hf))
    {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (hf : labelledFace f ∈ s) :
    faceValue (mapSpace.ofHom (ofFaceValues e he)) f hf = e f hf :=
  (congrArg (fun φ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ (Y.obj J).map φ.op (e f hf))
    (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans
      (ConcreteCategory.congr_hom ((Y.obj J).map_id (op ⦋0⦌)) (e f hf))

/-- **Two maps out of a shape joined by edges of values** natural in the faces lie in one
component. -/
theorem π₀_mk_eq_of_edges (u₀ u₁ : (shape s).toDiagram ⟶ Y)
    (e : ∀ {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J), labelledFace f ∈ s →
      (Y.obj J) _⦋1⦌)
    (he : ∀ {J J' : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (a : J ⟶ J')
      (hf : labelledFace f ∈ s) (hf' : labelledFace (f ≫ a) ∈ s),
      e (f ≫ a) hf' = (Y.map a).app (op ⦋1⦌) (e f hf))
    (h₀ : ∀ {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (hf : labelledFace f ∈ s),
      (Y.obj J).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (e f hf) =
        faceValue (mapSpace.ofHom u₀) f hf)
    (h₁ : ∀ {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (hf : labelledFace f ∈ s),
      (Y.obj J).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (e f hf) =
        faceValue (mapSpace.ofHom u₁) f hf) :
    SSet.π₀.mk (mapSpace.ofHom u₀) = SSet.π₀.mk (mapSpace.ofHom u₁) := by
  let G : (shape s).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y :=
    { app := fun J ↦
        { app := fun L ↦ ↾fun z ↦
            (Y.obj J).map (SSet.stdSimplex.objEquiv z.2).op (e z.1.1 z.1.2)
          naturality := fun L L' θ ↦ by
            ext z
            exact ConcreteCategory.congr_hom
              ((Y.obj J).map_comp (SSet.stdSimplex.objEquiv z.2).op θ) (e z.1.1 z.1.2) }
      naturality := fun J J' a ↦ by
        ext L z
        show (Y.obj J').map (SSet.stdSimplex.objEquiv z.2).op (e (z.1.1 ≫ a) _) =
          (Y.map a).app L ((Y.obj J).map (SSet.stdSimplex.objEquiv z.2).op (e z.1.1 z.1.2))
        refine (congrArg ((Y.obj J').map (SSet.stdSimplex.objEquiv z.2).op)
          (he z.1.1 a z.1.2 _)).trans ?_
        exact (NatTrans.naturality_apply (Y.map a) _ _).symm }
  let v : Fin 2 → ((shape s).toDiagram ⟶ Y) := fun b ↦
    Local.insertAt _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ b) :
      (Δ[1] : SSet.{0}) _⦋0⦌) ≫ G
  have hv : ∀ (b : Fin 2) (u : (shape s).toDiagram ⟶ Y),
      (∀ {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (hf : labelledFace f ∈ s),
        (Y.obj J).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op (e f hf) =
          faceValue (mapSpace.ofHom u) f hf) → v b = u := fun b u hb ↦ by
    refine NatTrans.ext (funext fun J ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _
      fun x ↦ ?_)
    let θ : op ⦋0⦌ ⟶ L := (SimplexCategory.const L.unop ⦋0⦌ 0).op
    let x₀ : ((shape s).toDiagram.obj J) _⦋0⦌ := ⟨x.1, x.2⟩
    have hx : ((v b).app J).app (op ⦋0⦌) x₀ =
        (Y.obj J).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op (e x.1 x.2) :=
      congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ ↦ (Y.obj J).map φ.op (e x.1 x.2))
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ rfl)))
    exact (NatTrans.naturality_apply ((v b).app J) θ x₀).trans
      ((congrArg ((Y.obj J).map θ) (hx.trans (hb x.1 x.2))).trans
        (NatTrans.naturality_apply (u.app J) θ x₀).symm)
  rw [← hv 0 u₀ h₀, ← hv 1 u₁ h₁]
  refine Canon.mapSpace.π₀_mk_ofHom_of_homotopy G (fun J ↦ ?_) fun J ↦ ?_
  all_goals
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine congrArg (fun y ↦ (G.app J).app L y) (Prod.ext rfl ?_)
    refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun q ↦ ?_)))
    first
      | exact SSet.ι₀_app_snd_apply x q
      | exact SSet.ι₁_app_snd_apply x q

end TangleGeneral.Values
