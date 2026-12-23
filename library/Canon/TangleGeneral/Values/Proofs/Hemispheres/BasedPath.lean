import Canon.TangleGeneral.Values.Proofs.Pointed.CubeElements

/-!
# Paths of based values

A homotopy of maps out of the cube over a multi-index which moves the sides over a part inside the
base gives a homotopy of the values in the based plane, constant at the base on the faces of the
part.

## Main definitions

* `TangleGeneral.Values.cubeHomotopy`: the homotopy out of the cube given by an edge.
* `TangleGeneral.Values.basedPath`: the homotopy of values.

## Main results

* `TangleGeneral.Values.ι₀_basedPath`, `ι₁_basedPath`: its ends.
* `TangleGeneral.Values.basedPath_map_based`: it is constant on the part.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {j : ℕ} {K : Fin 2 → SimplexCategory} {A₀ A : Local.Diagram (j + 2)}

/-- **The homotopy out of the cube given by an edge.** -/
def cubeHomotopy {z z' : (A.obj (op ((planeIndex j).obj K))) _⦋0⦌} (e : SSet.Edge z z') :
    (cube j).obj (mapSpace.corep (op K)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ A :=
  Functor.whiskerRight (cubeCorep j K).hom _ ≫
    { app := fun d ↦
        { app := fun l ↦ ↾fun q ↦ (A.map q.1).app l ((SSet.yonedaEquiv.symm e.edge).app l q.2)
          naturality := fun l l' g ↦ by
            ext q
            refine Eq.trans ?_ (NatTrans.naturality_apply (A.map q.1) g _)
            exact congrArg ((A.map q.1).app l')
              (NatTrans.naturality_apply (SSet.yonedaEquiv.symm e.edge) g q.2) }
      naturality := fun d d' f ↦ by
        ext l q
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp q.1 f) l) _ }

/-- Its ends are the cubes at the two vertices. -/
theorem ι_cubeHomotopy {z z' : (A.obj (op ((planeIndex j).obj K))) _⦋0⦌} (e : SSet.Edge z z') :
    (∀ d, SSet.ι₀ ≫ (cubeHomotopy e).app d = (cubeElement j z).app d) ∧
      ∀ d, SSet.ι₁ ≫ (cubeHomotopy e).app d = (cubeElement j z').app d := by
  constructor <;> intro d <;> ext l y
  · refine Eq.trans ?_ (NatTrans.naturality_apply (A.map (((cubeCorep j K).hom.app d).app l y))
      (SimplexCategory.const l.unop ⦋0⦌ 0).op z)
    refine congrArg ((A.map (((cubeCorep j K).hom.app d).app l y)).app l) ?_
    refine Eq.trans ?_
      (congrArg ((A.obj _).map (SimplexCategory.const l.unop ⦋0⦌ 0).op) e.src_eq)
    show (A.obj _).map _ e.edge = _
    rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun g ↦ (A.obj _).map g e.edge) (congrArg Quiver.Hom.op (by
      ext i
      rfl))
  · refine Eq.trans ?_ (NatTrans.naturality_apply (A.map (((cubeCorep j K).hom.app d).app l y))
      (SimplexCategory.const l.unop ⦋0⦌ 0).op z')
    refine congrArg ((A.map (((cubeCorep j K).hom.app d).app l y)).app l) ?_
    refine Eq.trans ?_
      (congrArg ((A.obj _).map (SimplexCategory.const l.unop ⦋0⦌ 0).op) e.tgt_eq)
    show (A.obj _).map _ e.edge = _
    rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun g ↦ (A.obj _).map g e.edge) (congrArg Quiver.Hom.op (by
      ext i
      rfl))

/-- The homotopy applied to the constant map is constant. -/
theorem const_precompHomotopy {N : ℕ} {B B' : Local.Diagram N}
    (H : B ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ B') (X : Local.Diagram N)
    (x : NUpleSimplicialSpace.Obj X) :
    (SSet.const (constVertex B' x) : Δ[0] ⟶ _) ▷ Δ[1] ≫ mapSpace.precompHomotopy H X =
      SSet.const (constVertex B x) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ NatTrans.ext (funext fun _ ↦
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Homotopies restrict. -/
theorem precompHomotopy_restrict {N : ℕ} {B₀ B C₀ C : Local.Diagram N}
    (H : B ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ C) (H₀ : B₀ ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ C₀)
    (b : B₀ ⟶ B) (c : C₀ ⟶ C) (w : H₀ ≫ c = Functor.whiskerRight b _ ≫ H) (X : Local.Diagram N) :
    mapSpace.precompHomotopy H X ≫ mapSpace.precomp b X =
      mapSpace.precomp c X ▷ Δ[1] ≫ mapSpace.precompHomotopy H₀ X := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun p ↦ NatTrans.ext (funext fun d ↦ ?_)
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
  exact congrArg (fun y ↦ (p.1.app d).app n (y, q.2)) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app w d) n)
    ((q.1, (SSet.yonedaEquiv.symm p.2).app n q.2) : (B₀.obj d).obj n × _)).symm

variable (S : Local.Sub (mapSpace.corep (op K))) {i : A₀ ⟶ A}
  (H : (cube j).obj (mapSpace.corep (op K)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ A)
  (H₀ : (cubeSides j S).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ A₀)
  (w : H₀ ≫ i = Functor.whiskerRight (cubeSides j S).ι _ ≫ H)
  (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- **The homotopy of values.** -/
def basedPath : strictBased i X x ⊗ Δ[1] ⟶ (basedPlane j X x).obj (op K) :=
  pullback.lift (f := mapSpace.precomp (cubeSides j S).ι X)
      (g := (SSet.const (constVertex (cubeSides j S).toDiagram x) : Δ[0] ⟶ _))
      (pullback.fst _ _ ▷ Δ[1] ≫ mapSpace.precompHomotopy H X)
      (SSet.stdSimplex.isTerminalObj₀.from _)
      (by
        rw [Category.assoc, precompHomotopy_restrict H H₀ _ i w, ← comp_whiskerRight_assoc,
          pullback.condition, comp_whiskerRight_assoc, const_precompHomotopy, SSet.comp_const,
          SSet.comp_const]) ≫
    basedValue S (𝟙 _) (𝟙 _) ((Category.id_comp _).trans (Category.comp_id _).symm) X x

/-- An end of it is a value. -/
theorem ι_comp_basedPath (ι : ∀ Z : SSet.{0}, Z ⟶ Z ⊗ Δ[1])
    (hι : ∀ {Z Z' : SSet.{0}} (f : Z ⟶ Z'), ι Z ≫ f ▷ Δ[1] = f ≫ ι Z')
    {g : (cube j).obj (mapSpace.corep (op K)) ⟶ A}
    (hg : ι _ ≫ mapSpace.precompHomotopy H X = mapSpace.precomp g X)
    (g₀ : (cubeSides j S).toDiagram ⟶ A₀) (w' : g₀ ≫ i = (cubeSides j S).ι ≫ g) :
    ι _ ≫ basedPath S H H₀ w X x = basedValue S g g₀ w' X x := by
  have e : ι _ ≫ pullback.lift (f := mapSpace.precomp (cubeSides j S).ι X)
      (g := (SSet.const (constVertex (cubeSides j S).toDiagram x) : Δ[0] ⟶ _))
      (pullback.fst _ _ ▷ Δ[1] ≫ mapSpace.precompHomotopy H X)
      (SSet.stdSimplex.isTerminalObj₀.from (strictBased i X x ⊗ Δ[1]))
      (by
        rw [Category.assoc, precompHomotopy_restrict H H₀ _ i w, ← comp_whiskerRight_assoc,
          pullback.condition, comp_whiskerRight_assoc, const_precompHomotopy, SSet.comp_const,
          SSet.comp_const]) =
      pullback.map _ _ _ _ (mapSpace.precomp g X) (𝟙 _) (mapSpace.precomp g₀ X)
        (by rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, w'])
        (by rw [SSet.const_comp, precomp_constVertex, Category.id_comp]) := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [pullback.map, Category.assoc, pullback.lift_fst]
    rw [← Category.assoc, hι, Category.assoc, hg]
  unfold basedPath
  rw [← Category.assoc, e]
  unfold basedValue basedReading
  simp only [← Category.assoc]
  refine congrArg (fun t ↦ ((t ≫ _) ≫ _) ≫ _) ?_
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  rw [mapSpace.precomp_id, Category.comp_id]

/-- **It starts at the value of the first vertex.** -/
theorem ι₀_basedPath {g : (cube j).obj (mapSpace.corep (op K)) ⟶ A}
    (hg : ∀ d, SSet.ι₀ ≫ H.app d = g.app d) (g₀ : (cubeSides j S).toDiagram ⟶ A₀)
    (w' : g₀ ≫ i = (cubeSides j S).ι ≫ g) :
    SSet.ι₀ ≫ basedPath S H H₀ w X x = basedValue S g g₀ w' X x :=
  ι_comp_basedPath S H H₀ w X x (fun _ ↦ SSet.ι₀) (fun f ↦ SSet.ι₀_comp f)
    (mapSpace.ι₀_precompHomotopy hg X) g₀ w'

/-- **It ends at the value of the second vertex.** -/
theorem ι₁_basedPath {g : (cube j).obj (mapSpace.corep (op K)) ⟶ A}
    (hg : ∀ d, SSet.ι₁ ≫ H.app d = g.app d) (g₀ : (cubeSides j S).toDiagram ⟶ A₀)
    (w' : g₀ ≫ i = (cubeSides j S).ι ≫ g) :
    SSet.ι₁ ≫ basedPath S H H₀ w X x = basedValue S g g₀ w' X x :=
  ι_comp_basedPath S H H₀ w X x (fun _ ↦ SSet.ι₁) (fun f ↦ SSet.ι₁_comp f)
    (mapSpace.ι₁_precompHomotopy hg X) g₀ w'

/-- **It is constant at the base on the faces of the part.** -/
theorem basedPath_map_based {K' : (Fin 2 → SimplexCategory)ᵒᵖ} (a : op K ⟶ K')
    (ha : ∀ {d : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (c : ((mapSpace.corep K').obj d).obj l),
      S.Mem (l := l) (((mapSpace.corepMap a).app d).app l c)) :
    basedPath S H H₀ w X x ≫ (basedPlane j X x).map a =
      SSet.const (objPoint (basedPoint j X x) K') := by
  rw [basedPath, Category.assoc, basedValue_map_based _ _ _ _ X x a ha, SSet.comp_const]

end TangleGeneral.Values

end
