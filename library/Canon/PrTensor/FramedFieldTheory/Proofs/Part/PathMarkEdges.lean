/-
The markings along an edge of cells, as pointings of paths of pinned cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFaces
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathMarks
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathReading

/-!
# Markings along edges of cells

The faces of an edge of a change of objects at an index of cells are an edge of simplices of the
levels `(a, 0, …, 0)`. The family of pointed simplices of that edge consists of the pinned edges
of paths of the new objects and of a row of the pinned cell of paths, so a marking along the edge
gives pointings of paths, whose two ends are the markings of the ends.

## Main definitions and results

* `BraidedDualizability.FramedPart.faceSimplices`: the edge of simplices.
* `readPoint_faceElement`, `readCell_faceElement`, `readPath_faceElement`: its readings.
* `pointed_point_faceElement`, `pointed_simplex_faceElement`: its pointed simplex.
* `BraidedDualizability.FramedPart.exists_pointing_of_marking`: pointings of paths.
* `BraidedDualizability.FramedPart.markArrow_intervalVertex`: the markings at the ends.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

/-- A pointing is one between 1-morphisms with the same edges, with the same images. -/
theorem exists_pointing_of_edges {W W' : SimplicialObject (SimplicialObject SSet.{u})}
    {S S' : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
    {h : IsMarked σ} {h' : IsMarked σ'} {a b c a' b' c' : MarkedBicat h} {p : MarkedArr h a b}
    {q : MarkedArr h a c} {f : MarkedArr h b c} {p' : MarkedArr h a' b'} {q' : MarkedArr h a' c'}
    {f' : MarkedArr h b' c'} (π : Pointing p q f) (ep : p.edge = p'.edge) (eq : q.edge = q'.edge)
    (ef : f.edge = f'.edge) :
    ∃ π' : Pointing p' q' f', ∀ G : MarkMap h h',
      HoPoint.arrow (mapPointing G π') = HoPoint.arrow (mapPointing G π) := by
  obtain rfl : a = a' := congrArg MarkedBicat.mk
    (p.start_eq.symm.trans ((congrArg (fun t => markOf σ (levelMap _ t)) ep).trans p'.start_eq))
  obtain rfl : b = b' := congrArg MarkedBicat.mk
    (p.end_eq.symm.trans ((congrArg (fun t => markOf σ (levelMap _ t)) ep).trans p'.end_eq))
  obtain rfl : c = c' := congrArg MarkedBicat.mk
    (q.end_eq.symm.trans ((congrArg (fun t => markOf σ (levelMap _ t)) eq).trans q'.end_eq))
  obtain rfl := markedArr_ext ep
  obtain rfl := markedArr_ext eq
  obtain rfl := markedArr_ext ef
  exact ⟨π, fun _ => rfl⟩

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

/-- The paths of a map of homotopy fibre products of diagrams. -/
theorem map_comp_path_hoPullbackFunctor {I : Type*} [Category I] {F G H : I ⥤ SSet.{u}}
    (f : F ⟶ H) (g : G ⟶ H) {i i' : I} (φ : i ⟶ i') :
    (hoPullbackFunctor f g).map φ ≫ hoPullback.path (f.app i') (g.app i') =
      hoPullback.path (f.app i) (g.app i) ≫ (ihom Δ[1]).map (H.map φ) :=
  hoPullback.map_path (F.map φ) (G.map φ) (H.map φ) (f.naturality φ).symm (g.naturality φ).symm

section Rows

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {a b : ℕ}
  {c : Δ[1] ⟶ (Y _⦋a⦌) _⦋b⦌} {q : Fin (a + 1) → (Δ[1] ⟶ (Y _⦋0⦌) _⦋0⦌)}
  {γ : Fin (a + 1) → (Δ[1] ⟶ pathSpace ((Y _⦋0⦌) _⦋b⦌))}
  {h₀ : ∀ v, c ≫ vertexApp Y (op ⦋a⦌) (op ⦋b⦌) v = γ v ≫ pathSpace.ev _ 0}
  {h₁ : ∀ v, q v ≫ markDegeneracy Y b = γ v ≫ pathSpace.ev _ 1}
  {z : Δ[1] ⟶ (Y _⦋a⦌) _⦋0⦌} {q' : Fin (a + 1) → (Δ[1] ⟶ (Y _⦋0⦌) _⦋0⦌)}
  {γ' : Fin (a + 1) → (Δ[1] ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌))}
  {h₀' : ∀ v, z ≫ FFT.vertexMap Y v = γ' v ≫ pathSpace.ev _ 0}
  {h₁' : ∀ v, q' v = γ' v ≫ pathSpace.ev _ 1}

/-- **A row of a path of pinned cells is the point of the family of the restricted cells.** -/
theorem rowAt_pathPin (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (hz : z = c ≫ (Y _⦋a⦌).map θ.op) (hq : ∀ v, q' v = q v)
    (hγ : ∀ v, γ' v = γ v ≫ (ihom Δ[1]).map ((Y _⦋0⦌).map θ.op)) :
    rowAt θ (pathPin c q γ h₀ h₁) = FFT.pinnedPowerPoint z q' γ' h₀' h₁' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine FFT.mk_comp_map
    (hf := (((vertexLeg (FFT.powerSpace Δ[1] Y)).app (op ⦋a⦌)).naturality θ.op).symm)
    (hg := (((markLeg (FFT.powerSpace Δ[1] Y)).app (op ⦋a⦌)).naturality θ.op).symm) _ _ _ ?_ ?_ ?_
  · exact (FFT.curry_fst_comp c _).trans (by rw [hz])
  · refine vertexPower.hom_ext fun v => ?_
    refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
    refine ((Category.assoc _ _ _).trans
      (congrArg (pathMarks q ≫ ·) (vertexPower.map_π _ _))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (vertexPower.lift_π _ _))).trans ?_
    rw [hq]
    exact Category.comp_id _
  · refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ?_)
    refine vertexPower.hom_ext fun v => ?_
    refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (vertexPower.map_π _ _))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (vertexPower.lift_π _ _))).trans ?_
    exact (FFT.swapPath_comp (γ v) _).trans (congrArg FFT.swapPath (hγ v).symm)

end Rows

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {m : SegalGamma} {a b : ℕ}

/-- The later entries of the face of an index of cells at a vertex. -/
abbrev faceTail (v : Fin (b + 1)) :
    (op (fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ) :
      (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶ op (zeroIndex (n + 1)) :=
  (Quiver.Hom.op (X := zeroIndex (n + 1))
    (Y := fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)
    fun i => Fin.cases (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) (fun _ => 𝟙 ⦋0⦌) i)

/-- Restricting to the face at a vertex, then relabelling, is one map of homotopy fibre
products. -/
theorem map_markFace_comp_relabel {J : Type w} [Category.{v} J]
    {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)} {R : J ⥤ SSet.{u}}
    {g : R ⟶ B ⋙ objectSpace (n + 1)} {j : J} (v : Fin (b + 1)) :
    ((repointed B g).obj j).map (markFace (cellIndex n ⦋a⦌ ⦋b⦌) v).op ≫
        (((repointedLevels B g).obj j).obj (op ⦋a⦌)).map
          (relabelFirst n (zeroIndex (n + 1))).op =
      (hoPullbackFunctor (vertexLegs B) (markLegs B g)).map
        (Prod.mkHom (𝟙 (j, op ⦋a⦌)) (faceTail (a := a) v)) := by
  let H := hoPullbackFunctor (vertexLegs B) (markLegs B g)
  refine (congrArg (· ≫ _) (repointed_map_eq g j (markFace (cellIndex n ⦋a⦌ ⦋b⦌) v))).trans ?_
  refine (H.map_comp (X := ((j, op ⦋a⦌), op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ))
    (Y := ((j, op ⦋a⦌), op ((consFunctor n).obj (⦋0⦌, zeroIndex n))))
    (Z := ((j, op ⦋a⦌), op (zeroIndex (n + 1)))) _
    (Prod.mkHom (𝟙 (j, op ⦋a⦌)) (relabelFirst n (zeroIndex (n + 1))).op)).symm.trans ?_
  refine congrArg H.map (Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun i => ?_)))
  refine Fin.cases ?_ (fun _ => ?_) i
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

variable (s : Δ[1] ⟶ ((repointed A (pointingTarget τ)).obj m).obj (op (cellIndex n ⦋a⦌ ⦋b⦌)))
  (v : Fin (b + 1))

/-- The simplices of the faces along an edge of cells. -/
abbrev faceSimplices : Δ[1] ⟶ (rowObjects (repointed A (pointingTarget τ))).obj (m, op ⦋a⦌) :=
  s ≫ ((repointed A (pointingTarget τ)).obj m).map (markFace (cellIndex n ⦋a⦌ ⦋b⦌) v).op

/-- The element of the simplices of the faces. -/
abbrev faceElement :
    (simplices (rowObjects (repointed A (pointingTarget τ)))).Elements :=
  ⟨((m, op ⦋a⦌), op ⦋1⦌), SSet.yonedaEquiv (faceSimplices s v)⟩

/-- The components of the simplices of the faces. -/
theorem faceSimplices_rowComparison :
    faceSimplices s v ≫ (rowComparison τ).app (m, op ⦋a⦌) =
      s ≫ (hoPullbackFunctor (vertexLegs A) (markLegs A (pointingTarget τ))).map
        (Prod.mkHom (𝟙 (m, op ⦋a⦌)) (faceTail (a := a) v)) :=
  (Category.assoc _ _ _).trans
    (congrArg (s ≫ ·) (map_markFace_comp_relabel (g := pointingTarget τ) v))

/-- The map out of the simplices of the faces. -/
theorem elementMap_faceElement :
    elementMap (faceElement s v) = s ≫
      (hoPullbackFunctor (vertexLegs A) (markLegs A (pointingTarget τ))).map
        (Prod.mkHom (𝟙 (m, op ⦋a⦌)) (faceTail (a := a) v)) :=
  (congrArg (· ≫ (rowComparison τ).app (m, op ⦋a⦌)) (Equiv.symm_apply_apply _ _)).trans
    (faceSimplices_rowComparison s v)

/-- **The new objects along the faces are those along the edge.** -/
theorem readPoint_faceElement (w : Fin (a + 1)) :
    readPoint (elementMap (faceElement s v)) w = s ≫ repointedObjectMap w := by
  let S := hoPullbackFunctor.snd (vertexLegs A) (markLegs A (pointingTarget τ))
  rw [elementMap_faceElement]
  refine (Category.assoc _ _ _).trans (congrArg (s ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ vertexPower.π (op ⦋a⦌) (Q.obj m) w) (S.naturality _)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (hoPullback.snd _ _ ≫ ·) ?_)
  refine (uncurry_vertexPowers_map_π (Q ⋙ Functor.const _) (𝟙 m) (𝟙 (op ⦋a⦌)) (faceTail (a := a) v)
    w).trans ?_
  exact (congrArg (_ ≫ ·) ((Category.comp_id _).trans
    (CategoryTheory.Functor.map_id Q m))).trans (Category.comp_id _)

/-- The cells along the faces are the restricted cells along the edge. -/
theorem readCell_faceElement :
    readCell (elementMap (faceElement s v)) =
      (s ≫ ((repointedι A (pointingTarget τ)).app m).app (op (cellIndex n ⦋a⦌ ⦋b⦌))) ≫
        (((A.obj m).cells 1).obj (op ⦋a⦌)).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ v).op := by
  let S := hoPullbackFunctor.fst (vertexLegs A) (markLegs A (pointingTarget τ))
  rw [elementMap_faceElement, repointedι_app_app]
  refine (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (A.obj m).map _) (S.naturality _)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (hoPullback.fst _ _ ≫ ·) ?_
  let k : (Fin (n + 1) → SimplexCategory)ᵒᵖ := op fun i => cellIndex n ⦋a⦌ ⦋b⦌ i.succ
  let c : (consFunctor (n + 1)).obj (⦋a⦌, zeroIndex (n + 1)) ⟶
      (consFunctor (n + 1)).obj (⦋a⦌, k.unop) :=
    (consFunctor (n + 1)).map (Prod.mkHom (𝟙 ⦋a⦌) (faceTail (a := a) v).unop)
  refine Eq.trans (b := (A.obj m).map c.op ≫
    (A.obj m).map (simplexIndexIso n ⦋a⦌).hom.op) ?_ ?_
  · refine congrArg (· ≫ _) ?_
    show (((A.map (𝟙 m)).app _) ≫ ((((splitFirst (n + 1)).obj (A.obj m)).map (𝟙 (op ⦋a⦌))).app _)) ≫
      (((splitFirst (n + 1)).obj (A.obj m)).obj (op ⦋a⦌)).map (faceTail (a := a) v) = _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      NatTrans.id_app]
    exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Category.id_comp _)
  · refine ((A.obj m).map_comp _ _).symm.trans (Eq.trans ?_ ((A.obj m).map_comp _ _))
    refine congrArg (fun t => (A.obj m).map (Quiver.Hom.op t)) (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · exact (Category.comp_id (X := (⦋a⦌ : SimplexCategory)) (Y := ⦋a⦌) _).trans rfl
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
    · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The pins at a vertex, restricted to a face. -/
theorem map_faceTail_π (w : Fin (a + 1)) :
    (Functor.uncurry.obj (Functor.uncurry.obj (zeroRow A ⋙ vertexPowers (n + 1)))).map
        (Prod.mkHom (𝟙 (m, op ⦋a⦌)) (faceTail (n := n) (a := a) v)) ≫
      vertexPower.π (op ⦋a⦌) _ w ≫ (A.obj m).map (simplexIndexIso n ⦋0⦌).hom.op =
      (vertexPower.π (op ⦋a⦌) _ w ≫ zeroRowMap m ⦋a⦌ ⦋b⦌) ≫
        (((A.obj m).cells 1).obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ v).op := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (uncurry_vertexPowers_map_π (zeroRow A) (𝟙 m) (𝟙 (op ⦋a⦌)) (faceTail (a := a) v) w)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (vertexPower.π (op ⦋a⦌) _ w ≫ ·) ?_
  rw [show (zeroRow A).map (𝟙 m) = 𝟙 _ from CategoryTheory.Functor.map_id _ _, NatTrans.id_app]
  refine (congrArg (· ≫ _) (Category.id_comp _)).trans ?_
  refine ((A.obj m).map_comp _ _).symm.trans (Eq.trans ?_ ((A.obj m).map_comp _ _))
  refine congrArg (fun t => (A.obj m).map (Quiver.Hom.op t)) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The paths along the faces are the restricted pins along the edge. -/
theorem readPath_faceElement (w : Fin (a + 1)) :
    readPath (elementMap (faceElement s v)) w =
      (s ≫ repointedPinsMap w) ≫ (ihom Δ[1]).map
        ((((A.obj m).cells 1).obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ v).op) := by
  let c : ((m, op ⦋a⦌), op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ) ⟶
      ((m, op ⦋a⦌), op (zeroIndex (n + 1))) :=
    Prod.mkHom (𝟙 (m, op ⦋a⦌)) (faceTail (a := a) v)
  rw [elementMap_faceElement]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((congrArg (s ≫ ·)
    (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))
  refine congrArg (s ≫ ·) ?_
  refine Eq.trans ?_ (congrArg (hoPullback.path _ _ ≫ ·) ((ihom Δ[1]).map_comp _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (map_comp_path_hoPullbackFunctor (vertexLegs A) (markLegs A (pointingTarget τ)) c)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (hoPullback.path _ _ ≫ ·)
    (((ihom Δ[1]).map_comp _ _).symm.trans (congrArg (ihom Δ[1]).map (map_faceTail_π v w))))

/-- **The simplices along the faces are the rows of the pinned cell of paths.** -/
theorem pointed_simplex_faceElement
    (h : IsMarked (pinnedMark (FFT.powerSpace Δ[1] ((A.obj m).cells 1)))) :
    ((readFamily (elementMap (faceElement s v))).pointed h).simplex =
      rowAt (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) (repointedPathPin s) := by
  refine (rowAt_pathPin (h₀' := (readFamily (elementMap (faceElement s v))).path_zero)
    (h₁' := (readFamily (elementMap (faceElement s v))).path_one) _ (readCell_faceElement s v)
    (fun w => ?_) (fun w => readPath_faceElement s v w)).symm
  refine (pointEdgeMap_readPoint _ w).trans ((congrArg (· ≫ pathSpace.ev _ 1)
    (readPath_faceElement s v w)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathSpace.map_ev _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Category.assoc _ _ _)).trans ?_)
  refine (congrArg (fun t => (s ≫ t) ≫ _) (repointedPinsMap_ev_one w).symm).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (s ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
  rw [markDegeneracy, ← Functor.map_comp, ← op_comp,
    SimplexCategory.isTerminalZero.hom_ext (_ ≫ _) (𝟙 (⦋0⦌ : SimplexCategory)), op_id,
    CategoryTheory.Functor.map_id]

/-- **The points along the faces are the pinned edges of paths of the new objects.** -/
theorem pointed_point_faceElement
    (h : IsMarked (pinnedMark (FFT.powerSpace Δ[1] ((A.obj m).cells 1)))) (w : Fin (a + 1)) :
    ((readFamily (elementMap (faceElement s v))).pointed h).point w =
      pointPathPin (s ≫ repointedObjectMap w ≫ τ.app m) := by
  have hr := readPoint_faceElement s v w
  have he : pointEdgeMap (τ := τ) (readPoint (elementMap (faceElement s v)) w) =
      (s ≫ repointedObjectMap w ≫ τ.app m) ≫
        hoPullback.fst ((endMap A 1).app m) ((baseMap A e).app m) :=
    (congrArg (pointEdgeMap (τ := τ)) hr).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ hoPullback.fst ((endMap A 1).app m) ((baseMap A e).app m))
        (Category.assoc s (repointedObjectMap w) (τ.app m))))
  have hs : pointStartMap (τ := τ) (readPoint (elementMap (faceElement s v)) w) =
      (s ≫ repointedObjectMap w ≫ τ.app m) ≫
        hoPullback.path ((endMap A 1).app m) ((baseMap A e).app m) :=
    (congrArg (pointStartMap (τ := τ)) hr).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ hoPullback.path ((endMap A 1).app m) ((baseMap A e).app m))
        (Category.assoc s (repointedObjectMap w) (τ.app m))))
  have ht : pointEdgeMap (τ := τ) (readPoint (elementMap (faceElement s v)) w) ≫
      FFT.vertexMap ((A.obj m).cells 1) (1 : Fin 2) =
        (s ≫ repointedObjectMap w ≫ τ.app m) ≫ (pointTarget A e).app m := by
    refine (congrArg (· ≫ _) he).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (fun t => _ ≫ hoPullback.fst _ _ ≫ t) (endMap_app (m := m) (0 : Fin 2)).symm
  let σ : Δ[1] ⟶ (pointFibre A e).obj m := s ≫ repointedObjectMap w ≫ τ.app m
  refine (rowAt_pathPin (Y := (A.obj m).cells 1) (a := 1) (b := 0)
    (c := σ ≫ hoPullback.fst ((endMap A 1).app m) ((baseMap A e).app m))
    (q := pointPathMarks σ) (γ := pointPathPins σ)
    (h₀' := (readFamily (elementMap (faceElement s v))).pointPaths_zero w)
    (h₁' := (readFamily (elementMap (faceElement s v))).pointPaths_one w)
    (𝟙 (⦋0⦌ : SimplexCategory)) ?_
    (Fin.forall_fin_two.2 ⟨(Matrix.cons_val_zero _ _).trans (Matrix.cons_val_zero _ _).symm, ht⟩)
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩)).symm.trans
      (show rowAt (𝟙 (⦋0⦌ : SimplexCategory)) (pointPathPin σ) = pointPathPin σ by
        rw [rowAt, op_id, CategoryTheory.Functor.map_id]
        rfl)
  · exact he.trans ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
      ((((A.obj m).cells 1) _⦋1⦌).map_id (op ⦋0⦌)).symm))
  · exact hs.trans ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
      (((ihom Δ[1]).map_id _).symm.trans (congrArg (ihom Δ[1]).map
        ((((A.obj m).cells 1) _⦋0⦌).map_id (op ⦋0⦌)).symm))))
  · exact ((congrArg (· ≫ pathSpace.const _) ht).trans (Category.assoc _ _ _)).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
        (((ihom Δ[1]).map_id _).symm.trans (congrArg (ihom Δ[1]).map
          ((((A.obj m).cells 1) _⦋0⦌).map_id (op ⦋0⦌)).symm))))

variable (hA : ∀ m, IsNUpleSegal (A.obj m))

/-- The arrow of a marked simplex is the arrow of the evaluated pointing. -/
theorem markArrow_mk {x : (SegalGamma × SimplexCategoryᵒᵖ) × SimplexCategoryᵒᵖ}
    (z : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj x)
    (u : Marks _ (readingMarks (τ := τ) hA) x z)
    (v : (SSet.stdSimplex.obj x.2.unop : SSet.{u}) _⦋0⦌) (i j : Fin (x.1.2.unop.len + 1))
    (hij : i ≤ j) :
    markArrow hA ⟨z, u⟩ v i j hij = HoPoint.arrow (FFT.mapPointing
      (FFT.FamilyObj.evalMap (P := (readingFamilies hA).obj ⟨x, z⟩)
        (cellsRows hA x.1.1) (cellsColumns hA x.1.1) v) (u.pointing i j hij)) :=
  rfl

/-- The marking at an end of a marked edge of simplices, read at that end. -/
theorem markArrow_intervalVertex
    (z : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋a⦌), op ⦋1⦌))
    (u : Marks _ (readingMarks (τ := τ) hA) ((m, op ⦋a⦌), op ⦋1⦌) z) (i : Fin 2)
    (w w' : Fin (a + 1)) (hw : w ≤ w') :
    markArrow hA ((markedSimplices (readingMarks (τ := τ) hA)).map
        (Prod.mkHom (𝟙 (m, op ⦋a⦌)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) ⟨z, u⟩)
        FFT.pointVertexZero w w' hw =
      markArrow hA ⟨z, u⟩ (SSet.stdSimplex.obj₀Equiv.symm i) w w' hw := by
  refine (markArrow_map hA
    (y := ((m, op ⦋a⦌), op ⦋0⦌)) (Prod.mkHom (𝟙 (m, op ⦋a⦌))
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) z u FFT.pointVertexZero w w' hw).trans ?_
  have hid : cellsImage hA (𝟙 m) = FFT.markMapId (isMarked_pinned (cellsRows hA m)
      (cellsColumns hA m)) := by
    have e₀ : cellsMap 1 (A.map (𝟙 m)) = 𝟙 _ := (congrArg (cellsMap 1) (A.map_id m)).trans rfl
    refine FFT.FamilyObj.markMap_ext ?_ (funext fun x => ?_)
    · exact (congrArg pinnedMap e₀).trans (Bridge.pinnedMap_id _)
    · exact congrArg (fun t => mapPoint t x) e₀
  have hv : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).app (op ⦋0⦌)
      FFT.pointVertexZero = (SSet.stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) :=
    rfl
  refine (FFT.arrow_mapPointing_of_eq_id hid _).trans ?_
  exact (congrArg (fun t => HoPoint.arrow (markPointing hA z u t w w' hw)) hv).trans
    (markArrow_mk hA (x := ((m, op ⦋a⦌), op ⦋1⦌)) z u _ w w' hw).symm

/-- A marking of an edge of simplices is a pointing of paths between the edges of its family. -/
theorem exists_pointing_of_markedEdge
    (z : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋1⦌), op ⦋1⦌))
    (u : Marks _ (readingMarks (τ := τ) hA) ((m, op ⦋1⦌), op ⦋1⦌) z)
    {x₀ x₁ x₂ : MarkedBicat (pathsMarked (cellsRows hA m) (cellsColumns hA m))}
    (p : MarkedArr (pathsMarked (cellsRows hA m) (cellsColumns hA m)) x₀ x₁)
    (q : MarkedArr (pathsMarked (cellsRows hA m) (cellsColumns hA m)) x₀ x₂)
    (f : MarkedArr (pathsMarked (cellsRows hA m) (cellsColumns hA m)) x₁ x₂)
    (hp : ((readFamily (elementMap ⟨((m, op ⦋1⦌), op ⦋1⦌), z⟩)).pointed
      (pathsMarked (cellsRows hA m) (cellsColumns hA m))).point (0 : Fin 2) = p.edge)
    (hq : ((readFamily (elementMap ⟨((m, op ⦋1⦌), op ⦋1⦌), z⟩)).pointed
      (pathsMarked (cellsRows hA m) (cellsColumns hA m))).point (1 : Fin 2) = q.edge)
    (hf : ((readFamily (elementMap ⟨((m, op ⦋1⦌), op ⦋1⦌), z⟩)).pointed
      (pathsMarked (cellsRows hA m) (cellsColumns hA m))).simplex = f.edge) :
    ∃ π : FFT.Pointing p q f, ∀ i : Fin 2,
      HoPoint.arrow (FFT.mapPointing
          (endMarkMap (cellsRows hA m) (cellsColumns hA m) i) π) =
        markArrow hA (⟨z, u⟩ : Σ t, Marks _ (readingMarks (τ := τ) hA) _ t)
          (SSet.stdSimplex.obj₀Equiv.symm i) (0 : Fin 2) 1 (Fin.zero_le _) := by
  let P : FFT.FamilyObj.{u} := (readingFamilies hA).obj ⟨((m, op ⦋1⦌), op ⦋1⦌), z⟩
  obtain ⟨π, hπ⟩ := FFT.exists_pointing_of_edges (h := isMarked_pinned P.row P.column)
    (h' := isMarked_pinned (cellsRows hA m) (cellsColumns hA m))
    (p' := p) (q' := q) (f' := f) (u.pointing (0 : Fin 2) 1 (Fin.zero_le _))
    hp hq ((CobordismLow.DimensionTwo.DualPart.edgeOf_self _).trans hf)
  refine ⟨π, fun i => (hπ (FFT.FamilyObj.evalMap (P := P) (cellsRows hA m) (cellsColumns hA m)
    (SSet.stdSimplex.obj₀Equiv.symm i))).trans ?_⟩
  exact (markArrow_mk hA (x := ((m, op ⦋1⦌), op ⦋1⦌)) z u _ _ _ _).symm

/-- **A marking along an edge of cells is a pointing of paths.** Its ends are the markings read at
the ends. -/
theorem exists_pointing_of_marking
    (s : Δ[1] ⟶ ((repointed A (pointingTarget τ)).obj m).obj (op (cellIndex n ⦋1⦌ ⦋b⦌)))
    (v : Fin (b + 1)) (u : (readingMarks (τ := τ) hA).obj (faceElement s v))
    {x y z : MarkedBicat (pathsMarked (cellsRows hA m) (cellsColumns hA m))}
    (p : MarkedArr (pathsMarked (cellsRows hA m) (cellsColumns hA m)) x y)
    (q : MarkedArr (pathsMarked (cellsRows hA m) (cellsColumns hA m)) x z)
    (f : MarkedArr (pathsMarked (cellsRows hA m) (cellsColumns hA m)) y z)
    (hp : p.edge = pointPathPin (s ≫ repointedObjectMap 0 ≫ τ.app m))
    (hq : q.edge = pointPathPin (s ≫ repointedObjectMap 1 ≫ τ.app m))
    (hf : f.edge = rowAt (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) (repointedPathPin s)) :
    ∃ π : FFT.Pointing p q f, ∀ i : Fin 2,
      HoPoint.arrow (FFT.mapPointing
          (endMarkMap (cellsRows hA m) (cellsColumns hA m) i) π) =
        markArrow hA (⟨(faceElement s v).2, u⟩ : Σ t, Marks _ (readingMarks (τ := τ) hA) _ t)
          (SSet.stdSimplex.obj₀Equiv.symm i) (0 : Fin 2) 1 (Fin.zero_le _) := by
  let h := pathsMarked (cellsRows hA m) (cellsColumns hA m)
  have e₀ := (pointed_point_faceElement s v h (0 : Fin 2)).trans hp.symm
  have e₁ := (pointed_point_faceElement s v h (1 : Fin 2)).trans hq.symm
  have e₂ := (pointed_simplex_faceElement s v h).trans hf.symm
  exact exists_pointing_of_markedEdge hA (faceElement s v).2 u p q f e₀ e₁ e₂

end BraidedDualizability.FramedPart

end
