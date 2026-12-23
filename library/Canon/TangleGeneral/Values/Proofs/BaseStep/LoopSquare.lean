import Canon.TangleGeneral.Values.Proofs.BaseStep.CornerSquare
import Canon.TangleGeneral.Values.Proofs.BaseStep.Gluing
import Canon.TangleGeneral.Values.Proofs.BaseStep.Halves
import Canon.TangleGeneral.Values.Proofs.CapGood.Solid
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeBased

/-!
# Right edges of loops as based squares

An edge of the based fibre of a solid is a square of the bottom plane whose two sides in the first
direction are the base, and with that direction read backwards its first vertex is the target and
its second the source.  So maps out of the right short edge into the based fibre are squares whose
sides are those given by the ends of the edge.

## Main definitions

* `TangleGeneral.Values.loopSquare`, `loopVertex`: edges and objects of the based fibre as squares
  and edges.
* `TangleGeneral.Values.endsToSides`: the four sides given by the ends of an edge.

## Main results

* `TangleGeneral.Values.isPullback_endsToSides`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherCat (NUpleSimplicialSpace appendZeroFunctor toZero)
open CobordismLow.Local (pairIndex cornerLeft)
open CobordismLow.DimensionTwo.DualPart (cellIndex rightVertices)
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The vertex at the outer end of the right short edge. -/
abbrev outerVertex : op pairIndex ⟶ op (cellIndex 0 0) :=
  pairMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)

/-- The outer vertex ends the right short edge. -/
theorem outerVertex_eq_right : outerVertex = topEdge 2 3 (Fin.le_last 2) ≫ edgeEnd 1 :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl))
    | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl)))

/-- The outer vertex is a common face of the left sides and the right short edge. -/
theorem outerVertex_mem : labelledFace outerVertex ∈ cornerLeft ⊓ rightEdge := by
  have hr := rightEdge.lower (labelledFace_comp_le _ (edgeEnd 1)) topEdge_mem_rightEdge
  rw [← outerVertex_eq_right] at hr
  refine ⟨⟨rightEdge_le hr, fun h ↦ ?_⟩, hr⟩
  obtain ⟨q, hq⟩ := (mem_labelledFace_iff outerVertex 0 2).1
    (h.2.1 (Finset.mem_insert_self _ _))
  exact absurd hq (by revert q; decide)

/-- A common face is one of the two vertices. -/
theorem exists_vertex_comp {J : (Fin 2 → SimplexCategory)ᵒᵖ} (g : op pairIndex ⟶ J)
    (hg : labelledFace g ∈ cornerLeft ⊓ rightEdge) :
    ∃ i : Fin 2, ∃ a, (![midVertex, outerVertex] i) ≫ a = g := by
  obtain ⟨h₀, h₁⟩ := subset_of_mem_rightEdge hg.2
  rcases (by decide : ∀ a : Finset (Fin 4), a ⊆ {2, 3} → ¬({2, 3} ⊆ a) → a ⊆ {2} ∨ a ⊆ {3})
      _ h₀ (fun e ↦ hg.1.2 ⟨zero_mem_labelledFace g, e, fun x hx ↦ by
        rw [Finset.mem_singleton.1 hx,
          ← Finset.mem_singleton.1 (h₁ ((mem_labelledFace_iff g 1 _).2 ⟨0, rfl⟩))]
        exact (mem_labelledFace_iff g 1 _).2 ⟨0, rfl⟩⟩) with h | h
  · exact ⟨0, exists_midVertex_comp g h h₁⟩
  · refine ⟨1, Quiver.Hom.op fun i ↦ match i with
      | 0 => SimplexCategory.const (J.unop 0) ⦋0⦌ 0
      | 1 => SimplexCategory.const (J.unop 1) ⦋0⦌ 0, Quiver.Hom.unop_inj (funext fun i ↦ ?_)⟩
    match i with
    | 0 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦
        (Finset.mem_singleton.1 (h ((mem_labelledFace_iff g 0 _).2 ⟨q, rfl⟩))).symm))
    | 1 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦
        (Finset.mem_singleton.1 (h₁ ((mem_labelledFace_iff g 1 _).2 ⟨q, rfl⟩))).symm))

variable (X : Local.Diagram 3)

/-- The index of an edge of the edge plane, as that of a square of the bottom plane. -/
theorem loopSquareIndex :
    (consIndex ⦋1⦌ 2).obj (cellIndex 1 0) = (appendZeroFunctor 2 1).obj (cellIndex 1 1) :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- The index of an object of the edge plane, as that of an edge of the bottom plane. -/
theorem loopVertexIndex :
    (consIndex ⦋1⦌ 2).obj (cellIndex 0 0) = (appendZeroFunctor 2 1).obj (cellIndex 1 0) :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- The index of an end of an edge, as that of a side of a square. -/
theorem loopSideIndex :
    (consIndex ⦋0⦌ 2).obj (cellIndex 1 0) = (appendZeroFunctor 2 1).obj (cellIndex 0 1) :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- Restrictions along maps agreeing in every direction, up to identifications of indices. -/
theorem map_eqToHom_comp {A B C D : (Fin 3 → SimplexCategory)ᵒᵖ} (h : A = B) (g : B ⟶ C)
    (f : A ⟶ D) (h' : D = C)
    (e : ∀ i, g.unop i ≫ eqToHom (congrFun (congrArg unop h).symm i) =
      eqToHom (congrFun (congrArg unop h').symm i) ≫ f.unop i) :
    X.map (eqToHom h) ≫ X.map g = X.map f ≫ X.map (eqToHom h') := by
  subst h h'
  have : g = f := Quiver.Hom.unop_inj (funext fun i ↦ by simpa using e i)
  simp [this]

/-- Edges of the edge plane are squares of the bottom plane. -/
def planeSquare : X.obj ((consIndex ⦋1⦌ 2).op.obj (op (cellIndex 1 0))) ⟶
    (Values.reverse 1 (bottomPlane X)).obj (op (cellIndex 1 1)) :=
  X.map (eqToHom (congrArg op loopSquareIndex))

/-- Objects of the edge plane are edges of the bottom plane. -/
def planeVertex : X.obj ((consIndex ⦋1⦌ 2).op.obj (op (cellIndex 0 0))) ⟶
    (Values.reverse 1 (bottomPlane X)).obj (op (cellIndex 1 0)) :=
  X.map (eqToHom (congrArg op loopVertexIndex))

/-- Ends of edges of the edge plane are sides of squares. -/
def planeSide : X.obj ((consIndex ⦋0⦌ 2).op.obj (op (cellIndex 1 0))) ⟶
    (Values.reverse 1 (bottomPlane X)).obj (op (cellIndex 0 1)) :=
  X.map (eqToHom (congrArg op loopSideIndex))

instance : IsIso (planeSquare X) := by
  unfold planeSquare
  exact Functor.map_isIso X _

instance : IsIso (planeVertex X) := by
  unfold planeVertex
  exact Functor.map_isIso X _

instance : IsIso (planeSide X) := by
  unfold planeSide
  exact Functor.map_isIso X _

/-- The target of the square of an edge is its first vertex. -/
theorem planeSquare_target :
    planeSquare X ≫ (Values.reverse 1 (bottomPlane X)).map squareTarget =
      X.map ((consIndex ⦋1⦌ 2).op.map (edgeEnd 0)) ≫ planeVertex X :=
  map_eqToHom_comp X _ _ _ _ fun i ↦ by
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
      fin_cases x <;> rfl))

/-- The source of the square of an edge is its second vertex. -/
theorem planeSquare_source :
    planeSquare X ≫ (Values.reverse 1 (bottomPlane X)).map squareSource =
      X.map ((consIndex ⦋1⦌ 2).op.map (edgeEnd 1)) ≫ planeVertex X :=
  map_eqToHom_comp X _ _ _ _ fun i ↦ by
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
      fin_cases x <;> rfl))

/-- The sides of the square of an edge are its ends in the first direction. -/
theorem planeSquare_side (v : Fin 2) :
    planeSquare X ≫ (Values.reverse 1 (bottomPlane X)).map (squareSide v) =
      (endMap X v).app (op (cellIndex 1 0)) ≫ planeSide X :=
  map_eqToHom_comp X _ _ _ _ fun i ↦ by
    fin_cases i <;> fin_cases v <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun x ↦ by fin_cases x <;> rfl))

/-- The right short edge with all its faces is a box. -/
theorem rightEdge_eq : rightEdge = boxFaces rightVertices :=
  congrArg LowerSet.Iic (Prod.ext (funext fun i ↦ match i with
    | 0 => rfl
    | 1 => rfl) rfl)

variable (p : NUpleSimplicialSpace.Obj X)

/-- **An edge of the based fibre as a square** of the bottom plane read backwards. -/
def loopSquare : (loopFibre X p).obj (op (cellIndex 1 0)) ⟶
    (Values.reverse 1 (bottomPlane X)).obj (op (cellIndex 1 1)) :=
  (loopSub X p).ι.app _ ≫ planeSquare X

/-- An object of the based fibre as an edge. -/
def loopVertex : (loopFibre X p).obj (op (cellIndex 0 0)) ⟶
    (Values.reverse 1 (bottomPlane X)).obj (op (cellIndex 1 0)) :=
  (loopSub X p).ι.app _ ≫ planeVertex X

/-- The degenerate side at the base. -/
def sideBase : ((Values.reverse 1 (bottomPlane X)).obj (op (cellIndex 0 1))) _⦋0⦌ :=
  (X.map (toZero ((appendZeroFunctor 2 1).obj (cellIndex 0 1))).op).app (op ⦋0⦌) p

/-- **The four sides given by the ends of a right short edge.** -/
def endsToSides : mapSpace (shape (cornerLeft ⊓ rightEdge)).toDiagram (loopFibre X p) ⟶
    sidesSpace (Values.reverse 1 (bottomPlane X)) :=
  lift (lift (faceEval midVertex midVertex_mem ≫ loopVertex X p)
      (faceEval outerVertex outerVertex_mem ≫ loopVertex X p))
    (lift (SSet.const (sideBase X p)) (SSet.const (sideBase X p)))

/-- The sides of the square of a right short edge are those given by its ends. -/
theorem edgeEndsMap_endsToSides :
    edgeEndsMap (loopFibre X p) ≫ endsToSides X p =
      (faceEval (topEdge 2 3 (Fin.le_last 2)) topEdge_mem_rightEdge ≫ loopSquare X p) ≫
        squareSides (Values.reverse 1 (bottomPlane X)) := by
  have hv : ∀ (i : Fin 2), (loopFibre X p).map (edgeEnd i) ≫ (loopSub X p).ι.app _ =
      (loopSub X p).ι.app _ ≫ X.map ((consIndex ⦋1⦌ 2).op.map (edgeEnd i)) :=
    fun i ↦ (loopSub X p).ι.naturality (edgeEnd i)
  simp only [endsToSides, squareSides, comp_lift, loopSquare, loopVertex, Category.assoc,
    planeSquare_target, planeSquare_source, planeSquare_side]
  congr 1 <;> congr 1
  · rw [← reassoc_of% hv 0, ← Category.assoc, precomp_shapeMap_faceEval,
      reassoc_of% faceEval_map _ (edgeEnd 0) topEdge_mem_rightEdge midVertex_eq_right]
  · rw [← reassoc_of% hv 1, ← Category.assoc, precomp_shapeMap_faceEval,
      reassoc_of% faceEval_map _ (edgeEnd 1) topEdge_mem_rightEdge outerVertex_eq_right]
  all_goals
    rw [SSet.comp_const]
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun e ↦ ?_
    simp only [NatTrans.comp_app_apply]
    erw [endMap_loop, map_objValue]
    rfl

/-- **Right short edges of the based fibre are squares with the sides given by their ends.** -/
theorem isPullback_endsToSides :
    IsPullback (edgeEndsMap (loopFibre X p))
      (faceEval (topEdge 2 3 (Fin.le_last 2)) topEdge_mem_rightEdge ≫ loopSquare X p)
      (endsToSides X p) (squareSides (Values.reverse 1 (bottomPlane X))) := by
  have hiso : IsIso (faceEval (Y := loopFibre X p) (topEdge 2 3 (Fin.le_last 2))
      topEdge_mem_rightEdge) := by
    have e : boxFace rightVertices = topEdge 2 3 (Fin.le_last 2) :=
      Quiver.Hom.unop_inj (funext fun i ↦ match i with
        | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ match x with
          | (0 : Fin 2) => rfl
          | (1 : Fin 2) => rfl))
        | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ match x with
          | (0 : Fin 1) => rfl)))
    have hm : labelledFace (boxFace rightVertices) ∈ rightEdge :=
      e ▸ topEdge_mem_rightEdge
    rw [← faceEval_congr (h := hm) (h' := topEdge_mem_rightEdge) e]
    exact isIso_boxEval_of_eq _ rightEdge_eq hm _
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨by rw [← NatTrans.comp_app, ← NatTrans.comp_app, edgeEndsMap_endsToSides], ?_, ?_⟩
  · intro e e' h
    refine ((isIso_iff_bijective ((faceEval (Y := loopFibre X p) (topEdge 2 3 (Fin.le_last 2))
      topEdge_mem_rightEdge).app l)).1 inferInstance).1 (Subtype.ext ?_)
    exact ((isIso_iff_bijective ((planeSquare X).app l)).1
      inferInstance).1 h.2
  · intro t σ h
    obtain ⟨z, hz⟩ := ((isIso_iff_bijective
      ((planeSquare X).app l)).1 inferInstance).2 σ
    have hside : ∀ v, ((endMap X v).app (op (cellIndex 1 0))).app l z =
        objValue X p ((consIndex ⦋0⦌ 2).op.obj (op (cellIndex 1 0))) l := fun v ↦ by
      refine ((isIso_iff_bijective
        ((planeSide X).app l)).1 inferInstance).1 ?_
      rw [← NatTrans.comp_app_apply, ← planeSquare_side, NatTrans.comp_app_apply, hz]
      erw [map_objValue]
      have hcomp := congrArg Prod.snd h
      fin_cases v
      · exact (congrArg Prod.fst hcomp).symm
      · exact (congrArg Prod.snd hcomp).symm
    let u : ((loopFibre X p).obj (op (cellIndex 1 0))).obj l :=
      ⟨z, Prod.ext (hside 0) (hside 1)⟩
    obtain ⟨e, he⟩ := ((isIso_iff_bijective ((faceEval (Y := loopFibre X p)
      (topEdge 2 3 (Fin.le_last 2)) topEdge_mem_rightEdge).app l)).1 inferInstance).2 u
    have hσ : (faceEval (topEdge 2 3 (Fin.le_last 2)) topEdge_mem_rightEdge ≫
        loopSquare X p).app l e = σ := by
      rw [NatTrans.comp_app_apply, he]
      exact hz
    refine ⟨e, ?_, hσ⟩
    have hsides : (endsToSides X p).app l ((edgeEndsMap (loopFibre X p)).app l e) =
        (endsToSides X p).app l t := by
      rw [← NatTrans.comp_app_apply, edgeEndsMap_endsToSides, NatTrans.comp_app_apply, hσ]
      exact h.symm
    have hinj : Function.Injective ((loopVertex X p).app l) := fun a b hab ↦ Subtype.ext
      (((isIso_iff_bijective ((planeVertex X).app l)).1
        inferInstance).1 hab)
    refine subEval_ext (S := shape (cornerLeft ⊓ rightEdge)) (fun _ : Fin 2 ↦ op (cellIndex 0 0))
      ![midVertex, outerVertex] (fun i {_ _} b ↦ ?_)
      (fun {_ _} g hg ↦ exists_vertex_comp g hg) fun i ↦ ?_
    · fin_cases i
      · exact (cornerLeft ⊓ rightEdge).lower (labelledFace_comp_le midVertex b) midVertex_mem
      · exact (cornerLeft ⊓ rightEdge).lower (labelledFace_comp_le outerVertex b) outerVertex_mem
    · fin_cases i
      · exact hinj (congrArg (fun q ↦ q.1.1) hsides)
      · exact hinj (congrArg (fun q ↦ q.1.2) hsides)

end TangleGeneral.Values

end
