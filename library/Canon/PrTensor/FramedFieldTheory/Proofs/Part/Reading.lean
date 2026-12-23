/-
Simplices of a change of objects read as families of pointed simplices.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.FirstCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Family
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointFibre
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Power
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedPart

/-!
# Reading a change of objects

For a map `τ` of a diagram `Q` to the point fibre, a simplex of the levels `(a, 0, …, 0)` of the
change of objects along the targets is a family of pointed simplices of the 1-cells: its cell,
at each vertex the edge and the start of the new object, and the path between them. This is
functorial in Segal's category, in `a` and in the simplex.

## Main definitions and results

* `BraidedDualizability.FramedPart.pointingTarget`: the targets of the new objects.
* `BraidedDualizability.FramedPart.readFamily`, `isImage_readFamily`.
* `BraidedDualizability.FramedPart.readingFamilies`, `readingMarks`: the functors on simplices.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.FFT (vertexMap)

noncomputable section

namespace BraidedDualizability.FramedPart

/-- A projection followed by a map of values, along the path between its two sides. -/
theorem comp_path_ev {K P X W Z Z' : SSet.{u}} (b : K ⟶ P) {f : P ⟶ X} {h : X ⟶ W}
    {w : W ⟶ Z'} {p : P ⟶ pathSpace Z} {k : Z ⟶ Z'} {g : X ⟶ Z} {i : Fin 2}
    (c : f ≫ g = p ≫ pathSpace.ev Z i) (e : h ≫ w = g ≫ k) :
    (b ≫ f ≫ h) ≫ w = (b ≫ p ≫ (ihom Δ[1]).map k) ≫ pathSpace.ev Z' i := by
  simp only [Category.assoc, pathSpace.map_ev, e]
  rw [reassoc_of% c]

/-- The uncurried structure maps in Segal's category and the first direction. -/
theorem uncurry_map_pair {J : Type w} [Category.{v} J] {n : ℕ}
    (F : J ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n)) {j j' : J} (f : j ⟶ j')
    {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (Functor.uncurry.obj (Functor.uncurry.obj F)).map
        (Prod.mkHom (Prod.mkHom f θ) (𝟙 k)) =
      ((F.map f).app a).app k ≫ ((F.obj j').map θ).app k := by
  show ((F.map f).app a ≫ (F.obj j').map θ).app k ≫ ((F.obj j').obj a').map (𝟙 k) = _
  simp

/-- The levels `(a, 0, …, 0)` of a diagram given by its levels in the first direction, relabelled,
are natural. -/
theorem rowObjects_map_joinFirst {J : Type w} [Category.{v} J] {n : ℕ}
    (L : J ⥤ SimplicialObject (NUpleSimplicialSpace.{u} (n + 1))) {j j' : J} (f : j ⟶ j')
    {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') :
    (rowObjects (L ⋙ joinFirst (n + 1))).map (Prod.mkHom f θ) ≫
        ((L.obj j').obj a').map (relabelFirst n (zeroIndex (n + 1))).op =
      ((L.obj j).obj a).map (relabelFirst n (zeroIndex (n + 1))).op ≫
        ((L.map f).app a).app (op (zeroIndex (n + 1))) ≫
          ((L.obj j').map θ).app (op (zeroIndex (n + 1))) := by
  let k : (Fin (n + 1) → SimplexCategory)ᵒᵖ := op ((consFunctor n).obj (⦋0⦌, zeroIndex n))
  have e : (rowObjects (L ⋙ joinFirst (n + 1))).map (Prod.mkHom f θ) =
      ((L.map f).app a).app k ≫ ((L.obj j').map θ).app k := by
    show (((L.map f).app a).app _) ≫
      (((L.obj j').map θ).app _ ≫ ((L.obj j').obj a').map (𝟙 _)) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  let r : k ⟶ op (zeroIndex (n + 1)) := (relabelFirst n (zeroIndex (n + 1))).op
  change _ ≫ ((L.obj j').obj a').map r = ((L.obj j).obj a).map r ≫ _
  refine (congrArg (· ≫ ((L.obj j').obj a').map r) e).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (((L.map f).app a).app k ≫ ·) (((L.obj j').map θ).naturality r).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ ((L.obj j').map θ).app _) (((L.map f).app a).naturality r).symm).trans ?_
  exact Category.assoc _ _ _

/-- The index of simplices of 1-cells is natural in their size. -/
theorem simplexIndexIso_naturality (n : ℕ) {a a' : SimplexCategory} (θ : a' ⟶ a) :
    (cellIndexFunctor 1 (n + 2)).map (Prod.mkHom θ (𝟙 ⦋0⦌)) ≫ (simplexIndexIso n a).hom =
      (simplexIndexIso n a').hom ≫
        (consFunctor (n + 1)).map (Prod.mkHom θ (𝟙 (zeroIndex (n + 1)))) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (Category.comp_id θ).trans (Category.id_comp θ).symm
  · refine Fin.cases ?_ (fun i => ?_) i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2))

/-- The objects of the 1-cells, in the coordinates of the objects. -/
def vertexRelabel : vertexSpaces A ⟶ A ⋙ objectSpace (n + 1) :=
  Functor.whiskerLeft A ((evaluation _ _).map (simplexIndexIso n ⦋0⦌).inv.op)

variable {A} {e : (A.obj (0 : ℕ)).Obj} {Q : SegalGamma ⥤ SSet.{u}}

/-- The target of a new object. -/
def pointingTarget (τ : Q ⟶ pointFibre A e) : Q ⟶ A ⋙ objectSpace (n + 1) :=
  τ ≫ pointTarget A e ≫ vertexRelabel A

variable (τ : Q ⟶ pointFibre A e)

/-- The levels `(a, 0, …, 0)` of the change of objects along the targets, as homotopy fibre
products. -/
abbrev pointedRow : SegalGamma × SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  Prod.sectL (SegalGamma × SimplexCategoryᵒᵖ) (op (zeroIndex (n + 1))) ⋙
    hoPullbackFunctor (vertexLegs A) (markLegs A (pointingTarget τ))

variable {τ} {K : SSet.{u}} {m : SegalGamma} {a : SimplexCategoryᵒᵖ}

/-- The cell of a simplex. -/
def readCell (b : K ⟶ (pointedRow τ).obj (m, a)) :
    K ⟶ (((A.obj m).cells 1).obj a) _⦋0⦌ :=
  b ≫ hoPullback.fst (vertexLegAt A m a (op (zeroIndex (n + 1))))
      ((vertexPower.obj a).map (markAt A (pointingTarget τ) m (op (zeroIndex (n + 1))))) ≫
    (A.obj m).map (simplexIndexIso n a.unop).hom.op

/-- The new object at a vertex of a simplex. -/
def readPoint (b : K ⟶ (pointedRow τ).obj (m, a)) (v : Fin (a.unop.len + 1)) : K ⟶ Q.obj m :=
  b ≫ hoPullback.snd (vertexLegAt A m a (op (zeroIndex (n + 1))))
      ((vertexPower.obj a).map (markAt A (pointingTarget τ) m (op (zeroIndex (n + 1))))) ≫
    vertexPower.π a (Q.obj m) v

/-- The path at a vertex of a simplex. -/
def readPath (b : K ⟶ (pointedRow τ).obj (m, a)) (v : Fin (a.unop.len + 1)) :
    K ⟶ pathSpace ((((A.obj m).cells 1) _⦋0⦌) _⦋0⦌) :=
  b ≫ hoPullback.path (vertexLegAt A m a (op (zeroIndex (n + 1))))
      ((vertexPower.obj a).map (markAt A (pointingTarget τ) m (op (zeroIndex (n + 1))))) ≫
    (ihom Δ[1]).map (vertexPower.π a _ v ≫ (A.obj m).map (simplexIndexIso n ⦋0⦌).hom.op)

/-- The edge of a new object. -/
abbrev pointEdgeMap (q : K ⟶ Q.obj m) : K ⟶ (((A.obj m).cells 1) _⦋1⦌) _⦋0⦌ :=
  q ≫ τ.app m ≫ hoPullback.fst ((endMap A 1).app m) ((baseMap A e).app m)

/-- The path at the start of the edge of a new object. -/
abbrev pointStartMap (q : K ⟶ Q.obj m) : K ⟶ pathSpace ((((A.obj m).cells 1) _⦋0⦌) _⦋0⦌) :=
  q ≫ τ.app m ≫ hoPullback.path ((endMap A 1).app m) ((baseMap A e).app m)

theorem endMap_app (i : Fin 2) :
    (endMap A i).app m = vertexMap ((A.obj m).cells 1) (1 - i) :=
  congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => (((A.obj m).cells 1).map θ.op).app (op ⦋0⦌))
    ((by decide : ∀ i : Fin 2, SimplexCategory.δ i = SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 - i)) i)

variable (b : K ⟶ (pointedRow τ).obj (m, a)) (v : Fin (a.unop.len + 1))

theorem readCell_vertexMap :
    readCell b ≫ vertexMap ((A.obj m).cells 1) v = readPath b v ≫ pathSpace.ev _ 0 := by
  refine comp_path_ev b (hoPullback.condition₀ _ _) ?_
  refine Eq.trans ?_ (Category.assoc (vertexLegAt A m a (op (zeroIndex (n + 1))))
    (vertexPower.π a _ v) ((A.obj m).map (simplexIndexIso n ⦋0⦌).hom.op))
  refine ((A.obj m).map_comp _ _).symm.trans (Eq.trans ?_ ((A.obj m).map_comp _ _))
  exact congrArg (fun t => (A.obj m).map t.op)
    (simplexIndexIso_naturality n (SimplexCategory.const ⦋0⦌ a.unop v))

theorem pointEdgeMap_readPoint :
    pointEdgeMap (τ := τ) (readPoint b v) ≫ vertexMap ((A.obj m).cells 1) (1 : Fin 2) =
      readPath b v ≫ pathSpace.ev _ 1 := by
  have h : pointEdgeMap (τ := τ) (readPoint b v) = b ≫ hoPullback.snd _ _ ≫
      vertexPower.π a (Q.obj m) v ≫ τ.app m ≫ hoPullback.fst _ _ :=
    (Category.assoc _ _ _).trans (congrArg (b ≫ ·) (Category.assoc _ _ _))
  rw [h]
  refine comp_path_ev b (hoPullback.condition₁ _ _) ?_
  refine Eq.trans ?_ (Category.assoc
    ((vertexPower.obj a).map (markAt A (pointingTarget τ) m (op (zeroIndex (n + 1)))))
    (vertexPower.π a _ v) ((A.obj m).map (simplexIndexIso n ⦋0⦌).hom.op))
  rw [vertexPower.map_π]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).trans (congrArg (vertexPower.π a (Q.obj m) v ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc
    (τ.app m ≫ (pointTarget A e).app m ≫ (vertexRelabel A).app m) _ _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (τ.app m ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (hoPullback.fst _ _ ≫ ·) ?_
  refine ((endMap_app (m := m) (0 : Fin 2)).symm.trans (Category.comp_id _).symm).trans
    (congrArg ((endMap A 0).app m ≫ ·) ?_)
  rw [show toZero (zeroIndex (n + 1)) = 𝟙 _ from hom_zeroIndex_ext _ _, op_id]
  refine ((congrArg ((A.obj m).map (simplexIndexIso n ⦋0⦌).inv.op ≫ ·)
    ((congrArg (· ≫ (A.obj m).map (simplexIndexIso n ⦋0⦌).hom.op)
      (CategoryTheory.Functor.map_id (((splitFirst (n + 1)).obj (A.obj m)).obj (op ⦋0⦌)) _)).trans
        (Category.id_comp _))).trans ?_).symm
  refine ((A.obj m).map_comp _ _).symm.trans ?_
  exact (congrArg (fun t => (A.obj m).map t.op) (simplexIndexIso n ⦋0⦌).hom_inv_id).trans
    ((A.obj m).map_id _)

theorem pointStartMap_zero (q : K ⟶ Q.obj m) :
    pointEdgeMap (τ := τ) q ≫ vertexMap ((A.obj m).cells 1) (0 : Fin 2) =
      pointStartMap (τ := τ) q ≫ pathSpace.ev _ 0 := by
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (q ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (τ.app m ≫ ·) ?_)
    (Category.assoc _ _ _).symm)
  exact (congrArg (hoPullback.fst _ _ ≫ ·) (endMap_app (m := m) (1 : Fin 2)).symm).trans
    (hoPullback.condition₀ _ _)

theorem pointStartMap_one (q : K ⟶ Q.obj m) :
    SSet.const (baseVertex A e m) = pointStartMap (τ := τ) q ≫ pathSpace.ev _ 1 := by
  refine Eq.trans ?_ ((congrArg (fun t => q ≫ τ.app m ≫ t)
    (hoPullback.condition₁ _ _)).trans ((congrArg (q ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ (congrArg (fun t => q ≫ τ.app m ≫ t) (SSet.comp_const _ _)).symm
  rw [SSet.comp_const, SSet.comp_const]

/-- **A simplex as a family of pointed simplices.** -/
def readFamily : FFT.SimplexFamily ((A.obj m).cells 1) (baseVertex A e m) K a.unop.len where
  simplex := readCell b
  edge v := pointEdgeMap (τ := τ) (readPoint b v)
  path v := readPath b v
  start v := pointStartMap (τ := τ) (readPoint b v)
  path_zero := readCell_vertexMap b
  path_one := pointEdgeMap_readPoint b
  start_zero _ := pointStartMap_zero _
  start_one _ := pointStartMap_one _

section Natural

variable {K' : SSet.{u}} {m' : SegalGamma} {a' : SimplexCategoryᵒᵖ} (f : m ⟶ m') (θ : a ⟶ a')

theorem pointedRow_map_fst :
    (pointedRow τ).map (Prod.mkHom f θ) ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫
      (((A.map f).app (op ((consFunctor (n + 1)).obj (a.unop, zeroIndex (n + 1))))) ≫
        (((splitFirst (n + 1)).obj (A.obj m')).map θ).app (op (zeroIndex (n + 1)))) :=
  ((hoPullbackFunctor.fst (vertexLegs A) (markLegs A (pointingTarget τ))).naturality
    (Prod.mkHom (Prod.mkHom f θ) (𝟙 (op (zeroIndex (n + 1)))))).trans
      (congrArg (hoPullback.fst _ _ ≫ ·) (uncurry_map_pair (A ⋙ splitFirst (n + 1)) f θ _))

theorem pointedRow_map_snd :
    (pointedRow τ).map (Prod.mkHom f θ) ≫ hoPullback.snd _ _ = hoPullback.snd _ _ ≫
      ((vertexPower.obj a).map (Q.map f) ≫ (vertexPower.map θ).app (Q.obj m')) :=
  ((hoPullbackFunctor.snd (vertexLegs A) (markLegs A (pointingTarget τ))).naturality
    (Prod.mkHom (Prod.mkHom f θ) (𝟙 (op (zeroIndex (n + 1)))))).trans
      (congrArg (hoPullback.snd _ _ ≫ ·)
        (uncurry_map_pair ((Q ⋙ Functor.const _) ⋙ vertexPowers (n + 1)) f θ _))

theorem pointedRow_map_path :
    (pointedRow τ).map (Prod.mkHom f θ) ≫ hoPullback.path _ _ = hoPullback.path _ _ ≫
      (ihom Δ[1]).map ((vertexPower.obj a).map
          ((A.map f).app (op ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1))))) ≫
        (vertexPower.map θ).app _) := by
  refine Eq.trans ?_ (congrArg (fun t => hoPullback.path _ _ ≫ (ihom Δ[1]).map t)
    (uncurry_map_pair (zeroRow A ⋙ vertexPowers (n + 1)) f θ (op (zeroIndex (n + 1)))))
  exact hoPullback.map_path _ _ _
    ((vertexLegs A).naturality (Prod.mkHom (Prod.mkHom f θ) (𝟙 (op (zeroIndex (n + 1)))))).symm
    ((markLegs A (pointingTarget τ)).naturality
      (Prod.mkHom (Prod.mkHom f θ) (𝟙 (op (zeroIndex (n + 1)))))).symm

theorem readCell_map :
    readCell (b ≫ (pointedRow τ).map (Prod.mkHom f θ)) =
      readCell b ≫ ((cellsMap 1 (A.map f)).app a).app (op ⦋0⦌) ≫
        (((A.obj m').cells 1).map θ).app (op ⦋0⦌) := by
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (congrArg (b ≫ ·) (Category.assoc
    (hoPullback.fst _ _) ((A.obj m).map (simplexIndexIso n a.unop).hom.op) _).symm |>.trans
      (Category.assoc _ _ _).symm))
  refine congrArg (b ≫ ·) ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ (A.obj m').map (simplexIndexIso n a'.unop).hom.op)
    (pointedRow_map_fst f θ)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (hoPullback.fst _ _ ≫ ·) ?_)
  let c := (consFunctor (n + 1)).map (Prod.mkHom θ.unop (𝟙 (zeroIndex (n + 1))))
  let d := (cellIndexFunctor 1 (n + 2)).map (Prod.mkHom θ.unop (𝟙 (⦋0⦌ : SimplexCategory)))
  have h : (A.obj m').map c.op ≫ (A.obj m').map (simplexIndexIso n a'.unop).hom.op =
      (A.obj m').map (simplexIndexIso n a.unop).hom.op ≫ (A.obj m').map d.op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun t => (A.obj m').map t.op) (simplexIndexIso_naturality n θ.unop).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (A.obj m').map d.op)
    ((A.map f).naturality (simplexIndexIso n a.unop).hom.op).symm).trans ?_
  exact Category.assoc _ _ _

variable (v : Fin (a'.unop.len + 1))

theorem readPoint_map :
    readPoint (b ≫ (pointedRow τ).map (Prod.mkHom f θ)) v =
      readPoint b (θ.unop.toOrderHom v) ≫ Q.map f := by
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (b ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ vertexPower.π a' (Q.obj m') v)
    (pointedRow_map_snd f θ)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (hoPullback.snd _ _ ≫ ·) ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((vertexPower.obj a).map (Q.map f) ≫ ·)
    (vertexPower.flip_obj_map_π (Q.obj m') θ v)).trans ?_
  exact vertexPower.map_π _ _

theorem readPath_map :
    readPath (b ≫ (pointedRow τ).map (Prod.mkHom f θ)) v =
      readPath b (θ.unop.toOrderHom v) ≫
        (ihom Δ[1]).map (((cellsMap 1 (A.map f)).app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (b ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (ihom Δ[1]).map (vertexPower.π a' _ v ≫
      (A.obj m').map (simplexIndexIso n ⦋0⦌).hom.op))
    (pointedRow_map_path f θ)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (hoPullback.path _ _ ≫ ·) ?_
  refine ((ihom Δ[1]).map_comp _ _).symm.trans (Eq.trans ?_ ((ihom Δ[1]).map_comp _ _))
  refine congrArg (ihom Δ[1]).map ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (vertexPower.flip_obj_map_π _ θ v)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (A.obj m').map (simplexIndexIso n ⦋0⦌).hom.op)
    (vertexPower.map_π _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (vertexPower.π a _ _ ≫ ·)
    ((A.map f).naturality (simplexIndexIso n ⦋0⦌).hom.op).symm).trans ?_
  exact (Category.assoc _ _ _).symm

theorem pointEdgeMap_map (q : K ⟶ Q.obj m) :
    pointEdgeMap (τ := τ) (q ≫ Q.map f) =
      pointEdgeMap (τ := τ) q ≫ ((cellsMap 1 (A.map f)).app (op ⦋1⦌)).app (op ⦋0⦌) := by
  have h := hoPullback.map_fst ((edgeSpaces A).map f) (𝟙 (Δ[0] : SSet.{u}))
    ((vertexSpaces A).map f) ((endMap A 1).naturality f).symm ((baseMap A e).naturality f).symm
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (q ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hoPullback.fst _ _)
    (τ.naturality f)).trans ((Category.assoc _ _ _).trans (congrArg (τ.app m ≫ ·) h)))

theorem pointStartMap_map (q : K ⟶ Q.obj m) :
    pointStartMap (τ := τ) (q ≫ Q.map f) = pointStartMap (τ := τ) q ≫
      (ihom Δ[1]).map (((cellsMap 1 (A.map f)).app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  have h := hoPullback.map_path ((edgeSpaces A).map f) (𝟙 (Δ[0] : SSet.{u}))
    ((vertexSpaces A).map f) ((endMap A 1).naturality f).symm ((baseMap A e).naturality f).symm
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (q ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hoPullback.path _ _)
    (τ.naturality f)).trans ((Category.assoc _ _ _).trans (congrArg (τ.app m ≫ ·) h)))

variable (κ : K' ⟶ K)

/-- **Reading is natural: simplices that correspond give families that correspond.** -/
theorem isImage_readFamily {b' : K' ⟶ (pointedRow τ).obj (m', a')}
    (h : κ ≫ b ≫ (pointedRow τ).map (Prod.mkHom f θ) = b') :
    (readFamily b).IsImage (readFamily b') (cellsMap 1 (A.map f)) κ θ.unop where
  base := mapPoint_baseVertex A e f
  simplex := by
    subst h
    exact ((congrArg (κ ≫ ·) (readCell_map b f θ)).symm).trans (Category.assoc _ _ _).symm
  edge v := by
    subst h
    have h₁ := congrArg (pointEdgeMap (τ := τ))
      ((congrArg (κ ≫ ·) (readPoint_map b f θ v)).trans (Category.assoc _ _ _).symm)
    exact (((congrArg (pointEdgeMap (τ := τ)) (Category.assoc κ _ _)).trans h₁).trans
      ((pointEdgeMap_map (τ := τ) f _).trans ((congrArg
        (· ≫ ((cellsMap 1 (A.map f)).app (op ⦋1⦌)).app (op ⦋0⦌)) (Category.assoc _ _ _)).trans
          (Category.assoc _ _ _)))).symm
  path v := by
    subst h
    exact ((congrArg (κ ≫ ·) (readPath_map b f θ v)).symm).trans (Category.assoc _ _ _).symm
  start v := by
    subst h
    have h₁ := congrArg (pointStartMap (τ := τ))
      ((congrArg (κ ≫ ·) (readPoint_map b f θ v)).trans (Category.assoc _ _ _).symm)
    exact (((congrArg (pointStartMap (τ := τ)) (Category.assoc κ _ _)).trans h₁).trans
      ((pointStartMap_map (τ := τ) f _).trans ((congrArg
        (· ≫ (ihom Δ[1]).map (((cellsMap 1 (A.map f)).app (op ⦋0⦌)).app (op ⦋0⦌)))
          (Category.assoc _ _ _)).trans (Category.assoc _ _ _)))).symm

end Natural

section Functor

variable (τ)

/-- The levels `(a, 0, …, 0)` of the change of objects, relabelled as the homotopy fibre
products. -/
def rowComparison : rowObjects (repointed A (pointingTarget τ)) ⟶ pointedRow τ where
  app x := (((repointedLevels A (pointingTarget τ)).obj x.1).obj x.2).map
    (relabelFirst n (zeroIndex (n + 1))).op
  naturality := fun ⟨m, a⟩ ⟨m', a'⟩ ⟨f, θ⟩ => by
    refine (rowObjects_map_joinFirst (repointedLevels A (pointingTarget τ)) f θ).trans
      (congrArg (_ ≫ ·) ?_)
    exact ((congrArg (hoPullbackFunctor (vertexLegs A) (markLegs A (pointingTarget τ))).map
      (Prod.ext (Prod.ext (Category.comp_id f).symm (Category.id_comp θ).symm)
        (Category.comp_id _).symm)).trans (Functor.map_comp _ _ _)).symm

variable {τ} (hA : ∀ m, IsNUpleSegal (A.obj m))

/-- The map out of the simplex of a marked element. -/
abbrev elementMap (z : (simplices (rowObjects (repointed A (pointingTarget τ)))).Elements) :
    SSet.stdSimplex.obj z.1.2.unop ⟶ (pointedRow τ).obj z.1.1 :=
  SSet.yonedaEquiv.symm z.2 ≫ (rowComparison τ).app z.1.1

theorem elementMap_map
    {z z' : (simplices (rowObjects (repointed A (pointingTarget τ)))).Elements} (φ : z ⟶ z') :
    SSet.stdSimplex.map φ.1.2.unop ≫ elementMap z ≫ (pointedRow τ).map φ.1.1 = elementMap z' := by
  refine (congrArg (fun t => SSet.stdSimplex.map φ.1.2.unop ≫ t)
    ((Category.assoc _ _ _).trans (congrArg (SSet.yonedaEquiv.symm z.2 ≫ ·)
      ((rowComparison τ).naturality φ.1.1).symm))).trans ?_
  let u := SSet.stdSimplex.map φ.1.2.unop ≫ SSet.yonedaEquiv.symm z.2
  refine (Category.assoc _ _ _).symm.trans ((Category.assoc u _ _).symm.trans ?_)
  refine congrArg (· ≫ (rowComparison τ).app z'.1.1)
    (SSet.yonedaEquiv.injective (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm))
  refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ φ.2)
  refine (congrArg _ ((congrArg SSet.yonedaEquiv
    (SSet.yonedaEquiv_symm_naturality_left φ.1.2.unop z.2)).trans
      (Equiv.apply_symm_apply _ _))).trans ?_
  exact NatTrans.naturality_apply ((rowObjects (repointed A (pointingTarget τ))).map φ.1.1)
    φ.1.2 z.2

/-- **The families of the simplices of a change of objects, functorially.** -/
def readingFamilies :
    (simplices (rowObjects (repointed A (pointingTarget τ)))).Elements ⥤ FFT.FamilyObj.{u} where
  obj z :=
    { space := (A.obj z.1.1.1).cells 1
      base := baseVertex A e z.1.1.1
      param := SSet.stdSimplex.obj z.1.2.unop
      row := FFT.isSegalSpace_powerSpace_row
        (fun b => (hA _).isSegalSpace_cells_row (by omega) b) z.1.2.unop.len
      column := FFT.isSegalSpace_powerSpace_column
        (fun b => (hA _).isSegalSpace_cells_row (by omega) b)
        (fun b => (hA _).isSegalSpace_cells_column one_pos (by omega) b) z.1.2.unop.len
      length := z.1.1.2.unop.len
      family := readFamily (elementMap z) }
  map {z z'} φ :=
    { space := cellsMap 1 (A.map φ.1.1.1)
      param := SSet.stdSimplex.map φ.1.2.unop
      index := φ.1.1.2.unop
      isImage := isImage_readFamily (elementMap z) φ.1.1.1 φ.1.1.2 (SSet.stdSimplex.map φ.1.2.unop)
        (elementMap_map φ) }
  map_id z := by
    refine FFT.FamilyObj.Hom.ext ?_ ?_ rfl
    · exact (congrArg (cellsMap 1) (A.map_id _)).trans rfl
    · exact SSet.stdSimplex.map_id _
  map_comp φ ψ := by
    refine FFT.FamilyObj.Hom.ext ?_ ?_ rfl
    · exact (congrArg (cellsMap 1) (A.map_comp _ _)).trans rfl
    · exact SSet.stdSimplex.map_comp _ _

/-- **The markings of the simplices of a change of objects.** -/
def readingMarks :
    (simplices (rowObjects (repointed A (pointingTarget τ)))).Elements ⥤ Type u :=
  readingFamilies hA ⋙ FFT.FamilyObj.toChain ⋙ FFT.PointedChain.marking

end Functor

end BraidedDualizability.FramedPart

end
