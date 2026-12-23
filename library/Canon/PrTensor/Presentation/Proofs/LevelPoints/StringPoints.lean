import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringLabelling
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.ValuePoints
import Canon.Lemmas.PrTensor.Proofs.NormalStrings.Diagram
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelBaseChange
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelDiagram
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelStrings

/-!
# The points of chains of icons of normal strings

A chain of icons of normal strings of level diagrams gives a point of the `Γ`-object of all maps
into the powers of the rows of the bicategory of families of presentable categories, naturally.

## Main definitions and results

* `BraidedDualizability.TensModel.vertexPoint`: the point of a vertex of the space of normal
  strings.
* `BraidedDualizability.TensModel.map_vertexPoint`: it is natural.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory MonoidalCategory Opposite Simplicial SSet InfinityCat PrTensor
open HigherCat (dropFunctor initFunctor rowsAmbient takeFunctor)

namespace BraidedDualizability.TensModel

open ComparisonTheorems.TCPresentation
open ComparisonTheorems.TCPresentation.Points (Place placeFunctor placeFunctor_comp_base pointedColour)

section Places

/-- The places of the simplices of families of algebras. -/
def allPlaces (A : FinPtd.{u}) (I : Fin 1 → SimplexCategory) :
    nerve (Under A) ⊗ NDelta.over.{u} I ⟶ nerve (Place.{u} A.card (I 0).len) :=
  nerveProd _ _ ≫ nerveMap (placeFunctor A I)

/-- The places are compatible with restriction. -/
theorem allPlaces_natural {A A' : FinPtd.{u}} {I I' : Fin 1 → SimplexCategory} (α : A ⟶ A')
    (θ : I' ⟶ I) : allPlaces A' I' ≫ nerveMap (Place.base (pointedColour α) (θ 0).toOrderHom) =
      (nerveMap (Under.map α) ⊗ₘ (NDelta.overFunctor.{u} 1).map θ) ≫ allPlaces A I := by
  ext ⟨n⟩ x
  exact congrArg (fun F => Functor.prod' x.1 x.2 ⋙ F) (placeFunctor_comp_base α θ)

end Places

variable {k : Type w} [Field k] {m m' : ℕ} {K K' : Fin (1 + 1 + 1) → SimplexCategory}
  {V : Fin ((K 1).len + 1) → LevelData k m (Fin ((K 0).len + 1))}
  (X : Fin ((K 2).len + 1) ⥤ LevelString V) (hX : ∀ i, (LevelString.core V).IsNormal (X.obj i))

/-- The point of a chain of icons of normal strings. -/
def stringPoint : (((rowsAmbient (rows (PrOp2.{w} k)) 1).obj m).obj (op K)) _⦋0⦌ :=
  valuePoint (levelFamilies k m (K 0).len)
    ((LevelString.core V).simplex (l := (dropFunctor (1 + 1) 1).obj K 0) X hX)
    (allPlaces (FinPtd.ofGamma.obj m) ((initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K)))

/-- The restriction of a chain of icons of strings along maps of the pointed set and of the
multi-index. -/
abbrev restrictChain (f : @Quiver.Hom HigherCat.SegalGamma _ m m') (g : K' ⟶ K) :
    Fin ((K' 2).len + 1) ⥤ LevelString fun β => (V ((g 1).toOrderHom β)).pullback
      (levelColour (pointedColour (FinPtd.ofGamma.{w + 2}.map f))) (g 0).toOrderHom :=
  (g 2).toOrderHom.monotone.functor ⋙ X ⋙ LevelString.pullbackFunctor
    (levelColour (pointedColour (FinPtd.ofGamma.{w + 2}.map f))) (g 0).toOrderHom (g 1).toOrderHom

/-- The point of a chain of icons of normal strings is natural. -/
theorem map_stringPoint (f : @Quiver.Hom HigherCat.SegalGamma _ m m') (g : K' ⟶ K)
    (hX' : ∀ i, (LevelString.core _).IsNormal ((restrictChain X f g).obj i)) :
    (((rowsAmbient (rows (PrOp2.{w} k)) 1).map f).app (op K')).app _
      ((((rowsAmbient (rows (PrOp2.{w} k)) 1).obj m).map g.op).app _ (stringPoint X hX)) =
        stringPoint (restrictChain X f g) hX' := by
  refine (map_valuePoint _ ((isBaseChange_levelCharts
    (pointedColour (FinPtd.ofGamma.{w + 2}.map f)) (g 0).toOrderHom).comp (PrOp2.Chart.realize k))
      f g (allPlaces_natural (FinPtd.ofGamma.{w + 2}.map f)
        ((initFunctor 1).map ((takeFunctor (1 + 1) 1).map g)))).trans ?_
  refine congrArg (fun Y => valuePoint _ Y _) ?_
  exact (StringCore.simplex_restriction (LevelString.isRestriction_pullbackFunctor V _ _ _)
    _ X hX hX').symm

section Normal

variable {P Q R R' : Type} [Preorder P] [Preorder Q] [Preorder R] [Preorder R']

/-- A constant string is normal. -/
theorem isNormal_of_eq_constString {C : LevelCondition k} {x : C.StringCat m P R} {L : C.Obj m P}
    (h : x = LevelCondition.constString L) : (LevelString.core _).IsNormal x.2 := by
  subst h
  exact fun β => ⟨rfl, rfl⟩

/-- Restrictions of normal strings are normal. -/
theorem isNormal_pullback {V : R → LevelData k m P} {x : LevelString V}
    (hx : (LevelString.core V).IsNormal x) (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) :
    (LevelString.core _).IsNormal (x.pullback φ f g) := fun β => by
  obtain ⟨h, e⟩ := hx (g β)
  exact ⟨congrArg (LevelHom.pullbackFunctor φ f).obj h,
    (congrArg (LevelHom.pullbackFunctor φ f).mapIso e).trans (eqToIso_map _ _)⟩

/-- The strings with constant points are normal. -/
theorem isNormal_of_mem {C : LevelCondition k}
    {X : Canon.SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {x : C.stringDiagram.obj X}
    (hx : (constPoints C).strings.mem x) : (LevelString.core _).IsNormal (Sigma.snd x) :=
  fun β => by
    obtain ⟨L, hL⟩ := hx (SimplexCategory.const ⦋0⦌ X.2.2.unop β).op
    exact isNormal_of_eq_constString hL (0 : Fin 1)

end Normal

section Vertices

open BrTensModel.Universe

variable {γ γ' : Canon.SegalGamma} {K K' : Fin 3 → SimplexCategory}

/-- The chain of icons of strings of a vertex of the space of normal strings. -/
def stringChain (z : ((normalStrings k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    Fin ((K 2).len + 1) ⥤ (moritaCondition k).StringCat γ.card (Fin ((K 0).len + 1))
      (Fin ((K 1).len + 1)) :=
  ((show ComposableArrows (Core (ComposableArrows ((normalStrings k).obj (γ, op (K 0), op (K 1)))
      (K 2).len)) 0 from z).obj (0 : Fin 1)).of ⋙
    (constPoints (moritaCondition k)).strings.incl (γ, op (K 0), op (K 1))

/-- The strings of a vertex of the space of normal strings are normal. -/
theorem isNormal_stringChain (z : ((normalStrings k).stringSpace.obj (γ, op K)) _⦋0⦌)
    (i : Fin ((K 2).len + 1)) : (LevelString.core _).IsNormal ((stringChain z).obj i).2 :=
  isNormal_of_mem (X := (γ, op (K 0), op (K 1)))
    (((show ComposableArrows (Core (ComposableArrows ((normalStrings k).obj (γ, op (K 0), op (K 1)))
      (K 2).len)) 0 from z).obj (0 : Fin 1)).of.obj i).2

/-- The chain of icons of strings is natural. -/
theorem stringChain_map (u : ((γ, op K) : Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ) ⟶
    (γ', op K')) (z : ((normalStrings k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    stringChain (((normalStrings k).stringSpace.map u).app _ z) =
      (u.2.unop 2).toOrderHom.monotone.functor ⋙ stringChain z ⋙
        LevelCondition.restrictStrings (SegalGamma.colour u.1) (u.2.unop 0).toOrderHom
          (u.2.unop 1).toOrderHom :=
  rfl

/-- A chain of icons with given vertices that a vertex of the space of normal strings is consists of
normal strings. -/
theorem isNormal_of_comp_eq {z : ((normalStrings k).stringSpace.obj (γ, op K)) _⦋0⦌}
    {V : Fin ((K 1).len + 1) → (moritaCondition k).Obj γ.card (Fin ((K 0).len + 1))}
    {X : Fin ((K 2).len + 1) ⥤ (moritaCondition k).StringsWith V}
    (h : X ⋙ LevelCondition.stringIncl V = stringChain z) (i : Fin ((K 2).len + 1)) :
    (LevelString.core _).IsNormal (X.obj i) := by
  have := isNormal_stringChain z i
  rw [← h] at this
  exact this

/-- Every chain of strings has fixed vertices. -/
theorem exists_comp_stringIncl_eq {C : LevelCondition k} {c : ℕ} {P R : Type} [Preorder P]
    [Preorder R] (Z : Fin (c + 1) ⥤ C.StringCat m P R) :
    ∃ (V : R → C.Obj m P) (X : Fin (c + 1) ⥤ C.StringsWith V),
      X ⋙ LevelCondition.stringIncl V = Z :=
  ⟨_, Points.exists_comp_incl_eq Z _ fun j =>
    (LevelCondition.fst_eq (Z.map (homOfLE (Fin.zero_le j)))).symm⟩

/-- The point of a vertex of the space of normal strings exists. -/
theorem exists_stringPoint (z : ((normalStrings k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    ∃ y : (((rowsAmbient (rows (PrOp2.{w} k)) 1).obj γ.card).obj (op K)) _⦋0⦌,
      ∀ (V : Fin ((K 1).len + 1) → (moritaCondition k).Obj γ.card (Fin ((K 0).len + 1)))
        (X : Fin ((K 2).len + 1) ⥤ (moritaCondition k).StringsWith V)
        (hX : ∀ i, (LevelString.core _).IsNormal (X.obj i)),
          X ⋙ LevelCondition.stringIncl V = stringChain z → y = stringPoint X hX := by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain z)
  refine ⟨stringPoint X (isNormal_of_comp_eq h), fun V' X' hX' h' => ?_⟩
  obtain ⟨rfl, hX⟩ := Points.comp_incl_unique (h.trans h'.symm)
  obtain rfl := eq_of_heq hX
  rfl

/-- The point of the ambient space that a vertex of the space of normal strings gives. -/
def vertexPoint (z : ((normalStrings k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    (((rowsAmbient (rows (PrOp2.{w} k)) 1).obj γ.card).obj (op K)) _⦋0⦌ :=
  (exists_stringPoint z).choose

/-- The point of a vertex, for any chain of icons of strings with given vertices. -/
theorem vertexPoint_eq {z : ((normalStrings k).stringSpace.obj (γ, op K)) _⦋0⦌}
    {V : Fin ((K 1).len + 1) → (moritaCondition k).Obj γ.card (Fin ((K 0).len + 1))}
    {X : Fin ((K 2).len + 1) ⥤ (moritaCondition k).StringsWith V}
    (h : X ⋙ LevelCondition.stringIncl V = stringChain z)
    (hX : ∀ i, (LevelString.core _).IsNormal (X.obj i)) : vertexPoint z = stringPoint X hX :=
  (exists_stringPoint z).choose_spec V X hX h

/-- Restriction of strings with given vertices. -/
theorem stringIncl_comp_restrictStrings {C : LevelCondition k} {P Q R R' : Type} [Preorder P]
    [Preorder Q] [Preorder R] [Preorder R'] (V : R → C.Obj m P) (φ : ColourMap m' m) (f : Q →o P)
    (g : R' →o R) : LevelCondition.stringIncl V ⋙ LevelCondition.restrictStrings φ f g =
      LevelString.pullbackFunctor φ f g ⋙
        LevelCondition.stringIncl fun β => (V (g β)).pullback φ f :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The point of a vertex is natural. -/
theorem map_vertexPoint (u : ((γ, op K) : Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ) ⟶
    (γ', op K')) (z : ((normalStrings k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    (((rowsAmbient (rows (PrOp2.{w} k)) 1).map
        (HigherCat.Bridge.fromCanonGamma.map u.1)).app (op K')).app _
      ((((rowsAmbient (rows (PrOp2.{w} k)) 1).obj γ.card).map u.2).app _ (vertexPoint z)) =
      vertexPoint (((normalStrings k).stringSpace.map u).app _ z) := by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain z)
  have hX := isNormal_of_comp_eq h
  have hX' (i : Fin ((K' 2).len + 1)) := isNormal_pullback (hX ((u.2.unop 2).toOrderHom i))
    (levelColour (pointedColour
      (FinPtd.ofGamma.{w + 2}.map (HigherCat.Bridge.fromCanonGamma.map u.1))))
    (u.2.unop 0).toOrderHom (u.2.unop 1).toOrderHom
  rw [vertexPoint_eq h hX]
  refine (map_stringPoint X hX (HigherCat.Bridge.fromCanonGamma.map u.1) u.2.unop hX').trans
    (vertexPoint_eq (V := fun β => (V ((u.2.unop 1).toOrderHom β)).pullback
      (levelColour (pointedColour
        (FinPtd.ofGamma.{w + 2}.map (HigherCat.Bridge.fromCanonGamma.map u.1))))
      (u.2.unop 0).toOrderHom)
      (X := restrictChain X (HigherCat.Bridge.fromCanonGamma.map u.1) u.2.unop) ?_ hX').symm
  refine Eq.trans ?_ (stringChain_map u z).symm
  refine (Points.comp_comp_comp_eq _ X _ (stringIncl_comp_restrictStrings V (levelColour
    (pointedColour (FinPtd.ofGamma.{w + 2}.map
      (HigherCat.Bridge.fromCanonGamma.map u.1)))) _ _).symm).trans ?_
  exact congrArg₂ (fun Z φ => (u.2.unop 2).toOrderHom.monotone.functor ⋙ Z ⋙
    LevelCondition.restrictStrings (levelColour φ) (u.2.unop 0).toOrderHom
      (u.2.unop 1).toOrderHom) h (Points.pointedColour_map_fromCanonGamma.{w + 2} u.1)

end Vertices

end BraidedDualizability.TensModel
