import Canon.FusionFieldTheory.Framed.Proofs.Converse.ArrowClasses
import Canon.FusionFieldTheory.Framed.Proofs.Converse.DualityData
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowEdges
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap
import Canon.Lemmas.HigherCat.OneFoldSegal

/-!
# The first direction of a symmetric monoidal n-fold Segal space

The levels `(k, 0, …, 0)` of the values of a symmetric monoidal complete n-fold Segal space,
`n ≥ 1`, form a symmetric monoidal complete Segal space, with the same homotopy categories, the same
components of edges and the same first two directions of the bar construction. The levels may lie in
any universe.

## Main results

* `StandardForms.AnySize.isSymmetricMonoidalComplete_line`
* `StandardForms.AnySize.full_fromLine`, `StandardForms.AnySize.faithful_fromLine`
* `StandardForms.AnySize.arrowClass_fromLine`
* `StandardForms.AnySize.lineCells`: the comparison of the bar constructions.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open FusionFieldTheory
open FusionFieldTheory.Dualizable (arrowClass arrowClass_homMk arrowClass_comp_left
  arrowClass_comp_right)

noncomputable section

namespace StandardForms.AnySize

section Line

variable {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)} (hX : IsCompleteNFoldSegal X)

include hX

/-- The first direction of a complete space is complete. -/
theorem isCompleteNFoldSegal_line : IsCompleteNFoldSegal ((lineFunctor n).obj X) :=
  (isCompleteNFoldSegal_ofSimplicial_iff _).2 (isCompleteSegalSpace_zeroSlice hX)

/-- Every morphism of a complete space comes from its first direction. -/
theorem full_fromLine : (fromLine X).Full := ⟨fun {p q} φ => by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
  obtain ⟨b, rfl⟩ := exists_homMk_eq hX φ
  have key : ∀ {p q : (X.zeroSlice _⦋0⦌) _⦋0⦌} {x y : X.Obj} (hp : p = X.objZero x)
      (hq : q = X.objZero y) (b : (X.homSpace x y).Obj),
      ∃ c : (mapSpace X.zeroSlice p q) _⦋0⦌, classOf hp hq c = hoCat.homMk b := by
    rintro _ _ x y rfl rfl b
    exact ⟨b, rfl⟩
  obtain ⟨a, ha⟩ := key (line_objZero x) (line_objZero y) b
  exact ⟨hoCat.homMk (X := (lineFunctor n).obj X) a, (fromLine_map_homMk X _).trans ha⟩⟩

/-- A complete space distinguishes the morphisms of its first direction. -/
theorem faithful_fromLine : (fromLine X).Faithful := ⟨fun {p q} f g e => by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
  obtain ⟨a, rfl⟩ := exists_homMk_eq (isCompleteNFoldSegal_line hX) f
  obtain ⟨b, rfl⟩ := exists_homMk_eq (isCompleteNFoldSegal_line hX) g
  have key : ∀ {p q : (X.zeroSlice _⦋0⦌) _⦋0⦌} {x y : X.Obj} (hp : p = X.objZero x)
      (hq : q = X.objZero y) (a b : (mapSpace X.zeroSlice p q) _⦋0⦌),
      classOf hp hq a = classOf hp hq b → SSet.π₀.mk a = SSet.π₀.mk b := by
    rintro _ _ x y rfl rfl a b h
    exact π₀_mk_eq_of_homMk_eq hX (p := x) (q := y) (a := a) (b := b) h
  exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (key (line_objZero x) (line_objZero y) a b
    ((fromLine_map_homMk X a).symm.trans (e.trans (fromLine_map_homMk X b)))))⟩

/-- The component of edges of a morphism of the first direction is that of its morphism of the
space. -/
theorem arrowClass_fromLine {x y : ((lineFunctor n).obj X).Obj} (φ : hoCat.mk x ⟶ hoCat.mk y) :
    arrowClass hX ((fromLine X).map φ) = arrowClass (isCompleteNFoldSegal_line hX) φ := by
  obtain ⟨a, rfl⟩ := exists_homMk_eq (isCompleteNFoldSegal_line hX) φ
  have key : ∀ {p q : (X.zeroSlice _⦋0⦌) _⦋0⦌} {x y : X.Obj} (hp : p = X.objZero x)
      (hq : q = X.objZero y) (c : (mapSpace X.zeroSlice p q) _⦋0⦌),
      arrowClass hX (classOf hp hq c) = SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) c) := by
    rintro _ _ x y rfl rfl c
    exact arrowClass_homMk hX _
  refine (congrArg (arrowClass hX) (fromLine_map_homMk X a)).trans ((key _ _ _).trans ?_)
  exact (arrowClass_homMk (isCompleteNFoldSegal_line hX) a).symm

end Line

variable {n : ℕ}

/-- The first directions of a symmetric monoidal complete space form one. -/
theorem isSymmetricMonoidalComplete_line {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}
    (hA : IsSymmetricMonoidalComplete A) : IsSymmetricMonoidalComplete (A ⋙ lineFunctor n) :=
  ⟨⟨fun m => (isCompleteNFoldSegal_line (hA.2 m)).1, fun m _ => hA.1.2 m _⟩,
    fun m => isCompleteNFoldSegal_line (hA.2 m)⟩

/-- The homotopy categories of the first directions, over those of the values. -/
def lineDiagramMap (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) :
    hoDiagram (A ⋙ lineFunctor n) ⟶ hoDiagram A where
  app m := (fromLine (A.obj m)).toCatHom
  naturality _ _ f := congrArg Functor.toCatHom (fromLine_naturality (A.map f)).symm

/-- The index of a level of the bar construction, without its first entry, as an index of the first
direction. -/
theorem barIndex_eq_lineIndex (n : ℕ) :
    cellIndexFunctor 1 (n + 2) ⋙ Functor.pi' (fun j : Fin (n + 1) =>
        Pi.eval (fun _ : Fin (n + 2) => SimplexCategory) j.succ) =
      CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.sectL SimplexCategory (zeroIndex n) ⋙
        consFunctor n :=
  Functor.pi_ext _ _ fun i => by induction i using Fin.cases <;> rfl

/-- The first two directions of the bar construction are those of the first directions. -/
theorem barSpace_line (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) :
    barSpace (A ⋙ lineFunctor n) = (deloopingSpace A).cells 1 := by
  change _ = Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
      (cellIndexFunctor 1 (n + 2) ⋙ unconsFunctor (n + 1)).op ⋙
      (prodOpEquiv SimplexCategory).functor ⋙
        Functor.uncurry.obj (SegalGamma.ofSimplex ⋙ A))
  rw [show cellIndexFunctor 1 (n + 2) ⋙ unconsFunctor (n + 1) =
      Functor.prod' (CategoryTheory.Prod.fst _ _) (CategoryTheory.Prod.snd _ _ ⋙
        CategoryTheory.Prod.sectL SimplexCategory (zeroIndex n) ⋙ consFunctor n) from
    congrArg (Functor.prod' (cellIndexFunctor 1 (n + 2) ⋙ Pi.eval _ 0)) (barIndex_eq_lineIndex n)]
  exact (Functor.curry_obj_uncurry_obj (SegalGamma.ofSimplex ⋙ A ⋙
    (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.sectL SimplexCategory (zeroIndex n) ⋙
      consFunctor n).op)).symm

/-- The comparison restricts the levels. -/
theorem eqToHom_barSpace_line_app_app (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
    (a b : SimplexCategoryᵒᵖ) : ((eqToHom (barSpace_line A)).app a).app b =
      (A.obj (SegalGamma.ofSimplex.obj a)).map
        (eqToHom (Functor.congr_obj (barIndex_eq_lineIndex n) (a.unop, b.unop))).op := by
  rw [eqToHom_app, eqToHom_app, eqToHom_op, eqToHom_map]
  rfl

/-- The cells of the bar construction of the first directions, as those of the bar construction. -/
def lineCells (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) :
    (deloopingSpace (A ⋙ lineFunctor n)).cells 1 ⟶ (deloopingSpace A).cells 1 :=
  (barSpaceIso (A ⋙ lineFunctor n)).hom ≫ eqToHom (barSpace_line A)

end StandardForms.AnySize
