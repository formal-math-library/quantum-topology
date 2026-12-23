import Canon.PrTensor.Presentation.Proofs.Model.CollageEdgeEnds
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CompatIso

/-!
# Bimodule functors respecting central systems on edges

The morphism of edge collages of a bimodule functor respects central systems as soon as their
restrictions to the two points are compared and the functor carries the crossing over the edge of
one system to that of the other.

## Main definitions

* `BraidedDualizability.BrTensModel.CentralSystem.Compat.ofEdge`: the comparison data of a
  bimodule functor.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystem.Compat.edge_cross`: the converse, at the edge.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory Simplicial

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P R : PrCode k}
  [MonoidalCategory P.Obj] [MonoidalPreadditive P.Obj]
  [MonoidalLinear k P.Obj] [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory R.Obj] [MonoidalPreadditive R.Obj]
  [MonoidalLinear k R.Obj] [∀ X : R.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : R.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N : PrCode k} [MonoidalLeftAction P.Obj M.Obj] [MonoidalRightAction R.Obj M.Obj]
  [BimoduleCategory k P.Obj R.Obj M.Obj] [IsCocontinuousBimodule P.Obj R.Obj M.Obj]
  [MonoidalLeftAction P.Obj N.Obj] [MonoidalRightAction R.Obj N.Obj]
  [BimoduleCategory k P.Obj R.Obj N.Obj] [IsCocontinuousBimodule P.Obj R.Obj N.Obj]
  {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}

/-- The inclusion of the first point of the edge. -/
abbrev sourcePoint : Fin 1 →o Fin 2 :=
  (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom

/-- The inclusion of the second point of the edge. -/
abbrev targetPoint : Fin 1 →o Fin 2 :=
  (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom

namespace CentralSystem.Compat

variable (F : BimHom k P.Obj R.Obj M.Obj N.Obj)
  {S : CentralSystem (Collage.edge P R M) A br} {S' : CentralSystem (Collage.edge P R N) A br}
  (c₀ : Compat (CollageHom.id (Collage.point P)) (S.restrict sourcePoint) (S'.restrict sourcePoint))
  (c₁ : Compat (CollageHom.id (Collage.point R)) (S.restrict targetPoint) (S'.restrict targetPoint))

/-- The comparisons of the images at the two points. -/
def edgeIso : ∀ (q : Fin 2) (a : A),
    (S'.obj q).obj a ≅ ((Collage.edgeMap F).app q q le_rfl).obj ((S.obj q).obj a)
  | 0 => c₀.iso 0
  | 1 => c₁.iso 0

/-- A bimodule functor that carries the crossing over the edge respects the central systems. -/
def ofEdge
    (hcross : ∀ (a : A) (X : (Collage.edge P R M).Cell 0 1 (by decide)),
      (Collage.edge P R N).mulRight le_rfl (by decide) (c₀.iso 0 a).hom
            (((Collage.edgeMap F).app 0 1 (by decide)).obj X) ≫
          ((Collage.edgeMap F).μ le_rfl (by decide) ((S.obj 0).obj a) X).hom ≫
            ((Collage.edgeMap F).app 0 1 (by decide)).map (S.cross (by decide) a X).hom =
        (S'.cross (by decide) a (((Collage.edgeMap F).app 0 1 (by decide)).obj X)).hom ≫
          (Collage.edge P R N).mulLeft (by decide) le_rfl
              (((Collage.edgeMap F).app 0 1 (by decide)).obj X) (c₁.iso 0 a).hom ≫
            ((Collage.edgeMap F).μ (by decide) le_rfl X ((S.obj 1).obj a)).hom) :
    Compat (Collage.edgeMap F) S S' where
  iso := edgeIso F c₀ c₁
  naturality q {a b} f := by
    fin_cases q
    · exact c₀.naturality 0 f
    · exact c₁.naturality 0 f
  iso_μ q a a' := by
    fin_cases q
    · exact c₀.iso_μ 0 a a'
    · exact c₁.iso_μ 0 a a'
  iso_ε q := by
    fin_cases q
    · exact c₀.iso_ε 0
    · exact c₁.iso_ε 0
  iso_cross {p q} g a X := by
    fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide))
    · exact c₀.iso_cross (p := 0) (q := 0) le_rfl a X
    · exact hcross a X
    · exact c₁.iso_cross (p := 0) (q := 0) le_rfl a X

/-- A bimodule functor whose morphism of edges respects central systems carries the crossing over
the edge. -/
theorem edge_cross (c : Compat (Collage.edgeMap F) S S') (a : A)
    (X : (Collage.edge P R M).Cell 0 1 (by decide)) :
    (Collage.edge P R N).mulRight le_rfl (by decide) (c.iso 0 a).hom
          (((Collage.edgeMap F).app 0 1 (by decide)).obj X) ≫
        ((Collage.edgeMap F).μ le_rfl (by decide) ((S.obj 0).obj a) X).hom ≫
          ((Collage.edgeMap F).app 0 1 (by decide)).map (S.cross (by decide) a X).hom =
      (S'.cross (by decide) a (((Collage.edgeMap F).app 0 1 (by decide)).obj X)).hom ≫
        (Collage.edge P R N).mulLeft (by decide) le_rfl
            (((Collage.edgeMap F).app 0 1 (by decide)).obj X) (c.iso 1 a).hom ≫
          ((Collage.edgeMap F).μ (by decide) le_rfl X ((S.obj 1).obj a)).hom :=
  c.iso_cross (by decide) a X

end CentralSystem.Compat

end BraidedDualizability.BrTensModel

end
