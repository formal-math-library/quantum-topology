/-
Surface defects between the theories of two Drinfeld centres: statement.
-/
import Canon.TensorCat.BimoduleEquivalent
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.Modular
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.SphericalFusion
import Canon.TensorCat.SurfaceDefects.Defect
import Canon.TensorCat.TC.Indecomposable
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Surface defects between Drinfeld centres are bimodule categories

For spherical fusion categories `A` and `B`, the surface defects between the theories of `Z(A)`
and `Z(B)` correspond to the indecomposable semisimple `A`–`B`-bimodule categories, a bimodule
category going to its dual category with the canonical trivialisation.

* `TensorCat.surfaceDefects_drinfeldCenter_classified`: the statement.
-/

universe w v

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

/-- **Surface defects between Drinfeld-centre theories are bimodule categories.**  Let `A` and
`B` be spherical fusion categories over an algebraically closed field of characteristic zero.

* `Z(A)` and `Z(B)` are modular tensor categories: each has a pivotal structure that the
  forgetful functor carries to the given one; it is spherical, and with its twist the centre is
  modular.
* Equivalence of surface defects between them, that is, of Witt trivialisations of
  `Z(A) ⊠ Z(B)^rev`, is an equivalence relation.
* Every indecomposable semisimple `A`–`B`-bimodule category `M` has a dual defect: the category
  of its bimodule endofunctors is fusion, and its canonical functor from pairs makes its centre
  `Z(A) ⊠ Z(B)^rev`.
* The duals of two such bimodule categories are equivalent defects exactly when the bimodule
  categories are equivalent.
* Every defect is equivalent to the dual of one.

So the equivalence classes of defects are in bijection with those of indecomposable
`A`–`B`-bimodule categories.

Convention: defects are equivalent by monoidal equivalences of their fusion categories; with any invertible bimodule category allowed our formalisation of the text fails in Lean (all trivialisations equivalent, by ENO, while Vec_{ℤ/2} has several bimodule categories). Categories are small, as every fusion category is up to equivalence.

Catalogue: qt-thm-w-surface-defects-between-drinfeld-centre-rt-theor
First proved or stated (we believe): Davydov–Müger–Nikshych–Ostrik (2013), The Witt group of non-degenerate braided fusion categories [algebraic statement, preprint 2010]; Kitaev–Kong (2012), Models for gapped boundaries and domain walls [description by bimodule categories]; Fuchs–Schweigert–Valentino (2012), Bicategories for boundary conditions and for surface defects in 3-d TFT [form for surface defects]. -/
theorem surfaceDefects_drinfeldCenter_classified (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (A B : FinTensorCat.{w, v, v} k)
    [RigidCategory A.carrier] [PivotalCategoryB A.carrier] [IsSphericalFusion k A.carrier]
    [RigidCategory B.carrier] [PivotalCategoryB B.carrier] [IsSphericalFusion k B.carrier] :
    ((∃ _ : PivotalCategoryB (DrinfeldCenter A.carrier),
        (∀ X : DrinfeldCenter A.carrier,
          (DrinfeldCenter.forget A.carrier).map (pivotalIso X).hom =
            (pivotalIso ((DrinfeldCenter.forget A.carrier).obj X)).hom) ∧
        IsSpherical (DrinfeldCenter A.carrier) ∧
          IsModular k (pivotalTwist (DrinfeldCenter A.carrier) pivotalIso pivotalIso_naturality)) ∧
      ∃ _ : PivotalCategoryB (DrinfeldCenter B.carrier),
        (∀ X : DrinfeldCenter B.carrier,
          (DrinfeldCenter.forget B.carrier).map (pivotalIso X).hom =
            (pivotalIso ((DrinfeldCenter.forget B.carrier).obj X)).hom) ∧
        IsSpherical (DrinfeldCenter B.carrier) ∧
          IsModular k (pivotalTwist (DrinfeldCenter B.carrier) pivotalIso pivotalIso_naturality)) ∧
    Equivalence (SurfaceDefect.IsEquivalent :
      SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier) →
        SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier) → Prop) ∧
    (∀ M : FinBimodCat k A B, IsSemisimple M.carrier → M.IsIndecomposable →
      ∃ S : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier),
        S.IsDualOf M) ∧
    (∀ M N : FinBimodCat k A B, IsSemisimple M.carrier → M.IsIndecomposable →
      IsSemisimple N.carrier → N.IsIndecomposable →
        ∀ S T : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier),
          S.IsDualOf M → T.IsDualOf N → (S.IsEquivalent T ↔ M.IsEquivalent N)) ∧
    ∀ S : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier),
      ∃ M : FinBimodCat k A B, IsSemisimple M.carrier ∧ M.IsIndecomposable ∧
        ∃ T : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier),
          T.IsDualOf M ∧ S.IsEquivalent T :=
  sorry

end TensorCat
