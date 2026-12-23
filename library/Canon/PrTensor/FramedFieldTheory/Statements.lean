/-
Framed field theories from cp-rigid tensor categories, cp-rigid braided tensor categories and
braided fusion categories: statement.
-/
import Canon.Bordism.Higher.FramedPoint
import Canon.Bordism.Higher.Stabilisation
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun
import Canon.PrTensor.FramedFieldTheory
import Canon.PrTensor.FramedFieldTheory.StateSpace
import Canon.PrTensor.RigidBrTens
import Mathlib.Algebra.CharZero.Defs

/-!
# Framed field theories from cp-rigid tensor categories

Brochier, Jordan and Snyder combine the cobordism hypothesis with their dualizability
theorems: a cp-rigid tensor category is 2-dualizable in the Morita 3-category `Tens`, a
cp-rigid braided tensor category is 3-dualizable in the Morita 4-category `BrTens`, and a
braided fusion category is fully dualizable in `BrFus`, so each is the value at the point of
a fully extended framed field theory of the corresponding dimension.

* `PrTensor.exists_framedFieldTheory_of_isCpRigid`: the three field theories, with the vector
  spaces and actions of framed mapping class groups that theories of the first two kinds assign
  to closed framed manifolds of top dimension, and the extension of the 3-dimensional theory of a
  braided fusion category to dimension 4.

The Morita categories enter through their presentations `PrTensor.TensPresentation` and
`PrTensor.BrTensPresentation`; the statement says that presentations strict at a unit
exist and makes its claims for every one of them. A framed field theory of dimension `n` is
a homotopy coherent map of `Γ`-objects (`HigherCat.symmMonoidalFun`) from the `n`-framed
bordisms of Calaque and Scheimbauer, lifted to the universe of the target; for `n = 2` and
`n = 3` the bordisms are extended by a constant last direction, so that the target keeps its
top morphisms, the natural transformations, through which mapping class groups act. The
3-dimensional bordisms map to the 4-dimensional ones by the product with an interval, and a
4-dimensional theory extends a
3-dimensional one when its restriction along this map is equivalent to it
(`HigherBord.PBordFrGamma.IsRestriction`).
-/

namespace PrTensor

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherCat.NUpleSimplicialSpace
open scoped Manifold

universe u

/-- **Framed field theories from cp-rigid tensor categories** (Brochier, Jordan and Snyder).
Let `k` be a field. For `n = 2, 3` write `B n` for the `Γ`-object of `n`-framed bordisms,
lifted to the universe above that of `k` and extended by a constant last direction, and `B₄`
for the lifted `Γ`-object of 4-framed bordisms; the point is the framed point of each.

1. The Morita 3-category `Tens` of tensor categories over `k` has a model: a symmetric
   monoidal complete 3-fold Segal space `T` with a presentation as `Tens` that is strict at
   a unit. For every such `T`, presentation and unit, and every cp-rigid tensor category `C`,
   there is a framed 2-dimensional field theory `Z` with values in `T` whose values lie in
   `RigidTens`, the sub-3-category of the cp-rigid tensor categories, the bimodule categories
   with enough compact projectives and all bimodule functors and transformations between
   them, and whose value at the point is equivalent to the object of `C`. It is categorified,
   as is every theory with values in `T`: every closed framed surface `M` is, by some embedding,
   a 2-morphism of the bordisms, so that a theory `Z` assigns it the vector space `Z(M)` over `k`;
   for every embedding the framed mapping class group of `M` acts on `Z(M)` linearly, each class
   having mapping loops and acting as the monodromy of every one of them; and two embeddings give
   isomorphic representations.
2. The Morita 4-category `BrTens` of braided tensor categories has a model: a symmetric
   monoidal complete 4-fold Segal space `A` with a presentation as `BrTens` that is strict up
   to dimension 2 at a unit; its sub-4-category `RigidBrTens` exists. For every such `A`,
   presentation and unit, every sub-4-category `S` that is `RigidBrTens` and every cp-rigid
   braided tensor category `X`, there is a framed 3-dimensional field theory `Z` with values
   in `A` whose values lie in `S` and whose value at the point is equivalent to the object of
   `X`. It is categorified, as is every theory with values in `A`, in the sense of 1 for closed
   framed 3-manifolds.
3. If `k` has characteristic zero, then the sub-4-category `BrFus` of braided fusion categories
   exists. For every `A`, presentation and unit as in
   2, every sub-4-category `S'` that is `BrFus`, every `S` that is `RigidBrTens` and every
   braided fusion category `X`, an object of `S'`, there is a framed 3-dimensional field
   theory as in 2, with values in `S` and value at the point equivalent to the object of `X`,
   and every theory `Z` with values in `S` and this value at the point extends: there is a
   framed 4-dimensional field theory `Z'` with values in `A` whose values lie in `S'`, whose
   value at the point is equivalent to the object of `X` and whose restriction to the bordisms
   of dimension at most 3, along the product with an interval, is equivalent to `Z`.

Catalogue: qt-cor-framed-local-tfts-from-cp-rigid-braided-tensor-categories-an

First proved or stated (we believe): Douglas, Schommer-Pries, Snyder (2020), Dualizable tensor categories [finite tensor categories]; Brochier, Jordan, Snyder (2021), On dualizability of braided tensor categories.
See more: brochier-jordan-snyder-dualizability p.10

Convention: Tens, BrTens are given by cells, through presentations strict at the unit; bordisms are those of Calaque and Scheimbauer, not completed, with a constant last direction for n = 2, 3; a field theory is a coherent symmetric monoidal map; theories to sub-categories are ambient ones with values there. -/
theorem exists_framedFieldTheory_of_isCpRigid (k : Type u) [Field k] :
    let U : NUpleSimplicialSpace.{0} 4 ⥤ NUpleSimplicialSpace.{u + 1} 4 :=
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}
    let B : ∀ n : ℕ, SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1) := fun n =>
      (PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}) ⋙
        NUpleSimplicialSpace.extensionFunctor n
    let B₄ : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4 := PBordFrGamma 4 4 ⋙ U
    ((∃ (T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3) (P : TensPresentation k T)
          (e : (T.obj (0 : ℕ)).Obj), IsSymmetricMonoidalComplete T ∧ P.IsStrictAtUnit e) ∧
        ∀ (T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3) (P : TensPresentation k T)
          (e : (T.obj (0 : ℕ)).Obj), IsSymmetricMonoidalComplete T →
          ∀ hP : P.IsStrictAtUnit e,
          (∀ C : TensCat k, IsCpRigid k C.carrier →
            ∃ Z : (symmMonoidalFun (B 2) T).Obj, P.HasRigidValues Z ∧
              IsEquivalentObj (T.obj (1 : ℕ))
                ((symmMonoidalFun.evalObj T (ULift.up (PBordFrGamma.point 2))).app (op ⦋0⦌) Z)
                (P.obj C)) ∧
          ∀ X : Manifold.ClosedTangentFramed (𝓡∂ 2), Nonempty (FramedBordism.Marked X) ∧
            (∀ (Z : (symmMonoidalFun (B 2) T).Obj) (m m' : FramedBordism.Marked X),
              ∃ φ : TensPresentation.stateSpace hP Z m ≃ₗ[k]
                  TensPresentation.stateSpace hP Z m',
                ∀ a x, φ (TensPresentation.mappingClassAction hP Z m a x) =
                  TensPresentation.mappingClassAction hP Z m' a (φ x)) ∧
            ∀ (m : FramedBordism.Marked X) (a : Manifold.FramedMCG X.isTangentFraming),
              Nonempty (FramedBordism.SurfaceLoop.{u} m a) ∧
              ∀ (Z : (symmMonoidalFun (B 2) T).Obj) (l : FramedBordism.SurfaceLoop.{u} m a),
                TensPresentation.mappingClassAction hP Z m a =
                  TensPresentation.monodromy hP Z l) ∧
      (∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4)
          (P : BrTensPresentation (⊤ : SubBrTens k) A) (e : (A.obj (0 : ℕ)).Obj),
          IsSymmetricMonoidalComplete A ∧ BrTensPresentation.IsStrictAtUnitTwo P e) ∧
      (∃ S : SubBrTens k, S.IsRigidBrTens) ∧
      ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4)
        (P : BrTensPresentation (⊤ : SubBrTens k) A) (e : (A.obj (0 : ℕ)).Obj),
        IsSymmetricMonoidalComplete A → ∀ hP : BrTensPresentation.IsStrictAtUnitTwo P e,
        (∀ X : Manifold.ClosedTangentFramed (𝓡∂ 3), Nonempty (FramedBordism.Marked X) ∧
          (∀ (Z : (symmMonoidalFun (B 3) A).Obj) (m m' : FramedBordism.Marked X),
            ∃ φ : BrTensPresentation.stateSpace hP Z m ≃ₗ[k]
                BrTensPresentation.stateSpace hP Z m',
              ∀ a x, φ (BrTensPresentation.mappingClassAction hP Z m a x) =
                BrTensPresentation.mappingClassAction hP Z m' a (φ x)) ∧
          ∀ (m : FramedBordism.Marked X) (a : Manifold.FramedMCG X.isTangentFraming),
            Nonempty (FramedBordism.ThreeManifoldLoop.{u} m a) ∧
            ∀ (Z : (symmMonoidalFun (B 3) A).Obj) (l : FramedBordism.ThreeManifoldLoop.{u} m a),
              BrTensPresentation.mappingClassAction hP Z m a =
                BrTensPresentation.monodromy hP Z l) ∧
        (∀ S : SubBrTens k, S.IsRigidBrTens →
          ∀ X : BrTensCat k, IsCpRigid k X.carrier →
            ∃ Z : (symmMonoidalFun (B 3) A).Obj, BrTensPresentation.HasValuesIn P S Z ∧
              IsEquivalentObj (A.obj (1 : ℕ))
                ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point 3))).app (op ⦋0⦌) Z)
                (P.obj ⟨X, trivial⟩)) ∧
        (CharZero k →
          (∃ S' : SubBrTens k, S'.IsBrFus) ∧
          ∀ S' : SubBrTens k, S'.IsBrFus → ∀ S : SubBrTens k, S.IsRigidBrTens →
          ∀ X : BrTensCat k, S'.obj X →
            (∃ Z : (symmMonoidalFun (B 3) A).Obj, BrTensPresentation.HasValuesIn P S Z ∧
              IsEquivalentObj (A.obj (1 : ℕ))
                ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point 3))).app (op ⦋0⦌) Z)
                (P.obj ⟨X, trivial⟩)) ∧
            ∀ Z : (symmMonoidalFun (B 3) A).Obj, BrTensPresentation.HasValuesIn P S Z →
              IsEquivalentObj (A.obj (1 : ℕ))
                ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point 3))).app (op ⦋0⦌) Z)
                (P.obj ⟨X, trivial⟩) →
              ∃ Z' : (symmMonoidalFun B₄ A).Obj, BrTensPresentation.HasValuesIn P S' Z' ∧
                IsEquivalentObj (A.obj (1 : ℕ))
                  ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point 4))).app (op ⦋0⦌) Z')
                  (P.obj ⟨X, trivial⟩) ∧
                PBordFrGamma.IsRestriction Z' Z) :=
  sorry

end PrTensor
