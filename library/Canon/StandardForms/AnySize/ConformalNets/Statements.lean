import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun
import Canon.StatementNotions.MonoidalPseudofunctor
import Canon.StatementNotions.Triequivalence
import Canon.StatementNotions.Trifunctor.HomotopyPseudofunctor
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory

/-!
# Framed field theories of finite conformal nets, for targets of any size

A finite conformal net is the value at the point of a framed local field theory in dimension
three, once the 3-category of conformal nets is given by a symmetric monoidal complete 3-fold Segal
space. The levels of that Segal space may lie in an arbitrary universe, to which the framed
bordisms are lifted.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLurie StatementNotions
open FieldTheoryResults FieldTheoryResults.ConformalNets

namespace StandardForms.AnySize

/-- **Framed field theories of finite conformal nets, for targets of any size** (Bartels, Douglas
and Henriques). Let `C` be the symmetric monoidal 3-category of finite conformal nets, defects,
sectors and intertwiners with the spatial tensor product, a dicategory object in symmetric monoidal
categories. Suppose that the framed cobordism hypothesis applies to it. That is, `C` is given by a
symmetric monoidal complete 3-fold Segal space `T`, whose levels may lie in any universe: there is
an equivalence `E` from the tricategory of `T` to that of `C` which is monoidal on homotopy
2-categories, so that it respects the unit and the products of nets and of defects. Let `A` be a
finite conformal net, a finite direct sum of irreducible conformal nets of finite μ-index. Then some
symmetric monoidal functor from the lifted 3-framed bordisms to `T` has at the positively framed
point a value that is equivalent to `A` under `E`, and any two such functors are equivalent: they
lie in one path component of the space of these functors.

Catalogue: qt-thm-w-std-anysize-conformal-net-theories

See more: bdh-conformal-nets-v p.34
See more: bdh-conformal-nets-v p.10
Convention: `C` is any version of CN (one exists: `exists_symmetricMonoidalDicategory`), `T` any symmetric monoidal model as in footnote 1, of any universe; small bordisms (Calaque–Scheimbauer, uncompleted) lifted to it; theories: coherent symmetric monoidal maps; the zero net is allowed. -/
theorem conformal_net_theories {S : SpatialTensor} {O : Operations}
    {C : Dicategory ConcreteTwoCategory.smc.{1, 0}} (hS : HasNetTensorCells S C.toCells)
    (hO : IsNetsDicategory O C.toTransformations)
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (hT : IsSymmetricMonoidalComplete T)
    {hV : ∀ m, IsNFoldSegal (T.obj m)}
    {E : Trifunctor (homotopyTricategory (hV (1 : ℕ))) C.tricategory} (hE : E.IsTriequivalence)
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1) (HomotopyTwoCategory.delooping C)
      E.homotopyPseudofunctor)
    (A : FiniteNet) (a : C.tricategory.Obj) (ha : HEq a A) :
    (∃ Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) T).Obj,
        AreEquivalent (E.obj ((liftedEvalPoint 3 T).app (op ⦋0⦌) Z)) a) ∧
      ∀ Z Z' : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) T).Obj,
        AreEquivalent (E.obj ((liftedEvalPoint 3 T).app (op ⦋0⦌) Z)) a →
          AreEquivalent (E.obj ((liftedEvalPoint 3 T).app (op ⦋0⦌) Z')) a →
            SSet.π₀.mk (X := (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) T).core) Z =
              SSet.π₀.mk (X := (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) T).core) Z' :=
  sorry

end StandardForms.AnySize
