/-
Module categories over fusion categories as categories of modules over algebras, and the ADE
classifications for the Verlinde category of quantum `sl₂`.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.PrincipalGraph.ADE
import Canon.QuantumSl2.SpinHalf
import Canon.TensorCat.CoendHopfPairing
import Canon.TensorCat.Condensable
import Canon.TensorCat.FusionGraph
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.ModuleEquivalent
import Canon.TensorCat.RightModule.LeftAction
import Canon.TensorCat.RigidAlgebra
import Canon.TensorCat.SeparableAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Ostrik's theorem and the ADE classifications

A semisimple indecomposable module category over a fusion category is the category of right
modules over a separable algebra.  Over the Verlinde category of quantum `sl₂` at level `n` such
module categories correspond to the simply laced Dynkin diagrams of Coxeter number `n + 2`, and
the commutative rigid algebras with trivial twist to those of them of types `A`, `D` with even
index, `E₆` and `E₈`.
-/

universe w v u v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Ostrik's theorem.** Over an algebraically closed field of characteristic zero, every
indecomposable semisimple module category with finitely many simple objects over a fusion
category `C` is equivalent, as a module category, to the category of right modules over a
separable algebra of `C`.

Catalogue: qt-thm-w-ostrik-s-theorem-semisimple-module-categories-ov
First proved or stated (we believe): Ostrik (2001), Module categories, weak Hopf algebras and modular invariants; Davydov, Müger, Nikshych, Ostrik (2010), The Witt group of non-degenerate braided fusion categories [published 2013]. -/
theorem exists_isSeparableAlgebra_isModuleEquivalent_rightMod {k : Type w} [Field k]
    [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsModuleCategory k C M] [IsFiniteAbelian k M] [IsSemisimple M]
    (hM : IsIndecomposableModuleCategory C M) :
    ∃ A : Mon C, IsSeparableAlgebra A.X ∧ IsModuleEquivalent k C M (RightMod A.X) :=
  sorry

/-- **Module categories over the Verlinde category of quantum `sl₂` are classified by ADE
diagrams.** Let `n ≥ 1`, let `q = exp (πi/(n + 2))` and let `s` be either square root of `q`.  For
indecomposable semisimple module categories with finitely many simple objects over
`VerlindeCat s`:

* the fusion graph of the object `V_1` is a simply laced Dynkin diagram of Coxeter number `n + 2`
  (in particular it has no loop);
* two of them are equivalent exactly when their fusion graphs are isomorphic;
* every such diagram is the fusion graph of one of them.

Catalogue: qt-thm-w-ade-classification-of-module-categories-over-qua
First proved or stated (we believe): Ostrik (2001), Module categories, weak Hopf algebras and modular invariants; Ocneanu (2000), Paths on Coxeter diagrams; Böckenhauer, Evans, Kawahigashi (2000), Chiral structure of modular invariants for subfactors. -/
theorem isADEDiagram_fusionGraph_classification (n : ℕ) (hn : 1 ≤ n) (s : ℂˣ)
    (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / (n + 2))) :
    (∀ (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
        [MonoidalLeftAction (QuantumSl2.VerlindeCat s) M]
        [IsModuleCategory ℂ (QuantumSl2.VerlindeCat s) M] [IsFiniteAbelian ℂ M] [IsSemisimple M],
        IsIndecomposableModuleCategory (QuantumSl2.VerlindeCat s) M →
          ∃ (V : Type) (G : PointedGraph V), G.IsADEDiagram (n + 2) ∧
            IsFusionGraph ℂ M (QuantumSl2.VerlindeCat.spinHalf s) G.adj) ∧
      (∀ (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
        [MonoidalLeftAction (QuantumSl2.VerlindeCat s) M]
        [IsModuleCategory ℂ (QuantumSl2.VerlindeCat s) M] [IsFiniteAbelian ℂ M] [IsSemisimple M]
        (N : Type u₂) [Category.{v₂} N] [Preadditive N] [Linear ℂ N]
        [MonoidalLeftAction (QuantumSl2.VerlindeCat s) N]
        [IsModuleCategory ℂ (QuantumSl2.VerlindeCat s) N] [IsFiniteAbelian ℂ N] [IsSemisimple N],
        IsIndecomposableModuleCategory (QuantumSl2.VerlindeCat s) M →
        IsIndecomposableModuleCategory (QuantumSl2.VerlindeCat s) N →
          ∀ (V W : Type) (G : PointedGraph V) (H : PointedGraph W),
            IsFusionGraph ℂ M (QuantumSl2.VerlindeCat.spinHalf s) G.adj →
            IsFusionGraph ℂ N (QuantumSl2.VerlindeCat.spinHalf s) H.adj →
              (IsModuleEquivalent ℂ (QuantumSl2.VerlindeCat s) M N ↔
                G.UnderlyingIsomorphic H)) ∧
      ∀ (V : Type) (G : PointedGraph V), G.IsADEDiagram (n + 2) →
        ∃ (M : Type 1) (_ : Category.{0} M) (_ : Preadditive M) (_ : Linear ℂ M)
          (_ : MonoidalLeftAction (QuantumSl2.VerlindeCat s) M),
          IsModuleCategory ℂ (QuantumSl2.VerlindeCat s) M ∧ IsFiniteAbelian ℂ M ∧
            IsSemisimple M ∧ IsIndecomposableModuleCategory (QuantumSl2.VerlindeCat s) M ∧
            IsFusionGraph ℂ M (QuantumSl2.VerlindeCat.spinHalf s) G.adj :=
  sorry

/-- **The ADE classification of commutative algebras in the Verlinde category of quantum
`sl₂`.** Let `n ≥ 1` and `s = exp (πi/(2(n + 2)))`, so that the twist of `V_m` in `VerlindeCat s`
is `exp (2πi m(m + 2)/(4(n + 2)))`.  For an algebra `A` with trivial twist three conditions agree:
`A` is rigid; `A` is commutative and connected and, for some non-zero `ε : A ⟶ 𝟙`, the pairing
`μ ≫ ε` is non-degenerate (a non-zero dimension then being automatic); `A` is condensable, that
is, connected étale.  These algebras correspond, up to isomorphism, to the diagrams of types `A`,
`D` with even index, `E₆` and `E₈` of Coxeter number `n + 2`: for each such algebra `A` the modules
over `A` form a semisimple category and the action of `V_1` on its simple objects has such a
diagram as its matrix, two such algebras are isomorphic exactly when the diagrams are, and every
such diagram occurs.

Convention: `A`-modules are right modules, `C` tensoring on the left: the source's `F(V) ⊗_A M` for commutative `A`; an excluded diagram is `E₇` or `Dₘ`, `m` odd; rigid is Definition 1.11, and its agreement here with the bare condition on the pairing is the conclusion's first clause.

Catalogue: qt-thm-w-kirillovostrik-ade-classification-of-commutative
First proved or stated (we believe): Kirillov, Ostrik (2001), On a q-analogue of the McKay correspondence and the ADE classification of sl2 conformal field theories [published 2002]. -/
theorem isADEDiagram_rigidAlgebra_classification (n : ℕ) (hn : 1 ≤ n) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * (n + 2)))) :
    (∀ A : Mon (QuantumSl2.VerlindeCat s),
        (QuantumSl2.VerlindeCat s).2.2.2.1.hom.app A.X = 𝟙 A.X →
          (IsRigidAlgebra ℂ (QuantumSl2.VerlindeCat s).2.2.2.1 A.X ↔
              IsCommMonObj A.X ∧
                Module.finrank ℂ (𝟙_ (QuantumSl2.VerlindeCat s) ⟶ A.X) = 1 ∧
                ∃ ε : A.X ⟶ 𝟙_ (QuantumSl2.VerlindeCat s),
                  ε ≠ 0 ∧ TensorCat.IsNondegeneratePairing (MonObj.mul (X := A.X) ≫ ε)) ∧
            (IsRigidAlgebra ℂ (QuantumSl2.VerlindeCat s).2.2.2.1 A.X ↔
              IsCondensable ℂ A.X)) ∧
      (∀ A : Mon (QuantumSl2.VerlindeCat s),
        IsRigidAlgebra ℂ (QuantumSl2.VerlindeCat s).2.2.2.1 A.X →
        (QuantumSl2.VerlindeCat s).2.2.2.1.hom.app A.X = 𝟙 A.X →
          IsSemisimple (RightMod A.X) ∧
          ∃ (V : Type) (G : PointedGraph V), G.IsADEDiagram (n + 2) ∧
            (¬ ∃ m, 5 ≤ m ∧ Odd m ∧ G.UnderlyingIsomorphic (PointedGraph.dynkinTypeD m)) ∧
            ¬ G.UnderlyingIsomorphic (PointedGraph.dynkinTypeE 7) ∧
            IsFusionGraph ℂ (RightMod A.X) (QuantumSl2.VerlindeCat.spinHalf s) G.adj) ∧
      (∀ A B : Mon (QuantumSl2.VerlindeCat s),
        IsRigidAlgebra ℂ (QuantumSl2.VerlindeCat s).2.2.2.1 A.X →
        (QuantumSl2.VerlindeCat s).2.2.2.1.hom.app A.X = 𝟙 A.X →
        IsRigidAlgebra ℂ (QuantumSl2.VerlindeCat s).2.2.2.1 B.X →
        (QuantumSl2.VerlindeCat s).2.2.2.1.hom.app B.X = 𝟙 B.X →
          ∀ (V W : Type) (G : PointedGraph V) (H : PointedGraph W),
            IsFusionGraph ℂ (RightMod A.X) (QuantumSl2.VerlindeCat.spinHalf s) G.adj →
            IsFusionGraph ℂ (RightMod B.X) (QuantumSl2.VerlindeCat.spinHalf s) H.adj →
              (Nonempty (A ≅ B) ↔ G.UnderlyingIsomorphic H)) ∧
      ∀ (V : Type) (G : PointedGraph V), G.IsADEDiagram (n + 2) →
        (¬ ∃ m, 5 ≤ m ∧ Odd m ∧ G.UnderlyingIsomorphic (PointedGraph.dynkinTypeD m)) →
        ¬ G.UnderlyingIsomorphic (PointedGraph.dynkinTypeE 7) →
          ∃ A : Mon (QuantumSl2.VerlindeCat s),
            IsRigidAlgebra ℂ (QuantumSl2.VerlindeCat s).2.2.2.1 A.X ∧
              (QuantumSl2.VerlindeCat s).2.2.2.1.hom.app A.X = 𝟙 A.X ∧
              IsFusionGraph ℂ (RightMod A.X) (QuantumSl2.VerlindeCat.spinHalf s) G.adj :=
  sorry

end TensorCat
