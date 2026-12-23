import Canon.Cluster.BipartiteMatrix
import Canon.Cluster.CartanCounterpart
import Canon.Cluster.ClusterType
import Canon.QuantumGroup.HernandezLeclerc.MonoidalCategorification
import Canon.RootSystem.SimplyLaced
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The category `C_1` of Hernandez and Leclerc as a monoidal categorification

For a simple Lie algebra of simply laced type with a bipartition `I = I₀ ⊔ I₁` of its diagram:
the Grothendieck ring of `C_1` is a cluster algebra of finite type, and `C_1` is a monoidal
categorification of it.  The cluster algebras live in `ℚ(x_u : u ∈ Fin (n + n))`, the first `n`
variables being exchangeable and the others frozen.
-/

open Cluster MvPolynomial SkewSymmetrizableSeed

namespace QuantumGroup

namespace QuantumAffine

variable {n : ℕ} (C : CartanDatum (Fin n)) (q : ℂˣ) (I₀ : Finset (Fin n))

/-- **Hernandez–Leclerc**: the Grothendieck ring of `C_1` is the cluster algebra of the bipartite
quiver with a frozen copy of its vertices, of finite type equal to the type of the Lie algebra;
the initial variables go to the fundamental modules `V_{i,q^(2-ξ_i)}` and to the
Kirillov–Reshetikhin modules `L(Y_{i,q^ξ_i} Y_{i,q^(ξ_i+2)})`.

Catalogue: qt-thm-w-grothendieck-ring-of-the-hernandezleclerc-catego
First proved or stated (we believe): Hernandez–Leclerc (2009), Cluster algebras and quantum affine algebras; Fomin–Zelevinsky (2003), Cluster algebras II: Finite type classification. -/
theorem exists_classRingIso_categoryC_one (hADE : C.IsADE) (hsimple : C.IsIndecomposable)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hq : ¬ IsOfFinOrder q) :
    let x : Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ) := fun u =>
      algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u)
    let S := (x, -hernandezLeclercMatrix C.cartan I₀)
    let mem := IsInCategoryC C q (bipartiteHeight I₀) 1
    (∀ (N M P : TypeOneModule C q) (f : N →ₗ[QuantumAffine C q] M)
      (g : M →ₗ[QuantumAffine C q] P), Function.Injective f → Function.Surjective g →
        Function.Exact f g → (mem M ↔ mem N ∧ mem P)) ∧
    HasFiniteClusterType S C.cartan ∧
    ∃ Φ : clusterSubring S →+ RepGroup C q, IsClassRingIso C q mem Φ ∧
      ∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ (2 - bipartiteHeight I₀ i)) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.castAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V := by
  sorry

/-- **Nakajima**: a ring isomorphism from the cluster algebra onto the Grothendieck ring of `C_1`,
with `x_i ↦ [L(Y_{i,q^ξ_i})]` and `f_i ↦ [L(Y_{i,q^ξ_i} Y_{i,q^(ξ_i+2)})]`, maps the cluster
monomials bijectively onto the classes of the real simple objects.

Catalogue: qt-thm-w-hernandezleclerc-category-c-1-cluster-monomials
First proved or stated (we believe): Nakajima (2009), Quiver varieties and cluster algebras. -/
theorem exists_clusterMonomials_eq_realSimple (hADE : C.IsADE)
    (hsimple : C.IsIndecomposable)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) :
    let x : Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ) := fun u =>
      algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u)
    let S := (x, sourceMutatedMatrix C.cartan I₀)
    let mem := IsInCategoryC C q (bipartiteHeight I₀) 1
    ∃ Φ : clusterSubring S →+ RepGroup C q, IsClassRingIso C q mem Φ ∧
      (∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.castAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
      Set.BijOn Φ {a | (a : FractionRing _) ∈ clusterMonomials S}
        (RepGroup.of C q '' {V | mem V ∧ IsRealSimple C q V}) := by
  sorry

/-- **Hernandez–Leclerc**: in types `A_n` and `D_4` there is a seed, with mutable part mutation
equivalent to an orientation of the diagram and with the classes of the modules
`L(Y_{i,q^ξ_i} Y_{i,q^(ξ_i+2)})` as frozen variables, whose cluster algebra is of finite type and
is monoidally categorified by `C_1`.

Catalogue: qt-thm-w-hernandezleclerc-monoidal-categorification-of-c
First proved or stated (we believe): Hernandez–Leclerc (2009), Cluster algebras and quantum affine algebras. -/
theorem exists_monoidalCategorification_typeA_D4 (hADE : C.IsADE)
    (hsimple : C.IsIndecomposable)
    (htype : C.cartan.SameCartanKillingType (CartanMatrix.A n) ∨
      C.cartan.SameCartanKillingType (CartanMatrix.D 4))
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) :
    ∃ B : Matrix (Fin (n + n)) (mutableLabels n) ℤ,
      (Cluster.principalPart B).transpose = -Cluster.principalPart B ∧
      let x : Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ) := fun u =>
        algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u)
      let mem := IsInCategoryC C q (bipartiteHeight I₀) 1
      HasFiniteClusterType (x, B) C.cartan ∧
      ∃ Φ : clusterSubring (x, B) →+ RepGroup C q,
        IsMonoidalCategorification C q mem (x, B) Φ ∧
        ∀ i, ∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring (x, B), (a : FractionRing _) = x (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V := by
  sorry

/-- **Nakajima's theorem**: in every type `A`, `D`, `E` the category `C_1` is a monoidal
categorification of the cluster algebra with the initial variables `[L(Y_{i,q^ξ_i})]` and the
frozen `[L(Y_{i,q^ξ_i} Y_{i,q^(ξ_i+2)})]`, which is of finite type equal to that of the Lie
algebra.

Catalogue: qt-thm-w-nakajima-s-theorem-c-1-monoidally-categorifies-i
First proved or stated (we believe): Nakajima (2009), Quiver varieties and cluster algebras. -/
theorem exists_monoidalCategorification_ADE (hADE : C.IsADE)
    (hsimple : C.IsIndecomposable)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) :
    let x : Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ) := fun u =>
      algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u)
    let S := (x, sourceMutatedMatrix C.cartan I₀)
    let mem := IsInCategoryC C q (bipartiteHeight I₀) 1
    HasFiniteClusterType S C.cartan ∧
    ∃ Φ : clusterSubring S →+ RepGroup C q, IsMonoidalCategorification C q mem S Φ ∧
      ∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.castAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V := by
  sorry

end QuantumAffine

end QuantumGroup
