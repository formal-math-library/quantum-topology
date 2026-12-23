import Canon.QuantumGroup.ReducedLusztigHopf
import Canon.RingTheory.Bialgebra.ExtAlgebra
import Canon.RingTheory.HopfAlgebra.Pointed.Basic
import Canon.RootSystem.Semisimple
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Finite generation of the cohomology of Hopf algebras: statements

* `Bialgebra.finiteType_cohomologyAlgebra_of_isCocomm`: finite group schemes (Friedlander–Suslin).
* `Bialgebra.finiteType_cohomologyAlgebra_reducedSmallQuantumGroup`: small quantum groups.
* `Bialgebra.finiteType_cohomologyAlgebra_of_isPointed`: pointed Hopf algebras with abelian group
  of group-like elements (Mastnak–Pevtsova–Schauenburg–Witherspoon).
-/

noncomputable section

universe u

open CategoryTheory Abelian
open scoped ModuleCat

namespace Bialgebra

/-- **Finite generation of cohomology for finite group schemes** (Friedlander–Suslin).  A finite
group scheme over a field `k` is given by its group algebra `H = kG`, a finite-dimensional
cocommutative Hopf algebra, and a `G`-module is an `H`-module.  The image of `H^•(G, k)` in
`Ext^•_G(M, M)` is graded-central; `H^•(G, k)` is a finitely generated `k`-algebra, and for
finite-dimensional `M` the algebra `Ext^•_G(M, M)` is a finitely generated module over it.

Catalogue: qt-thm-w-finite-generation-of-cohomology-for-finite-group
First proved or stated (we believe): Friedlander, Suslin (1997), Cohomology of finite group schemes over a field.
See more: mpsw-cohomology-finite-dimensional p.2
Convention: a finite group scheme is given by the dual `kG` of its coordinate Hopf algebra, so that its modules are `kG`-modules. -/
theorem finiteType_cohomologyAlgebra_of_isCocomm (k H : Type u) [Field k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] [Coalgebra.IsCocomm k H] :
    (∀ (M : ModuleCat.{u} H) (i j : ℕ) (a : Ext (trivialModule k H) (trivialModule k H) i)
        (v : Ext M M j),
      extAction M (ExtAlgebra.of i a) * ExtAlgebra.of j v =
        (-1 : k) ^ (i * j) • (ExtAlgebra.of j v * extAction M (ExtAlgebra.of i a))) ∧
    Algebra.FiniteType k (CohomologyAlgebra k H) ∧
      ∀ M : ModuleCat.{u} H, FiniteDimensional k M →
        ∃ (m : ℕ) (g : Fin m → ExtAlgebra M), ∀ x : ExtAlgebra M,
          ∃ a : Fin m → CohomologyAlgebra k H, x = ∑ i, extAction M (a i) * g i := sorry

/-- **Finite generation of cohomology for small quantum groups** (Ginzburg–Kumar;
Mastnak–Pevtsova–Schauenburg–Witherspoon).  For a semisimple `𝔤`, `l ≥ 3` odd, prime to `3` when
there is a factor of type `G₂`, and `q` a primitive `l`-th root of unity, `u = u_q(𝔤)` with
`K_i ^ l = 1`: `R = H^•(u, ℂ)` is graded-commutative and finitely generated, and `Ext^•_u(M, M)`
is a finitely generated `R`-module for every finite-dimensional `u`-module `M`.

Catalogue: qt-thm-w-finite-generation-of-cohomology-for-small-quantu
First proved or stated (we believe): Ginzburg, Kumar (1993), Cohomology of quantum groups at roots of unity; Bendel, Nakano, Parshall, Pillen (2007), Cohomology for quantum groups via the geometry of the nullcone; Mastnak, Pevtsova, Schauenburg, Witherspoon (2009), Cohomology of finite dimensional pointed Hopf algebras.
See more: mpsw-cohomology-finite-dimensional p.30 -/
theorem finiteType_cohomologyAlgebra_reducedSmallQuantumGroup {I : Type} [Fintype I]
    [DecidableEq I] (C : QuantumGroup.CartanDatum I) (hC : C.IsSemisimple) (l : ℕ) (hl : Odd l)
    (hl3 : 3 ≤ l) (hG2 : C.HasFactorG2 → ¬3 ∣ l) (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) l) :
    let u := C.reducedSmallQuantumGroup ℂ q l
    (∀ (i j : ℕ) (a : Ext (trivialModule ℂ u) (trivialModule ℂ u) i)
        (b : Ext (trivialModule ℂ u) (trivialModule ℂ u) j),
      ExtAlgebra.of i a * ExtAlgebra.of j b =
        (-1 : ℂ) ^ (i * j) • (ExtAlgebra.of j b * ExtAlgebra.of i a)) ∧
    Algebra.FiniteType ℂ (CohomologyAlgebra ℂ u) ∧
      ∀ M : ModuleCat.{0} u, FiniteDimensional ℂ M →
        ∃ (m : ℕ) (g : Fin m → ExtAlgebra M), ∀ x : ExtAlgebra M,
          ∃ a : Fin m → CohomologyAlgebra ℂ u, x = ∑ i, extAction M (a i) * g i := sorry

/-- **Finite generation of cohomology for finite-dimensional pointed Hopf algebras**
(Mastnak–Pevtsova–Schauenburg–Witherspoon).  Over an algebraically closed field of
characteristic zero, if `H` is pointed with abelian group of group-like elements of order
divisible by no prime below `11`, then `H^•(H, k)` is finitely generated and `Ext^•_H(M, M)` is a
finitely generated module over it for every finite-dimensional `M`.

Catalogue: qt-thm-w-finite-generation-of-cohomology-for-finite-dimen
First proved or stated (we believe): Mastnak, Pevtsova, Schauenburg, Witherspoon (2009), Cohomology of finite dimensional pointed Hopf algebras.
See more: mpsw-cohomology-finite-dimensional p.30 -/
theorem finiteType_cohomologyAlgebra_of_isPointed (k H : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (hH : HopfAlgebra.IsPointed k H) (hcomm : ∀ g h : GroupLike k H, g * h = h * g)
    (hcard : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card (GroupLike k H)) :
    Algebra.FiniteType k (CohomologyAlgebra k H) ∧
      ∀ M : ModuleCat.{u} H, FiniteDimensional k M →
        ∃ (m : ℕ) (g : Fin m → ExtAlgebra M), ∀ x : ExtAlgebra M,
          ∃ a : Fin m → CohomologyAlgebra k H, x = ∑ i, extAction M (a i) * g i := sorry

end Bialgebra
