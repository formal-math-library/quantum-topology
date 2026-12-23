/-
Turaev's theorem: the Seiberg-Witten invariant of a three-manifold is a coefficient of its
maximal abelian torsion.
-/
import Mathlib.GroupTheory.Torsion
import Canon.AlgebraicTopology.BettiNumber
import Canon.EulerStructure.Canonical
import Canon.EulerStructure.Opposite
import Canon.GroupRing.Expansion
import Canon.SeibergWitten.Invariant

/-!
# The Seiberg-Witten invariant and the maximal abelian torsion

For a closed connected oriented three-manifold `M` with first Betti number at least two, the
maximal abelian torsion of every smooth Euler structure lies in the group ring `ℤ[H₁(M)]`, and
the Seiberg-Witten invariant of the Euler structure is, up to a sign which is the same for all
Euler structures, the coefficient of the neutral element in the torsion.

When the first Betti number is one, the torsion lies in the subring of the ring of fractions of
`ℤ[H₁(M)]` whose elements expand as formal series, and the Seiberg-Witten invariant in the
chamber selected by a generator `t` of `H₁(M)` modulo torsion is, up to sign, the coefficient of
the neutral element in the expansion of the torsion with respect to `t⁻¹`.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology

namespace SeibergWitten

/-- **Turaev, (12.1.a).** Let `M` be a closed connected oriented three-manifold with first Betti
number at least two, let `H = H₁(M)` and let `w` be a homology orientation of `M`.

* For every smooth Euler structure `e` on `M`, the maximal abelian torsion `τ(M, e, w)`, an
  element of the ring of fractions `Q(H)`, lies in the group ring `ℤ[H]`: there is `x ∈ ℤ[H]`
  whose image in `Q(H)` is the torsion.
* There is a sign `ε = ±1`, not depending on `e`, such that for every smooth Euler structure `e`
  the Seiberg-Witten invariant of `e` is `ε` times the coefficient of the neutral element of `H`
  in `x = τ(M, e, w)`.
* The Seiberg-Witten invariant, as a function of the Euler structure, has finite support: only
  finitely many smooth Euler structures have a non-zero value of the invariant.

The torsion and the invariant are given by relations, so "is" reads: the values of the relation
are exactly the stated one.  The group `H` is written additively and the group ring is
`MonoidAlgebra ℤ (Multiplicative H)`, whose neutral element is `1`.

Catalogue: qt-thm-turaev-seiberg-witten-invariant-from-torsion
First proved or stated (we believe): Turaev (1997), Torsion invariants of Spin^c-structures on 3-manifolds; Turaev (1998), A combinatorial formulation for the Seiberg–Witten invariants of 3-manifolds. -/
theorem isInvariant_iff_eq_coeff_maximalAbelianTorsion
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hb : 2 ≤ bettiNumber 1 M)
    (w : HomologyOrientation M) :
    (∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
        ∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
          q = algebraMap _ _ x) ∧
    (∃ ε : ℤˣ, ∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
          q = algebraMap _ _ x) ∧
        ∀ n : ℤ, IsInvariant o e n ↔ n = ε * x.coeff 1) ∧
    {e : SmoothEulerStructure (𝓡∂ 3) M | ∃ n : ℤ, n ≠ 0 ∧ IsInvariant o e n}.Finite :=
  sorry

/-- **Turaev, (12.1.b).** Let `M` be a closed connected oriented three-manifold with first Betti
number one, let `H = H₁(M)`, let `w` be a homology orientation of `M` and let `t ∈ H` be an
element whose image generates `H / Tors H`.  There is a sign `ε = ±1` such that for every smooth
Euler structure `e` on `M` and the opposite Euler structure `e⁻¹` (`SmoothEulerStructure.conj`),
the class of the negated vector fields:

* the maximal abelian torsions `τ(M, e, w)` and `τ(M, e⁻¹, w)` lie in the subring of the ring of
  fractions `Q(H)` on which the expansions into formal series are defined: they are elements
  `a` and `b` of `GroupRing.expansionSubalgebra`;
* the coefficient of the neutral element of `H` in the expansion of `a = τ(M, e, w)` with
  respect to `t⁻¹` is `ε` times the Seiberg-Witten invariant `n = SW(e, t)` of `e` in the chamber
  selected by `t`;
* this coefficient equals the coefficient of the neutral element in the expansion of
  `b = τ(M, e⁻¹, w)` with respect to `t`.

The torsion and the invariant are given by relations, so "is" reads: the values of the relation
are exactly the stated one.  The group `H` is written additively, the group ring is
`MonoidAlgebra ℤ (Multiplicative H)`, and `t` is `Multiplicative.ofAdd t` there.

Catalogue: qt-thm-turaev-seiberg-witten-invariant-from-torsion-b1-one
First proved or stated (we believe): Turaev (1997), Torsion invariants of Spin^c-structures on 3-manifolds; Turaev (1998), A combinatorial formulation for the Seiberg–Witten invariants of 3-manifolds. -/
theorem isChamberInvariant_iff_eq_tExpansion_maximalAbelianTorsion
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hb : bettiNumber 1 M = 1)
    (w : HomologyOrientation M)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ht : AddSubgroup.zmultiples (QuotientAddGroup.mk t :
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) = ⊤) :
    ∃ ε : ℤˣ, ∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ (a b : GroupRing.expansionSubalgebra (Multiplicative
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) (n : ℤ),
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔ q = a) ∧
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e.conj w q ↔ q = b) ∧
        (∀ m : ℤ, IsChamberInvariant o e t m ↔ m = n) ∧
        GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 = (ε : ℤ) * n ∧
        GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 =
          GroupRing.tExpansion (Multiplicative.ofAdd t) b 1 :=
  sorry

end SeibergWitten
