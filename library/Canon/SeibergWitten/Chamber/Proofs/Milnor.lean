/-
Proofs: the Seiberg-Witten invariants of a three-manifold form its Milnor torsion.
-/
import Canon.SeibergWitten.Chamber.Statements
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.MilnorInstance

/-!
# The Meng-Taubes theorem

The monopole series of pieces bounded by tori and the torsions obey the same rules of surgery, so
on a closed model of `M` they agree up to sign along every class outside a proper subgroup.
-/

universe u

open scoped Manifold ContDiff LaurentPolynomial algebraMap
open AlgebraicTopology Set Module

namespace SeibergWitten

/-- **Meng-Taubes (Hutchings-Lee, Theorem 4.4): the invariants form the Milnor torsion.**

Route: the cited proof reduces to its Theorem 1.3 along classes and rests that on its Conjecture
4.3; its first half is kept. For the finite support (Witten's bounds),
`MengTaubes.exists_invariants_reading`, by which non-zero invariants come from monopoles, finitely
many below each level, and `TorsionSide.finite_support_of_finite_below`, which adds the other side
by conjugation; for the integrality of the torsion (Turaev, Theorem 1.1.2),
`Topology.CWComplex.exists_isMilnorTorsion_algebraMap`; for its invariant representative (Turaev,
1.11.5), the symmetry of the invariants and Lemma 4.5, `isInvariant_conj_iff` and
`TorsionSide.exists_symmetric_milnorTorsion_of_cone`; for Theorem 1.3 along a class,
`MengTaubes.exists_forall_mul_doubledSeries_eq_of_counts`, which compares the series with the image
of the Milnor torsion of the manifold itself, so that Turaev's Theorem 1.1.3 and Corollary 2.5 are
not needed; for `b₁ = 1`, where it is Theorem 1.3 alone, `MengTaubes.exists_stretchedCounts_reading`
and `MengTaubes.milnorTorsion_of_counts`. Departures: Theorem 1.3 uses neither Morse theory nor
Conjecture 4.3. The manifold is surgery on a link, `TorsionSide.exists_surgeryPresentation_torsion`;
the series of pieces bounded by tori are glued along flat necks with irrational directions of the
perturbation, `TorsionSide.Comparison.monopoleCounts` over `MengTaubes.OnData.capping_rule`,
`MengTaubes.OnData.gluing_rule` and `MengTaubes.OnData.persistence`; exteriors of closed braids are
found from crossings and twists, `MengTaubes.exists_braidSystem`. The invariants are compared with
the torsion on an open cone of classes, up to one sign of the closed piece. -/
theorem isInvariant_eq_milnorTorsion_proved
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [Topology.CWComplex (Set.univ : Set M)] [Topology.CWComplex.Finite (Set.univ : Set M)]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hb : 1 ≤ bettiNumber 1 M) :
    (2 ≤ bettiNumber 1 M →
      ∃ SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ,
        (∀ S n, IsInvariant o S n ↔ n = SW S) ∧
        (Function.support SW).Finite ∧
        ∃ m : MonoidAlgebra ℤ (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
          {m' : MonoidAlgebra ℤ (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) |
            Topology.CWComplex.IsMilnorTorsion (X := M)
              (m' : FractionRing (MonoidAlgebra ℤ (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))) ∧
            MonoidAlgebra.mapDomain (fun h => h⁻¹) m' = m'} = {m, -m} ∧
          ∃ ε : ℤˣ, ∀ c, ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
              (_ : IsHalfChernClass o S c), SW S =
            ε * m.coeff (Multiplicative.ofAdd c)) ∧
    (bettiNumber 1 M = 1 →
      ∀ (α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ)
        (c₀ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)), α c₀ = 1 →
      ∃ SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ,
        (∀ g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : M => TangentSpace (𝓡∂ 3) x),
          (∃ φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯, IsWindingHom (fun x => (φ x : ℂ)) α ∧
            ∀ S, IsLimitInvariant g o φ S (SW S)) ∧
          ∀ φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯, IsWindingHom (fun x => (φ x : ℂ)) α →
            ∀ S n, IsLimitInvariant g o φ S n → n = SW S) ∧
        (∀ j : ℤ,
          {S | SW S ≠ 0 ∧ IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))}.Finite) ∧
        ∃ (a : GroupRing.expansionSubalgebra (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))
          (ε : ℤˣ) (m : ℤ),
          Topology.CWComplex.IsMilnorTorsion (X := M)
            (a : FractionRing (MonoidAlgebra ℤ (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))) ∧
          ∀ j : ℤ,
            ((∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
                (_ : IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))),
              SW S : ℤ) : ℚ) =
              ε * GroupRing.tExpansion (Multiplicative.ofAdd (QuotientAddGroup.mk c₀)) a
                (Multiplicative.ofAdd (QuotientAddGroup.mk ((j - m) • c₀)))) :=
  MengTaubes.milnorTorsion_of_data M o hb

end SeibergWitten
