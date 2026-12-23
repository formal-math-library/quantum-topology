import Canon.Other.Proofs.Manifold.Torsion.EulerStructure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Turaev torsion

The sign-refined torsion of an Euler structure on a finite connected CW complex of Euler
characteristic zero, with respect to a ring homomorphism from the group ring of `H₁` to a field,
and the maximal abelian torsion in the classical ring of fractions of the group ring.

The unrefined Reidemeister torsion is given as well. All three are defined as relations over all
of the auxiliary choices.

## Main definitions

* `IsTuraevTorsion`: the torsion `τ^φ(X, e, ω)`.
* `IsReidemeisterTorsion`: the torsion relative to a base sequence of lifted cells, up to sign
  and the image of `H₁`, in any Euler characteristic.
* `IsMaximalAbelianTorsion`: the torsion `τ(X, e, ω)` in `Q(H₁(X))`.
-/

noncomputable section

namespace Canon

open AlgebraicTopology CategoryTheory Topology

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

namespace CellularChainComplex

variable {x : X} {P : MaximalAbelianCover X x} (K : CellularChainComplex P)

/-- The singular chain of `X` of a real cellular chain: the combination of its oriented cells. -/
def realChain (i : ℕ) (v : Fin (K.complex.rank i) → ℝ) : (singularChainsOver ℝ X).X i :=
  ∑ j, (v j * ((K.orientation i j : ℤ) : ℝ)) •
    simplexChain ℝ ((cellMap i (K.order i j)).comp (simplexToCube i))

/-- A real cellular cycle and a real singular homology class correspond when the class has a
representing cycle in the `i`-skeleton that agrees with the cellular chain modulo boundaries
there and chains in the `(i-1)`-skeleton.


-/
def Represents (i : ℕ) (v : Fin (K.complex.rank i) → ℝ)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of X)) : Prop :=
  ∃ z, ((singularChainsOver ℝ X).homologyπ i).hom z = c ∧
    ((singularChainsOver ℝ X).iCycles i).hom z ∈
      chainsSupportedIn ℝ i (RelCWComplex.skeletonLT (Set.univ : Set X) (i + 1 : ℕ) : Set X) ∧
    ∃ w ∈ chainsSupportedIn ℝ (i + 1)
        (RelCWComplex.skeletonLT (Set.univ : Set X) (i + 1 : ℕ) : Set X),
      ((singularChainsOver ℝ X).iCycles i).hom z - K.realChain i v
          - ((singularChainsOver ℝ X).d (i + 1) i).hom w
        ∈ chainsSupportedIn ℝ i (RelCWComplex.skeletonLT (Set.univ : Set X) (i : ℕ) : Set X)

/-- A basis of the homology of the real cellular complex is positive for a homology orientation
when the corresponding singular classes, listed by increasing degree, form a positively oriented
basis of the total real homology.


-/
def IsPositiveBasis (ω : HomologyOrientation X) (hb : K.realComplex.HomologyBasis) : Prop :=
  ∃ (hN : ∑ i : Fin (K.realComplex.length + 1), K.realComplex.betti i
      = Module.finrank ℝ (TotalRealHomology X))
    (b : Module.Basis (Fin (Module.finrank ℝ (TotalRealHomology X))) ℝ (TotalRealHomology X)),
    b.orientation = ω ∧
    ∀ (i : Fin (K.realComplex.length + 1)) (j : Fin (K.realComplex.betti i)),
      ∃ (z : K.realComplex.cycles i)
        (c : ((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj (ModuleCat.of ℝ ℝ)).obj
          (TopCat.of X)),
        K.realComplex.homologyMk i z = hb i j ∧ K.Represents i (z : K.realComplex.Chains i) c ∧
        b (finCongr hN (finSigmaFinEquiv ⟨i, j⟩)) =
          DirectSum.of
            (fun n => (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
              (ModuleCat.of ℝ ℝ)).obj (TopCat.of X))) i c

end CellularChainComplex

variable [RelCWComplex.Finite (Set.univ : Set X)] {x : X}

/-- The torsion `τ^φ(X, e, ω)` of an Euler structure and a homology orientation with respect to
a ring homomorphism `φ` to a field. It is `0` if the complex twisted by `φ` is not acyclic, and
otherwise the torsion of that complex times the sign of the sign-refined torsion of the real
cellular complex. The relation ranges over all auxiliary choices: the covering, the spider
representing `e` and its lift, orders and orientations of cells, and positive homology bases.


-/
def IsTuraevTorsion [ConnectedSpace X] {F : Type*} [Field F]
    (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) (t : F) : Prop :=
  ∃ (P : MaximalAbelianCover X x) (x₀ : P.proj ⁻¹' {x}) (s : EulerSpider X x)
    (K : CellularChainComplex P),
    s.eulerStructure = e ∧
    (∀ i j, (K.lift i j).center
      = P.isQuotientCoveringMap.isCoveringMap.monodromy (s.arc ⟨i, K.order i j⟩) x₀) ∧
    ((¬ (K.complex.baseChange φ).IsAcyclic ∧ t = 0) ∨
      ∃ (h : (K.complex.baseChange φ).IsAcyclic) (hb : K.realComplex.HomologyBasis),
        K.IsPositiveBasis ω hb ∧
        t = ((SignType.sign (K.realComplex.signRefinedTorsion hb) : ℤ) : F) * h.torsion)

/-- The Reidemeister torsion with respect to `φ`, a set of values: the torsion of the complex
twisted by `φ` relative to the basis given by one lift of each cell to the maximal abelian
covering, over all choices of these lifts, of their order and of their orientations. It is `0`
when the twisted complex is not acyclic.


-/
def IsReidemeisterTorsion {F : Type*} [Field F]
    (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F) (t : F) : Prop :=
  ∃ (P : MaximalAbelianCover X x) (K : CellularChainComplex P),
    (¬ (K.complex.baseChange φ).IsAcyclic ∧ t = 0) ∨
      ∃ h : (K.complex.baseChange φ).IsAcyclic, t = h.torsion

/-- The image of `τ` under every homomorphism from `Q(ℤ[H])` to a field stands in the relation
`R` to that homomorphism. -/
def HasFieldImages {H : Type} [CommGroup H]
    (R : ∀ (F : Type) [Field F], (MonoidAlgebra ℤ H →+* F) → F → Prop)
    (τ : FractionRing (MonoidAlgebra ℤ H)) : Prop :=
  ∀ (F : Type) [Field F] (ψ : FractionRing (MonoidAlgebra ℤ H) →+* F),
    R F (ψ.comp (algebraMap _ _)) (ψ τ)

/-- The maximal abelian torsion `τ(X, e, ω)`, an element of the classical ring of fractions of
the group ring of `H₁(X)`: its image in every field is the torsion for that field.


-/
def IsMaximalAbelianTorsion [ConnectedSpace X] (e : EulerStructure X) (ω : HomologyOrientation X)
    (τ : FractionRing (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))) : Prop :=
  HasFieldImages (fun _ _ φ t => IsTuraevTorsion φ e ω t) τ

end Canon
