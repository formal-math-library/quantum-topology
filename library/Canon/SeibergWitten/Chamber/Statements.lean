/-
The Meng-Taubes theorem: the Seiberg-Witten invariants of a three-manifold and its Milnor torsion.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.AlgebraicTopology.BettiNumber
import Canon.AlgebraicTopology.MilnorTorsion
import Canon.GroupRing.Expansion
import Canon.Manifold.HodgeStar
import Canon.SeibergWitten.Chamber
import Canon.SeibergWitten.Invariant
import Canon.SeibergWitten.SmallPerturbation
import Canon.SeibergWitten.TuraevClass

/-!
# The Meng-Taubes theorem

For a closed connected oriented three-manifold `M` with positive first Betti number, the
Seiberg-Witten invariants of the spin-c structures of `M`, collected according to the classes
`c₁(det S) / 2` in `H = H₁(M) / Tors`, form the Milnor torsion of `M`.  When `H₁(M)` is infinite
cyclic the counts for the suitable perturbations in the chamber of small perturbations are given
by the coefficients of the normalised Alexander polynomial.
-/

universe u

open scoped Manifold ContDiff LaurentPolynomial algebraMap
open AlgebraicTopology Set Module

namespace SeibergWitten

/-- **Meng-Taubes (Hutchings-Lee, Theorem 4.4).** Let `M` be a closed connected oriented smooth
three-manifold with a finite CW structure and `b₁(M) ≥ 1`, and `H = H₁(M) / Tors`, written
multiplicatively.  Spin-c structures are the smooth Euler structures `S`, and `g(S) ∈ H` is the
class of `c₁(det S) / 2` (`SeibergWitten.IsHalfChernClass`).

*Case `b₁(M) ≥ 2`.*  There is a function `SW` on spin-c structures such that

1. for every `S`, the counts of monopoles of `S` for suitable perturbations exist and all equal
   `SW S`;
2. `SW` vanishes outside a finite set;
3. there is `m ∈ ℤ[H]` such that the elements of `ℤ[H]` which are Milnor torsions of `M` and are
   invariant under `h ↦ h⁻¹` are exactly `m` and `-m`, and there is a sign `ε` such that for
   every class `c` the sum of `SW S` over the `S` with `g(S)` the class of `c` is `ε` times the
   coefficient of this class in `m`.

*Case `b₁(M) = 1`.*  Let `α : H₁(M) → ℤ` be a generator of `H¹(M; ℤ)`, and `c₀` a class with
`α c₀ = 1`; its image `t` generates `H`.  There is a function `SW` on spin-c structures such
that

1. for every metric there is a smooth map `φ` of class `α` from `M` to the circle such that, for
   every `S`, `SW S` is the limit of the counts of monopoles for the large perturbations
   `r ⋆dφ` (`dφ` is then the harmonic one-form of class `α`), and this does not depend on the
   choice: for every smooth `φ` of class `α` for which the limit is defined it is `SW S`;
2. for every integer `j`, only finitely many `S` with `g(S) = t ^ j` have `SW S ≠ 0`;
3. some Milnor torsion of `M` has an expansion in powers of `t` with finitely many negative
   powers, and there are a sign `ε` and an integer `m` such that for every `j` the sum of
   `SW S` over the `S` with `g(S) = t ^ j` is `ε` times the coefficient of `t ^ (j - m)` in
   this expansion.

Convention: the source's form `η` of class `α` is `dφ` for a map `φ` to the circle `ℝ / ℤ` of class `α`; as perturbations are closed two-forms, `r ⋆η` is one only for coclosed, hence harmonic, `η` (the proof on p.31 takes it so), and for other `φ` no limit is defined.

Catalogue: qt-thm-meng-taubes-seiberg-witten-equals-milnor-torsion
First proved or stated (we believe): Meng, Taubes (1996), SW = Milnor torsion; Taubes (2001), The Seiberg–Witten invariants and 4-manifolds with essential tori [gluing formula]; Mark (1999), Torsion, TQFT, and Seiberg–Witten invariants of 3-manifolds [alternate proof, closed case, with Hutchings–Lee]. -/
theorem isInvariant_eq_milnorTorsion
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
  sorry

/-- **Meng-Taubes formula for a homology `S¹ × S²` (Donaldson, (2)).** Let `M` be a closed
connected oriented smooth three-manifold whose first homology group is infinite cyclic with
generator `t`.  Then `M` has a normalised Alexander polynomial, an Alexander polynomial `Δ` of
`M` with `Δ(T⁻¹) = Δ(T)` and `Δ(1) = 1`; and for the normalised Alexander polynomial
`Δ = a₀ + ∑ aᵢ (Tⁱ + T⁻ⁱ)` of `M` there is a sign `ε` such that for every integer `d > 0` the
following holds.  There is a spin-c structure `S` with `c₁(det S) / 2 = d t` in `H₁(M)`, and for
every such `S` and every Riemannian metric `g` on `M` the Seiberg-Witten count `sw_η (S; g)`,
for a suitable perturbation `η` in the chamber of small perturbations, the chamber containing
`η = 0`, is `ε (a_{d+1} + 2 a_{d+2} + 3 a_{d+3} + ⋯)`.

In detail: let `g` be a smooth Riemannian metric on `M`.  For every global frame `e` which is
positively oriented at every point and orthonormal for `g`, every smooth nowhere vanishing
vector field `u` of the class `S`, every Sobolev index `k ≥ 2` and every perturbation `η` of
class `L²_k` which lies in the chamber of small perturbations and is suitable, the count of
monopoles is this number; and there are such `e`, `u`, `k` and `η` for `g`.

Convention: `c₁(det S)/2` is the class of `IsHalfChernClass`; as `t` is either generator, the claim is the same for this class and for its negative. The count for the metric `g` is taken in a positively oriented global frame which is orthonormal for `g`.

Catalogue: qt-thm-meng-taubes-formula-for-homology-s1-times-s2
First proved or stated (we believe): Meng, Taubes (1996), SW = Milnor torsion; Taubes (2001), The Seiberg–Witten invariants and 4-manifolds with essential tori [gluing formula]. -/
theorem isMonopoleCount_eq_sum_alexander_coeff_of_mem_smallPerturbations
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ht : ∀ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), ∃ j : ℤ, h = j • t)
    (ht' : ∀ j : ℤ, j • t = 0 → j = 0) :
    (∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial M Δ) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial M Δ → ∃ ε : ℤˣ, ∀ d : ℕ, 0 < d →
      (∃ S : SmoothEulerStructure (𝓡∂ 3) M,
        IsHalfChernClass o S (QuotientAddGroup.mk (d • t))) ∧
      ∀ S : SmoothEulerStructure (𝓡∂ 3) M, IsHalfChernClass o S (QuotientAddGroup.mk (d • t)) →
        ∀ g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : M => TangentSpace (𝓡∂ 3) x),
        (∀ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
          (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
          (u : (x : M) → TangentSpace (𝓡∂ 3) x)
          (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) (k : ℕ)
          (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x, ((he.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
          (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) →
          ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) →
          SmoothEulerStructure.mk u hu = S → 2 ≤ k →
          η ∈ smallPerturbations he u k → IsSuitable he u k η →
          IsMonopoleCount he u η (ε * ∑ᶠ j : ℕ, (j : ℤ) * Δ.coeff ((d : ℤ) + j))) ∧
        ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
          (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
          (u : (x : M) → TangentSpace (𝓡∂ 3) x)
          (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) (k : ℕ)
          (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x, ((he.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
          (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
          ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) ∧
          SmoothEulerStructure.mk u hu = S ∧ 2 ≤ k ∧
          η ∈ smallPerturbations he u k ∧ IsSuitable he u k η :=
  sorry

end SeibergWitten
