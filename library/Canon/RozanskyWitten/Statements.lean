import Canon.LMO.NormalizedInvariant
import Canon.Manifold.ComplexOrientation
import Canon.Manifold.Integral
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.KKTInvariant
import Canon.Jacobi.BaseChange
import Canon.Jacobi.DiagramIsomorphism
import Canon.Manifold.TwoFormPower
import Canon.RozanskyWitten.WeightSystem

/-!
# The Rozansky–Witten weight system of a compact holomorphic symplectic manifold

Existence and well-definedness of the weight system built from the Atiyah class, the invariants
of rational homology spheres it gives through the LMO invariant, and the conjecture that they
agree with the configuration space invariant.
-/

open scoped Manifold ContDiff DirectSum

namespace RozanskyWitten

open Manifold

/-- **The weight system built from the Atiyah class.** Let `X` be a compact complex manifold of
dimension `2n` with a nondegenerate holomorphic 2-form `σ`.  The class `Θ` has representatives,
and

* (a) permuting the three tensor slots of a representative gives a representative;
* (b) for every diagram with `2k` vertices orderings exist, the form of the diagram is a closed
  form of type `(0, 2k)`, and its class is the same for all representatives, all orderings and
  all diagrams isomorphic to the given one with their cyclic orders;
* (c) these classes are the values of a linear map on the diagrams modulo AS and IHX, and the
  empty diagram has the class of the constant `1`.

Catalogue: qt-thm-w-rozanskywitten-weight-system-built-from-the-atiy
First proved or stated (we believe): Rozansky–Witten (1997), Hyper-Kähler geometry and invariants of three-manifolds; Kontsevich (1997), Rozansky–Witten invariants via formal geometry; Kapranov (1997), Rozansky–Witten invariants via Atiyah classes.
See more: kapranov-rozansky-witten-invariants p.28
Convention: coefficients complex; the degree of a diagram is half its number of vertices; the class of a form is asserted to exist, which includes that the form is smooth, of type `(0, 2k)` and closed. -/
theorem exists_weightSystem (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℂ (Fin (2 * n))) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) ω X]
    (σ : (x : X) →
      TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) x [⋀^Fin 2]→L[ℂ] ℂ)
    (hσ : IsNondegenerateHolomorphicTwoForm σ) :
    (∃ Φ, IsThetaRepresentative σ Φ) ∧
    (∀ Φ, IsThetaRepresentative σ Φ → ∀ p : Equiv.Perm (Fin 3),
      IsThetaRepresentative σ fun x =>
        ((ContinuousMultilinearMap.domDomCongrₗᵢ ℂ (EuclideanSpace ℂ (Fin (2 * n))) ℂ
            p).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
              ℝ).compContinuousAlternatingMap (Φ x)) ∧
    (∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * k)) Empty),
      Nonempty (Choices D) ∧
      ∀ Φ, IsThetaRepresentative σ Φ → ∀ c : Choices D,
        ∃ a, DolbeaultCohomology.IsClassOf (weightForm σ Φ D c) a) ∧
    (∀ (k : ℕ) (D D' : Jacobi.Diagram (Fin (2 * k)) Empty), D.IsIsomorphicTo D' →
      ∀ Φ Φ', IsThetaRepresentative σ Φ → IsThetaRepresentative σ Φ' →
      ∀ (c : Choices D) (c' : Choices D') a a',
        DolbeaultCohomology.IsClassOf (weightForm σ Φ D c) a →
        DolbeaultCohomology.IsClassOf (weightForm σ Φ' D' c') a' → a = a') ∧
    ∃ W : Jacobi.Space ℂ Empty →ₗ[ℂ] ⨁ k : ℕ,
        DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k),
      IsWeightSystem σ W ∧
      ∃ a : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * 0),
        DolbeaultCohomology.IsClassOf
          (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
            (EuclideanSpace ℂ (Fin (2 * n))) (Fin 0) 1) a ∧
        W 1 = DirectSum.lof ℂ ℕ (fun k =>
            DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) 0 a :=
  sorry

/-- **Rozansky–Witten invariants of rational homology spheres.** Let `X` be a compact complex
manifold of dimension `2n` with a holomorphic symplectic form `σ`.  The groups `H^{0,j}(X)` form a
graded-commutative ring with unit the class of `1` under the wedge product and vanish for `j > 2n`.  The weight system `W`
exists; it is multiplicative under disjoint union, sends the empty diagram to `1` and degree `k`
to `H^{0,2k}`.  For either normalisation of the LMO invariant of rational homology spheres, every
sphere has a value, its parts of degree above `n` go to zero, and the sum of the remaining parts
is the same for manifolds related by an orientation-preserving homeomorphism.

Catalogue: qt-thm-w-rozanskywitten-invariants-of-rational-homology-s
First proved or stated (we believe): Rozansky–Witten (1997), Hyper-Kähler geometry and invariants of three-manifolds [weight system]; Kontsevich (1997), Rozansky–Witten invariants via formal geometry [classes for rational homology spheres]; Le–Murakami–Ohtsuki (1998), On a universal perturbative invariant of 3-manifolds [invariance of LMO].
See more: kapranov-rozansky-witten-invariants p.28
Convention: coefficients complex; products of classes are said through representing forms; the two normalisations are `LMO.IsValue` and `LMO.IsNormalizedValue`. -/
theorem invariant_of_rationalHomologySphere (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℂ (Fin (2 * n))) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) ω X]
    (σ : (x : X) →
      TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) x [⋀^Fin 2]→L[ℂ] ℂ)
    (hσ : IsHolomorphicSymplecticForm σ) :
    (∀ p q r : ℕ, p + q = r → ∃ cup :
        DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X p →ₗ[ℂ]
        DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X q →ₗ[ℂ]
          DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X r,
      ∀ a b, DolbeaultCohomology.IsWedgeProduct a b (cup a b)) ∧
    (∀ (p q r : ℕ) (a : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X p)
      (b : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X q)
      (c : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X r),
      DolbeaultCohomology.IsWedgeProduct a b c →
        DolbeaultCohomology.IsWedgeProduct b a ((-1 : ℂ) ^ (p * q) • c)) ∧
    (∀ (p q r s t u : ℕ) (a : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X p)
      (b : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X q)
      (c : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X r)
      (ab : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X s)
      (bc : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X t)
      (d : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X u),
      DolbeaultCohomology.IsWedgeProduct a b ab → DolbeaultCohomology.IsWedgeProduct b c bc →
        DolbeaultCohomology.IsWedgeProduct ab c d → DolbeaultCohomology.IsWedgeProduct a bc d) ∧
    (∃ e : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X 0,
      DolbeaultCohomology.IsClassOf (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (EuclideanSpace ℂ (Fin (2 * n))) (Fin 0) 1) e ∧
        ∀ (q : ℕ) (a : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X q),
          DolbeaultCohomology.IsWedgeProduct e a a) ∧
    (∀ j, 2 * n < j → Subsingleton (DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X j)) ∧
    (∃ W, IsWeightSystem σ W) ∧
    ∀ W, IsWeightSystem σ W →
      (∀ k, ∀ x ∈ Jacobi.Space.degreePart ℂ k, ∃ a,
        W x = DirectSum.lof ℂ ℕ (fun k =>
            DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) k a) ∧
      (∃ a : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * 0),
        DolbeaultCohomology.IsClassOf
          (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
            (EuclideanSpace ℂ (Fin (2 * n))) (Fin 0) 1) a ∧
        W 1 = DirectSum.lof ℂ ℕ (fun k =>
            DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) 0 a) ∧
      (∀ (k l : ℕ) (x y : Jacobi.Space ℂ Empty) a b,
        W x = DirectSum.lof ℂ ℕ
            (fun k => DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) k a →
        W y = DirectSum.lof ℂ ℕ
            (fun k => DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) l b →
        ∃ c : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * (k + l)),
          DolbeaultCohomology.IsWedgeProduct a b c ∧
          W (x * y) = DirectSum.lof ℂ ℕ
            (fun k => DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) (k + l) c) ∧
      ∀ Val : BordismB.ClosedOrientedManifold 3 → Jacobi.Space.Completed ℂ → Prop,
        (Val = LMO.IsValue ∨ Val = LMO.IsNormalizedValue) →
        (∀ M : BordismB.ClosedOrientedManifold 3,
          Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
            (∃ z, Val M z) ∧ ∀ z, Val M z → ∀ k, n < k →
              W (PowerSeries.coeff k (z : PowerSeries (Jacobi.Space ℂ Empty))) = 0) ∧
        ∀ M M' : BordismB.ClosedOrientedManifold 3,
          Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
          Manifold3.IsRationalHomologySphere (𝓡 3) M'.carrier →
          (∃ h : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation h) →
          ∀ z z', Val M z → Val M' z' →
            ∑ k ∈ Finset.range (n + 1),
                W (PowerSeries.coeff k (z : PowerSeries (Jacobi.Space ℂ Empty))) =
              ∑ k ∈ Finset.range (n + 1),
                W (PowerSeries.coeff k (z' : PowerSeries (Jacobi.Space ℂ Empty))) :=
  sorry

/-- **Conjecture of Rozansky and Witten, through configuration spaces.** The framing anomaly is
the unique series `δ` without a term of degree zero for which the corrected series of
configuration space integrals of every rational homology sphere is independent of all choices.
With this reading, which differs from the print, the Kontsevich–Kuperberg–Thurston series has, under the number
`b_X (Γ) = ∫_X W (Γ) ∧ σⁿ` of every compact holomorphic symplectic manifold `X` of dimension `2n`,
the same part of degree `n` as the normalised LMO invariant, without any further factor; the
orientation, the weight system and the LMO value that enter are asserted to exist.

Catalogue: qt-thm-w-rozanskywitten-invariants-agree-with-the-sigma-m
First proved or stated (we believe): Rozansky–Witten (1997), Hyper-Kähler geometry and invariants of three-manifolds; Habegger–Thompson (1999), The universal perturbative quantum 3-manifold invariant, Rozansky–Witten invariants, and the generalized Casson invariant; Kuperberg–Thurston (1999), Perturbative 3-manifold invariants by cut-and-paste topology.
See more: standard textbooks
Convention: a conjecture; the LMO invariant is the multiplicative normalisation `LMO.IsNormalizedValue`; the real series of configuration space integrals is read in complex coefficients; `X` has its complex orientation. -/
theorem invariant_eq_configurationSpaceInvariant :
    (∃! δ : Jacobi.Space.Completed ℝ,
      GradedCompletion.component (Jacobi.Space.degreePart ℝ) 0 δ = 0 ∧
      ∀ M : BordismB.ClosedOrientedManifold 3,
        Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
          ∃! z, Manifold3.IsKKTValue δ M z) ∧
    ∀ δ : Jacobi.Space.Completed ℝ,
      GradedCompletion.component (Jacobi.Space.degreePart ℝ) 0 δ = 0 →
      (∀ M : BordismB.ClosedOrientedManifold 3,
        Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
          ∃! z, Manifold3.IsKKTValue δ M z) →
      ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
        [ChartedSpace (EuclideanSpace ℂ (Fin (2 * n))) X]
        [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) ω X]
        (σ : (x : X) →
          TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) x [⋀^Fin 2]→L[ℂ] ℂ),
        IsHolomorphicSymplecticForm σ →
        (∃ o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℂ (Fin (2 * n))) X,
          IsComplexOrientation (2 * n) o) ∧
        (∃ W, IsWeightSystem σ W) ∧
        ∀ o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℂ (Fin (2 * n))) X,
        IsComplexOrientation (2 * n) o →
        ∀ W, IsWeightSystem σ W →
        ∀ M : BordismB.ClosedOrientedManifold 3,
          Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
          (∃ z, LMO.IsNormalizedValue M z) ∧
          ∀ z z', LMO.IsNormalizedValue M z → Manifold3.IsKKTValue δ M z' →
          ∀ η η',
            DolbeaultCohomology.IsClassOf η (DirectSum.component ℂ ℕ
              (fun k => DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) n
              (W (PowerSeries.coeff n (z : PowerSeries (Jacobi.Space ℂ Empty))))) →
            DolbeaultCohomology.IsClassOf η' (DirectSum.component ℂ ℕ
              (fun k => DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) n
              (W (PowerSeries.coeff n
                (Jacobi.Space.Completed.baseChange Complex.ofRealHom z' :
                  PowerSeries (Jacobi.Space ℂ Empty))))) →
            Manifold.integral 𝓘(ℝ, EuclideanSpace ℂ (Fin (2 * n))) o
                (wedgeForms η (twoFormPower σ n)) =
              Manifold.integral 𝓘(ℝ, EuclideanSpace ℂ (Fin (2 * n))) o
                (wedgeForms η' (twoFormPower σ n)) :=
  sorry

end RozanskyWitten
