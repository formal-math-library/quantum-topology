/-
The trisection invariants of dichromatic Hopf triplets: statement.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.EulerStructure.Canonical
import Canon.Hopf.DoubleTriplet
import Canon.Hopf.DrinfeldDoubleInclusion
import Canon.Hopf.FDRep.Restrict
import Canon.Hopf.FDRep.Pivotal
import Canon.Hopf.FDRep.RibbonCategory
import Canon.Hopf.Integral
import Canon.QuantumInvariant.Dichromatic
import Canon.Trisection.Invariant
import Canon.Trisection.Manifold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Trisection invariants and dichromatic invariants

* `Trisection.invariantValue_doubleTriplet_eq_dichromatic`: the trisection invariant of the
  triplet of a morphism out of a Drinfeld double is the dichromatic invariant of the restriction
  functor times a power of a positive number.
-/

open CategoryTheory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Trisection

/-- **Trisection invariants of dichromatic Hopf triplets are dichromatic invariants**
(Chaidez–Cotler–Cui).  Let `H` be a semisimple Hopf algebra over `ℂ`.  It has exactly one
two-sided integral `e` with `ε e = 1`, and the trace `μ_H` of left multiplication is a two-sided
integral on it.  For every semisimple Hopf algebra `K` and every morphism of Hopf algebras
`φ : D(H) → K`:

* the restrictions of `φ` to `H*cop` and to `H` are morphisms of Hopf algebras and `φ` is their
  product, and `μ_K` is a two-sided integral on `K`;
* the representations of `D(H)` form a premodular category, those of `K` a spherical fusion
  category, and restriction along `φ` is a pivotal functor;
* for `ẽ = φ ((1/dim H) μ_H ⊗ e)` the number `r = dim H * μ_K ẽ / dim K` is positive, and every
  closed connected oriented smooth 4-manifold `X` has a balanced diagram, and for each such
  diagram both invariants have values and every value of the trisection invariant of the triplet
  of `φ` is `r ^ ((2 - χ(X))/3)` times every value of the dichromatic invariant of the restriction.

For a universal R-matrix `R` on `H`, there is a morphism `φ (q ⊗ h) = (q ⊗ id) R * h` from the
double to `K = H`; it has `μ_H ẽ = 1`, and the two invariants are equal on balanced diagrams.

Catalogue: qt-thm-w-trisection-invariants-of-dichromatic-hopf-triple

Convention: balanced diagrams, as the source defines them; connected manifolds, as a diagram has a connected surface; positive real roots and powers; the pivotal structure of `S² = id` is that of the pivotal element `1`, the twist of the double that of its Drinfeld element.
First proved or stated (we believe): Chaidez, Cotler, Cui (2019), 4-Manifold Invariants From Hopf Algebras. -/
theorem invariantValue_doubleTriplet_eq_dichromatic {H : Type} [Ring H] [HopfAlgebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] :
    (∃! e : H, Hopf.IsLeftIntegral ℂ e ∧ Hopf.IsRightIntegral ℂ e ∧
      Coalgebra.counit (R := ℂ) e = 1) ∧
    (Hopf.IsLeftIntegralOn ℂ (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) ∧
      Hopf.IsRightIntegralOn ℂ (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H)) ∧
    ∀ e : H, Hopf.IsLeftIntegral ℂ e → Hopf.IsRightIntegral ℂ e →
      Coalgebra.counit (R := ℂ) e = 1 →
    let eD : Hopf.DrinfeldDouble ℂ H :=
      Hopf.DrinfeldDouble.dualInclusion ℂ H (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) *
        Hopf.DrinfeldDouble.inrBialgHom ℂ H e
    ∃ hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
        (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)),
      letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
        (Hopf.FDRep.ribbonCategory hv).1.1
      let θ : 𝟭 (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) ≅
          𝟭 (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := (Hopf.FDRep.ribbonCategory hv).1.2
      ∃ hD : TensorCat.IsPremodular ℂ θ,
      (∀ {K : Type} [Ring K] [HopfAlgebra ℂ K] [FiniteDimensional ℂ K] [IsSemisimpleRing K]
        (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K),
        (let φ₁ : Module.Dual ℂ H →ₗ[ℂ] K :=
            (φ : Hopf.DrinfeldDouble ℂ H →ₗ[ℂ] K) ∘ₗ Hopf.DrinfeldDouble.dualInclusion ℂ H
         (∀ l l' : Module.Dual ℂ H,
            φ₁ (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map l l' ∘ₗ Coalgebra.comul) =
              φ₁ l * φ₁ l') ∧
          φ₁ (Coalgebra.counit (R := ℂ) (A := H)) = 1 ∧
          (∀ (l : Module.Dual ℂ H) (t : Module.Dual ℂ H ⊗[ℂ] Module.Dual ℂ H),
            (∀ a b : H, TensorProduct.dualDistrib ℂ H H t (a ⊗ₜ[ℂ] b) = l (b * a)) →
              Coalgebra.comul (R := ℂ) (φ₁ l) = TensorProduct.map φ₁ φ₁ t) ∧
          (∀ l : Module.Dual ℂ H, Coalgebra.counit (R := ℂ) (φ₁ l) = l 1) ∧
          (∃ φ₂ : H →ₐc[ℂ] K, ∀ h, φ₂ h = φ (Hopf.DrinfeldDouble.inrBialgHom ℂ H h)) ∧
          ∀ (l : Module.Dual ℂ H) (h : H),
            φ (Hopf.DrinfeldDouble.dualInclusion ℂ H l *
                Hopf.DrinfeldDouble.inrBialgHom ℂ H h) =
              φ₁ l * φ (Hopf.DrinfeldDouble.inrBialgHom ℂ H h)) ∧
        (Hopf.IsLeftIntegralOn ℂ (LinearMap.trace ℂ K ∘ₗ LinearMap.mul ℂ K) ∧
          Hopf.IsRightIntegralOn ℂ (LinearMap.trace ℂ K ∘ₗ LinearMap.mul ℂ K)) ∧
        ∃ hK : Hopf.IsPivotalElem ℂ (1 : K),
          letI : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
          TensorCat.IsSphericalFusion ℂ (Hopf.FDRep ℂ K) ∧
          ∃ hM : (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K)).Monoidal,
          Hopf.FDRep.underlyingMap (Functor.LaxMonoidal.ε
              (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K))) = LinearMap.id ∧
          (∀ M N : Hopf.FDRep ℂ K, Hopf.FDRep.underlyingMap (Functor.LaxMonoidal.μ
              (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K)) M N) = LinearMap.id) ∧
          (letI : PivotalCategoryB (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
            TensorCat.twistPivotal θ hD.2.1;
           TensorCat.IsPivotalFunctor
              (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K))) ∧
          ∃ r : ℝ, 0 < r ∧
            (r : ℂ) = (Module.finrank ℂ H : ℂ) *
              LinearMap.trace ℂ K (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ • φ eD)) / (Module.finrank ℂ K : ℂ) ∧
            ∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
              ConnectedSpace X.carrier →
              (∃ T : Diagram, T.k 0 = T.k 1 ∧ T.k 1 = T.k 2 ∧ IsDiagramOf T X) ∧
              (∃ z : ℂ, Dichromatic.IsInvariant ℂ θ
                (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K))
                X.carrier X.orientation z) ∧
              ∀ T : Diagram, T.k 0 = T.k 1 → T.k 1 = T.k 2 → IsDiagramOf T X →
                (∃ z : ℂ, IsInvariantValue (Hopf.doubleTriplet φ).pairAB
                  (Hopf.doubleTriplet φ).pairBC (Hopf.doubleTriplet φ).pairCA T z) ∧
                ∀ z z' : ℂ, IsInvariantValue (Hopf.doubleTriplet φ).pairAB
                    (Hopf.doubleTriplet φ).pairBC (Hopf.doubleTriplet φ).pairCA T z →
                  Dichromatic.IsInvariant ℂ θ
                      (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K))
                      X.carrier X.orientation z' →
                    z = ((r ^ (((2 - AlgebraicTopology.eulerCharacteristic X.carrier : ℤ) : ℝ) / 3)
                      : ℝ) : ℂ) * z') ∧
      ∀ R : H ⊗[ℂ] H, Hopf.IsUniversalRMatrix ℂ R →
        ∃ hH : Hopf.IsPivotalElem ℂ (1 : H),
          letI : PivotalCategoryB (Hopf.FDRep ℂ H) := Hopf.FDRep.pivotalCategory hH
          ∃ (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] H)
            (hM : (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H)).Monoidal),
            Hopf.FDRep.underlyingMap (Functor.LaxMonoidal.ε
              (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H))) = LinearMap.id ∧
            (∀ M N : Hopf.FDRep ℂ H, Hopf.FDRep.underlyingMap (Functor.LaxMonoidal.μ
              (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H)) M N) = LinearMap.id) ∧
            (∀ (l : Module.Dual ℂ H) (h : H),
              φ (Hopf.DrinfeldDouble.dualInclusion ℂ H l *
                  Hopf.DrinfeldDouble.inrBialgHom ℂ H h) =
                TensorProduct.lid ℂ H (l.rTensor H R) * h) ∧
            LinearMap.trace ℂ H (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ • φ eD)) = 1 ∧
            ∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
              ConnectedSpace X.carrier →
              ∀ T : Diagram, T.k 0 = T.k 1 → T.k 1 = T.k 2 → IsDiagramOf T X → ∀ z z' : ℂ,
                IsInvariantValue (Hopf.doubleTriplet φ).pairAB
                  (Hopf.doubleTriplet φ).pairBC (Hopf.doubleTriplet φ).pairCA T z →
                Dichromatic.IsInvariant ℂ θ
                    (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H))
                    X.carrier X.orientation z' →
                  z = z' :=
  sorry

end Trisection
