import Canon.Skein.Cluster.Ensemble.Duality
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.RingTheory.KTheory.Bloch
import Canon.RingTheory.KTheory.Steinberg
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.RingTheory.Kaehler.Basic


noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Manifold ContDiff

namespace ClusterAlgebra

abbrev DoubleTorusRing (I : Type) : Type := AddMonoidAlgebra ℚ ((I → ℤ) × (I → ℤ))

namespace DoubleTorusRing

variable {I : Type} [DecidableEq I]





def dlog (m : (I → ℤ) × (I → ℤ)) : Ω[DoubleTorusRing I⁄ℚ] :=
  AddMonoidAlgebra.single (-m) (1 : ℚ) •
    KaehlerDifferential.D ℚ (DoubleTorusRing I) (AddMonoidAlgebra.single m 1)

end DoubleTorusRing

abbrev DoubleFunctionField (I : Type) : Type := FractionRing (MvPolynomial (I ⊕ I) ℤ)

def coordUnit {σ : Type} (a : σ) : (FractionRing (MvPolynomial σ ℤ))ˣ :=
  Units.mk0 (algebraMap _ _ (MvPolynomial.X a)) fun h => MvPolynomial.X_ne_zero a
    (IsFractionRing.injective (MvPolynomial σ ℤ) _ (h.trans (map_zero _).symm))

namespace Feed

variable {I : Type} [Fintype I] [DecidableEq I]

def doubleForm (i : Feed I) (u v : (I → ℤ) × (I → ℤ)) : ℚ :=
  (∑ a, ∑ b, (i.ε a b : ℚ) / i.d b * u.2 a * v.2 b) +
    ∑ a, ((u.2 a : ℚ) * v.1 a - u.1 a * v.2 a) / i.d a




def doubleSymplecticForm (i : Feed I) : ⋀[DoubleTorusRing I]^2 Ω[DoubleTorusRing I⁄ℚ] :=
  -(∑ a, ∑ b, max (i.d a * i.ε a b) 0 • exteriorPower.ιMulti _ 2
      ![DoubleTorusRing.dlog (Pi.single a 1, 0), DoubleTorusRing.dlog (Pi.single b 1, 0)]) -
    ∑ a, i.d a • exteriorPower.ιMulti _ 2
      ![DoubleTorusRing.dlog (Pi.single a 1, 0), DoubleTorusRing.dlog (0, Pi.single a 1)]

/-- The mutation `μ_k : D_i → D_{μ_k i}` of the feed tori of the symplectic double, on points
`p = (B, X)` with coordinates in a field: `B'_a = B_a` for `a ≠ k`,
`B'_k = (B_k⁻ + X_k B_k⁺) / (B_k (1 + X_k))`, and the `X`-coordinates change by the cluster
`X`-mutation. The printed bijection `µ_k : I → I′` is taken as the identity of `I`.

Convention: the map is total; where `B_k (1 + X_k) = 0`, off the domain of the birational map, the new `B_k` is the default `0`.

See more: fock-goncharov-quantum-dilogarithm p.15
See more: fock-goncharov-quantum-dilogarithm p.14 -/
def mutateD {K : Type*} [Field K] (i : Feed I) (k : I) (p : (I → K) × (I → K)) :
    (I → K) × (I → K) :=
  (Function.update p.1 k ((i.monomialMinus k p.1 + p.2 k * i.monomialPlus k p.1) /
    (p.1 k * (1 + p.2 k))), i.mutateXCluster k p.2)

def dCoordinateSystems (i : Feed I) :
    Set (Feed I × ((I → DoubleFunctionField I) × (I → DoubleFunctionField I))) :=
  {p | Relation.ReflTransGen (fun p q => (∃ k, q = (p.1.mutate k, p.1.mutateD k p.2)) ∨
      ∃ σ : Equiv.Perm I, q = (p.1.relabel σ, (p.2.1 ∘ σ.symm, p.2.2 ∘ σ.symm)))
    (i, (fun a => algebraMap (MvPolynomial (I ⊕ I) ℤ) _ (MvPolynomial.X (Sum.inl a)),
      fun a => algebraMap (MvPolynomial (I ⊕ I) ℤ) _ (MvPolynomial.X (Sum.inr a)))) p}

def doubleRing (i : Feed I) : Subalgebra ℤ (DoubleFunctionField I) :=
  ⨅ p ∈ i.dCoordinateSystems, Algebra.adjoin ℤ (Set.range p.2.1 ∪ Set.range (fun a => (p.2.1 a)⁻¹) ∪
    Set.range p.2.2 ∪ Set.range fun a => (p.2.2 a)⁻¹)

end Feed

end ClusterAlgebra

structure SymplecticGroupoid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') (X : Type*)
    [TopologicalSpace X] [ChartedSpace H' X] where
  form : SymplecticForm I M
  source : M → X
  target : M → X
  unit : X → M
  inv : M → M
  comp : M → M → M
  source_comp : ∀ g h, target g = source h → source (comp g h) = source g
  target_comp : ∀ g h, target g = source h → target (comp g h) = target h
  comp_assoc : ∀ g h k, target g = source h → target h = source k →
    comp (comp g h) k = comp g (comp h k)
  source_unit : ∀ x, source (unit x) = x
  target_unit : ∀ x, target (unit x) = x
  unit_comp : ∀ g, comp (unit (source g)) g = g
  comp_unit : ∀ g, comp g (unit (target g)) = g
  source_inv : ∀ g, source (inv g) = target g
  target_inv : ∀ g, target (inv g) = source g
  comp_inv : ∀ g, comp g (inv g) = unit (source g)
  inv_comp : ∀ g, comp (inv g) g = unit (target g)
  contMDiff_source : ContMDiff I J ∞ source
  contMDiff_target : ContMDiff I J ∞ target
  isSubmersion_source : Manifold.IsSubmersion I J ∞ source
  isSubmersion_target : Manifold.IsSubmersion I J ∞ target
  contMDiff_unit : ContMDiff J I ∞ unit
  contMDiff_inv : ContMDiff I I ∞ inv
  contMDiffOn_comp :
    ContMDiffOn (I.prod I) I ∞ (Function.uncurry comp) {p | target p.1 = source p.2}
  form_inv : ∀ g (v w : TangentSpace I g),
    form.toFun (inv g) ![mfderiv I I inv g v, mfderiv I I inv g w] = -form.toFun g ![v, w]
  form_comp : ∀ g h (v v' : TangentSpace I g) (w w' : TangentSpace I h), target g = source h →
    mfderiv I J target g v = mfderiv I J source h w →
    mfderiv I J target g v' = mfderiv I J source h w' →
    form.toFun (comp g h)
      ![mfderivWithin (I.prod I) I (Function.uncurry comp) {p | target p.1 = source p.2} (g, h)
          (v, w),
        mfderivWithin (I.prod I) I (Function.uncurry comp) {p | target p.1 = source p.2} (g, h)
          (v', w')] = form.toFun g ![v, v'] + form.toFun h ![w, w']
