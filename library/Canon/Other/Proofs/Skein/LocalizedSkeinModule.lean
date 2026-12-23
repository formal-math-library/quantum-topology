import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Manifold.SphereOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Skein.SkeinModule
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The localised skein module of a knot exterior

The skein module `S` of the complement of a knot, with scalars `ℂ[t^±1]`, is a module over
`ℂ[t^±1][x]`, where `x` adds a meridian on the boundary torus. Sending `x` to `-(M + M⁻¹)` and
extending scalars to the localisation of `ℂ[t^±1, M^±1]` at the prime ideal of `1 + t` gives the
localised skein module.

## Main definitions

* `Canon.LocalizedMeridianRing`
* `Canon.Knot.IsMeridianExtension`
* `Canon.Knot.LocalizedSkeinModule`
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open LaurentPolynomial

-- Needed to find the ring structure of a localisation below a tensor product.
set_option maxSynthPendingDepth 3

namespace Canon

/-- The complement of a knot in the three-sphere, as an open subset. -/
def Knot.sphereComplement (K : Knot) : TopologicalSpace.Opens SphereThree :=
  ⟨(K.1.sphereImage)ᶜ, K.1.isClosed_sphereImage.isOpen_compl⟩

/-- The orientation of the complement of a knot, that of the three-sphere. -/
def Knot.complementOrientation (K : Knot) : ManifoldOrientation (𝓡 3) K.sphereComplement :=
  (ManifoldOrientation.sphere 3).restrict K.sphereComplement

/-- A smooth open embedding of `S¹ × ℂ` in the sphere, with injective differential, that carries
`S¹ × {0}` onto the knot. Its restriction to `S¹ × D²` is a closed tube about the knot. -/
def Knot.IsSmoothTube (K : Knot) (f : Circle × ℂ → SphereThree) : Prop :=
  Topology.IsOpenEmbedding f ∧ ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f ∧
    (∀ p, Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p)) ∧
    Set.range (fun z => f (z, 0)) = K.1.sphereImage

/-- The framed link `U` is the framed link `L` with a meridian of the knot added: for some tube
about the knot that `L` misses, the added circle is `{1} × {|w| = 1/2}`, framed radially.


-/
def Knot.IsMeridianExtension (K : Knot) (L U : FramedLink (𝓡 3) K.sphereComplement) : Prop :=
  ∃ f : Circle × ℂ → SphereThree, K.IsSmoothTube f ∧
    Disjoint (Subtype.val '' L.image) (Set.range f) ∧
    ∃ μ : FramedLink (𝓡 3) K.sphereComplement, L.IsDisjointUnion μ U ∧
      tangentMap (𝓡 3) (𝓡 3) Subtype.val '' μ.support =
        (fun w : ℂ => tangentMap 𝓘(ℝ, ℂ) (𝓡 3) (fun v => f (1, v)) ⟨w, w⟩) ''
          Metric.sphere 0 (1 / 2)

/-- Setting `t = -1` in a Laurent polynomial in `t` and `M`; the outer variable is `M`. -/
def specializeAtNegOne : (ℂ[T;T⁻¹])[T;T⁻¹] →+* ℂ[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ))

/-- The prime ideal `(1 + t)` of `ℂ[t^±1, M^±1]`, as the kernel of `t ↦ -1`. -/
def onePlusTIdeal : Ideal (ℂ[T;T⁻¹])[T;T⁻¹] :=
  RingHom.ker specializeAtNegOne

instance : onePlusTIdeal.IsPrime := RingHom.ker_isPrime _

/-- The ring `D̄`: the localisation of `ℂ[t^±1, M^±1]` at the prime ideal `(1 + t)`.


-/
def LocalizedMeridianRing : Type :=
  Localization.AtPrime onePlusTIdeal
deriving CommRing

namespace LocalizedMeridianRing

instance instAlgebra {R : Type*} [CommSemiring R] [Algebra R (ℂ[T;T⁻¹])[T;T⁻¹]] :
    Algebra R LocalizedMeridianRing :=
  inferInstanceAs (Algebra R (Localization.AtPrime onePlusTIdeal))

instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R (ℂ[T;T⁻¹])[T;T⁻¹]]
    [Algebra S (ℂ[T;T⁻¹])[T;T⁻¹]] [SMul R S] [IsScalarTower R S (ℂ[T;T⁻¹])[T;T⁻¹]] :
    IsScalarTower R S LocalizedMeridianRing :=
  inferInstanceAs (IsScalarTower R S (Localization.AtPrime onePlusTIdeal))

instance : IsLocalization.AtPrime LocalizedMeridianRing onePlusTIdeal :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime onePlusTIdeal) onePlusTIdeal)

instance : IsDomain LocalizedMeridianRing :=
  inferInstanceAs (IsDomain (Localization.AtPrime onePlusTIdeal))

instance : IsLocalRing LocalizedMeridianRing :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime onePlusTIdeal))

end LocalizedMeridianRing

/-- The value `-(M + M⁻¹)` of the meridian in `D̄`. -/
def meridianValue : LocalizedMeridianRing :=
  algebraMap (ℂ[T;T⁻¹])[T;T⁻¹] LocalizedMeridianRing (-(T 1 + T (-1)))

namespace Knot

/-- The relations that make adding a meridian the multiplication by `-(M + M⁻¹)`. -/
def meridianRelations (K : Knot) :
    Submodule LocalizedMeridianRing (LocalizedMeridianRing ⊗[ℂ[T;T⁻¹]]
      SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit) :=
  Submodule.span _ {y | ∃ L U, K.IsMeridianExtension L U ∧
    y = (1 : LocalizedMeridianRing) ⊗ₜ[ℂ[T;T⁻¹]] SkeinModule.mk K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit U -
      meridianValue • ((1 : LocalizedMeridianRing) ⊗ₜ[ℂ[T;T⁻¹]] SkeinModule.mk K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit L)}

/-- The localised skein module of a knot exterior: its skein module over `ℂ[t^±1]`, `t` the
bracket variable, tensored over `ℂ[t^±1][x]` with `D̄`, where `x` adds a meridian and goes to
`-(M + M⁻¹)`.


-/
def LocalizedSkeinModule (K : Knot) : ModuleCat LocalizedMeridianRing :=
  ModuleCat.of LocalizedMeridianRing ((LocalizedMeridianRing ⊗[ℂ[T;T⁻¹]]
      SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit) ⧸
    K.meridianRelations)

/-- The class of a framed link in the localised skein module.

-/
def localizedClass (K : Knot) (L : FramedLink (𝓡 3) K.sphereComplement) :
    K.LocalizedSkeinModule :=
  Submodule.Quotient.mk
    ((1 : LocalizedMeridianRing) ⊗ₜ[ℂ[T;T⁻¹]] SkeinModule.mk K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit L)

end Knot

end Canon

end
