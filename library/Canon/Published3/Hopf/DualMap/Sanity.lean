/-
Tests for the transpose of a homomorphism of bialgebras.
-/
import Canon.Published3.Hopf.DualMap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for `Published3.dualMap`

* The transpose is a contravariant functor.
* For the homomorphism of group algebras of a homomorphism of finite groups it is the pullback of
  functions.
* The transpose of a surjective homomorphism is injective, and over a field that of an injective one
  is surjective.
-/

namespace Published3.DualMapSanity

variable {R H K L : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring K] [Bialgebra R K]
  [Semiring L] [Bialgebra R L] [Module.Free R H] [Module.Finite R H] [Module.Free R K]
  [Module.Finite R K] [Module.Free R L] [Module.Finite R L]

/-- The transpose of the identity is the identity. -/
theorem dualMap_id : dualMap (BialgHom.id R H) = BialgHom.id R (Hopf.Dual R H) :=
  rfl

/-- The transpose of a composite is the composite of the transposes in the other order. -/
theorem dualMap_comp (g : K →ₐc[R] L) (f : H →ₐc[R] K) :
    dualMap (g.comp f) = (dualMap f).comp (dualMap g) :=
  rfl

/-- Pullback of functions: on the group algebra of a finite group the elements of the dual are the
functions on the group. -/
theorem pullback {G G' : Type*} [Group G] [Finite G] [Group G'] [Finite G'] (u : G →* G')
    (φ : Hopf.Dual ℚ (MonoidAlgebra ℚ G')) (g : G) :
    dualMap (MonoidAlgebra.mapDomainBialgHom ℚ u) φ (MonoidAlgebra.of ℚ G g) =
      φ (MonoidAlgebra.of ℚ G' (u g)) := by
  change φ (MonoidAlgebra.mapDomainBialgHom ℚ u (MonoidAlgebra.of ℚ G g)) = _
  simp

/-- The transpose of a surjection is injective. -/
theorem injective_dualMap {f : H →ₐc[R] K} (hf : Function.Surjective f) :
    Function.Injective (dualMap f) := by
  intro φ ψ h
  ext y
  obtain ⟨x, rfl⟩ := hf y
  exact congrArg (fun χ : Hopf.Dual R H => χ x) h

/-- Over a field the transpose of an injection is surjective. -/
theorem surjective_dualMap {k A B : Type*} [Field k] [Ring A] [Bialgebra k A] [Ring B] [Bialgebra k B]
    [Module.Finite k A] [Module.Finite k B] {f : A →ₐc[k] B} (hf : Function.Injective f) :
    Function.Surjective (dualMap f) := by
  intro φ
  obtain ⟨ψ, hψ⟩ := LinearMap.dualMap_surjective_of_injective (f := (f : A →ₗ[k] B)) hf
    (Hopf.Dual.linearEquiv k A φ)
  exact ⟨(Hopf.Dual.linearEquiv k B).symm ψ, Hopf.Dual.ext fun x => congrArg (· x) hψ⟩

end Published3.DualMapSanity
