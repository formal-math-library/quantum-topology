/-
The categorifications of a based ring, as data, and their equivalence.
-/
import Canon.RingTheory.BundledBasedRing
import Canon.TensorCat.Basic
import Canon.TensorCat.Functor
import Canon.TensorCat.Grothendieck

/-!
# Categorifications of a based ring and their equivalence

A categorification over a field `k` of a based ring `R` is a multifusion category over `k`
together with an isomorphism of based rings from `R` to its Grothendieck ring. Here the pair
is a structure, so that the categorifications of `R` form a type, and two of them are
compared by tensor equivalences that respect the isomorphisms.

* `TensorCat.Categorification k R`: the categorifications over `k` of the based ring `R`, a
  term of `BundledBasedRing`.
* `TensorCat.Categorification.IsEquivalent 𝒞 𝒟`: some tensor equivalence `F` from `𝒞` to `𝒟`
  satisfies `Gr(F) ∘ i = i'`.

The proposition `TensorCat.IsCategorification` of `Canon.TensorCat.Categorification` is the
same notion as a property of a given category, a given isomorphism and a set of elements of a
ring.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w x v u

/-- A **categorification over `k`** of a based ring `R`: a multifusion category over `k`,
here a type `carrier` with the structure of a `k`-linear monoidal category that is
multifusion, together with an isomorphism of based rings `iso` from `R` to the Grothendieck
ring of the category, whose basis is the set of classes of simple objects.

Convention: an isomorphism of based rings, `IsBasedRingIso`, is a ring isomorphism that matches the bases; the involutions, which a ring and its basis determine, then correspond. The field `k` is arbitrary, where the source's is algebraically closed.

See more: egno-tensor-categories p.95 -/
structure Categorification (k : Type w) [Field k] (R : BundledBasedRing.{x}) where
  /-- The underlying category. -/
  carrier : Type u
  /-- Its morphisms and composition. -/
  [category : Category.{v} carrier]
  /-- Its morphism groups. -/
  [preadditive : Preadditive carrier]
  /-- Its `k`-linear structure. -/
  [linear : Linear k carrier]
  /-- Its tensor product. -/
  [monoidalCategory : MonoidalCategory carrier]
  /-- The category is a multifusion category over `k`. -/
  isMultifusion : IsMultifusion k carrier
  /-- The ring isomorphism from `R` to the Grothendieck ring. -/
  iso : R.carrier ≃+* GrothendieckRing carrier
  /-- It is an isomorphism of based rings, from `R` with its basis to the Grothendieck ring with
  the classes of simple objects. -/
  map_basis : IsBasedRingIso (Set.range R.basis) (GrothendieckRing.simpleClasses carrier) iso

namespace Categorification

variable {k : Type w} [Field k] {R : BundledBasedRing.{x}}

instance (𝒞 : Categorification.{w, x, v, u} k R) : Category.{v} 𝒞.carrier :=
  𝒞.category

instance (𝒞 : Categorification.{w, x, v, u} k R) : Preadditive 𝒞.carrier :=
  𝒞.preadditive

instance (𝒞 : Categorification.{w, x, v, u} k R) : Linear k 𝒞.carrier :=
  𝒞.linear

instance (𝒞 : Categorification.{w, x, v, u} k R) : MonoidalCategory 𝒞.carrier :=
  𝒞.monoidalCategory

/-- Two categorifications `(C, i)` and `(C', i')` of the same based ring are **equivalent**
when there is a tensor equivalence `F : C ⥤ C'`, that is a monoidal functor that is a tensor
functor over `k` and an equivalence of categories, such that the induced homomorphism of
Grothendieck rings satisfies `Gr(F) ∘ i = i'`.

Convention: an equivalence of multitensor categories that respects the isomorphisms, as the source counts categorifications: its Proposition 4.10.3 parametrises those of the group ring of `G` by `H³(G, kˣ)`, and its Remark 4.10.4 the tensor equivalence classes of their categories by `H³(G, kˣ) / Out(G)`.

See more: egno-tensor-categories p.95 -/
def IsEquivalent (𝒞 𝒟 : Categorification.{w, x, v, u} k R) : Prop :=
  ∃ (F : 𝒞.carrier ⥤ 𝒟.carrier) (_ : F.Monoidal) (_ : F.IsEquivalence),
    IsTensorFunctor k F ∧
      (GrothendieckRing.map F).comp (𝒞.iso : R.carrier →+* GrothendieckRing 𝒞.carrier) =
        (𝒟.iso : R.carrier →+* GrothendieckRing 𝒟.carrier)

end Categorification

end TensorCat
