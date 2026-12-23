/-
Monoidal functors from the decorated cobordisms to multigraded vector spaces.
-/
import Canon.CGP.CobordismFunctor
import Canon.Published5.SignedBraiding

/-!
# Graded field theories

The non-semisimple topological quantum field theories assign to a decorated surface with `n`
connected components a finite dimensional vector space graded by `ℤ ^ n`, and to a decorated
cobordism a linear map that preserves the total degree.  They are monoidal functors, and for even
levels the exchange of two surfaces goes to the exchange of super vector spaces.

## Main definitions

* `Published5.IsGradedFieldTheory obj part map μ ε`: the vector spaces `obj S` with their parts
  `part S k` of the multidegrees `k`, the maps `map M`, the products `μ` and the unit `ε` form a
  graded field theory.
-/

open BordismB CGP CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

namespace Published5

variable {r : ℕ} [NeZero r] {K : Type u} [Field K]

/-- A **graded field theory** on the category `Cob` of decorated surfaces and cobordisms of the
level `r`: a symmetric monoidal functor from `Cob` to the finite dimensional graded vector spaces
and their maps of degree `0`, where the braiding of the graded vector spaces is the usual exchange
for odd `r` and that of super vector spaces for even `r`.  The data are

* a `ℤ`-graded vector space `obj S` for every decorated surface `S`;
* for every family `k` of integers indexed by the connected components of `S`, the part `part S k`
  of the multidegree `k`, a subspace of the part of `obj S` whose degree is the sum of the `k i`;
* a linear map `map M` of degree `0` for every decorated cobordism `M`;
* products `μ S T : obj S ⊗ obj T ≅ obj (S ⊔ T)` and a unit `ε : K ≅ obj ∅`.

They form a graded field theory when

* `map`, `μ` and `ε` form a monoidal functor from `Cob`;
* every `obj S` is finite dimensional and the direct sum of its parts;
* the product of two vectors of the multidegrees `k` and `l` has the multidegree `(k, l)`;
* the cobordism that exchanges two surfaces acts on products as the exchange of the two factors with
  the sign of the level: for `x` of degree `m` and `y` of degree `n`, it sends the product of `x`
  and `y` to `(-1) ^ ((r - 1) * m * n)` times the product of `y` and `x`.

See more: bcgp-non-semisimple-tqft p.3; bcgp-non-semisimple-tqft p.36; bcgp-non-semisimple-tqft p.1
Convention: what the source proves of its functor V and the products P is the definition here, for any functor and products; any field K replaces the complex numbers; the part of the multidegree k is given together with an integer m equal to the sum of the k i; the exchange of S and T is any mapping cylinder of the canonical diffeomorphism from S ⊔ T to T ⊔ S. -/
structure IsGradedFieldTheory (obj : DecoratedSurface r → GradedObject ℤ (ModuleCat.{u} K))
    (part : ∀ (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ) (m : ℤ), ∑ i, k i = m →
      Submodule K (obj S m))
    (map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (μ : ∀ S T : DecoratedSurface r, obj S ⊗ obj T ≅ obj (S.sum T))
    (ε : 𝟙_ (GradedObject ℤ (ModuleCat.{u} K)) ≅ obj (DecoratedSurface.empty r)) : Prop
    extends IsMonoidalCobordismFunctor obj map μ ε where
  /-- Every degree is the direct sum of the parts of the multidegrees with this sum. -/
  isInternal : ∀ (S : DecoratedSurface r) (m : ℤ), DirectSum.IsInternal
    fun k : {k : Fin S.numComponentsB → ℤ // ∑ i, k i = m} => part S k.1 m k.2
  /-- The product of vectors of the multidegrees `k` and `l` has the multidegree `(k, l)`. -/
  μ_mem_part : ∀ (S T : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ)
    (l : Fin T.numComponentsB → ℤ) (m n j : ℤ) (hk : ∑ i, k i = m) (hl : ∑ i, l i = n)
    (h : m + n = j) (hj : ∑ i, Fin.append k l i = j), ∀ x ∈ part S k m hk, ∀ y ∈ part T l n hl,
      ((μ S T).hom j).hom ((GradedObject.Monoidal.ιTensorObj (obj S) (obj T) m n j h).hom
        (x ⊗ₜ[K] y)) ∈ part (S.sum T) (Fin.append k l) j hj
  /-- The exchange of two surfaces acts as the exchange of the factors with the sign of the
  level. -/
  μ_comp_map_exchange : ∀ (S T : DecoratedSurface r) (B : DecoratedCobordism (S.sum T) (T.sum S)),
    B.IsMappingCylinder (ClosedOrientedManifold.sumComm S.surface T.surface) →
      (μ S T).hom ≫ map B = signedBraiding r (obj S) (obj T) ≫ (μ T S).hom
  /-- The vector spaces are finite dimensional. -/
  isFiniteDimensional : ∀ S : DecoratedSurface r,
    GradedObject.isFiniteDimensional ℤ K (obj S)

end Published5
