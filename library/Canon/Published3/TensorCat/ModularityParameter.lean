/-
The modularity parameter of a relative modular category.
-/
import Canon.Published3.TensorCat.OpenHopfLink
import Canon.RelativeModular.SurgeryInvariant

/-!
# The modularity parameter

Let `C` be a ribbon category graded by an abelian group `G` that is modular relative to a set `X` of
singular degrees, in the sense of Costantino, Geer and Patureau-Mirand.  In every degree `h` outside
`X` there is a Kirby colour `Ω_h = ∑ d(W) W`, the sum of finitely many simple objects `W` weighted
by their modified dimensions.  A circle with this colour cuts two parallel strands, coloured by a
simple object `U` and by its dual, up to a scalar `ζ / d(U)`.  The number `ζ` depends neither on `U`
nor on the degrees: it is the modularity parameter.

## Main definition

* `Published3.IsModularityParameter θ 𝒞 X σ A t S ζ`: `ζ` is the modularity parameter.
-/

open CategoryTheory MonoidalCategory RelativeModular

namespace Published3

variable {k : Type*} [Field k] {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {G Z : Type*} [AddCommGroup G] [AddCommGroup Z]

/-- The scalar `ζ` is the **modularity parameter** of the relative modular category `C`, with twist
`θ`, classes `𝒞 g` of objects of degree `g`, set `X` of singular degrees and periodicity objects
`σ z`, with the modified trace `t` on the ideal `A`, of modified dimension `d(V) = t_V(id_V)`, and
with the finite sets `S g` of representatives of the simple objects of degree `g`, up to tensoring
with the objects `σ z`.

It is not zero, and for all degrees `g` and `h` outside `X` and all `U` in `S g`:

* the circle coloured by the Kirby colour `∑_{W ∈ S h} d(W) W` around a strand coloured `U` and a
  strand coloured `U^*` is `ζ / d(U)` times the evaluation `U ⊗ U^* ⟶ 𝟙` followed by the
  coevaluation `𝟙 ⟶ U ⊗ U^*`;
* the same circle around a strand coloured `U` and a strand coloured `V^*`, for another object `V`
  in `S g`, is zero.

See more: costantino-geer-patureau-surgery-non-semisimple p.24
See more: standard textbooks
Convention: the groups `G` and `Z` are written additively, and the dual of an object is its right dual. -/
def IsModularityParameter (θ : 𝟭 C ≅ 𝟭 C) (𝒞 : G → ObjectProperty C) (X : Set G) (σ : Z → C)
    (A : ObjectProperty C) (t : ∀ P : A.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (S : G → Finset C) (ζ : k) : Prop :=
  IsRelativeModular θ 𝒞 X σ A t S ∧ ζ ≠ 0 ∧ ∀ g ∉ X, ∀ h ∉ X, ∀ U ∈ S g,
    ∑ W ∈ S h, modifiedDim A t W • openHopfLink θ W (U ⊗ Uᘁ) =
      (ζ / modifiedDim A t U) • (ModifiedTrace.twistedEvaluation θ U ≫ η_ U Uᘁ) ∧
    ∀ V ∈ S g, U ≠ V → ∑ W ∈ S h, modifiedDim A t W • openHopfLink θ W (U ⊗ Vᘁ) = 0

end Published3
