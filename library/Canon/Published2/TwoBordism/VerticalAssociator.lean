/-
The diffeomorphism between the two ways to glue three stacked bordisms.
-/
import Canon.Bordism.TwoGluing

/-!
# The associator of the vertical gluing of bordisms

Three bordisms `W₁`, `W₂`, `W₃` between bordisms, stacked on each other, can be glued in two ways:
`W₁` and `W₂` first, or `W₂` and `W₃` first.  The associator is the diffeomorphism between the two
results which is the identity on each of the three pieces.

## Main definitions

* `Published2.TwoBordism.IsVerticalAssociator`: a diffeomorphism is the associator of two such
  gluings.
-/

open scoped Manifold ContDiff
open BordismB BordismB.TwoBordism

noncomputable section

namespace Published2.TwoBordism

/-- Let `W₁`, `W₂`, `W₃` be bordisms from `S` to `T`, from `T` to `U` and from `U` to `V`.  The
diffeomorphism `a` from `Z` to `Z'` is the *associator* of their vertical gluings:

* `Z` is glued from the three with the first two first: `X` is a vertical gluing of `W₁` and `W₂`,
  with the inclusions `i₁` and `i₂`, and `Z` one of `X` and `W₃`, with the inclusions `k` and `k₃`;
* `Z'` is glued from them with the last two first: `X'` is a vertical gluing of `W₂` and `W₃`, with
  the inclusions `l₂` and `l₃`, and `Z'` one of `W₁` and `X'`, with the inclusions `r₁` and `r`;
* `a` is the identity on each of the three pieces: it carries the copy in `Z` of a point of `W₁`,
  `W₂` or `W₃` to the copy of this point in `Z'`.

See more: schommer-pries-thesis-2d-extended-tqft p.209
See more: khovanov-functor-valued-tangles p.5
See more: khovanov-functor-valued-tangles p.53
See more: standard textbooks
Convention: the source says that vertical composition is associative on isomorphism classes; this is the diffeomorphism behind it. The composites are recognised by their inclusions, not constructed. -/
def IsVerticalAssociator {m : ℕ} {M N : ClosedOrientedManifold m} {S T U V : BordismB M N}
    {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {W₃ : TwoBordism U V}
    {X : TwoBordism S U} {X' : TwoBordism T V} {Z Z' : TwoBordism S V}
    (i₁ : W₁.carrier → X.carrier) (i₂ : W₂.carrier → X.carrier)
    (k : X.carrier → Z.carrier) (k₃ : W₃.carrier → Z.carrier)
    (l₂ : W₂.carrier → X'.carrier) (l₃ : W₃.carrier → X'.carrier)
    (r₁ : W₁.carrier → Z'.carrier) (r : X'.carrier → Z'.carrier)
    (a : Z.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Z'.carrier) :
    Prop :=
  (IsVerticalGluing W₁ W₂ X i₁ i₂ ∧ IsVerticalGluing X W₃ Z k k₃) ∧
  (IsVerticalGluing W₂ W₃ X' l₂ l₃ ∧ IsVerticalGluing W₁ X' Z' r₁ r) ∧
  (∀ w, a (k (i₁ w)) = r₁ w) ∧ (∀ w, a (k (i₂ w)) = r (l₂ w)) ∧ ∀ w, a (k₃ w) = r (l₃ w)

end Published2.TwoBordism
