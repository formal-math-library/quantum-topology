/-
Broda's normalised value of a framed link.
-/
import Canon.Published3.Knot.LinkingNullity
import Canon.ReshetikhinTuraev.ColourSum
import Canon.TensorCat.Conformed

/-!
# Broda's normalised value of a framed link

A semisimple ribbon category gives an invariant of framed links whose components carry the Kirby
colour, the formal sum of the simple objects weighted by their dimensions.  Broda's normalisation
of this invariant is not changed by the moves between the framed links that present one
4-manifold.  This file names the normalised value of a link; the invariant of 4-manifolds that it
gives is `Broda.IsInvariant`.

## Main definitions

* `Published3.Broda.IsLinkValue k θ x L z`: the scalar `z` is Broda's normalised value of the
  framed link `L`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped Manifold

namespace Published3.Broda

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- The scalar `z` is Broda's normalised value `ω_C(L) * x ^ (ν(L) - |L|) * N ^ (-ν(L))` of the
framed link `L` in the 3-sphere, for the semisimple ribbon category `C` with the twist `θ` and the
square root `x` of the value `b` of the Hopf link with the Kirby colour on both components.  Here
`ω_C(L)` is the invariant of `L` with the Kirby colour `∑ (dim s) s` on every component, `|L|` is
the number of components, `ν(L)` the nullity of the linking matrix and `N` the sum of the squares
of the dimensions of the simple objects.

The category with its twist has to be 4-conformed: `b` and `N` are not zero.

See more: crane-kauffman-yetter-state-sum p.33
See more: crane-kauffman-yetter-state-sum p.32
Convention: a relation, false for every `z` unless `C` is 4-conformed and `x ^ 2 = b`; the simple objects are one from each isomorphism class, and `ω_C(L)` is their sum `ReshetikhinTuraev.IsColourSum`; `b ^ ((ν - |L|) / 2)` is read as `x ^ (ν - |L|)`. -/
def IsLinkValue (θ : 𝟭 C ≅ 𝟭 C) (x : k) {m : ℕ}
    (L : _root_.Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (z : k) : Prop :=
  TensorCat.IsFourConformed k θ ∧ x ^ 2 = TensorCat.hopfValue k θ ∧
    ∃ (_ : Fintype (TensorCat.SimpleClass C))
      (_ : HasBiproduct fun a : TensorCat.SimpleClass C => a.out) (s : k),
      ReshetikhinTuraev.IsColourSum k θ (fun a : TensorCat.SimpleClass C => a.out) L s ∧
        z = s * x ^ ((Knot.linkingNullity L : ℤ) - (m : ℤ)) *
          TensorCat.premodularDim k θ ^ (-(Knot.linkingNullity L : ℤ))

end Published3.Broda
