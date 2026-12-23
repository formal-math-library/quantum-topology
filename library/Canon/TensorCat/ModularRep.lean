import Canon.TensorCat.Modular

/-!
# The modular data of a modular category

A modular category with twist `θ` has an S-matrix and a T-matrix, both indexed by the
isomorphism classes of simple objects.  In the conventions of Rowell and Wang the entry of the
S-matrix at the classes of `a` and `b` is the invariant of the Hopf link coloured by the dual
of `a` and by `b`, and the T-matrix is the diagonal matrix of the twists.  These are the two
matrices that give the projective representation of the modular group,
`TensorCat.modularRep`.

## Main definitions

* `TensorCat.twistMatrix k θ`: the T-matrix whose diagonal entries are the twists.
* `TensorCat.dualSMatrix k θ`: the S-matrix with entries `Tr(c_{b, a^*} ∘ c_{a^*, b})`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix

/-- The T-matrix of a category with twist `θ`: the diagonal matrix indexed by the isomorphism
classes of simple objects whose entry at the class of `a` is the twist `θ_a`, the scalar
`TensorCat.twistScalar` by which `θ` acts on the chosen representative of the class.

Convention: the diagonal entries are the twists `θ_a` themselves, read on the chosen representatives; `TensorCat.tMatrix` of EGNO has their inverses. The source's hypotheses, a modular category with twist `θ`, are dropped; an entry is the default `0` when `θ_a` is not a unique scalar multiple of the identity.

See more: rowell-wang-math-tqc p.39 -/
noncomputable def twistMatrix (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) :
    Matrix (SimpleClass C) (SimpleClass C) k :=
  Matrix.diagonal fun a => twistScalar k θ a.out

/-- The S-matrix in the form of Rowell and Wang: the square matrix indexed by the isomorphism
classes of simple objects whose entry at the classes of `a` and `b` is
`S_{a, b} = Tr(c_{b, a^*} ∘ c_{a^*, b})`, the trace with respect to `θ` of the double braiding
of the dual of `a` with `b`, read as an element of `k`.  The entry is computed on the chosen
representatives of the two classes, with the right dual of the representative of `a`.

Convention: no normalising factor; the dual is on the first index: the entry is `s_{a^*, b}` for `(s_{a, b})` of `TensorCat.sMatrix`. The hypotheses of the source, a ribbon fusion category, are dropped; an entry is the default `0` when the trace is no unique scalar multiple of the identity of the unit object.

See more: rowell-wang-math-tqc p.12 -/
noncomputable def dualSMatrix (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) : Matrix (SimpleClass C) (SimpleClass C) k :=
  fun a b => endScalar k (sPairing θ (a.out)ᘁ b.out)

end TensorCat
