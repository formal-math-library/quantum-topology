/-
The Segal maps of a simplicial space.
-/
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal

/-!
# Segal maps

A simplicial space `X` is a Segal space when a simplex with `a + b + 1` vertices is given, up to
homotopy, by its first `a + 1` and its last `b + 1` vertices, which have one vertex in common.

## Main definition

* `Published3.SegalSpace.segalMap X a b`: the map `X_{a+b} ⟶ X_a ×_{X_0} X_b` that restricts to
  these two faces.
-/

universe u

open CategoryTheory Limits Opposite Simplicial

namespace Published3.SegalSpace

/-- The **Segal map** `X_{a+b} ⟶ X_a ×_{X_0} X_b` of a simplicial space `X`. Its two components
restrict along the inclusions of `[a]` and `[b]` in `[a+b]` as the first and as the last part; the
fibre product is taken over the last vertex of the first part and the first vertex of the last part.

See more: grady-pavlov-extended-field-theories-local p.9 -/
noncomputable def segalMap (X : SimplicialObject SSet.{u}) (a b : ℕ) :
    X _⦋a + b⦌ ⟶ pullback (X.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op) :=
  SimplicialPresheaf.deltaSegalMap X a b

end Published3.SegalSpace
