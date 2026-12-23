/-
The generalized Broda invariant of an oriented 4-manifold.
-/
import Canon.Kirby.Dotted
import Canon.QuantumInvariant.ClosureSurgery
import Canon.ReshetikhinTuraev.Invariant
import Canon.TensorCat.Conformed
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The generalized Broda invariant

A framed link in the 3-sphere some of whose components carry a dot presents a 4-dimensional
handlebody, and also the closed oriented 4-manifold that is this handlebody closed up by
3-handles and a 4-handle; and every framed link is the closure of a braid word with its
blackboard framing.  Let `C` be a semisimple ribbon category with twist `θ`, let `N` be the sum
of the squares of the dimensions of its simple objects, one from each isomorphism class, let
`b` be the invariant of the Hopf link labelled by the Kirby colour `ω_C = ∑ (dim s) s`, and let
`x` be a square root of `b`.  Crane, Kauffman and Yetter attach to a presentation by a link `L`
with `|L|` components the scalar

`ω_C(L) * x ^ (ν(L) - |L|) * N ^ (-ν(L))`,

where `ω_C(L)` is the invariant of `L` with every component, dotted or not, labelled by `ω_C`
and `ν(L)` is the nullity of the linking matrix of `L`.  The source states that this scalar
depends only on the manifold; for a category with trivial centre this is part of its
Proposition 6.2.  The invariant is given here as a relation between an oriented manifold and a
scalar: the scalar is the value of some presentation of the manifold.

## Main definitions

* `Broda.IsInvariant.nullity w`: the nullity of the linking matrix of the closure of the braid
  word `w`.
* `Broda.IsInvariant.value k θ V x w`: the value of the presentation given by the braid word
  `w`.
* `Broda.IsInvariant k θ x W o z`: the scalar `z` is the generalized Broda invariant of the
  oriented 4-manifold `(W, o)`, for the category with twist `θ` and the square root `x` of `b`.
-/

universe w v u

namespace Broda

open CategoryTheory MonoidalCategory Limits ReshetikhinTuraev
open scoped Manifold

/-- The nullity of the linking matrix of the closure of a braid word with its blackboard
framing: the number of components minus the rank of the matrix over the rational numbers. -/
noncomputable def IsInvariant.nullity {n : ℕ} (w : List (Fin (n - 1) × Bool)) : ℕ :=
  Fintype.card (Component w) - ((linkingMatrix w).map (Int.cast : ℤ → ℚ)).rank

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- The value of the presentation given by a braid word `w`, computed with a finite family `V`
of objects that has a direct sum and a scalar `x`: for the framed link `L` that is the closure
of `w` with its blackboard framing, with `|L|` components and linking matrix of nullity `ν`,
the scalar `(∑_λ (∏_c dim V_(λ c)) * F(L, λ)) * x ^ (ν - |L|) * N ^ (-ν)`.  Here the sum is over
the colourings `λ` of the components of `L` by members of the family, `F(L, λ)` is the
invariant of the coloured framed link, and `N` is the dimension `TensorCat.premodularDim` of
the category. -/
noncomputable def IsInvariant.value {J : Type*} [Fintype J] (θ : 𝟭 C ≅ 𝟭 C) (V : J → C)
    [HasBiproduct V] (x : k) {n : ℕ} (w : List (Fin (n - 1) × Bool)) : k :=
  ReshetikhinTuraev.braidClosureValue.kirbySum k θ V w *
    x ^ ((IsInvariant.nullity w : ℤ) - (Fintype.card (Component w) : ℤ)) *
    TensorCat.premodularDim k θ ^ (-(IsInvariant.nullity w : ℤ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The scalar `z` is the generalized Broda invariant `B_C(W)` of the oriented 4-manifold
`(W, o)`, for the semisimple ribbon category `C` with twist `θ` and the square root `x` of the
value `b` of the Hopf link.

This means: `C` with `θ` is 4-conformed, that is, `b` and the sum `N` of the squares of the
dimensions of the simple objects, one from each isomorphism class, are not zero; `x ^ 2 = b`; the
only endomorphisms of a simple object of `C` are the scalars, as in the source's definition of a
semisimple category; some framed link `L` in the 3-sphere with a set `d` of dotted components presents `(W, o)`
(`Kirby.IsDottedPresentation`) and is the closure of a braid word `w` with its blackboard
framing; and `z` is the value `ω_C(L) * x ^ (ν(L) - |L|) * N ^ (-ν(L))` of the word, computed
with the family `V` of the chosen representatives of the isomorphism classes of simple objects,
which are finitely many and have a direct sum.  Here `ω_C(L) = ∑_λ (∏_c dim V_(λ c)) * F(L, λ)`,
the sum being over the colourings `λ` of all the components of `L`, dotted or not, by simple
objects and `F(L, λ)` the invariant of the coloured framed link; `|L|` is the number of
components of `L`; and `ν(L)` is the nullity of its linking matrix, in which a dotted
component has framing `0`.  The manifold `W` is smooth.  It is the handlebody that `L` draws, the
union of its handles of index at most two, or it is closed and is this handlebody closed up by
3-handles and a 4-handle, as in Section 5 of the source.  The handles are attached smoothly:
the maps of the hollow 0-handle and of the 2-handles are smooth with bijective differential at
all points that go to the interior of `W`, in particular on the attaching regions, so in the
closed case everywhere; in the case of the handlebody they are also smooth up to the boundary of
`W`, with bijective differential, off the corners (`Kirby.IsLocalDiffeomorphWithinAt`), and only
at these corners, the boundary tori of the tube of `L`, merely continuous: `W` is the handlebody
with its corners rounded.
In the closed case the closing piece is diffeomorphic, after rounding corners, to a connected sum
along the boundary of copies of `S¹ × D³`: it contains a copy of the hollow ball that is smooth up
to the boundary, and a flow of `W` crosses the two boundaries inwards (`Kirby.IsSmoothCopy`).

See more: crane-kauffman-yetter-state-sum p.33
See more: crane-kauffman-yetter-state-sum p.32
Convention: a relation: `z` is some presentation's value, none unless `C` is 4-conformed with scalar `End` of simples; `W` is the source's smooth handlebody, corners rounded (a diffeomorphism up to `∂W` off them), or it closed by 3- and 4-handles (p.35), smooth at gluings; `b^((ν-|L|)/2)` is `x^(ν-|L|)`, `x^2=b`; dots count in `|L|`,`ν`.
-/
def IsInvariant (θ : 𝟭 C ≅ 𝟭 C) (x : k) (W : Type*) [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I 1 W] (o : Manifold.Orientation I W) (z : k) : Prop :=
  TensorCat.IsFourConformed k θ ∧ x ^ 2 = TensorCat.hopfValue k θ ∧
    (∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) ∧
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (m : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (e : Fin m → Component w) (d : Set (Fin m)),
      Braid.IsFramedClosure w L e ∧ Kirby.IsDottedPresentation L d W o ∧
        ∃ (_ : Fintype (TensorCat.SimpleClass C))
          (_ : HasBiproduct fun a : TensorCat.SimpleClass C => a.out),
          z = IsInvariant.value k θ (fun a : TensorCat.SimpleClass C => a.out) x w

end Broda
