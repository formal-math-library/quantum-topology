/-
Hyperbolic frames of a bilinear form on a super vector space, with their torus elements and root
vectors.
-/
import Canon.LinearAlgebra.SuperVectorSpace.Decomposition
import Canon.Published2.Orthosymplectic.Wedge

/-!
# Hyperbolic frames

A hyperbolic frame of a bilinear form consists of two dual families of isotropic vectors `p l` and
`q l`.  For a supersymmetric form the wedges `p l ∧ q l` span a torus of the orthosymplectic Lie
superalgebra, and for `l ≠ m` the wedge `p l ∧ q m` is a root vector: its root is the difference of
the `l`-th and the `m`-th coordinate of the torus.

## Main definitions

* `Published2.Orthosymplectic.HyperbolicFrame S B r`: a hyperbolic frame of rank `r`.
* `Published2.Orthosymplectic.HyperbolicFrame.torusElement H l`: the endomorphism `p l ∧ q l`.
* `Published2.Orthosymplectic.HyperbolicFrame.rootVector H l m`: the endomorphism `p l ∧ q m`.
-/

namespace Published2.Orthosymplectic

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A *hyperbolic frame* (or Witt frame) of rank `r` of a bilinear form `B` on a super vector space:
homogeneous vectors `p 0, …, p (r - 1)` and `q 0, …, q (r - 1)`, where `p l` and `q l` have the same
degree, the form is zero between any two of the `p l` and between any two of the `q l`, and the two
families are dual to each other.

See more: standard textbooks
Convention: duality is read as `B (q l) (p m) = δ l m`, with `q` in the first place; for odd vectors of a supersymmetric form the opposite order gives `-δ l m`. -/
structure HyperbolicFrame (S : SuperVectorSpace k V) (B : LinearMap.BilinForm k V) (r : ℕ) where
  /-- The degree of `p l` and `q l`. -/
  degree : Fin r → ZMod 2
  /-- The vectors of the first family. -/
  p : Fin r → V
  /-- The vectors of the second family. -/
  q : Fin r → V
  /-- The vector `p l` is homogeneous. -/
  p_mem : ∀ l, p l ∈ S.part (degree l)
  /-- The vector `q l` is homogeneous, of the same degree. -/
  q_mem : ∀ l, q l ∈ S.part (degree l)
  /-- The first family spans an isotropic subspace. -/
  form_p_p : ∀ l m, B (p l) (p m) = 0
  /-- The second family spans an isotropic subspace. -/
  form_q_q : ∀ l m, B (q l) (q m) = 0
  /-- The two families are dual. -/
  form_q_p : ∀ l m, B (q l) (p m) = if l = m then 1 else 0

namespace HyperbolicFrame

variable {S : SuperVectorSpace k V} {B : LinearMap.BilinForm k V} {r : ℕ}

/-- The *torus element* `p l ∧ q l` of a hyperbolic frame.  These elements are a basis of a torus.

See more: standard textbooks -/
def torusElement (H : HyperbolicFrame S B r) (l : Fin r) : Module.End k V :=
  wedge B (H.degree l) (H.degree l) (H.p l) (H.q l)

/-- The *root vector* `p l ∧ q m` of a hyperbolic frame, for `l ≠ m`.  Its root is `x l - x m`,
where `x` are the coordinates with respect to the torus elements; so for `m = l + 1` it raises along
a simple root, and for `l = m + 1` it lowers.

See more: standard textbooks -/
def rootVector (H : HyperbolicFrame S B r) (l m : Fin r) : Module.End k V :=
  wedge B (H.degree l) (H.degree m) (H.p l) (H.q m)

end HyperbolicFrame

end Published2.Orthosymplectic
