/-
The chart of the twice punctured disc and the quantum tori of its quivers.
-/
import Canon.QuantumGroup.ClusterRealisation
import Canon.QuantumGroup.ClusterRealisation.HalfTwist.TwiceVertex
import Canon.Skein.QuantumTorus.FractionField

/-!
# The `Z_n`-quiver and its quantum torus

Two punctured discs, the left one and the right one, glued along a boundary arc form a disc with
two punctures `l`, `r` and two marked points `x₁` (top), `x₂` (bottom).  Amalgamation of two
`D_n`-quivers along the columns on this arc gives the `Z_n`-quiver, of the triangulation by
`l x₂ x₁`, `l x₁ x₂`, `r x₂ x₁`, `r x₁ x₂`.

## Main definitions

* `QuantumGroup.ClusterRealisation.amalgMap`, `twiceMatrix`: the amalgamation and the quiver.
* `QuantumGroup.ClusterRealisation.doubleMatrix`: the disjoint union of the two `D_n`-quivers,
  whose quantum torus `DoubleTorus` is `D_n ⊗ D_n`.
* `QuantumGroup.ClusterRealisation.TwiceTorus`, `TwiceField`, `DoubleTorus`: the quantum tori.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein

variable {n : ℕ}

/-- The identification map of the amalgamation of two `D_n`-quivers into the `Z_n`-quiver: the
vertex of the left column of the right quiver at the height of `(0, y, z)` is the vertex of the
right column of the left quiver at the same height, `(0, z, y)`, and the others stay.  The two
triangles at the glued arc see it with opposite orientations. -/
def amalgMap (n : ℕ) : DiscVertex n ⊕ DiscVertex n → TwiceVertex n
  | .inl a => ⟨.inl a, id⟩
  | .inr a =>
    if h : a.side = false ∧ a.point.x = 0 then
      ⟨.inl ⟨true, .of 0 a.point.z a.point.y
          ⟨by have := a.point.sum_eq; omega, by have := a.point.x_lt; omega, a.point.z_lt,
            a.point.y_lt⟩,
          show 0 < a.point.z by have := a.point.sum_eq; have := a.point.y_lt; omega⟩, id⟩
    else ⟨.inr a, h⟩

/-- The frozen vertices of the `Z_n`-quiver: those on the two boundary arcs of the twice punctured
disc.

See more: schrader-shapiro-cluster-realization-u p.4; schrader-shapiro-cluster-realization-u p.18 -/
def IsFrozen (a : TwiceVertex n) : Prop :=
  (∃ b, a.val = Sum.inl b ∧ b.side = false ∧ IsBoundary b) ∨
    ∃ b, a.val = Sum.inr b ∧ b.side = true ∧ IsBoundary b

/-- The doubled exchange matrix of the disjoint union of two `D_n`-quivers.

See more: schrader-shapiro-cluster-realization-u p.7
Convention: only the union `Q₁ ⊔ Q₂` with which the amalgamation of p.7 starts, both quivers being `D_n`: no vertices are identified and no weights added yet, which is done by `twiceMatrix`; entries are doubled and indexed as those of `discMatrix`. -/
def doubleMatrix (n : ℕ) : Matrix (DiscVertex n ⊕ DiscVertex n) (DiscVertex n ⊕ DiscVertex n) ℤ :=
  Matrix.fromBlocks (discMatrix n) 0 0 (discMatrix n)

/-- The doubled exchange matrix of the `Z_n`-quiver, the amalgamation of two `D_n`-quivers by one
column of frozen vertices.

See more: schrader-shapiro-cluster-realization-u p.18
Convention: entry `(a, b)` is `2 ε b a` for the adjacency matrix `ε` of p.5, where `X a X b = q ^ (2 ε b a) X b X a`: the transpose, doubled to stay integral, so that it is the form of the quantum torus; the glued arc is seen from both sides: `(0, y, z)` on the right is `(0, z, y)` on the left. -/
def twiceMatrix (n : ℕ) : Matrix (TwiceVertex n) (TwiceVertex n) ℤ :=
  amalgamate (amalgMap n) (doubleMatrix n)

/-- The exchange matrix `ε` of the `Z_n`-quiver, its weighted adjacency matrix: `ε a b` is the
weight of the arrows from `a` to `b` less that of those from `b` to `a`, and in the quantum torus
`X a X b = q ^ (2 ε b a) X b X a`.  It is half of the transpose of `twiceMatrix`.

See more: schrader-shapiro-cluster-realization-u p.18; schrader-shapiro-cluster-realization-u p.5 -/
def twiceExchange (n : ℕ) (a b : TwiceVertex n) : ℚ := (twiceMatrix n b a : ℚ) / 2

/-- The quantum torus `D_n ⊗ D_n` of two punctured discs: that of the disjoint union of the two
quivers, the monomial of exponent `Sum.elim a b` standing for the tensor product of those of `a`
and `b`.

See more: schrader-shapiro-cluster-realization-u p.21; schrader-shapiro-cluster-realization-u p.7
Convention: the tensor product over `k` of two quantum tori is taken in this form, over a commutative ring `k` with a unit `v` that is a square root of the source's `q`: `X u X w = q ^ (2 ε w u) X w X u` with `q = v ^ 2`. -/
abbrev DoubleTorus (k : Type*) [CommRing k] (v : kˣ) (n : ℕ) : Type _ :=
  QuantumTorus k v (quiverForm (doubleMatrix n))

/-- The quantum torus `Z_n` of the twice punctured disc.

See more: schrader-shapiro-cluster-realization-u p.18
Convention: over a commutative ring `k` with a unit `v` that is a square root of the source's `q`, as for `DiscTorus`: `X a X b = q ^ (2 ε b a) X b X a` for `ε = twiceExchange n` and `q = v ^ 2`. -/
abbrev TwiceTorus (k : Type*) [CommRing k] (v : kˣ) (n : ℕ) : Type _ :=
  QuantumTorus k v (quiverForm (twiceMatrix n))

/-- The skew field of fractions of the quantum torus `Z_n`, in which the cluster coordinates of
the seeds that are reached from the `Z_n`-quiver by mutations live.

See more: schrader-shapiro-cluster-realization-u p.5
Convention: `v` is a square root of the source's `q`, as for `TwiceTorus`: `q = v ^ 2`. -/
abbrev TwiceField (k : Type*) [Field k] (v : kˣ) (n : ℕ) : Type _ :=
  QuantumTorus.FractionField k v (quiverForm (twiceMatrix n))

/-- The monomial `X^c` of the quantum torus `Z_n` in Weyl order, as `DiscTorus.monomial`.

See more: schrader-shapiro-cluster-realization-u p.5 -/
noncomputable def TwiceTorus.monomial {k : Type*} [CommRing k] (v : kˣ) {n : ℕ}
    (c : TwiceVertex n → ℤ) : TwiceTorus k v n :=
  QuantumTorus.e v _ c

/-- The embedding of the quantum torus `Z_n` in its skew field of fractions.

See more: schrader-shapiro-cluster-realization-u p.5 -/
noncomputable def TwiceTorus.toField {k : Type*} [Field k] (v : kˣ) (n : ℕ) :
    TwiceTorus k v n →ₐ[k] TwiceField k v n :=
  QuantumTorus.toFractionField v _

/-- The cluster coordinate `X a` of the seed of the `Z_n`-quiver, in the skew field.

See more: schrader-shapiro-cluster-realization-u p.4
Convention: `v` is a square root of the source's `q`, so that these coordinates satisfy `X a X b = q ^ (2 ε b a) X b X a` for `ε = twiceExchange n` and `q = v ^ 2`, as in `TwiceTorus`. -/
noncomputable def twiceCoordinate {k : Type*} [Field k] (v : kˣ) {n : ℕ} (a : TwiceVertex n) :
    TwiceField k v n :=
  TwiceTorus.toField v n (TwiceTorus.monomial v (Pi.single a 1))

end QuantumGroup.ClusterRealisation
