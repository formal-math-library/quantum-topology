/-
Charged D-triangulations of a closed 3-manifold with a link and a character.
-/
import Canon.Knot.Peripheral
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Charged D-triangulations

The decorated triangulations of Baseilhac and Benedetti for a triple `(W, L, ρ)`: a space `W`, a
link `L` in it and a representation `ρ` of its fundamental group in `PSL(2, ℂ)`.  The
triangulations are those of `TuraevViro.GluedTetrahedra`, with no ideal vertex.

## Main definitions

* `QuantumHyperbolic.IsTameLink L`: `L` is a finite disjoint union of tame knots.
* `QuantumHyperbolic.IsBranching T rank`: the orders `rank t` of the vertices of the tetrahedra
  agree on glued faces.
* `QuantumHyperbolic.IsCocycle T z`: `z` is a simplicial 1-cocycle.
* `QuantumHyperbolic.Represents T h z ρ`: the holonomy of `z` is conjugate to `ρ`.
* `QuantumHyperbolic.IsIntegralCharge T H c`: `c` is an integral charge for the edges `H`.
* `QuantumHyperbolic.DecoratedTriangulation W L ρ`: a D-triangulation of `(W, L, ρ)`.
* `QuantumHyperbolic.DTriangulation W L ρ`: a charged D-triangulation of `(W, L, ρ)`.
-/

noncomputable section

open scoped unitInterval
open TuraevViro

namespace QuantumHyperbolic

/-- A tame link: a subset that is the union of finitely many pairwise disjoint knots, each with
a tubular neighbourhood.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.3
Convention: links are subsets of the space, unoriented; the empty set is the link without components; tameness is taken in its tube form. -/
def IsTameLink {M : Type*} [TopologicalSpace M] (L : Set M) : Prop :=
  ∃ (n : ℕ) (K : Fin n → Set M), Pairwise (fun i j => Disjoint (K i) (K j)) ∧ (⋃ i, K i) = L ∧
    ∀ i, ∃ ν, Knot.IsTube (K i) ν

/-- The group `PSL(2, ℂ)`. -/
abbrev PSL2 : Type := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ

/-- The vector of `ℂ²` to which the chosen lift of an element of `PSL(2, ℂ)` moves a vector; it
is defined up to sign. -/
def moveVec (g : PSL2) (q : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ((Quotient.out g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).mulVec q

/-- The determinant of two vectors of `ℂ²`. -/
def det2 (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 1 - u 1 * v 0

variable {W : Type*} [TopologicalSpace W] (T : GluedTetrahedra W)

/-- A branching of a triangulation, given by the place `rank t a` of each vertex `a` in the
order of the vertices of each tetrahedron `t`: across every face the order of its three vertices
is kept.  This orients every edge of the triangulation, from the smaller end to the larger, so
that no face is an oriented cycle.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.11 -/
def IsBranching (rank : T.Tet → Equiv.Perm (Fin 4)) : Prop :=
  ∀ (f : T.Face) (b c : Fin 4), b ≠ (T.side (f, false)).2 → c ≠ (T.side (f, false)).2 →
    (rank (T.side (f, true)).1 (T.perm f b) < rank (T.side (f, true)).1 (T.perm f c) ↔
      rank (T.side (f, false)).1 b < rank (T.side (f, false)).1 c)

/-- A simplicial 1-cocycle with values in `PSL(2, ℂ)`: a value `z t a b` on the edge from `a` to
`b` of each tetrahedron `t`, multiplicative on every face and equal on glued edges.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.13
Convention: values are on both directions of each edge, inverse to each other; the source uses the one given by the branching. -/
def IsCocycle (z : T.Tet → Fin 4 → Fin 4 → PSL2) : Prop :=
  (∀ t a b c, z t a b * z t b c = z t a c) ∧
    ∀ (f : T.Face) (a b : Fin 4), a ≠ (T.side (f, false)).2 → b ≠ (T.side (f, false)).2 →
      z (T.side (f, true)).1 (T.perm f a) (T.perm f b) = z (T.side (f, false)).1 a b

/-- The point of `W` with barycentric coordinates `x` in the tetrahedron `t`, for a
triangulation without ideal vertices. -/
def point (h : ∀ t a, ¬ T.ideal t a) (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) : W :=
  T.homeo (Quot.mk _ ⟨t, ⟨x.1, x.2, fun a ha => absurd ha (h t a)⟩⟩)

theorem continuous_point (h : ∀ t a, ¬ T.ideal t a) (t : T.Tet) : Continuous (point T h t) :=
  T.homeo.continuous.comp
    (continuous_quot_mk.comp (continuous_sigmaMk.comp (Continuous.subtype_mk continuous_subtype_val _)))

/-- The vertex `a` of the tetrahedron `t` as a point of `W`. -/
def corner (h : ∀ t a, ¬ T.ideal t a) (t : T.Tet) (a : Fin 4) : W :=
  point T h t ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩

/-- The edge from `a` to `b` of the tetrahedron `t` as a path in `W`. -/
def edgePath (h : ∀ t a, ¬ T.ideal t a) (t : T.Tet) (a b : Fin 4) :
    Path (corner T h t a) (corner T h t b) where
  toFun s := point T h t ⟨fun i => (1 - (s : ℝ)) * (Pi.single a 1 : Fin 4 → ℝ) i +
      (s : ℝ) * (Pi.single b 1 : Fin 4 → ℝ) i,
    convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ a) (single_mem_stdSimplex ℝ b)
      (sub_nonneg.2 s.2.2) s.2.1 (by ring)⟩
  continuous_toFun := (continuous_point T h t).comp
    (Continuous.subtype_mk (continuous_pi fun i => by fun_prop) _)
  source' := congrArg (point T h t) (Subtype.ext (funext fun i => by simp))
  target' := congrArg (point T h t) (Subtype.ext (funext fun i => by simp))

/-- The holonomy of the cocycle `z` is in the class of `ρ`: there is a frame `F` on homotopy
classes of paths from the base point which an edge moves by the value of `z` and a loop by the
inverse of the value of `ρ`.
Multiplying the values of `z` along a closed path of edges then gives a conjugate of the inverse
of the value of `ρ` in Mathlib's order of loops.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.13
Convention: Mathlib multiplies loops in the order opposite to concatenation, so the product of the values along a loop is conjugate to the inverse of the value of `ρ` on its class, which is how a representation of the usual group reads there. -/
def Represents (h : ∀ t a, ¬ T.ideal t a) (z : T.Tet → Fin 4 → Fin 4 → PSL2) {x₀ : W}
    (ρ : FundamentalGroup W x₀ →* PSL2) : Prop :=
  ∃ F : ∀ p : W, Path.Homotopic.Quotient x₀ p → PSL2,
    (∀ (t : T.Tet) (a b : Fin 4) (ξ : Path.Homotopic.Quotient x₀ (corner T h t a)),
      F _ (ξ.trans ⟦edgePath T h t a b⟧) = F _ ξ * z t a b) ∧
    ∀ (p : W) (ℓ : Path.Homotopic.Quotient x₀ x₀) (ξ : Path.Homotopic.Quotient x₀ p),
      F p (ℓ.trans ξ) = (ρ (FundamentalGroup.fromPath ℓ))⁻¹ * F p ξ

/-- A loop in the triangulation in normal position without back-tracking: a cyclic sequence of
tetrahedra, each entered by the face `enter i` and left by another face `leave i`, which is
glued to the face by which the next is entered. -/
def IsNormalLoop {m : ℕ} [NeZero m] (tet : Fin m → T.Tet) (enter leave : Fin m → Fin 4) : Prop :=
  ∀ i, enter i ≠ leave i ∧ ∃ (f : T.Face) (b : Bool),
    T.side (f, b) = (tet i, leave i) ∧ T.side (f, !b) = (tet (i + 1), enter (i + 1))

open Classical in
/-- An integral charge on a triangulation with a distinguished set `H` of edges: an integer on
each edge of each tetrahedron, equal on opposite edges, the three at every vertex of a
tetrahedron summing to `1`; around an edge of the triangulation the total is `0` on `H` and `2`
off `H`; and along every normal loop without back-tracking the total on the selected edges, those
shared by the entering and leaving faces, is even.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.26
Convention: a simple closed curve in general position enters only through the sequence of faces it crosses, and every such cyclic sequence comes from a curve. -/
def IsIntegralCharge (H : Set T.Edge) (c : T.Tet → TetEdge → ℤ) : Prop :=
  (∀ (t : T.Tet) (s s' : TetEdge), Disjoint s.1 s'.1 → c t s = c t s') ∧
    (∀ (t : T.Tet) (a : Fin 4),
      ∑ s ∈ Finset.univ.filter (fun s : TetEdge => a ∈ s.1), c t s = 1) ∧
    (∀ e : T.Edge,
      ∑ x ∈ Finset.univ.filter (fun x : T.Tet × TetEdge => T.edge x.1 x.2 = e), c x.1 x.2 =
        if e ∈ H then 0 else 2) ∧
    ∀ (m : ℕ) [NeZero m] (tet : Fin m → T.Tet) (enter leave : Fin m → Fin 4) (s : Fin m → TetEdge),
      IsNormalLoop T tet enter leave → (∀ i, enter i ∉ (s i).1 ∧ leave i ∉ (s i).1) →
        Even (∑ i, c (tet i) (s i))

/-- A D-triangulation `(T, H, b, z)` of the triple `(W, L, ρ)`: a singular triangulation `T` of
`W` all of whose edges have distinct ends, a set `H` of edges which makes up `L` and contains
every vertex, a branching `b` and a cocycle `z` in the class of `ρ` that is idealizable: in every
tetrahedron with vertices `v₀, …, v₃` in the order of `b` the images of `0` by the values on the
edges from `v₀` to `v₀, …, v₃` lie in `ℂ` and are four distinct points.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.24
See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.13
Convention: `W` is any space, `L` any set; the statements assume a closed oriented manifold and a tame link, and then two edges of `H` meet at each vertex; `L` is the union of the edges of `H`, up to isotopy in the statements; the base point of the idealization is `0`, as on p.13: others conjugate the cocycle. -/
structure DecoratedTriangulation (W : Type*) [TopologicalSpace W] (L : Set W) {x₀ : W}
    (ρ : FundamentalGroup W x₀ →* PSL2) where
  /-- The triangulation. -/
  tri : GluedTetrahedra W
  /-- No vertex is ideal. -/
  not_ideal : ∀ t a, ¬ tri.ideal t a
  /-- The two ends of every edge are distinct vertices. -/
  corner_ne : ∀ t a b, a ≠ b → corner tri not_ideal t a ≠ corner tri not_ideal t b
  /-- The edges that form the link. -/
  H : Set tri.Edge
  /-- The edges of `H` cover exactly the link. -/
  link_eq : L = {p | ∃ (t : tri.Tet) (a b : Fin 4) (hab : ({a, b} : Finset (Fin 4)).card = 2),
    tri.edge t ⟨{a, b}, hab⟩ ∈ H ∧ p ∈ Set.range (edgePath tri not_ideal t a b)}
  /-- Every vertex lies on the link. -/
  corner_mem : ∀ t a, corner tri not_ideal t a ∈ L
  /-- The place of each vertex of each tetrahedron in the branching. -/
  rank : tri.Tet → Equiv.Perm (Fin 4)
  /-- The orders form a branching. -/
  isBranching : IsBranching tri rank
  /-- The cocycle. -/
  z : tri.Tet → Fin 4 → Fin 4 → PSL2
  /-- The values form a cocycle. -/
  isCocycle : IsCocycle tri z
  /-- The cocycle represents `ρ`. -/
  represents : Represents tri not_ideal z ρ
  /-- The values on the edges from the least vertex send `0` to points of `ℂ`. -/
  ne_infty : ∀ (t : tri.Tet) (j : Fin 4),
    moveVec (z t ((rank t).symm 0) ((rank t).symm j)) ![0, 1] 1 ≠ 0
  /-- These four points are distinct: their homogeneous coordinates are independent in pairs. -/
  full : ∀ (t : tri.Tet) (j k : Fin 4), j ≠ k →
    det2 (moveVec (z t ((rank t).symm 0) ((rank t).symm j)) ![0, 1])
      (moveVec (z t ((rank t).symm 0) ((rank t).symm k)) ![0, 1]) ≠ 0

/-- A charged D-triangulation `((T, H, b, z), c)` of the triple `(W, L, ρ)`: a D-triangulation of
it together with an integral charge `c` on the distinguished triangulation `(T, H)`.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.26
Convention: `W` is any space and `L` any set, as for `DecoratedTriangulation`; the statements assume a closed oriented manifold and a tame link. -/
structure DTriangulation (W : Type*) [TopologicalSpace W] (L : Set W) {x₀ : W}
    (ρ : FundamentalGroup W x₀ →* PSL2) extends DecoratedTriangulation W L ρ where
  /-- The charge. -/
  charge : tri.Tet → TetEdge → ℤ
  /-- The charge is an integral charge. -/
  isIntegralCharge : IsIntegralCharge tri H charge

end QuantumHyperbolic
