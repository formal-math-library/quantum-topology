/-
The quantum trace of the ideal triangle for SLn.
-/
import Canon.Lemmas.FurtherNotions.TriangleArc
import Canon.QuantumGroup.QuantumDeterminant
import Canon.QuantumTrace.SLn.TriangleMap.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# The quantum trace of the ideal triangle

Lê and Yu's quantum trace of the ideal triangle is the algebra homomorphism from the reduced stated
skein algebra to the Fock–Goncharov torus that sends the quantum torus frame, one element `γ_v` for
each vertex `v` of the `n`-triangulated triangle, to the monomials of the rows of their matrix `K`.

The triangle is a face `f` of a smooth triangulation none of whose sides are glued, hence a
component of the surface.  Its sides `a` and `a + 2` meet at the corner `a`.

## Main definitions

* `FurtherNotions.TriangleTrace.ReducedSkein`: the reduced stated skein algebra of the triangle.
* `FurtherNotions.TriangleTrace.frame`: the quantum torus frame.
* `FurtherNotions.TriangleTrace.matrixK`: the matrix `K`.
* `Skein.IsSLnTriangleMap w τ f φ`: `φ` is the quantum trace of the triangle `f`.
-/

open scoped Manifold ContDiff
open Surface Skein QuantumGroup FurtherTheory.TriangleFrame

noncomputable section

namespace FurtherNotions.TriangleTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]
  {o : Manifold.Orientation I D} {n : ℕ} {F E' : Type*} {R : Type*} [CommRing R]
  {τ : IdealTriangulation D F E'} (hτ : τ.IsSmooth I o)
  (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F)

/-- The arc around the corner `a` from the side `a`, where its state is `s`, to the side `a + 2`,
where it is `t`: the one class of all simple stated arcs of the triangle `f` between these sides. -/
def forwardArc (q : Rˣ) (a : Fin 3) (s t : Fin n) : StatedSLnSkein n o R q :=
  (show ∃! x, ∀ W : FramedWeb I D n,
      W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t →
        StatedSLnSkein.mk o R q W = x from
    existsUnique_mk_eq hτ hinj f ((by decide : ∀ a : Fin 3, a ≠ a + 2) a) s t q).choose

/-- The arc around the corner `a` in the other direction, from the side `a + 2`, where its state is
`t`, to the side `a`, where it is `s`. -/
def reverseArc (q : Rˣ) (a : Fin 3) (s t : Fin n) : StatedSLnSkein n o R q :=
  (show ∃! x, ∀ W : FramedWeb I D n,
      W.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) t s →
        StatedSLnSkein.mk o R q W = x from
    existsUnique_mk_eq hτ hinj f ((by decide : ∀ a : Fin 3, a + 2 ≠ a) a) t s q).choose

/-- **The reduced stated skein algebra** of the triangle `f`: the quotient of the stated skein
algebra by the two-sided ideal that the bad arcs generate, the arcs around a corner `a`, in either
direction, whose state on the side `a` is less than that on the side `a + 2`. -/
abbrev ReducedSkein (n : ℕ) (q : Rˣ) : Type _ :=
  (TwoSidedIdeal.span {x : StatedSLnSkein n o R q | ∃ (a : Fin 3) (s t : Fin n), s < t ∧
    (x = forwardArc hτ hinj f q a s t ∨ x = reverseArc hτ hinj f q a s t)}).ringCon.Quotient

/-- **The quantum torus frame** of the triangle `f`, at `q^(1/(2n)) = w^n`: the element
`γ_ijk = q^(-jk/(2n)) M₂(j) M₁(i, k)` of the reduced stated skein algebra, for `i`, `j`, `k` counted
at the corners `a`, `a + 2`, `a + 1`.  Here `M₂(j)` is the quantum minor of the arcs around the
corner `a + 2` with the `j` highest states at both ends, and `M₁(i, k)` that of the reverse arcs
around the corner `a` with the states `i + 1, …, i + k` at the tails and the `k` highest at the
heads. -/
def frame (w : Rˣ) (a : Fin 3) (i j k : ℕ) (h : i + j + k = n) :
    ReducedSkein hτ hinj f n (w ^ n) :=
  RingCon.mkₐ R _ (((w ^ (n * j * k))⁻¹ : Rˣ) •
    (qdet (w ^ (2 * n ^ 2))⁻¹ (fun r c : Fin j =>
        forwardArc hτ hinj f (w ^ n) (a + 2) ⟨i + k + r, by omega⟩ ⟨i + k + c, by omega⟩) *
      qdet (w ^ (2 * n ^ 2))⁻¹ fun r c : Fin k =>
        reverseArc hτ hinj f (w ^ n) a ⟨i + j + c, by omega⟩ ⟨i + r, by omega⟩))

/-- **The matrix `K`** of two vertices of the `n`-triangulated triangle.  It is invariant under the
rotations of the triangle, and it is `v 2 * b 1 + v 1 * b 0 + b 0 * v 2` if `b 0 ≤ v 0` and
`v 2 ≤ b 2`.  Every two vertices can be rotated into this position. -/
def matrixK (v : Fin 3 → ℕ) (b : SmallVertex n) : ℤ :=
  if b.1 0 ≤ v 0 ∧ v 2 ≤ b.1 2 then v 2 * b.1 1 + v 1 * b.1 0 + b.1 0 * v 2
  else if b.1 1 ≤ v 1 ∧ v 0 ≤ b.1 0 then v 0 * b.1 2 + v 2 * b.1 1 + b.1 1 * v 0
  else v 1 * b.1 0 + v 0 * b.1 2 + b.1 2 * v 1

variable [Fintype F]

/-- The homomorphism `φ` is the projection to the reduced stated skein algebra of the triangle `f`
followed by the quantum trace `ψ` of the triangle: the homomorphism that sends the element of the
quantum torus frame to the monomial of the row `K(v, ·)`, for every vertex `v` of the
`n`-triangulated triangle and at every corner `a`. -/
def IsReducedTrace (w : Rˣ) (φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n) :
    Prop :=
  ∃ ψ : ReducedSkein hτ hinj f n (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n,
    φ = ψ.comp (RingCon.mkₐ R _) ∧
      ∀ (a : Fin 3) (v : Fin 3 → ℕ) (hv : v a + v (a + 2) + v (a + 1) = n),
        ψ (frame hτ hinj f w a (v a) (v (a + 2)) (v (a + 1)) hv) =
          QuantumTorus.e w (τ.nForm n) (triangleExponent τ f (matrixK v))

/-- No two sides of the triangles are glued, and `φ` is given by the quantum trace of the triangle
`f`. -/
def IsTriangleTrace (w : Rˣ) (φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n) :
    Prop :=
  ∃ hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2, IsReducedTrace hτ hinj f w φ

end FurtherNotions.TriangleTrace

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]
  {n : ℕ} {F E' : Type*} [Fintype F] {R : Type*} [CommRing R]

/-- **Lê and Yu's quantum trace of the ideal triangle.**  Let `q^(1/(2n)) = w^n`.  The triangulation
`τ` cuts the oriented surface `D` smoothly into ideal triangles none of whose sides are glued, with
the vertices `0, 1, 2` of each counterclockwise, so that the face `f` is one standard ideal
triangle, a component of `D`.  The algebra homomorphism `φ` from the stated `SLₙ` skein algebra of
`D` to the Fock–Goncharov torus of `τ` factors through the reduced stated skein algebra of `f`, the
quotient by the bad arcs, and sends the element `γ_v` of the quantum torus frame of `f` to the
monomial `x^K(v, ·)`, for every vertex `v` of the `n`-triangulated triangle.

By a theorem (`FurtherNotions.SLnTriangleMap.iff_hasArcValues`) such a `φ` sends the arcs around the
corners to the entries of the quantum transport matrices, and these values suffice.

See more: le-yu-quantum-traces-sl p.61
See more: le-yu-quantum-traces-sl p.57
See more: le-yu-quantum-traces-sl p.60
See more: le-yu-quantum-traces-sl p.58
See more: le-yu-quantum-traces-sl p.55
Convention: a predicate, as existence is a theorem; on the whole skein algebra, bad arcs to 0, into the whole torus, as the image is balanced by a theorem; the frame by the minors of the p.58 Lemma, at every corner, and with the 3 vertices, where γ = 1 and K = 0 (for n = 1); f is one standard component of D. -/
def IsSLnTriangleMap {o : Manifold.Orientation I D} (w : Rˣ)
    (τ : Surface.IdealTriangulation D F E') (f : F)
    (φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n) : Prop :=
  ∃ h : τ.IsSmooth I o ∧ Module.finrank ℝ E = 2, FurtherNotions.TriangleTrace.IsTriangleTrace h.1 f w φ

end Skein
