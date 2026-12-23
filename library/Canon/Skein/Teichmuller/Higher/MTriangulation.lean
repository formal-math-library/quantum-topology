import Canon.Skein.Teichmuller.Higher.Triangulation
import Canon.Skein.Teichmuller.FockGoncharov.Surface
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section

open Finset
open scoped MatrixGroups UpperHalfPlane

/-- The `m`-triangulation of the triangle `x + y + z = m`, `x, y, z ≥ 0`, cut by the lines `x = p`,
`y = p`, `z = p` (`0 ≤ p ≤ m` integral), by its small triangles, each given by its three vertices
`a ∈ ℕ³`, `∑ a = m`: `a + e_i` for `∑ a = m - 1` (pointing up), `c + 1 - e_i` for `∑ c = m - 2`
(pointing down); `m²` in all. For `m = 1` it is the triangle itself; for `m = 0` the triangle is a
point and there is none. A triangulation isotopic to it is a realisation of this one.
See more: fock-goncharov-moduli-local-systems, §15, unnumbered.
Catalogue: qt-def-the-m-triangulation-of-a-triangle. -/
def mTriangulationTriangles (m : ℕ) : Finset (Finset (Fin 3 → ℕ)) :=
  ((Finset.Nat.antidiagonalTuple 3 (m - 1)).filter fun _ => 1 ≤ m).image
      (fun a => univ.image fun i => a + Pi.single i 1) ∪
    ((Finset.Nat.antidiagonalTuple 3 (m - 2)).filter fun _ => 2 ≤ m).image
      (fun c => univ.image fun i => c + 1 - Pi.single i 1)

namespace CombinatorialTriangulation

variable (Δ : CombinatorialTriangulation) (m : ℕ)

/-- The gluing of the points of the m-triangulated faces of `T`, corners included: `a` on side `i`
of `f` is `b` on side `j` of `g` when the two sides carry one edge of `T`, read in opposite
directions (`mGluing` on all the points, not only the non-corner ones).
See more: fock-goncharov-moduli-local-systems, §15, unnumbered.
Catalogue: qt-def-the-m-triangulation-of-an-ideal-triangulation-t. -/
def mVertexGluing (p q : Δ.Face × Finset.Nat.antidiagonalTuple 3 m) : Prop :=
  ∃ i j, (p.1, i) ≠ (q.1, j) ∧ Δ.side p.1 i = Δ.side q.1 j ∧ p.2.1 (i + 2) = 0 ∧
    q.2.1 (j + 2) = 0 ∧ q.2.1 j = p.2.1 (i + 1) ∧ q.2.1 (j + 1) = p.2.1 i

/-- The vertices of the m-triangulation of `T`: the points of its m-triangulated faces, glued along
the sides of `T`. Each side of `T` carries `m + 1` of them; the classes of the corners are the
punctures, and the other classes are `I^m_T`.
See more: fock-goncharov-moduli-local-systems, §15, unnumbered.
Catalogue: qt-def-the-m-triangulation-of-an-ideal-triangulation-t. -/
def MVertex : Type := Quot (Δ.mVertexGluing m)

/-- The m-triangulation of `T`: a face for each small triangle `t` of the m-triangulation of each
face `f` of `T`, with vertices the classes in `MVertex` of the three points of `t` in `f`.
See more: fock-goncharov-moduli-local-systems, §15, unnumbered.
Catalogue: qt-def-the-m-triangulation-of-an-ideal-triangulation-t. -/
def mTriangulation (t : Δ.Face × mTriangulationTriangles m) : Set (Δ.MVertex m) :=
  {v | ∃ a ∈ t.2.1, ∃ h : a ∈ Finset.Nat.antidiagonalTuple 3 m,
    v = Quot.mk (Δ.mVertexGluing m) (t.1, ⟨a, h⟩)}

/-- The oriented internal edges of the m-triangulation of `T`: those that lie inside a face `f`, not
on a side of `T`. Each points the same way as the side of `f` that it is parallel to: with
`v₀, v₁, v₂` the vertices of `f`, listed along its boundary in the sense of the orientation of the
surface, an edge parallel to the side `v_k v_{k+1}` runs from a point `a` to `b = a - e_k + e_{k+1}`,
that is from the `v_k` end to the `v_{k+1}` end. It is not on that side, so `a (k + 2) ≠ 0`.
Internal edges never meet a corner. `mEdgeCount` counts these edges as arrows between the points
off the corners.
See more: fock-goncharov-moduli-local-systems, §15, unnumbered.
Catalogue: qt-def-internal-edges-of-the-m-triangulation-and-their-orientation. -/
def MInternalEdge : Type :=
  {e : Δ.Face × Finset.Nat.antidiagonalTuple 3 m × Finset.Nat.antidiagonalTuple 3 m //
    ∃ k, e.2.2.1 + Pi.single k 1 = e.2.1.1 + Pi.single (k + 1) 1 ∧ e.2.1.1 (k + 2) ≠ 0}

variable {Δ m}

/-- The source of an oriented internal edge of the m-triangulation of `T`, a vertex.
See more: fock-goncharov-moduli-local-systems, §15, unnumbered.
Catalogue: qt-def-internal-edges-of-the-m-triangulation-and-their-orientation. -/
def MInternalEdge.source (e : Δ.MInternalEdge m) : Δ.MVertex m :=
  Quot.mk _ (e.1.1, e.1.2.1)

/-- The target of an oriented internal edge of the m-triangulation of `T`, a vertex.
See more: fock-goncharov-moduli-local-systems, §15, unnumbered.
Catalogue: qt-def-internal-edges-of-the-m-triangulation-and-their-orientation. -/
def MInternalEdge.target (e : Δ.MInternalEdge m) : Δ.MVertex m :=
  Quot.mk _ (e.1.1, e.1.2.2)

end CombinatorialTriangulation

namespace UpperHalfPlane

/-- `F` follows `E` in the Farey triangulation: both are sides of one Farey triangle (a vertex `v`
of the dual trivalent tree) and `F` comes right after `E` in the counterclockwise order at `v`. The
triangle `0, 1, ∞` has the consecutive sides `E = ∞0 = iℝ₊`, `F = 01 = U(iℝ₊)`,
`U = [[1, 0], [1, 1]]`, and `SL(2, ℤ)` acts transitively on such pairs.
See more: fock-goncharov-cluster-ensembles, §2.8, prose (p. 30).
Catalogue: qt-con-farey-tessellation-farey-cluster-ensemble. -/
def IsFareySuccessor (E F : Set ℍ) : Prop :=
  ∃ γ : SL(2, ℤ), E = (γ • ·) '' {z : ℍ | z.re = 0} ∧
    F = ((γ * ⟨!![1, 0; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩) • ·) '' {z : ℍ | z.re = 0}

open Classical in
/-- The exchange function `ε : I_F × I_F → {0, ±1}` of the Farey seed, on the edges `I_F` of the
Farey triangulation (the edges of its dual tree): FG's (44) for the dual tree,
`ε_EF = δ_{v,E,F}` at the common vertex `v` of `E` and `F` (at most one), `+1` if `F` follows `E`,
`-1` if `E` follows `F`, `0` if they bound no common triangle. The Farey cluster ensemble
`(X_F, A_F)` is the cluster ensemble of this seed (each row has finite support).
See more: fock-goncharov-cluster-ensembles, §2.8, prose (p. 30).
Catalogue: qt-con-farey-tessellation-farey-cluster-ensemble. -/
def fareyExchange : Matrix fareyEdges fareyEdges ℤ := Matrix.of fun E F =>
  (if IsFareySuccessor E F then 1 else 0) - if IsFareySuccessor F E then 1 else 0

/-- A decorated Farey set, a point of FG's set (47) whose `SL(2, ℝ)`-orbits form `A⁺`: a vector
`α(p, q) ∈ ℝ² ∖ 0` (a complex number) for each primitive `(p, q) ∈ ℤ²` (a point of `S¹(ℚ)`), odd
(`α(-p, -q) = -α(p, q)`), such that the rays of the `α(p, q)` are in the cyclic order of the rays
of the `(p, q)`. The values at non-primitive vectors are not used.
See more: fock-goncharov-cluster-ensembles, §2, unnumbered (remark ii after Lemma 2.36).
Catalogue: qt-con-a-coordinates-on-the-farey-triangulation-via-pl-cker-area-da. -/
structure FareyDecoration where
  /-- The vector `α(p, q)`. -/
  toFun : ℤ × ℤ → ℂ
  map_neg : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → toFun (-v) = -toFun v
  ne_zero : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → toFun v ≠ 0
  sbtw_arg : ∀ u v w : ℤ × ℤ, IsCoprime u.1 u.2 → IsCoprime v.1 v.2 → IsCoprime w.1 w.2 →
    sbtw (Complex.arg ((u.1 : ℂ) + u.2 * Complex.I) : Real.Angle)
      (Complex.arg ((v.1 : ℂ) + v.2 * Complex.I)) (Complex.arg ((w.1 : ℂ) + w.2 * Complex.I)) →
    sbtw (Complex.arg (toFun u) : Real.Angle) (Complex.arg (toFun v)) (Complex.arg (toFun w))

/-- The area coordinate of two points `±u`, `±v` of `S¹(ℚ)` for a decoration `α`: the area
`|det(α u, α v)|` of the parallelogram generated by their vectors (each defined up to sign, which
the absolute value removes). It is defined for any two points, Farey neighbours or not, so the
Plücker relation among the vectors of four points is statable through it.
See more: fock-goncharov-cluster-ensembles, §2, unnumbered (remark ii after Lemma 2.36).
Catalogue: qt-con-a-coordinates-on-the-farey-triangulation-via-pl-cker-area-da. -/
def FareyDecoration.area (α : FareyDecoration) (u v : ℤ × ℤ) : ℝ :=
  |(α.toFun u).re * (α.toFun v).im - (α.toFun u).im * (α.toFun v).re|

/-- The `A⁺`-coordinate of a decoration `α` at the Farey edge `E = γ(iℝ₊)` with ends
`p₁(E) = γ(∞) = a/c` and `p₂(E) = γ(0) = b/d`: the area `α.area (a, c) (b, d)`, that is
`|det(α(a, c), α(b, d))|`, of the parallelogram generated by the vectors of its ends. Here `γ`
is a chosen matrix with `E = γ(iℝ₊)`, representing the `SL(2, ℝ)`-orbit.
See more: fock-goncharov-cluster-ensembles, §2, unnumbered (remark ii after Lemma 2.36).
Catalogue: qt-con-a-coordinates-on-the-farey-triangulation-via-pl-cker-area-da. -/
def FareyDecoration.areaCoordinate (α : FareyDecoration) (E : fareyEdges) : ℝ :=
  let γ := (Set.mem_range.1 E.2).choose
  α.area (γ 0 0, γ 1 0) (γ 0 1, γ 1 1)

end UpperHalfPlane
