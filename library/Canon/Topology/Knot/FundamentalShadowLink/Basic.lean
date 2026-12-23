/-
Fundamental shadow links, built from blocks, and their coloured Jones invariants.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic
import Canon.Topology.ThreeManifold.Shadow.Basic
import Canon.TuraevViro.Coefficient
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Constructions

/-!
# Fundamental shadow links

A connected 4-valent graph with `g` vertices gives a link in a connected sum of `g + 1` copies of
`S² × S¹`.  Over each vertex lies a block: two copies of a tetrahedron with truncated corners,
glued along the four hexagonal faces.  Its boundary consists of four spheres, one for each corner,
and each is met by three of the six edges of the tetrahedron.  The blocks are glued in pairs of
spheres as the edges of the graph say, three marked points going to three marked points, and the
edges of the tetrahedra form the link.

A shadow of the link is a simple polyhedron with one true vertex over each vertex of the graph
and one arc of triple points over each edge; the link is its boundary.  At a vertex six wings meet,
one at each strand, and across an edge three wings go on into three, so that the classes of wings
are the regions, each an annulus with one component of the link as a boundary circle.  A shadow
state sum multiplies factors of regions, vertices and edges and adds them up over the admissible
colours of the regions; on this shadow the states stabilise as the level grows, and the coloured
Jones invariant is the sum over the stable states.

## Main definitions

* `FundamentalShadowLink g`: the gluing data, with `Space` and `link`.
* `FurtherTheory.coloredJonesInvariant`: the invariant `J_b` as a function of `t = q^{1/2}`, the
  state sum on the shadow.
* `FundamentalShadowLink.coloredJones`, `FundamentalShadowLink.coloredJonesLeadingAbs`: the state
  sum with each weight computed by itself, and the number `|ev_n(J_b)|`.
-/

noncomputable section

open QuantumGroup

/-- A fundamental shadow link with `g` vertices, given by a connected 4-valent graph with a
bijection of strands on each edge: the four ends at the vertex `v` are `(v, i)`, `i : Fin 4`, one
for each corner of a tetrahedron, `partner` pairs the ends into edges, and `gluing (v, i)` takes the
corners at `v` to those at the other end, `i` to its partner, and so the three strands through
`(v, i)` to the three through its partner.  The links that arise are those presented by surgery
diagrams with a 3-braid on each edge, by `FundamentalShadowLink.Sanity.exists_surgeryDrawing_iff`.

These are the links of Definition 2.6 of the source: by
`FundamentalShadowLink.Sanity.exists_surgeryDrawing_iff` a set in a space is the link of some `D`,
up to homeomorphism, exactly when a surgery drawing presents it, that is a 4-valent graph in the
3-sphere with a maximal subtree, six strands in place of each vertex, a 3-braid in place of each
edge and a circle with the framing `0` around each braid off the tree.

See more: costantino-6j-hyperbolic-volume p.6
Convention: the link is given by the decomposition of its complement into blocks instead of a surgery diagram: each 3-braid enters through its permutation, which determines the gluing of two spheres with three marked points, reversing orientation; loops and multiple edges are allowed. -/
structure FundamentalShadowLink (g : ℕ) where
  /-- The other end of the edge at an end. -/
  partner : Fin g × Fin 4 → Fin g × Fin 4
  /-- The map of corners along the edge at an end. -/
  gluing : Fin g × Fin 4 → Equiv.Perm (Fin 4)
  partner_partner : ∀ e, partner (partner e) = e
  partner_ne : ∀ e, partner e ≠ e
  gluing_apply : ∀ e, gluing e e.2 = (partner e).2
  gluing_partner : ∀ e, gluing (partner e) = (gluing e)⁻¹
  connected : ∀ v w, Relation.ReflTransGen (fun x y => ∃ i, (partner (x, i)).1 = y) v w
  pos : 0 < g

namespace FundamentalShadowLink

/-- The tetrahedron with truncated corners, in barycentric coordinates: the corner `i` is cut off
along `p i = 2/3`, and the face opposite to it lies in `p i = 0`. -/
def Block : Type :=
  {p : Fin 4 → ℝ // (∀ i, 0 ≤ p i ∧ p i ≤ 2 / 3) ∧ ∑ i, p i = 1}

instance : TopologicalSpace Block := inferInstanceAs (TopologicalSpace {p : Fin 4 → ℝ // _})

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The identifications: the two layers of a block agree on the faces of the tetrahedron, and the
triangle at the end `e` goes to the triangle at its partner, into the other layer exactly when
`gluing e` is an even permutation, so that the orientations of the blocks agree. -/
def Glued (x y : Fin g × Block × Bool) : Prop :=
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ ∃ i, x.2.1.1 i = 0) ∨
    ∃ i, x.2.1.1 i = 2 / 3 ∧ y.1 = (D.partner (x.1, i)).1 ∧
      (∀ j, y.2.1.1 (D.gluing (x.1, i) j) = x.2.1.1 j) ∧
      y.2.2 = if Equiv.Perm.sign (D.gluing (x.1, i)) = 1 then !x.2.2 else x.2.2

/-- The closed oriented 3-manifold `N` that contains the link: the union of the blocks, each a
double of a truncated tetrahedron along its faces, glued along their boundary spheres.

See more: costantino-6j-hyperbolic-volume p.6
Convention: `N` is built from the blocks, not by surgery; by the theorem of Costantino and Thurston it is a connected sum of `g + 1` copies of `S² × S¹`, which is not used here. -/
def Space : Type := Quot D.Glued

instance : TopologicalSpace D.Space := inferInstanceAs (TopologicalSpace (Quot _))

/-- The link: the image of the edges of the tetrahedra, the points where two barycentric
coordinates vanish.

See more: costantino-6j-hyperbolic-volume p.6 -/
def link : Set D.Space :=
  Quot.mk D.Glued '' {x | ∃ i j, i ≠ j ∧ x.2.1.1 i = 0 ∧ x.2.1.1 j = 0}

/-- The corners joined by the edges `e₀, …, e₅` of a tetrahedron; `eⱼ` and `eⱼ₊₃` are opposite. -/
def strandEnds : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (2, 3), (1, 3), (1, 2)]

/-- The edges `eⱼ` at each corner. -/
def cornerStrands : Fin 4 → Fin 6 × Fin 6 × Fin 6 := ![(0, 1, 2), (0, 4, 5), (1, 3, 5), (2, 3, 4)]

/-- The middle of the edge `eⱼ`. -/
def edgeMiddle (j : Fin 6) : Block :=
  ⟨fun m => if m = (strandEnds j).1 ∨ m = (strandEnds j).2 then 1 / 2 else 0, by
    refine ⟨fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    fin_cases j <;> simp [strandEnds, Fin.sum_univ_four] <;> norm_num⟩

/-- The component of the link that passes the vertex `v` along the strand `j`. -/
def strand (v : Fin g) (j : Fin 6) : ConnectedComponents D.link :=
  ConnectedComponents.mk ⟨Quot.mk D.Glued (v, edgeMiddle j, false),
    ⟨(v, edgeMiddle j, false), by
      refine ⟨?_, rfl⟩
      fin_cases j
      exacts [⟨2, 3, by decide, by simp [edgeMiddle, strandEnds], by simp [edgeMiddle, strandEnds]⟩,
        ⟨1, 3, by decide, by simp [edgeMiddle, strandEnds], by simp [edgeMiddle, strandEnds]⟩,
        ⟨1, 2, by decide, by simp [edgeMiddle, strandEnds], by simp [edgeMiddle, strandEnds]⟩,
        ⟨0, 1, by decide, by simp [edgeMiddle, strandEnds], by simp [edgeMiddle, strandEnds]⟩,
        ⟨0, 2, by decide, by simp [edgeMiddle, strandEnds], by simp [edgeMiddle, strandEnds]⟩,
        ⟨0, 3, by decide, by simp [edgeMiddle, strandEnds], by simp [edgeMiddle, strandEnds]⟩]⟩⟩

/-- The strand between two different corners. -/
def strandBetween : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 5, 4], ![1, 5, 0, 3], ![2, 4, 3, 0]]

/-- The regions of the shadow: the wings at the vertices, one for each strand, where the wing at
the strand between the corners `i` and `k` goes on across the edge at `i` into the wing at the
strand between their images. -/
def Region : Type :=
  Quot fun x y : Fin g × Fin 6 => ∃ e : Fin g × Fin 4, ∃ k, k ≠ e.2 ∧
    x = (e.1, strandBetween e.2 k) ∧
      y = ((D.partner e).1, strandBetween (D.partner e).2 (D.gluing e k))

/-- The region that has the wing at the strand `j` of the vertex `v`. -/
def regionAt (v : Fin g) (j : Fin 6) : D.Region := Quot.mk _ (v, j)

/-- The tetrahedral coefficient at `A = u ^ 2` in the variable `t = u ^ 4` of the `6j`-symbols. -/
@[simp]
theorem tet_sq (u : ℂˣ) (i j k l m n : ℕ) :
    TuraevViro.tet (u ^ 2) i j k l m n = tetrahedralCoefficient (u ^ 4) i j k l m n := by
  simp only [TuraevViro.tet, tetrahedralCoefficient, sixJSymbol, racahSum, racahFaceSum,
    racahQuadSum, ← pow_mul, qFactorial_eq_balanced, min_assoc, Fin.prod_univ_four,
    Fin.prod_univ_three, Matrix.cons_val]
  norm_num [mul_assoc]

/-- The trihedral coefficient at `A = u ^ 2` in the variable `t = u ^ 4` of the `6j`-symbols. -/
@[simp]
theorem theta_sq (u : ℂˣ) (i j k : ℕ) :
    TuraevViro.theta (u ^ 2) i j k = trihedralCoefficient (u ^ 4) i j k := by
  simp only [TuraevViro.theta, trihedralCoefficient, ← pow_mul, qFactorial_eq_balanced]
  ring

namespace ShadowSum

/- The data of a gleamed shadow that its state sums read: `adjoins Y l` if the boundary circle of
the component `l` lies in the closure of the region `Y`; the six regions at each true vertex, `j`
and `j + 3` opposite; the three regions along each singular edge; Euler characteristics, `1` for an
arc between vertices and `0` for a circle; twice the gleam of each region. -/
variable {L R V E : Type} (adjoins : R → L → Prop) (wings : V → Fin 6 → R) (sides : E → Fin 3 → R)
  (eulerChar : R → ℤ) (edgeEulerChar : E → ℤ) (doubledGleam : R → ℤ)

/-- An admissible state of level `r` that extends the doubled colours `c` of the boundary: a colour
at most `r - 2` for each region, `r`-admissible along each edge. -/
def IsLevelState (r : ℕ) (c : L → ℕ) (s : R → ℕ) : Prop :=
  (∀ Y, s Y ∈ levelColors r) ∧ (∀ Y l, adjoins Y l → s Y = c l) ∧
    ∀ e, IsAdmissibleColorTriple r (s (sides e 0)) (s (sides e 1)) (s (sides e 2))

/-- A stable state: one that is admissible at every large level. -/
def IsStableState (c : L → ℕ) (s : R → ℕ) : Prop :=
  ∀ᶠ r in Filter.atTop, IsLevelState adjoins sides r c s

/-- The weight of a state at `u`, where `u ^ 2 = A` and so `u ^ 4 = t = q^{1/2}`: for each region its
quantum dimension to the power of the Euler characteristic times its twist to the power of the
gleam, for each vertex the tetrahedral coefficient, for each edge the trihedral coefficient to the
power `-χ`.  These take the quantum integers `[k] = (t^k - t^{-k}) / (t - t⁻¹)` at `t = A ^ 2`;
a gleam of one is the twist `(-1)^c A^{c(c+2)}` of the doubled colour `c`. -/
def stateWeight (u : ℂˣ) (s : R → ℕ) : ℂ :=
  (∏ᶠ Y, colorWeight (u ^ 4) (s Y) ^ eulerChar Y *
      LinkShadow.regionTwist u (s Y) (doubledGleam Y)) *
    (∏ᶠ v, TuraevViro.tet (u ^ 2) (s (wings v 0)) (s (wings v 1)) (s (wings v 2))
      (s (wings v 3)) (s (wings v 4)) (s (wings v 5))) *
    ∏ᶠ e, TuraevViro.theta (u ^ 2) (s (sides e 0)) (s (sides e 1)) (s (sides e 2)) ^
      (-edgeEulerChar e)

/-- The shadow state sum of all large levels, as a function of `u`: the weights of the stable
states added up. -/
def stableStateSum (u : ℂˣ) (c : L → ℕ) : ℂ :=
  ∑ᶠ s ∈ {s | IsStableState adjoins sides c s},
    stateWeight wings sides eulerChar edgeEulerChar doubledGleam u s

end ShadowSum

/-- The Euler characteristic of a region: its wings are discs, joined along one seam for each side
of a wing at an edge of the graph, a seam being counted at one of its two ends. -/
def regionEulerChar (Y : D.Region) : ℤ :=
  ({x : Fin g × Fin 6 | D.regionAt x.1 x.2 = Y}.ncard : ℤ) -
    {x : (Fin g × Fin 4) × Fin 4 | x.2 ≠ x.1.2 ∧ toLex x.1 < toLex (D.partner x.1) ∧
      D.regionAt x.1.1 (strandBetween x.1.2 x.2) = Y}.ncard

/-- The singular edges of the shadow: an arc over each edge of the graph, taken at one end. -/
abbrev ShadowEdge : Type := {e : Fin g × Fin 4 // toLex e < toLex (D.partner e)}

/-- The three regions that meet along an edge of the shadow. -/
def edgeRegions (e : D.ShadowEdge) : Fin 3 → D.Region :=
  ![D.regionAt e.1.1 (cornerStrands e.1.2).1, D.regionAt e.1.1 (cornerStrands e.1.2).2.1,
    D.regionAt e.1.1 (cornerStrands e.1.2).2.2]

/-- A region adjoins the components along the strands of its wings. -/
def Adjoins (Y : D.Region) (l : ConnectedComponents D.link) : Prop :=
  ∃ v j, D.regionAt v j = Y ∧ D.strand v j = l

/-- The state sum on the shadow of the link, with the gleams `0` of the canonical framing. -/
def shadowStateSum (u : ℂˣ) (c : ConnectedComponents D.link → ℕ) : ℂ :=
  ShadowSum.stableStateSum D.Adjoins D.regionAt D.edgeRegions D.regionEulerChar (fun _ => 1)
    (fun _ => 0) u c

/-- The value at `t` of the state sum that defines `FurtherTheory.coloredJonesInvariant`, with each
weight computed by itself: the coloured Jones invariant `J_b` of the link at `t = q^{1/2}`, unless a
`[k]` in a denominator vanishes there.  This happens only at roots of unity, and then the value is a
default, also if the singularity is removable.  It serves the lemmas on the growth of the invariant.

See more: costantino-6j-hyperbolic-volume p.13
See more: costantino-6j-hyperbolic-volume p.14
See more: costantino-6j-hyperbolic-volume p.7
Convention: `c` holds doubled colours `2 bᵢ`; defaults at `t = 0` and where a denominator is `0` (poles, removable); gleams `0` (canonical framing; others: powers of the variable); Prop. 4.1's shadow as cells; no global factor, the sum fixes the sign; `t = q^{1/2}`; `u = t^{1/4}` principal, immaterial here. -/
def coloredJones (c : ConnectedComponents D.link → ℕ) (t : ℂ) : ℂ :=
  if h : t = 0 then 0
  else D.shadowStateSum
    (Units.mk0 (t ^ (1 / 4 : ℂ)) (by simp [Complex.cpow_eq_zero_iff, h])) c

end FundamentalShadowLink

namespace FurtherTheory

/-- The coloured Jones invariant `J_b` of the link, as a meromorphic function of `t = q^{1/2}`: the
shadow state sum over the states that are admissible at all large levels, so that at a large level
`r` its value at `t = e^{πi/r}` is the state sum of level `r`.  The cells are those of a shadow of
the link, `FundamentalShadowLink.shadow`: a simple polyhedron that is a spine of a 4-manifold with
boundary `N` and meets `N` in the link.  The choice of the shadow does not matter, by a theorem of
Turaev that is not used here.  The quantum integers in the weights are those of the `6j`-symbols,
`[k] = (t^k - t^{-k}) / (t - t⁻¹) = (q^{k/2} - q^{-k/2}) / (q^{1/2} - q^{-1/2})`.  Zeros of
denominators that cancel leave no trace: the function is in normal form, with its limit as value
wherever it has one.

See more: costantino-6j-hyperbolic-volume p.13
See more: costantino-6j-hyperbolic-volume p.14
See more: costantino-6j-hyperbolic-volume p.7
Convention: `c` holds doubled colours `2 bᵢ`; the value `0` at the poles of `J_b` is a default; gleams `0` (canonical framing; others: powers of the variable); Prop. 4.1's shadow as cells; no global factor, the sum fixes the sign; `t = q^{1/2}`; `u = t^{1/4}` principal, immaterial here. -/
def coloredJonesInvariant {g : ℕ} (D : FundamentalShadowLink g)
    (c : ConnectedComponents D.link → ℕ) : ℂ → ℂ :=
  toMeromorphicNFOn (fun t => if h : t = 0 then 0 else D.shadowStateSum
    (Units.mk0 (t ^ (1 / 4 : ℂ)) (by simp [Complex.cpow_eq_zero_iff, h])) c) Set.univ

end FurtherTheory

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The absolute value `|ev_n(J_b)|` of the evaluation of `J_b` at `q_n = e^{2πi/n}`: the absolute
value of the lowest coefficient of its Laurent series in `q` at `q_n`, where `t = q^{1/2}` is the
branch with the value `e^{πi/n}` at `q_n`.  The evaluation itself, with its phase, is
`coloredJonesEval`; the tests show that this is its modulus.

See more: costantino-6j-hyperbolic-volume p.16
See more: costantino-6j-hyperbolic-volume p.3
See more: costantino-6j-hyperbolic-volume p.15
Convention: the modulus of `coloredJonesEval`, kept for the growth lemmas; the page has `J_b` as a function of `q^{1/2}`, here the branch near `q_n` with the value `e^{πi/n}`; `c` holds the doubled colours; the lowest coefficient of the zero function is `0`; meant for `n ≥ 1`. -/
def coloredJonesLeadingAbs (n : ℕ) (c : ConnectedComponents D.link → ℕ) : ℝ :=
  ‖meromorphicTrailingCoeffAt (fun q => D.coloredJones c (sqrtNearRoot n q))
    (Complex.exp (2 * Real.pi * Complex.I / n))‖

end FundamentalShadowLink
