/-
Loop operators on the colours of a triangle, and the weights of a block.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StellarShapes
import Canon.Other.Proofs.QuantumGroup.QuantumInteger
import Canon.Topology.Knot.FundamentalShadowLink

/-!
# Colours on a sphere with three punctures and on a block

The state sum of the octahedral triangulation of the complement of a fundamental shadow link sees
the colours of the three edges between the punctures of a sphere at each corner of a block.  A
loop about one puncture acts on such triples of colours; the joint eigenfunctions are indexed by
the colours of the strands through the punctures.

## Main definitions

* `TuraevViro.ShadowLink.loopOp`: the operator of a loop about a puncture.
* `TuraevViro.ShadowLink.loopVec`: the joint eigenfunctions.
* `TuraevViro.ShadowLink.tetraSquare`: the square of the normalised tetrahedral coefficient.
* `TuraevViro.ShadowLink.cubeSum`, `blockWeight`, `octahedralSum`, `shadowSum`: the sums of an
  octahedron, a block, the octahedral triangulation and a link.
-/

noncomputable section

open Finset
open Canon Canon.RobertsDouble

namespace TuraevViro.ShadowLink

variable {r : ℕ} (q : ℂˣ)

/-- The entry of the S-matrix at two colours, without normalisation. -/
def sMat (i p : Colour r) : ℂ :=
  qNat q ((i.1 + 1) * (p.1 + 1))

/-- The reciprocal trihedral coefficient of a triple of colours. -/
def triInv (x : Fin 3 → Colour r) : ℂ :=
  triangleInv r q (x 0).1 (x 1).1 (x 2).1

/-- The factor of a new vertex, the inverse square of the normalising constant. -/
def vertexFactor (r : ℕ) : ℂ :=
  (so3TuraevViroEta r q ^ 2)⁻¹

/-- The weight of a triple of colours on a sphere with three punctures. -/
def tripleWeight (x : Fin 3 → Colour r) : ℂ :=
  (∏ n, colorWeight q (x n).1) * triInv q x ^ 2

/-- The colour `0`. -/
def zeroColour : Colour r :=
  ⟨0, by simp⟩

/-- The function at the triple of zeros. -/
def unitVec : (Fin 3 → Colour r) → ℂ :=
  fun x => if x = fun _ => zeroColour then 1 else 0

/-- A loop of colour `p` about the puncture opposite to the edge `j`: it keeps the colour of that
edge and changes the other two by `p`. -/
def loopOp (j : Fin 3) (p : Colour r) (f : (Fin 3 → Colour r) → ℂ) (x : Fin 3 → Colour r) : ℂ :=
  ∑ b : Colour r, ∑ c : Colour r,
    colorWeight q b.1 * colorWeight q c.1 * triangleInv r q (x j).1 b.1 c.1 ^ 2 *
      triangleInv r q (x (j + 1)).1 b.1 p.1 * triangleInv r q (x (j + 2)).1 c.1 p.1 *
      tetrahedronTerm r q (x j).1 (x (j + 1)).1 (x (j + 2)).1 p.1 c.1 b.1 ^ 2 *
      f (Function.update (Function.update x (j + 1) b) (j + 2) c)

/-- The joint eigenfunction of the loops whose eigenvalues are those of the colours `i` of the
punctures. -/
def loopVec (i : Fin 3 → Colour r) (x : Fin 3 → Colour r) : ℂ :=
  ∑ p : Colour r, ∑ s : Colour r, ∑ u : Colour r,
    sMat q (i 0) p * sMat q (i 1) s * sMat q (i 2) u *
      loopOp q 0 p (loopOp q 1 s (loopOp q 2 u unitVec)) x

/-- The square of the tetrahedral coefficient over the trihedral coefficients of its triangles. -/
def tetraSquare (z : Fin 6 → Colour r) : ℂ :=
  triangleInv r q (z 0).1 (z 1).1 (z 2).1 * triangleInv r q (z 5).1 (z 1).1 (z 3).1 *
      triangleInv r q (z 4).1 (z 2).1 (z 3).1 * triangleInv r q (z 0).1 (z 5).1 (z 4).1 *
    tetrahedronTerm r q (z 0).1 (z 1).1 (z 2).1 (z 3).1 (z 4).1 (z 5).1 ^ 2

/-- The edge of the octahedron on the face of the corner `i` and the face opposite to `k` joins
the spokes of the strands at `i` other than the one to `k`. -/
def otherTwo (i k : Fin 4) : Fin 4 × Fin 4 :=
  if h : ((univ.erase i).erase k).Nonempty then
    (((univ.erase i).erase k).min' h, ((univ.erase i).erase k).max' h)
  else (i, k)

/-- The colours of the edges at a corner, by the puncture opposite to each. -/
def cornerColours (x : Fin 4 → Fin 4 → Colour r) (i : Fin 4) (n : Fin 3) : Colour r :=
  x i (i.succAbove n)

/-- The colours of the edges on a face of the tetrahedron, by their corners. -/
def faceColours (x : Fin 4 → Fin 4 → Colour r) (k : Fin 4) (n : Fin 3) : Colour r :=
  x (k.succAbove n) k

/-- The colours of the strands through the punctures at a corner. -/
def cornerStrandColours (z : Fin 6 → Colour r) (i : Fin 4) (n : Fin 3) : Colour r :=
  z (FundamentalShadowLink.strandBetween i (i.succAbove n))

/-- An octahedron with the colours `x i k` on its edges, coned from its centre: the edge `x i k`
is that on the triangle of the corner `i` and the hexagon opposite to `k`, and the spokes `s` go
to the six strands. -/
def cubeSum (x : Fin 4 → Fin 4 → Colour r) : ℂ :=
  (vertexFactor q r)⁻¹ * ∑ s : Fin 6 → Colour r,
    (∏ m, colorWeight q (s m).1) *
      (∏ e ∈ univ.filter fun e : Fin 4 × Fin 4 => e.1 ≠ e.2,
        triangleInv r q (x e.1 e.2).1
          (s (FundamentalShadowLink.strandBetween e.1 (otherTwo e.1 e.2).1)).1
          (s (FundamentalShadowLink.strandBetween e.1 (otherTwo e.1 e.2).2)).1) *
      (∏ i : Fin 4,
        tetrahedronTerm r q (x i (i.succAbove 2)).1 (x i (i.succAbove 1)).1
          (x i (i.succAbove 0)).1
          (s (FundamentalShadowLink.strandBetween i (i.succAbove 2))).1
          (s (FundamentalShadowLink.strandBetween i (i.succAbove 1))).1
          (s (FundamentalShadowLink.strandBetween i (i.succAbove 0))).1) *
      ∏ k : Fin 4,
        tetrahedronTerm r q (x (k.succAbove 0) k).1 (x (k.succAbove 1) k).1
          (x (k.succAbove 2) k).1
          (s (FundamentalShadowLink.strandBetween (k.succAbove 1) (k.succAbove 2))).1
          (s (FundamentalShadowLink.strandBetween (k.succAbove 0) (k.succAbove 2))).1
          (s (FundamentalShadowLink.strandBetween (k.succAbove 0) (k.succAbove 1))).1

/-- The two layers of a block, glued along the four hexagons. -/
def blockWeight (x : Fin 4 → Fin 4 → Colour r) : ℂ :=
  cubeSum q x ^ 2 * ∏ k, triInv q (faceColours x k)

variable (r) in
open Classical in
/-- The state sum of the octahedral triangulation: the colours of the edges at a corner agree with
those at its partner, and a pair of corners carries the weight of their triple. -/
def octahedralSum {g : ℕ} (D : FundamentalShadowLink g) : ℂ :=
  ∑ X ∈ univ.filter fun X : Fin g → Fin 4 → Fin 4 → Colour r =>
      (∀ v i, X v i i = zeroColour) ∧
        ∀ e k, X (D.partner e).1 (D.partner e).2 (D.gluing e k) = X e.1 e.2 k,
    (∏ e ∈ univ.filter fun e => toLex e < toLex (D.partner e),
        tripleWeight q (cornerColours (X e.1) e.2)) *
      ∏ v, blockWeight q (X v)

variable (r) in
/-- The sum over the colours of the components of a fundamental shadow link of the products of
the squares at its vertices. -/
def shadowSum {g : ℕ} (D : FundamentalShadowLink g) [Fintype (ConnectedComponents D.link)]
    [DecidableEq (ConnectedComponents D.link)] : ℂ :=
  ∑ z : ConnectedComponents D.link → Colour r, ∏ v, tetraSquare q fun j => z (D.strand v j)

end TuraevViro.ShadowLink

end
