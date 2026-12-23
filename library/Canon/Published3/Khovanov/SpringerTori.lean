import Canon.Lemmas.Links3.Khovanov.SpringerLines
import Canon.Published3.Khovanov.MatchingDiagonal
import Canon.Published3.Khovanov.MatchingParity

/-!
# The Springer fibre as a union of products of two-spheres

The points of the `(n, n)` Springer fibre are the complete flags `0 = V₀ < V₁ < ⋯ < V₂ₙ = ℂ²ⁿ` that
are lowered by a nilpotent operator with two Jordan blocks of size `n`. The plane `ℂ²` is the image
of `ℂ²ⁿ` under the map that identifies the `n` vectors of each Jordan chain, and every step of a
flag gives a line of this plane, a point of the two-sphere. The `2n` points of a flag are antipodal
in the pairs of some crossingless matching. This describes the Springer fibre as a union of products
of two-spheres, and the antipodal map at every second point turns it into Khovanov's space `S̃`,
where the points of a pair are equal.

## Main definitions

* `Published3.springerLine V i`: the line of `ℂ²` of the step from `Vᵢ` to `Vᵢ₊₁`.
* `Published3.linePoint l`: the point of the two-sphere that corresponds to a line of `ℂ²`.
* `Published3.springerAntidiagonalHomeomorph n`: the homeomorphism of the Springer fibre with the
  sequences of points that are antipodal in the pairs of some crossingless matching.
* `Published3.antidiagonalHomeomorph n`: the homeomorphism of that space with `S̃`.
* `Published3.springerDiagonalHomeomorph n`: the homeomorphism of the Springer fibre with `S̃`.
-/

noncomputable section

open Khovanov Khovanov.SpringerFibre

namespace Published3

variable {n : ℕ}

/-- The line of `ℂ²` that belongs to the step from `Vᵢ` to `Vᵢ₊₁` of a flag `V` of the `(n, n)`
Springer fibre, for `i = 0, …, 2n - 1`: the image of the orthogonal complement of `Vᵢ` in `Vᵢ₊₁`
under the linear map `ℂ²ⁿ → ℂ²` that sends each vector `e (b, j)` of the two Jordan chains, `b = 0`
and `b = 1`, to the basis vector `e b`.

See more: cautis-kamnitzer-knot-homology-derived p.7 -/
def springerLine (V : SpringerFibre (twoBlockNilpotent n)) (i : Fin (2 * n)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  (V.space (i + 1) ⊓ (V.space i)ᗮ).map (eval n)

/-- The point of the unit sphere of `ℝ³` that corresponds to a line of `ℂ²`, a point of the complex
projective line: `(2 Re P₀₁, 2 Im P₀₁, P₀₀ - P₁₁)` for the matrix `P` of the orthogonal projection
onto the line. For the line of a unit vector `(v₀, v₁)` it is `(2 Re v₀ v̄₁, 2 Im v₀ v̄₁, |v₀|² -
|v₁|²)`, and orthogonal lines have antipodal points. The subspaces of dimension `0` and `2` have the
value `0`.

See more: standard textbooks -/
def linePoint (l : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) : EuclideanSpace ℝ (Fin 3) :=
  let P : Fin 2 → Fin 2 → ℂ := fun i j => l.starProjection (EuclideanSpace.single j 1) i
  WithLp.toLp 2 ![2 * (P 0 1).re, 2 * (P 0 1).im, (P 0 0).re - (P 1 1).re]

/-- The homeomorphism of the `(n, n)` Springer fibre with the space of the sequences of `2n` points
of the two-sphere that are antipodal in the pairs of some crossingless matching. The points of a
flag are its lines `springerLine V i`.

See more: abouzaid-smith-khovanov-homology-floer p.29
See more: cautis-kamnitzer-knot-homology-derived p.7 -/
def springerAntidiagonalHomeomorph (n : ℕ) :
    SpringerFibre (twoBlockNilpotent n) ≃ₜ sphereAntidiagonals n :=
  IsHomeomorph.homeomorph
    (fun V => ⟨fun i => ⟨linePoint (springerLine V i), (lineHomeomorphSphere (lineAt V i)).2⟩,
      lineAt_mem_sphereAntidiagonals V⟩)
    (isHomeomorph_points fun _ _ => rfl)

/-- The homeomorphism with Khovanov's space `S̃`, in which the points of the pairs of some
crossingless matching are equal, of the space in which they are antipodal. It applies the antipodal
map to every second of the `2n` points, beginning with the second one: the two points of a pair have
numbers of different parity.

See more: standard textbooks -/
def antidiagonalHomeomorph (n : ℕ) : sphereAntidiagonals n ≃ₜ sphereDiagonals n :=
  (Homeomorph.piCongrRight fun i : Fin (2 * n) =>
    if Even (i : ℕ) then Homeomorph.refl _ else Homeomorph.neg _).subtype fun x => by
    simp only [sphereAntidiagonals, sphereDiagonals, matchingDiagonals, Set.mem_iUnion,
      Set.mem_univ, exists_true_left]
    refine exists_congr fun a => forall_congr' fun i => ?_
    have h := even_partner_iff a i
    by_cases hi : Even (i : ℕ) <;> simp [hi, h, neg_eq_iff_eq_neg]

/-- The homeomorphism of the `(n, n)` Springer fibre with Khovanov's space `S̃`, the sequences of
`2n` points of the two-sphere that are equal in the pairs of some crossingless matching. The `i`-th
point of a flag is its line `springerLine V i` as a point of the sphere for even `i`, and the
antipodal point for odd `i`.

See more: khovanov-crossingless-matchings-cohomology p.4 -/
def springerDiagonalHomeomorph (n : ℕ) :
    SpringerFibre (twoBlockNilpotent n) ≃ₜ sphereDiagonals n :=
  (springerAntidiagonalHomeomorph n).trans (antidiagonalHomeomorph n)

end Published3
