/-
Families of almost complex structures over the rectangles of all conformal structures.
-/
import Canon.Published5.RectangleEnds

/-!
# Families over rectangles

Holomorphic rectangles are counted for an almost complex structure of the symmetric product that
depends on the height of the rectangle and on the point of the rectangle.  Near each of the four
vertices it is the path of structures that counts the disks between the two tori that meet there.
When a rectangle becomes very tall or very flat it breaks into two triangles, and for such
rectangles the structures are put together from those that count triangles.

## Main definition

* `Published5.IsRectangleFamily a B V g P K J`: the structures `J` over the rectangles are smooth,
  nearly symmetric and compatible with the paths `P` over strips and the families `K` over
  triangles.
-/

open scoped Manifold ContDiff Topology
open Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace Published5

/-- The closed unit disk without the vertices of the rectangle, for each height. -/
def puncturedRectangles : Set (ℝ × ℂ) :=
  {p | 0 < p.1 ∧ ‖p.2‖ ≤ 1 ∧ p.2 ∉ ({-Complex.I, -1, fourthVertex p.1, Complex.I} : Set ℂ)}

/-- The first coordinate `s ∈ [0, 1]` for a conformal identification of the disk with the strip
`[0, 1] × ℝ` that carries `-i` to the lower end.  In the coordinate `i (1 + i z) / (1 - i z)` of the
upper half plane the other end is the point `-b`; for `b = 0` it is `i`, and the coordinate is
`stripCoordinate`. -/
def endCoordinate (b : ℝ) (z : ℂ) : ℝ :=
  Complex.arg (Complex.I * (1 + Complex.I * z) / (1 - Complex.I * z) + b) / Real.pi

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The structures `J h z` on `Sym^d(S)` are a *family of nearly symmetric structures over the
rectangles* for the four families `a 0`, …, `a 3` of curves, compatible with the paths `P i j` over
strips and the families `K i j l` over triangles.  Here `h > 0` is the height of the rectangle and
`z` a point of it.

* The marked points `B` meet every region that the four families of curves cut out.
* Away from the vertices `J` is smooth in `h`, in `z` and in the point of `Sym^d(S)`.
* Each `J h z` is `(j, η, V)`-nearly symmetric for every two of the four families of curves.
* Near the vertex between the edges of `a i` and `a j`, where `i < j`, it is the path `P i j`, read
  in the first coordinate of a conformal identification with a strip that has this vertex as an end
  and `s = 1` on the edge of `a i`.  The identification is one of the whole rectangle and depends
  smoothly on `h`; the neighbourhoods of the vertex have the same size for all heights near a given
  one.
* `K i j l` is a family over the triangles of `a i`, `a j`, `a l`, with the paths at its vertices.
* A tall rectangle is the strip `[0, 1] × ℝ` with two marked points on one edge that are far apart.
  But for a bounded distance from these points, `J` is the family of the lower triangle below the
  upper point, and that of the upper triangle, moved up, above the lower point.  So the two halves
  of the rectangle are parts of two triangles.
* For a flat rectangle the same holds after the quarter turn `z ↦ i z` of the disk.

See more: ozsvath-szabo-holomorphic-disks p.75 ; ozsvath-szabo-holomorphic-disks p.65
Convention: the halves of a long rectangle are identified with parts of triangles by translations of the strip with its marked points, where the source translates the rectangle `[0, 1] × [-T, T]`; the vertices are `-i`, `-1`, `fourthVertex h`, `i`, with the paths `P 0 1`, `P 1 2`, `P 2 3`, `P 0 3`. -/
structure IsRectangleFamily (a : Fin 4 → Fin d → Set S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (P : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (J : ℝ → ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : Prop where
  /-- The marked points meet every region of the four families of curves. -/
  meetsEveryRegion : MeetsEveryRegion (Fin.append (a 0) (a 1)) (Fin.append (a 2) (a 3)) B
  /-- The family is smooth away from the vertices. -/
  contMDiffOn : ContMDiffOn ((𝓘(ℝ, ℝ × ℂ)).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
    (fun p : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨p.2.1, J p.1.1 p.1.2 p.2.1 p.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
    (puncturedRectangles ×ˢ Set.univ)
  /-- Its structures are nearly symmetric for each two of the four families of curves. -/
  isNearlySymmetric : ∀ p ∈ puncturedRectangles, ∀ i j,
    IsNearlySymmetric (a i) (a j) B V g (J p.1 p.2)
  /-- Near the four vertices it is given by the paths. -/
  eq_path : ∃ b : Fin 4 → ℝ → ℝ, (∀ k, ContDiffOn ℝ ∞ (b k) (Set.Ioi 0)) ∧
    ∀ h₀ > 0, ∃ T, ∀ᶠ h in 𝓝 h₀, ∀ z, (h, z) ∈ puncturedRectangles →
      (z ∈ incomingEnd T → J h z = P 0 1 (endCoordinate (b 0 h) z)) ∧
      (Complex.I * z ∈ incomingEnd T → J h z = P 1 2 (endCoordinate (b 1 h) (Complex.I * z))) ∧
      (vertexTurn h z ∈ incomingEnd T →
        J h z = P 2 3 (endCoordinate (b 2 h) (vertexTurn h z))) ∧
      (-z ∈ incomingEnd T → J h z = P 0 3 (1 - endCoordinate (b 3 h) (-z)))
  /-- The families over triangles have the paths at their vertices. -/
  isTriangleFamily : ∀ i j l, i < j → j < l →
    ∃ T, IsTriangleFamily (a i) (a j) (a l) B V g (P i j) (P j l) (P i l) T (K i j l)
  /-- Tall rectangles have the structures of two triangles. -/
  eq_tall : ∃ T, ∀ᶠ h in atTop, ∀ z, (h, z) ∈ puncturedRectangles →
    (moveDown h z ∈ incomingEnd T → J h z = K 0 1 2 z) ∧
    (z ∈ outgoingEnd T → J h z = K 0 2 3 (moveDown h z))
  /-- Flat rectangles have the structures of the two other triangles. -/
  eq_flat : ∃ T, ∀ᶠ h in 𝓝[>] 0, ∀ z, (h, z) ∈ puncturedRectangles →
    (Complex.I * z ∈ incomingEnd T →
      J h z = K 1 2 3 (moveDown (-dualHeight h) (Complex.I * z))) ∧
    (moveDown (-dualHeight h) (Complex.I * z) ∈ outgoingEnd T → J h z = K 0 1 3 z)

end Published5

end
