import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Labelled discs in a surface

The skein category of a surface has as objects the finite families of small oriented discs in that
surface, each disc being coloured by an object of the colouring category. Here we define these
families.

## Main definitions

* `SurfaceLabeling ori C`: a finite family of open discs with disjoint images, embedded in the
  surface so as to respect the orientation `ori`, together with a label in `C` for every disc.
* `SurfaceLabeling.axis`: the union in the surface of the horizontal diameters of all the discs,
  which is where ribbons end.
-/

open Set Metric
open scoped Topology ContDiff Manifold

noncomputable section

namespace SurfaceLabeling

/-- The model disc `𝔻`: the open unit ball of `ℝ²`, regarded as an open submanifold. It is the
common source of the parametrisations in a labeling. -/
abbrev Disc :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩

/-- The standard orientation of `ℝ²`, restricted to `𝔻` by pulling it back along the
inclusion. -/
def discOrientation :
    Manifold.Orientation (𝓡 2) Disc :=
  (Manifold.Orientation.euclidean 2).comap
    Subtype.val contMDiff_subtype_val fun _ ↦ by
      -- including an open subset has identity derivative
      rewrite [Manifold.mfderiv_opens_subtype_val]
      refine ⟨fun _ _ heq ↦ heq, fun w ↦ ⟨w, rfl⟩⟩

end SurfaceLabeling

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- A labeling by `C` of a smooth surface `M` oriented by `ori`: finitely many smooth embeddings
of `𝔻` into `M`, preserving orientation and with pairwise disjoint images, and for each of them an
element of `C`.

The source takes as colours the objects of a ribbon category whose unit is simple. The definition
makes no use of that structure, so `C` can be any type.
See more: gjs-finiteness-skein-modules p.15 -/
structure SurfaceLabeling
    (ori : Manifold.Orientation (𝓡 2) M)
    (C : Type*) where
  /-- How many discs there are. -/
  n : ℕ
  /-- The map `x k` parametrising the disc of index `k`. -/
  disc (k : Fin n) : SurfaceLabeling.Disc → M
  /-- The colour `V k` in `C` of the disc of index `k`. -/
  label (k : Fin n) : C
  /-- The parametrisations are smooth. -/
  contMDiff (i : Fin n) : ContMDiff (𝓡 2) (𝓡 2) ∞ (disc i)
  /-- The parametrisations are topological embeddings. -/
  isEmbedding (i : Fin n) : Topology.IsEmbedding (disc i)
  /-- The parametrisations have invertible derivative everywhere, and carry the orientation of `𝔻`
  to that of the surface. -/
  isPreserving (i : Fin n) : SurfaceLabeling.discOrientation.Preserves ori (disc i)
  /-- Two different discs have disjoint images. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (range (disc i)) (range (disc j))

namespace SurfaceLabeling

variable {ori : Manifold.Orientation (𝓡 2) M}
  {C : Type*} (L : SurfaceLabeling ori C)

/-- The arc `x⃗ k` in the surface: what the disc of index `k` makes of the horizontal diameter
of `𝔻`. -/
def discAxis (k : Fin L.n) : Set M :=
  L.disc k '' {p | (p : EuclideanSpace ℝ (Fin 2)) 1 = 0}

/-- All the arcs `x⃗ k` of a labeling `L` taken together, as a subset `L⃗` of the surface.
See more: gjs-finiteness-skein-modules p.15 -/
def axis : Set M := ⋃ i, L.discAxis i

end SurfaceLabeling
