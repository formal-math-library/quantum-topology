/-
Capped gropes in a smooth 4-manifold.
-/
import Canon.TopologicalFour.Tower.FramedPiece

/-!
# Capped gropes

A capped grope of height `n` has `n` stages of surfaces of positive genus, each piece attached to
a curve of the stage below, and on the curves of the top surfaces a stage of caps: immersed discs,
which may meet themselves and one another but miss the body.

## Main definitions

* `TopologicalFour.GropeStages M n`: the stages of a capped grope, without a condition at the
  boundary of `M`.
* `TopologicalFour.CappedGrope M n`: capped gropes of height `n` in `M`.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace TopologicalFour

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The **stages of a capped grope of height `n`** in `M`, thickened, possibly with several
components: finite families of framed pieces in the stages `0, …, n`, at least one, of positive
genus in the stages below `n` and discs, the caps, in stage `n`.  The pieces of a stage correspond
to the curves of the stage before and are attached to them.  Blocks of the surface stages are
embedded, and meet other blocks only along attaching regions; the caps may be plumbed to
themselves and to each other.  Nothing is said about where the first stage is attached.

See more: cot-knot-concordance-whitney p.54
Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Powell, Ray, Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209, Section 4.3, (1) and (2)
Convention: the grope is given with its thickening and framings; several components with disjoint bodies form one capped grope, whose caps may meet; height `0` means a family of plumbed discs. -/
structure GropeStages [IsManifold (𝓡∂ 4) ∞ M] (n : ℕ) where
  /-- The indices of the pieces of each stage. -/
  Index : Fin (n + 1) → Type
  /-- Each stage is finite. -/
  finite_index : ∀ j, Finite (Index j)
  /-- There is a first stage piece. -/
  nonempty_index : Nonempty (Index 0)
  /-- The pieces. -/
  piece : ∀ j, Index j → FramedPiece M
  /-- The surfaces have positive genus. -/
  genus_pos : ∀ (j : Fin n) (i : Index j.castSucc), 0 < (piece j.castSucc i).genus
  /-- The caps are discs. -/
  genus_cap : ∀ i, (piece (Fin.last n) i).genus = 0
  /-- The pieces of a stage correspond to the curves of the stage before. -/
  child : ∀ j : Fin n,
    (Σ i : Index j.castSucc, Fin (piece j.castSucc i).genus × Bool) ≃ Index j.succ
  /-- Each piece is attached to its curve. -/
  isAttachedAlong : ∀ (j : Fin n) (c : Σ i, Fin (piece j.castSucc i).genus × Bool),
    (piece j.succ (child j c)).IsAttachedAlong (piece j.castSucc c.1) c.2
  /-- The blocks of the surface stages are embedded. -/
  injOn_tube : ∀ (j : Fin n) (i : Index j.castSucc),
    InjOn (piece j.castSucc i).tube (piece j.castSucc i).blockDomain
  /-- A surface block meets only the blocks attached to it and the one it is attached to. -/
  disjoint_block : ∀ p q : Σ j, Index j, p ≠ q → ¬(p.1 = Fin.last n ∧ q.1 = Fin.last n) →
    (∀ (j : Fin n) c, ¬(p = ⟨j.castSucc, c.1⟩ ∧ q = ⟨j.succ, child j c⟩) ∧
      ¬(q = ⟨j.castSucc, c.1⟩ ∧ p = ⟨j.succ, child j c⟩)) →
    Disjoint (piece p.1 p.2).block (piece q.1 q.2).block
  /-- The plumbings of the caps. -/
  plumbing : Plumbing fun i => (piece (Fin.last n) i).tube

/-- A **capped grope of height `n`** in `M`: the stages of a capped grope, embedded properly,
that is, the pieces of stage `0` meet the boundary of `M` exactly in their boundary and the
others miss it.

See more: cot-knot-concordance-whitney p.54
Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Powell, Ray, Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209, Section 4.3, (1) and (2)
Convention: a grope bounded by framed circles in the boundary of the manifold; one attached elsewhere is given by its stages alone. -/
structure CappedGrope [IsManifold (𝓡∂ 4) ∞ M] (n : ℕ) extends GropeStages M n where
  /-- The first stage meets the boundary of the manifold exactly in its boundary. -/
  preimage_boundary : ∀ i : Index 0,
    (piece 0 i).tube ⁻¹' (𝓡∂ 4).boundary M =
      (𝓡∂ 2).boundary (piece 0 i).carrier ×ˢ univ
  /-- The later stages miss the boundary of the manifold. -/
  disjoint_boundary : ∀ p : Σ j, Index j, p.1 ≠ 0 →
    Disjoint (piece p.1 p.2).block ((𝓡∂ 4).boundary M)

namespace GropeStages

variable {M} [IsManifold (𝓡∂ 4) ∞ M] {n : ℕ} (G : GropeStages M n)

/-- The caps of a capped grope. -/
def cap : G.Index (Fin.last n) → FramedPiece M := G.piece (Fin.last n)

/-- The body of a capped grope: the union of the blocks of the surface stages. -/
def body : Set M := ⋃ (j : Fin n) (i : G.Index j.castSucc), (G.piece j.castSucc i).block

/-- The thickened capped grope: the union of all blocks. -/
def thickening : Set M := ⋃ (j : Fin (n + 1)) (i : G.Index j), (G.piece j i).block

/-- The attaching region of a capped grope: those of the pieces of stage `0`. -/
def attachingRegion : Set M := ⋃ i : G.Index 0, (G.piece 0 i).attachingRegion

end GropeStages

end TopologicalFour
