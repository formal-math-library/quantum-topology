/-
Towers of capped gropes and disc blocks, finite and infinite.
-/
import Canon.TopologicalFour.Tower.CappedGrope
import Canon.TopologicalFour.Tower.DiscStage
import Canon.TopologicalFour.Tower.EndCompactification
import Mathlib.Data.ENat.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Towers

A storey consists of stages of surfaces followed by a stage of disc blocks.  In a tower the
first stage of each further storey is attached along the tip regions of the disc blocks of the
storey below.  A capped tower has discs on the tip regions of its last storey.  An infinite tower
is convergent when the numbers of surface stages of its storeys grow fast enough for its frontier
to shrink, and it is embedded with its compactification when its closure adds one point for each
end.

## Main definitions

* `TopologicalFour.Tower M N`: towers of `N ≤ ∞` storeys in `M`.
* `TopologicalFour.Tower.IsConvergent T`: the infinite tower `T` is convergent.
* `TopologicalFour.Tower.HasEndClosure T`: the closure of `T` is its end-point compactification.
* `TopologicalFour.CappedTower M n`: capped towers of `n + 1` storeys.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace TopologicalFour

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

variable {M} in
/-- The thickened stages of a grope with the corners rounded at the plumbed squares. -/
def GropeStages.roundedThickening {n : ℕ} (G : GropeStages M n) : Set M :=
  G.body ∪ G.plumbing.thickening

/-- A **tower of `N` storeys** in `M`, `N ≤ ∞`, thickened.  Each storey has at least one stage of
surfaces and then a stage of disc blocks.  The first stage pieces of a further storey correspond
to the plumbings of the disc blocks of the storey below and are attached along their tip regions,
consecutive storeys meet only there and other storeys are disjoint.  The tower meets the boundary
of `M` exactly in the boundary of its first stage, and is locally finite.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Powell, Ray, Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209, Section 4.3, (3) and (4); Cha, Powell, Casson towers and slice links,
arXiv:1411.1621
See more: standard textbooks
Convention: the tower is embedded in `M` with its thickening, corners rounded, and may have several components; every storey starts with surfaces and ends with disc blocks, which have at least one plumbing each; storeys are numbered from `0`. -/
structure Tower (N : ℕ∞) where
  /-- There is a storey. -/
  pos : 0 < N
  /-- The number of surface stages of each storey. -/
  height : ℕ → ℕ
  /-- Each storey has a stage of surfaces. -/
  one_le_height : ∀ j : ℕ, (j : ℕ∞) < N → 1 ≤ height j
  /-- The storeys. -/
  storey : ∀ j : ℕ, (j : ℕ∞) < N → GropeStages M (height j)
  /-- The last stage of each storey consists of disc blocks. -/
  isDiscStage : ∀ (j : ℕ) h, (storey j h).plumbing.IsDiscStage
  /-- The rounded corners miss the surface stages. -/
  disjoint_corner : ∀ (j : ℕ) h k, Disjoint ((storey j h).plumbing.corner k) (storey j h).body
  /-- The first stage of the next storey corresponds to the tip regions. -/
  tip : ∀ (j : ℕ) h h', Fin (storey j h).plumbing.count ≃ (storey (j + 1) h').Index 0
  /-- The next storey is attached along the tip regions. -/
  isAttachedAtTip : ∀ (j : ℕ) h h' k,
    ((storey (j + 1) h').piece 0 (tip j h h' k)).IsAttachedAtTip (storey j h).plumbing k
  /-- Consecutive storeys meet only in the tip regions. -/
  inter_succ : ∀ (j : ℕ) h h', (storey j h).roundedThickening ∩
    (storey (j + 1) h').roundedThickening = (storey (j + 1) h').attachingRegion
  /-- Other storeys are disjoint. -/
  disjoint_storey : ∀ (j l : ℕ) h h', j + 2 ≤ l →
    Disjoint (storey j h).roundedThickening (storey l h').roundedThickening
  /-- The first stage meets the boundary of the manifold exactly in its boundary. -/
  preimage_boundary : ∀ h i, ((storey 0 h).piece 0 i).tube ⁻¹' (𝓡∂ 4).boundary M =
    (𝓡∂ 2).boundary ((storey 0 h).piece 0 i).carrier ×ˢ univ
  /-- The later stages miss the boundary of the manifold. -/
  disjoint_boundary : ∀ (j : ℕ) h (p : Σ l, (storey j h).Index l),
    (j ≠ 0 ∨ p.1 ≠ 0) → Disjoint ((storey j h).piece p.1 p.2).block ((𝓡∂ 4).boundary M)
  /-- The rounded corners miss the boundary of the manifold. -/
  disjoint_corner_boundary : ∀ (j : ℕ) h k,
    Disjoint ((storey j h).plumbing.corner k) ((𝓡∂ 4).boundary M)
  /-- Each point of the tower has a neighbourhood that meets finitely many storeys only. -/
  locallyFinite : ∀ (j : ℕ) h, ∀ x ∈ (storey j h).roundedThickening, ∃ U ∈ 𝓝 x,
    {l : ℕ | ∃ h', ((storey l h').roundedThickening ∩ U).Nonempty}.Finite

namespace Tower

variable {M} {N : ℕ∞}

/-- The union of the thickened storeys of a tower. -/
def thickening (T : Tower M N) : Set M :=
  ⋃ (j : ℕ) (h : (j : ℕ∞) < N), (T.storey j h).roundedThickening

/-- The attaching region of a tower: that of its first storey. -/
def attachingRegion (T : Tower M N) : Set M := (T.storey 0 T.pos).attachingRegion

/-- An infinite tower is **convergent** when the series `∑ L j / 2 ^ j` diverges, where `L j` is
the number of surface stages of the storey `j`.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Powell, Ray, Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209, Theorem 5.4 (2)
See more: standard textbooks
Convention: storeys are numbered from `0`; a shift of the numbering does not change the condition. -/
def IsConvergent (T : Tower M ⊤) : Prop :=
  ¬ Summable fun j : ℕ => (T.height j : ℝ) / 2 ^ j

/-- An infinite tower is **embedded with its end-point compactification**: the inclusion of the
tower in `M` extends to a homeomorphism of its end-point compactification onto the closure of the
tower.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Guilbault, Ends, shapes, and boundaries in manifold topology and geometric group theory,
arXiv:1210.6741
See more: standard textbooks
Convention: the compactified tower is taken inside `M`, as the closure of the thickened tower; it may have finitely many components. -/
def HasEndClosure (T : Tower M ⊤) : Prop :=
  ∃ h : EndCompactification T.thickening ≃ₜ closure T.thickening,
    ∀ x : T.thickening, (h (EndCompactification.of x) : M) = x

end Tower

/-- A **capped tower of `n + 1` storeys** in `M`: a tower with a disc, the cap, attached along
each tip region of the last storey.  The caps miss the other storeys and the boundary of `M` and
may be plumbed to themselves and to each other.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Powell, Ray, Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209, Section 4.3, (3) and (4); Cha, Powell, Casson towers and slice links,
arXiv:1411.1621
See more: standard textbooks
Convention: the caps meet the last storey in their attaching regions only. -/
structure CappedTower (n : ℕ) extends Tower M (n + 1 : ℕ) where
  /-- The caps, one for each plumbing of the last disc stage. -/
  cap : Fin (storey n (ENat.natCast_lt_natCast.2 n.lt_succ_self)).plumbing.count → FramedPiece M
  /-- The caps are discs. -/
  genus_cap : ∀ k, (cap k).genus = 0
  /-- The caps are attached along the tip regions. -/
  cap_isAttachedAtTip : ∀ k,
    (cap k).IsAttachedAtTip (storey n (ENat.natCast_lt_natCast.2 n.lt_succ_self)).plumbing k
  /-- A cap meets the last storey only in its attaching region. -/
  cap_inter : ∀ k, (cap k).block ∩
    (storey n (ENat.natCast_lt_natCast.2 n.lt_succ_self)).roundedThickening = (cap k).attachingRegion
  /-- The caps miss the other storeys. -/
  disjoint_cap_storey : ∀ k (j : ℕ) h, j < n →
    Disjoint (cap k).block (storey j h).roundedThickening
  /-- The caps miss the boundary of the manifold. -/
  disjoint_cap_boundary : ∀ k, Disjoint (cap k).block ((𝓡∂ 4).boundary M)
  /-- The plumbings of the caps. -/
  capPlumbing : Plumbing fun k => (cap k).tube

end TopologicalFour
