import Canon.Topology.CWComplex.Classical.Skeleton
import Canon.Topology.Homotopy.HomotopyExtension
import Mathlib.Analysis.Convex.GaugeRescale

universe u

open Metric Set Topology

namespace EuclideanSpace

/-- The homeomorphism of the closed unit disk `Dⁿ` of `ℝⁿ` onto the sup-norm cube
`{x : Fin n → ℝ | ∀ i, |x i| ≤ 1}`, the domain of Mathlib's CW characteristic maps. It is the
radial rescaling `x ↦ (‖x‖₂ / ‖x‖_∞) x` (`gaugeRescale`), which carries the open disk onto the open
cube and the sphere `Sⁿ⁻¹` onto the boundary of the cube.

See more: Friedl, Algebraic topology I-VI, §36.1, second Definition (3).
Original citation: Milnor, Stasheff, Characteristic Classes, §6.
See more: Friedl, Algebraic topology I-VI, §36.1, second Definition, (3).
Catalogue: ht-def-characteristic-map. -/
noncomputable def diskCubeHomeomorph (n : ℕ) :
    closedUnitDisk n ≃ₜ closedBall (0 : Fin n → ℝ) 1 :=
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have h₀ : e ⁻¹' closedBall 0 1 ∈ nhds 0 :=
    e.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact closedBall_mem_nhds 0 one_pos)
  have hb : Bornology.IsVonNBounded ℝ (e ⁻¹' closedBall 0 1) :=
    NormedSpace.isVonNBounded_of_isBounded ℝ
      (e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1)).isBounded
  have hc : Convex ℝ (e ⁻¹' closedBall 0 1) := (convex_closedBall 0 1).linear_preimage e.toLinearMap
  let g := gaugeRescaleHomeomorph (closedBall 0 1) (e ⁻¹' closedBall 0 1) (convex_closedBall 0 1)
    (closedBall_mem_nhds 0 one_pos) (NormedSpace.isVonNBounded_closedBall ℝ _ 1) hc h₀ hb
  have himg : g '' closedBall 0 1 = e ⁻¹' closedBall 0 1 := by
    have := image_gaugeRescaleHomeomorph_closure
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (closedBall_mem_nhds 0 one_pos)
      (NormedSpace.isVonNBounded_closedBall ℝ _ 1) hc h₀ hb
    rwa [isClosed_closedBall.closure_eq,
      (isClosed_closedBall.preimage e.continuous).closure_eq] at this
  (g.trans e.toHomeomorph).subtype fun x => by
    change x ∈ closedBall 0 1 ↔ g x ∈ e ⁻¹' closedBall 0 1
    rw [← himg, g.injective.mem_set_image]

end EuclideanSpace

namespace Topology

variable {X : Type u} [TopologicalSpace X]

/-- A relative CW structure on `C` over `D` has the *colimit topology* when two conditions hold.
Write `Xⁿ = D ∪ ⋃ (m ≤ n), ēᵐ` for the relative skeleta, so `X⁻¹ = D`. First, a subset `B ⊆ C` is
closed as soon as `B ∩ D` is closed and, for every cell, the preimage of `B` under the
characteristic map is closed in the disk. Second, for every `n`, a subset `B ⊆ Xⁿ` is closed as
soon as `B ∩ Xⁿ⁻¹` is closed and the preimage of `B` under every `n`-cell is closed in the disk.
With these conditions a Mathlib `RelCWComplex C D` is a *relative CW complex* `(C, D)` of the
sources: `C` is the union of the closed skeleta `D = X⁻¹ ⊂ X⁰ ⊂ X¹ ⊂ ⋯`, the topology of each `Xⁿ`
is that of the pushout adjoining the `n`-cells to `Xⁿ⁻¹` (second condition), and a set is closed
iff it meets `D` and every closed cell in a closed set, as in the colimit (first condition). The
skeleta are explicit sets, not Mathlib's `skeletonLT`, which needs `T2Space`. Both conditions hold
automatically when `X` is Hausdorff. If `D` is a CW complex, `(C, D)` is a CW pair.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.3.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, relative CW structure
(RCW1–RCW3); Miller, Lectures on Algebraic Topology, Definition 48.1; May, A Concise Course in
Algebraic Topology.
See more: May, A Concise Course in Algebraic Topology, Definition, §1(ii), unnumbered (p. 73).
Catalogue: ht-def-relative-cw-complex. -/
class RelCWComplex.ColimitTopology (C : Set X) {D : Set X} [RelCWComplex C D] : Prop where
  /-- A subset of `C` meeting `D` in a closed set, with closed preimages in every cell, is
  closed. -/
  isClosed_of_isClosed_preimage (B : Set X) (hBC : B ⊆ C) (hBD : IsClosed (B ∩ D))
    (hB : ∀ (n : ℕ) (i : cell C n), IsClosed (closedBall 0 1 ∩ map n i ⁻¹' B)) : IsClosed B
  /-- Skeleton by skeleton: a subset of `Xⁿ` meeting `Xⁿ⁻¹` in a closed set, with closed preimages
  in every `n`-cell, is closed. -/
  isClosed_of_isClosed_preimage_skeleton (n : ℕ) (B : Set X)
    (hBn : B ⊆ D ∪ ⋃ (m : ℕ) (_ : m ≤ n) (j : cell C m), closedCell m j)
    (hBD : IsClosed (B ∩ (D ∪ ⋃ (m : ℕ) (_ : m < n) (j : cell C m), closedCell m j)))
    (hB : ∀ i : cell C n, IsClosed (closedBall 0 1 ∩ map n i ⁻¹' B)) : IsClosed B

/-- `C` is *obtained from the closed subset `D` by adjoining `n`-cells* if `C` carries a relative CW
structure over `D`, in the sense of `RelCWComplex.ColimitTopology`, all of whose cells have
dimension `n`. That is, `C` is `D` with the cells `eᵢ = φᵢ(Dⁿ)` added, whose interiors are
disjoint from each other and from `D`, with `φᵢ` a homeomorphism from the interior of the disk
onto `eᵢ − D` and `φᵢ(Sⁿ⁻¹) ⊆ D`. Equivalently, `C` is the pushout of `D ← ⊔ Sⁿ⁻¹ → ⊔ Dⁿ` along
the attaching maps. The characteristic maps exist but are not part of the data. Adjoining `0`-cells
is a disjoint union with a discrete set, and adjoining no cells leaves `D`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.2.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition before CW
structure; Sossinsky, Topology-2; Achinger, Fundamental groups in algebraic geometry, Definition
2.1.2.
Catalogue: ht-def-adjoining-cells. -/
def IsObtainedByAdjoiningCells (n : ℕ) (C D : Set X) : Prop :=
  ∃ _ : RelCWComplex C D, (∀ m, m ≠ n → IsEmpty (RelCWComplex.cell C m)) ∧
    RelCWComplex.ColimitTopology C

/-- The *characteristic map* `Φ : Dⁿ → X` of the `n`-cell `i`, on the Euclidean disk `Dⁿ`: Mathlib's
`map n i` precomposed with the radial homeomorphism of `Dⁿ` onto the cube. It extends the
attaching map `Sⁿ⁻¹ → Xⁿ⁻¹`, has image the closed cell, and carries the open disk homeomorphically
onto the open cell.

See more: Friedl, Algebraic Topology I–VI, §36.1, second Definition (3); Miller, Lectures on Algebraic
Topology.
Original citation: Milnor, Stasheff, Characteristic Classes, §6.
See more: Friedl, Algebraic topology I-VI, §36.1, second Definition, (3); Druţu–Kapovich, Geometric
Group Theory; Miller, Lectures on Algebraic Topology.
Catalogue: ht-def-characteristic-map. -/
noncomputable def RelCWComplex.characteristicMap {C D : Set X} [RelCWComplex C D] (n : ℕ)
    (i : cell C n) : C(EuclideanSpace.closedUnitDisk n, X) where
  toFun x := map n i (EuclideanSpace.diskCubeHomeomorph n x)
  continuous_toFun :=
    (continuousOn n i).domRestrict.comp (EuclideanSpace.diskCubeHomeomorph n).continuous

/-- The *CW structure on the quotient `X/A`* of a CW pair `(X, A)`. It is a CW complex structure on
the cofiber `X/A` (`Set.Cofiber`, with `X/∅ = X₊`) whose `n`-cells are the `n`-cells of `X` not in
`A`, plus, in dimension `0`, one new cell, the point `A/A`. The characteristic map of the cell
coming from a cell `eᵅ` of `X − A` is that of `eᵅ` followed by the quotient map, so its attaching
map is `Sⁿ⁻¹ → Xⁿ⁻¹ → Xⁿ⁻¹/Aⁿ⁻¹`.

See more: Friedl, Algebraic Topology I–VI, Lemma 36.32 (3) and its footnote; Miller, Lectures on
Algebraic Topology.
Catalogue: ht-con-cw-structure-on-a-cw-quotient-x-a. -/
structure QuotientCWStructure (X : Type u) [TopologicalSpace X] [CWSpace X]
    (A : RelCWComplex.Subcomplex (univ : Set X)) where
  /-- The CW complex structure on `X/A`. -/
  [cwSpace : CWSpace (A : Set X).Cofiber]
  /-- The `n`-cells of `X/A` are those of `X − A`, and one more, `A/A`, when `n = 0`. -/
  cellEquiv (n : ℕ) : RelCWComplex.cell (univ : Set (A : Set X).Cofiber) n ≃
    {i : RelCWComplex.cell (univ : Set X) n // i ∉ A.I n} ⊕ PLift (n = 0)
  /-- A cell of `X − A` has as characteristic map in `X/A` its map in `X`, then `X → X/A`. -/
  map_inl (n : ℕ) (i : {i : RelCWComplex.cell (univ : Set X) n // i ∉ A.I n}) :
    ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, RelCWComplex.map n ((cellEquiv n).symm (.inl i)) x =
      Set.Cofiber.proj (A : Set X) (RelCWComplex.map n i.1 x)
  /-- The new `0`-cell is the point `A/A`. -/
  map_inr : RelCWComplex.map 0 ((cellEquiv 0).symm (.inr ⟨rfl⟩)) 0 = Set.Cofiber.pt (A : Set X)

end Topology
