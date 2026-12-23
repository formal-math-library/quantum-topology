/-
Atlases of principal bundles, and the vector bundle associated to an orthogonal representation.
-/
import Canon.Topology.OrthonormalFrameBundle.Rotate
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.VectorBundle.Basic

/-!
# The vector bundle associated to a principal bundle

A principal `G`-bundle is a fibre bundle with fibre `G` whose changes of charts are left
translations.  The elements of `G` by which they translate are the transition functions.  A
homomorphism from `G` to `O(n)` turns them into the transition functions of a vector bundle with an
inner product, and the points of the principal bundle into orthonormal frames of that bundle.

## Main definitions

* `Published3.PrincipalAtlas G proj ι`: an atlas of a principal `G`-bundle.
* `Published3.PrincipalAtlas.transition`: its transition functions.
* `Published3.PrincipalAtlas.associatedBundle`: the associated vector bundle.
* `Published3.PrincipalAtlas.frame`: the frames given by the points of the principal bundle.
-/

namespace Published3

open Bundle

/-- An **atlas of a principal `G`-bundle** `proj : P → B`: local trivialisations with fibre `G`,
over open sets that cover `B`, such that any two of them differ over each point of `B` by a left
translation of `G`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.97.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §6.2; Michor, Topics in
Differential Geometry; Freed, Differential geometry, Definition 9.33
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.93.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §6.2; Michor, Topics in
Differential Geometry; Freed, Differential geometry, Definition 9.33
Convention: one of the charts around each point is chosen, as in Mathlib's vector bundle cores. -/
structure PrincipalAtlas (G : Type*) [Group G] [TopologicalSpace G] {P B : Type*}
    [TopologicalSpace P] [TopologicalSpace B] (proj : P → B) (ι : Type*) where
  /-- The charts. -/
  chart : ι → Trivialization G proj
  /-- The chosen chart around a point of the base. -/
  indexAt : B → ι
  /-- The chosen chart is defined over the point. -/
  mem_baseSet_at (b : B) : b ∈ (chart (indexAt b)).baseSet
  /-- The changes of charts are left translations. -/
  coordChange_eq_mul {i j : ι} {b : B} (hi : b ∈ (chart i).baseSet) (hj : b ∈ (chart j).baseSet)
    (g : G) : (chart i).coordChange (chart j) b g = (chart i).coordChange (chart j) b 1 * g

namespace PrincipalAtlas

variable {G : Type*} [Group G] [TopologicalSpace G] {P B : Type*} [TopologicalSpace P]
  [TopologicalSpace B] {proj : P → B} {ι : Type*} (A : PrincipalAtlas G proj ι)

/-- The **transition function** from the chart `i` to the chart `j`: over the point `b` the
coordinate of a point in the chart `j` is `transition i j b` times its coordinate in the chart `i`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.98.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §6.2; Michor, Topics in
Differential Geometry; Freed, Differential geometry, Definition 9.33
Convention: only its values at the points over which both charts are defined have a meaning. -/
def transition (i j : ι) (b : B) : G :=
  (A.chart i).coordChange (A.chart j) b 1

/-- The cocycle condition. -/
theorem transition_mul {A : PrincipalAtlas G proj ι} {i j k : ι} {b : B}
    (hi : b ∈ (A.chart i).baseSet) (hj : b ∈ (A.chart j).baseSet) (hk : b ∈ (A.chart k).baseSet) :
    A.transition j k b * A.transition i j b = A.transition i k b := by
  rw [transition, transition, ← A.coordChange_eq_mul hj hk,
    Trivialization.coordChange_coordChange _ _ _ hi hj, transition]

/-- The transition functions are continuous. -/
theorem continuousOn_transition (i j : ι) :
    ContinuousOn (A.transition i j) ((A.chart i).baseSet ∩ (A.chart j).baseSet) := by
  have h : Set.MapsTo (fun b : B => (A.chart i).toOpenPartialHomeomorph.symm (b, (1 : G)))
      ((A.chart i).baseSet ∩ (A.chart j).baseSet) (A.chart j).source := fun b hb => by
    rw [(A.chart j).mem_source, (A.chart i).proj_symm_apply' hb.1]
    exact hb.2
  exact continuous_snd.comp_continuousOn ((A.chart j).toOpenPartialHomeomorph.continuousOn.comp
    ((A.chart i).continuousOn_symm_prodMk_left.mono Set.inter_subset_left) h)

variable {n : ℕ} (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)

/-- The **associated vector bundle** of a continuous homomorphism `ρ : G → O(n)`: the vector bundle
with fibre `ℝⁿ` over `B` which has charts over the same open sets as the principal bundle and the
matrices `ρ(g)` as transition functions, where `g` runs through the transition functions of the
principal bundle.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.98.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §6.2; Michor, Topics in
Differential Geometry; Freed, Differential geometry, Definition 9.33
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.99.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §6.2; Michor, Topics in
Differential Geometry; Freed, Differential geometry, Definition 9.33 -/
noncomputable def associatedBundle : VectorBundleCore ℝ B (EuclideanSpace ℝ (Fin n)) ι where
  baseSet i := (A.chart i).baseSet
  isOpen_baseSet i := (A.chart i).open_baseSet
  indexAt := A.indexAt
  mem_baseSet_at := A.mem_baseSet_at
  coordChange i j b := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (ρ (A.transition i j b))
  coordChange_self i b hb v := by
    rw [transition, Trivialization.coordChange_same_apply _ hb, map_one]
    simp
  continuousOn_coordChange i j := by
    have h : Continuous (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) :=
      LinearMap.continuous_of_finiteDimensional
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
    exact h.comp_continuousOn ((continuous_subtype_val.comp ρ.continuous_toFun).comp_continuousOn
      (A.continuousOn_transition i j))
  coordChange_comp i j k b hb v := by
    rw [← transition_mul hb.1.1 hb.1.2 hb.2, map_mul]
    exact (DFunLike.congr_fun (map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
      (ρ (A.transition j k b) : Matrix (Fin n) (Fin n) ℝ) (ρ (A.transition i j b))) v).symm

/-- The fibres of the associated vector bundle are normed spaces: the changes of charts are
isometries. -/
noncomputable instance (b : B) : NormedAddCommGroup ((A.associatedBundle ρ).Fiber b) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin n)))

/-- The inner product on the fibres of the associated vector bundle. -/
noncomputable instance (b : B) : InnerProductSpace ℝ ((A.associatedBundle ρ).Fiber b) :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin n)))

/-- The **orthonormal frame** of the associated vector bundle given by a point `p` of the principal
bundle: in a chart in which `p` has the coordinate `g`, it consists of the columns of the matrix
`ρ(g)`.

Original citation: Kobayashi, Nomizu, Foundations of Differential Geometry I.
See more: Freed, Bordism: old and new; Michor, Topics in Differential Geometry -/
noncomputable def frame (p : P) : OrthonormalFrameB n (A.associatedBundle ρ).Fiber :=
  .mk (proj p) (precompBasis (ρ (A.chart (A.indexAt (proj p)) p).2)
    (EuclideanSpace.basisFun (Fin n) ℝ))

end PrincipalAtlas

end Published3
