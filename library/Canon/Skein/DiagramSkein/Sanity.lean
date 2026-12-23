/-
Tests for the notions of `Canon.Skein.DiagramSkein`.
-/
import Canon.Skein.DiagramSkein
import Canon.Skein.DiagramSkein.Witnesses.Circle
import Canon.Skein.DiagramSkein.Witnesses.FigureEight
import Canon.Skein.DiagramSkein.Witnesses.PuncturedPlane
import Canon.Skein.DiagramSkein.Witnesses.StretchedArc
import Canon.Skein.DiagramSkein.Witnesses.TwoArcs
import Canon.Skein.MarkedSkein.Sanity
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.SurfaceDiagram.Bigon
import Canon.Lemmas.SurfaceDiagram.Switch
import Canon.Lemmas.SurfaceDiagram.TripleGraphs
import Canon.Lemmas.Skein.Fibred.DiagramMap
import Canon.Lemmas.Skein.Fibred.Multicurve
import Canon.Surface.Multicurve

/-!
# Tests for the skein module of a marked surface and for multicurves

The examples live on the closed half-plane: round circles in its interior (trivial loops), one
parabola arc from the boundary to the boundary (a multicurve), and two parabola arcs that cross
once.  On the half-plane with a point removed, the circle about the puncture is an essential
loop and so a multicurve.  The general facts are proved in `Canon.Lemmas.SurfaceDiagram`, the
facts on the examples in the files of witnesses.  The mark of a crossing tells its two
smoothings apart: marking the other pair of opposite corners exchanges them
(`exists_switch_of_isKauffmanTriple`).

The last two sections tie the notions of this module to their relatives elsewhere in the
library: the multicurves of `Canon.Surface.Multicurve`, which are subsets of a surface without
marked points, and the skein module of `Canon.Skein.MarkedSkein`, which is presented by the
framed links of the thickened surface.
-/

namespace Skein.DiagramSkeinSanity

open scoped Manifold ContDiff Topology

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-! ### The two standard smoothings of the cross -/

/-- The rounded absolute value is the absolute value away from the origin. -/
theorem roundedAbs_eq_abs {u : ℝ} (h : 2 ≤ u * u) : roundedAbs u = |u| :=
  SurfaceDiagram.roundedAbs_eq_abs h

/-- The rounded absolute value is `1` at the origin, where the absolute value has its corner. -/
theorem roundedAbs_zero : roundedAbs 0 = 1 :=
  Parabolas.roundedAbs_zero

/-- The rounded absolute value is nowhere below `1`. -/
theorem one_le_roundedAbs (u : ℝ) : 1 ≤ roundedAbs u :=
  SurfaceDiagram.one_le_roundedAbs u

/-- Outside the disc of radius `2` the first smoothing is the pair of coordinate axes. -/
theorem mem_smoothingA_iff_of_notMem_ball {x : EuclideanSpace ℝ (Fin 2)}
    (h : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) :
    x ∈ smoothingA ↔ x 0 = 0 ∨ x 1 = 0 :=
  SurfaceDiagram.mem_smoothingA_iff_of_notMem_ball h

/-- Outside the disc of radius `2` the second smoothing is the pair of coordinate axes. -/
theorem mem_smoothingB_iff_of_notMem_ball {x : EuclideanSpace ℝ (Fin 2)}
    (h : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) :
    x ∈ smoothingB ↔ x 0 = 0 ∨ x 1 = 0 :=
  SurfaceDiagram.mem_smoothingB_iff_of_notMem_ball h

/-- The crossing point is removed by the first smoothing. -/
theorem zero_notMem_smoothingA : (0 : EuclideanSpace ℝ (Fin 2)) ∉ smoothingA :=
  SurfaceDiagram.zero_notMem_smoothingA

/-- The crossing point is removed by the second smoothing. -/
theorem zero_notMem_smoothingB : (0 : EuclideanSpace ℝ (Fin 2)) ∉ smoothingB :=
  SurfaceDiagram.zero_notMem_smoothingB

/-- The first smoothing stays in the closed second and fourth quadrants: it joins the first
quadrant to the third. -/
theorem smoothingA_subset : smoothingA ⊆ {x | x 0 * x 1 ≤ 0} :=
  SurfaceDiagram.smoothingA_subset

/-- The second smoothing stays in the closed first and third quadrants: it joins the second
quadrant to the fourth. -/
theorem smoothingB_subset : smoothingB ⊆ {x | 0 ≤ x 0 * x 1} :=
  SurfaceDiagram.smoothingB_subset

/-- The second smoothing passes through the point `(1/2, 1/2)` of the first quadrant. -/
theorem half_mem_smoothingB :
    (!₂[(1 : ℝ) / 2, (1 : ℝ) / 2] : EuclideanSpace ℝ (Fin 2)) ∈ smoothingB := by
  show |(1 : ℝ) / 2 + 1 / 2| = roundedAbs (1 / 2 - 1 / 2)
  rw [sub_self, Parabolas.roundedAbs_zero]
  norm_num

/-- The reflection in the second axis exchanges the two smoothings. -/
theorem mirrorPlane_preimage_smoothingA : mirrorPlane ⁻¹' smoothingA = smoothingB :=
  SurfaceDiagram.mirrorPlane_preimage_smoothingA

/-! ### Kauffman triples -/

/-- A link diagram has a Kauffman triple over it exactly when it has a crossing. -/
theorem exists_isKauffmanTriple_iff [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (D : SurfaceDiagram B) :
    (∃ DA DB : SurfaceDiagram B, D.IsKauffmanTriple DA DB) ↔ D.crossings.Nonempty :=
  ⟨fun ⟨_, _, h⟩ => h.crossings_nonempty, exists_isKauffmanTriple D⟩

/-- Each of the two smoothings of a Kauffman triple has one crossing less than the diagram. -/
theorem ncard_crossings_of_isKauffmanTriple [IsManifold (𝓡∂ 2) ∞ F] {D DA DB : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) :
    DA.crossings.ncard + 1 = D.crossings.ncard ∧ DB.crossings.ncard + 1 = D.crossings.ncard :=
  h.ncard_crossings

/-- There is no Kauffman triple over the one-arc diagram, which has no crossing. -/
theorem not_isKauffmanTriple_oneArc (DA DB : SurfaceDiagram Parabolas.B₀) :
    ¬ Parabolas.oneArc.IsKauffmanTriple DA DB := fun h =>
  Set.not_nonempty_empty (Parabolas.crossings_oneArc ▸ h.crossings_nonempty)

/-- In every Kauffman triple over the two-arc diagram the first smoothing does not enter the
marked pair of corners of the crossing, the region on the same side of both parabolas, and the
second smoothing passes through it, whatever the chart used for the smoothing. -/
theorem disjoint_marked_of_isKauffmanTriple_twoArcs {DA DB : SurfaceDiagram Parabolas.B₀}
    (h : Parabolas.twoArcs.IsKauffmanTriple DA DB) :
    Disjoint DA.carrier Parabolas.marked ∧ (DB.carrier ∩ Parabolas.marked).Nonempty :=
  Parabolas.disjoint_marked_of_isKauffmanTriple h

/-- The smoothings do not depend on the chart: two Kauffman triples over the two-arc diagram,
which has one crossing, have isotopic first smoothings and isotopic second smoothings. -/
theorem isotopic_of_isKauffmanTriple_twoArcs {DA DB DA' DB' : SurfaceDiagram Parabolas.B₀}
    (h : Parabolas.twoArcs.IsKauffmanTriple DA DB)
    (h' : Parabolas.twoArcs.IsKauffmanTriple DA' DB') : DA.IsotopicB DA' ∧ DB.IsotopicB DB' := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  rcases IsKauffmanTriple.exists_commute Parabolas.B₀_subset_boundary h h' with h1 | h1
  · exact h1
  · obtain ⟨DA₁, -, -, -, DAA, DAB, -, -, hiso, -, -, -, hT, -⟩ := h1
    have h2 := h.ncard_crossings.1
    rw [Parabolas.crossings_twoArcs, Set.ncard_singleton, hiso.ncard_crossings] at h2
    have h3 := hT.ncard_crossings.1
    omega

/-- The chart of a smoothing is immaterial: two Kauffman triples over one diagram either smooth
the same crossing, and then their smoothings are isotopic, or smooth two crossings, and then, up
to isotopy, their smoothings have common smoothings at the other crossing. -/
theorem exists_commute_of_isKauffmanTriple [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {D DA DB DA' DB' : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) (h' : D.IsKauffmanTriple DA' DB') :
    (DA.IsotopicB DA' ∧ DB.IsotopicB DB') ∨
      ∃ DA₁ DB₁ DA₁' DB₁' DAA DAB DBA DBB : SurfaceDiagram B,
        DA.IsotopicB DA₁ ∧ DB.IsotopicB DB₁ ∧ DA'.IsotopicB DA₁' ∧ DB'.IsotopicB DB₁' ∧
        DA₁.IsKauffmanTriple DAA DAB ∧ DB₁.IsKauffmanTriple DBA DBB ∧
        DA₁'.IsKauffmanTriple DAA DBA ∧ DB₁'.IsKauffmanTriple DAB DBB :=
  IsKauffmanTriple.exists_commute hB h h'

/-- A Kauffman triple can be carried along an isotopy of its diagram. -/
theorem exists_isKauffmanTriple_of_isotopic [IsManifold (𝓡∂ 2) ∞ F] {D DA DB D' : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) (hD : D.IsotopicB D') :
    ∃ DA' DB' : SurfaceDiagram B, D'.IsKauffmanTriple DA' DB' ∧ DA.IsotopicB DA' ∧
      DB.IsotopicB DB' :=
  h.exists_of_isotopic hD

/-! ### Removal of a trivial loop -/

/-- Removing one of two distant round circles, a trivial loop, leaves the other. -/
theorem isLoopRemoval_twoCircles (B : Set (EuclideanHalfSpace 2)) :
    (Circle.twoCircles B).IsLoopRemoval (Circle.circleDiagram B 3) :=
  Circle.isLoopRemoval_twoCircles B

/-- Removing a round circle from the diagram of that circle leaves the empty diagram. -/
theorem isLoopRemoval_circleDiagram (B : Set (EuclideanHalfSpace 2)) (a : ℝ) :
    (Circle.circleDiagram B a).IsLoopRemoval (Circle.emptyDiagram B) :=
  Circle.isLoopRemoval_circleDiagram B a

/-- Nothing can be removed from a multicurve. -/
theorem not_isLoopRemoval_of_isMulticurve [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (hD : D.IsMulticurve) :
    ¬ D.IsLoopRemoval D' := fun h =>
  h.not_isMulticurve hD

/-- An arc is not a trivial loop: nothing can be removed from the one-arc diagram. -/
theorem not_isLoopRemoval_oneArc (D' : SurfaceDiagram Parabolas.B₀) :
    ¬ Parabolas.oneArc.IsLoopRemoval D' := fun h =>
  h.not_isMulticurve Parabolas.isMulticurve_oneArc

/-- Removing a trivial loop does not change the crossings. -/
theorem crossings_eq_of_isLoopRemoval [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : D.IsLoopRemoval D') :
    D'.crossings = D.crossings :=
  (isLoopRemoval_iff.1 h).crossings_eq

/-! ### The skein module -/

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Isotopic link diagrams have the same class in the skein module. -/
theorem mk_eq_of_isotopic [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B} (h : D.IsotopicB D') :
    DiagramSkeinModule.mk R A D = DiagramSkeinModule.mk R A D' :=
  DiagramSkeinModule.mk_eq_of_isotopic R A h

/-- The Kauffman relation: the class of a diagram is `A` times the class of its first smoothing
plus `A⁻¹` times the class of its second smoothing. -/
theorem mk_eq_of_isKauffmanTriple [IsManifold (𝓡∂ 2) ∞ F]
    {D DA DB : SurfaceDiagram B} (h : D.IsKauffmanTriple DA DB) :
    DiagramSkeinModule.mk R A D =
      (A : R) • DiagramSkeinModule.mk R A DA + ((A⁻¹ : Rˣ) : R) • DiagramSkeinModule.mk R A DB :=
  DiagramSkeinModule.mk_eq_of_isKauffmanTriple R A h

/-- Switching a crossing exchanges its two smoothings.  If `DA` and `DB` are the two smoothings
of the link diagram `D` at a crossing, there is a different link diagram `D'` with the same
curves, marking the other pair of opposite corners at that crossing, whose smoothings are `DB`
and `DA` in this order; so its class is `A` times the class of `DB` plus `A⁻¹` times the class
of `DA`.  The mark of a crossing is what tells the two smoothings apart. -/
theorem exists_switch_of_isKauffmanTriple [IsManifold (𝓡∂ 2) ∞ F] {D DA DB : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) :
    ∃ D' : SurfaceDiagram B, D'.carrier = D.carrier ∧ D' ≠ D ∧
      (∃ p, ∀ q, q ≠ p → D'.mark q = D.mark q) ∧ D'.IsKauffmanTriple DB DA ∧
      DiagramSkeinModule.mk R A D' =
        (A : R) • DiagramSkeinModule.mk R A DB +
          ((A⁻¹ : Rˣ) : R) • DiagramSkeinModule.mk R A DA := by
  obtain ⟨D', hc, hne, hm, h'⟩ := h.exists_switch
  exact ⟨D', hc, hne, hm, h', DiagramSkeinModule.mk_eq_of_isKauffmanTriple R A h'⟩

/-- The Kauffman relation on the two parabola arcs that cross once: the class of the diagram is
`A` times the class of a first smoothing plus `A⁻¹` times the class of a second smoothing, where
the first smoothing does not enter the region on the same side of both parabolas, which is the
marked pair of corners of the crossing, and the second smoothing passes through it.  So the
smoothing with the coefficient `A` joins the two marked corners. -/
theorem exists_isKauffmanTriple_twoArcs :
    ∃ DA DB : SurfaceDiagram Parabolas.B₀, Parabolas.twoArcs.IsKauffmanTriple DA DB ∧
      Disjoint DA.carrier Parabolas.marked ∧ (DB.carrier ∩ Parabolas.marked).Nonempty ∧
      DiagramSkeinModule.mk R A Parabolas.twoArcs =
        (A : R) • DiagramSkeinModule.mk R A DA +
          ((A⁻¹ : Rˣ) : R) • DiagramSkeinModule.mk R A DB := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨DA, DB, h⟩ := exists_isKauffmanTriple Parabolas.twoArcs
    ⟨Parabolas.c₀, Parabolas.c₀_mem_crossings_twoArcs⟩
  exact ⟨DA, DB, h, (Parabolas.disjoint_marked_of_isKauffmanTriple h).1,
    (Parabolas.disjoint_marked_of_isKauffmanTriple h).2,
    DiagramSkeinModule.mk_eq_of_isKauffmanTriple R A h⟩

/-- Every crossing can be smoothed: a link diagram with a crossing has a Kauffman triple over
it, the two smoothings are link diagrams with one crossing less, and the class of the diagram is
`A` times the class of the first smoothing plus `A⁻¹` times the class of the second. -/
theorem exists_mk_eq_of_crossings_nonempty [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (D : SurfaceDiagram B)
    (hD : D.crossings.Nonempty) :
    ∃ DA DB : SurfaceDiagram B, D.IsKauffmanTriple DA DB ∧
      DA.crossings.ncard + 1 = D.crossings.ncard ∧ DB.crossings.ncard + 1 = D.crossings.ncard ∧
      DiagramSkeinModule.mk R A D =
        (A : R) • DiagramSkeinModule.mk R A DA +
          ((A⁻¹ : Rˣ) : R) • DiagramSkeinModule.mk R A DB := by
  obtain ⟨DA, DB, h⟩ := exists_isKauffmanTriple D hD
  exact ⟨DA, DB, h, h.ncard_crossings.1, h.ncard_crossings.2,
    DiagramSkeinModule.mk_eq_of_isKauffmanTriple R A h⟩

/-- The smoothings do not depend on the chart.  For a link diagram with exactly one crossing,
any two Kauffman triples over it have isotopic first smoothings and isotopic second smoothings,
so that these have the same classes in the skein module. -/
theorem mk_eq_mk_of_isKauffmanTriple [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {D DA DB DA' DB' : SurfaceDiagram B} (hD : D.crossings.ncard = 1)
    (h : D.IsKauffmanTriple DA DB) (h' : D.IsKauffmanTriple DA' DB') :
    (DA.IsotopicB DA' ∧ DB.IsotopicB DB') ∧
      DiagramSkeinModule.mk R A DA = DiagramSkeinModule.mk R A DA' ∧
      DiagramSkeinModule.mk R A DB = DiagramSkeinModule.mk R A DB' := by
  have key : DA.IsotopicB DA' ∧ DB.IsotopicB DB' := by
    rcases IsKauffmanTriple.exists_commute hB h h' with h1 | h1
    · exact h1
    · obtain ⟨DA₁, -, -, -, DAA, DAB, -, -, hiso, -, -, -, hT, -⟩ := h1
      have h2 := h.ncard_crossings.1
      rw [hD, hiso.ncard_crossings] at h2
      have h3 := hT.ncard_crossings.1
      omega
  exact ⟨key, DiagramSkeinModule.mk_eq_of_isotopic R A key.1,
    DiagramSkeinModule.mk_eq_of_isotopic R A key.2⟩

/-- The loop relation: removing a trivial loop multiplies the class by `-(A² + A⁻²)`. -/
theorem mk_eq_of_isLoopRemoval [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : D.IsLoopRemoval D') :
    DiagramSkeinModule.mk R A D =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        DiagramSkeinModule.mk R A D' :=
  DiagramSkeinModule.mk_eq_of_isLoopRemoval R A h

/-- The value of the trivial loop: the class of a round circle in the half-plane is
`-(A² + A⁻²)` times the class of the empty diagram. -/
theorem mk_circleDiagram (B : Set (EuclideanHalfSpace 2)) (a : ℝ) :
    DiagramSkeinModule.mk R A (Circle.circleDiagram B a) =
      -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        DiagramSkeinModule.mk R A (Circle.emptyDiagram B) :=
  Circle.mk_circleDiagram B R A a

/-- Two distant round circles: the class is `(A² + A⁻²)²` times the class of the empty
diagram. -/
theorem mk_twoCircles (B : Set (EuclideanHalfSpace 2)) :
    DiagramSkeinModule.mk R A (Circle.twoCircles B) =
      (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) *
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
          DiagramSkeinModule.mk R A (Circle.emptyDiagram B) := by
  rw [DiagramSkeinModule.mk_eq_of_isLoopRemoval R A (Circle.isLoopRemoval_twoCircles B),
    DiagramSkeinModule.mk_eq_of_isLoopRemoval R A (Circle.isLoopRemoval_circleDiagram B 3),
    smul_smul, neg_mul_neg]

/-! ### The first and the second Reidemeister move, as the two relations give them

No Reidemeister move is among the relations of the skein module.  The computations of
Przytycki's Lemma 3.5 are consequences of the Kauffman relation and of the loop relation: a kink
costs the factor `-A³` or `-A⁻³`, and the four smoothings of two strands that cross twice cancel
except for one. -/

/-- A kink: if the first smoothing of a crossing, with a trivial loop removed, is isotopic to
the second smoothing, then the class of the diagram is `-A³` times the class of the second
smoothing. -/
theorem mk_eq_neg_pow_smul_of_isLoopRemoval_fst [IsManifold (𝓡∂ 2) ∞ F]
    {D DA DB X : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) (hl : DA.IsLoopRemoval X) (hX : X.IsotopicB DB) :
    DiagramSkeinModule.mk R A D = (-(A : R) ^ 3) • DiagramSkeinModule.mk R A DB := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  rw [DiagramSkeinModule.mk_eq_of_isKauffmanTriple R A h,
    DiagramSkeinModule.mk_eq_of_isLoopRemoval R A hl,
    DiagramSkeinModule.mk_eq_of_isotopic R A hX, smul_smul, ← add_smul]
  congr 1
  linear_combination (-(((A⁻¹ : Rˣ) : R))) * hA

/-- The other kink: if the second smoothing of a crossing, with a trivial loop removed, is
isotopic to the first smoothing, then the class of the diagram is `-A⁻³` times the class of the
first smoothing. -/
theorem mk_eq_neg_pow_smul_of_isLoopRemoval_snd [IsManifold (𝓡∂ 2) ∞ F]
    {D DA DB X : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) (hl : DB.IsLoopRemoval X) (hX : X.IsotopicB DA) :
    DiagramSkeinModule.mk R A D =
      (-((A⁻¹ : Rˣ) : R) ^ 3) • DiagramSkeinModule.mk R A DA := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  rw [DiagramSkeinModule.mk_eq_of_isKauffmanTriple R A h,
    DiagramSkeinModule.mk_eq_of_isLoopRemoval R A hl,
    DiagramSkeinModule.mk_eq_of_isotopic R A hX, smul_smul, ← add_smul]
  congr 1
  linear_combination (-(A : R)) * hA

/-- The computation behind the second Reidemeister move.  Smooth a diagram at one crossing and
each of the two smoothings at a second crossing.  If the smoothings `DAA` and `DBB`, which
carry the coefficients `A²` and `A⁻²`, are isotopic, and the mixed smoothing `DAB` is a diagram
isotopic to them together with a trivial loop, then the three cancel: the class of the diagram
is the class of the other mixed smoothing `DBA`.  For two strands that cross twice and bound a
bigon, `DBA` is the diagram with the two strands pulled apart. -/
theorem mk_eq_mk_of_isKauffmanTriple_of_isLoopRemoval [IsManifold (𝓡∂ 2) ∞ F]
    {D DA DB DAA DAB DBA DBB X : SurfaceDiagram B} (h : D.IsKauffmanTriple DA DB)
    (hA : DA.IsKauffmanTriple DAA DAB) (hB : DB.IsKauffmanTriple DBA DBB)
    (hl : DAB.IsLoopRemoval X) (hX : X.IsotopicB DAA) (hBB : DBB.IsotopicB DAA) :
    DiagramSkeinModule.mk R A D = DiagramSkeinModule.mk R A DBA := by
  have hu : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have hu' : ((A⁻¹ : Rˣ) : R) * (A : R) = 1 := A.inv_mul
  rw [DiagramSkeinModule.mk_eq_of_isKauffmanTriple R A h,
    DiagramSkeinModule.mk_eq_of_isKauffmanTriple R A hA,
    DiagramSkeinModule.mk_eq_of_isKauffmanTriple R A hB,
    DiagramSkeinModule.mk_eq_of_isLoopRemoval R A hl,
    DiagramSkeinModule.mk_eq_of_isotopic R A hX, DiagramSkeinModule.mk_eq_of_isotopic R A hBB]
  simp only [smul_add, smul_smul]
  have e : (A : R) * (A : R) + (A : R) * (((A⁻¹ : Rˣ) : R) *
      -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) +
        ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) = 0 := by
    linear_combination (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) * hu
  have key : ∀ x y : DiagramSkeinModule R A B,
      ((A : R) * (A : R)) • x + ((A : R) * (((A⁻¹ : Rˣ) : R) *
        -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)))) • x +
          ((((A⁻¹ : Rˣ) : R) * (A : R)) • y + (((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • x) = y := by
    intro x y
    rw [add_comm ((((A⁻¹ : Rˣ) : R) * (A : R)) • y), ← add_assoc, ← add_smul, ← add_smul, e,
      hu', zero_smul, zero_add, one_smul]
  exact key _ _

/-! ### The second Reidemeister move and a kink, in a chart of the surface

The two computations of the last section, carried out for pictures in smooth plane coordinates
`(x, y)` of a surface: two strands that cross twice and bound a bigon, and a kink.  The strands
are the graphs of the smooth function `bigonGap`, which is `|x| - 6` away from the origin, and
of its negative; a smoothed crossing is drawn with the rounded absolute value.  The proofs are
in `Canon.Lemmas.SurfaceDiagram.Bigon`: the crossings are smoothed by the Kauffman relation, a
loop that bounds a disc is removed by the loop relation, and the remaining pictures are
isotopic by isotopies supported in the chart. -/

/-- The function of the model strands is `|x| - 6` for `2 ≤ |x|`. -/
theorem bigonGap_of_two_le_abs {x : ℝ} (h : 2 ≤ |x|) : bigonGap x = |x| - 6 :=
  SurfaceDiagram.bigonGap_of_two_le_abs h

/-- The function of the model strands is smooth. -/
theorem contDiff_bigonGap : ContDiff ℝ ∞ bigonGap :=
  SurfaceDiagram.contDiff_bigonGap

/-- The graphs of the function of the model strands and of its negative meet exactly over
`x = -6` and `x = 6`. -/
theorem bigonGap_eq_zero_iff {x : ℝ} : bigonGap x = 0 ↔ |x| = 6 :=
  SurfaceDiagram.bigonGap_eq_zero_iff

/-- **The second Reidemeister move holds in the skein module.**  Let `e` be smooth plane
coordinates of the surface whose image contains the window `|x| < 23`, `|y| < 34`.  Let the
link diagram `D'` be, in the window, the union of the graphs of `bigonGap` and of `-bigonGap`,
two strands that cross at `(-6, 0)` and at `(6, 0)`, and let it mark the corners above and below
one of these crossings and the corners to the left and to the right of the other, so that the
same strand is over at both.  Let the link diagram `D` be, in the window, the union of the two
disjoint graphs of `roundedAbs ∘ bigonGap` and of its negative, the two strands pulled apart,
and let it coincide with `D'` outside the window.  Then `D'` and `D` have the same class. -/
theorem mk_eq_of_bigon [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hW : bigonWindow ⊆ e.target) {D D' : SurfaceDiagram B}
    (hD' : ∀ q ∈ e.source, e q ∈ bigonWindow → (q ∈ D'.carrier ↔ |e q 1| = |bigonGap (e q 0)|))
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hm₁ : D'.mark (e.symm !₂[-6, 0]) =
      ((fun q => 0 < δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[-6, 0])) Prop))
    (hm₂ : D'.mark (e.symm !₂[6, 0]) =
      ((fun q => δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) < 0 : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[6, 0])) Prop))
    (hD : ∀ q ∈ e.source, e q ∈ bigonWindow →
      (q ∈ D.carrier ↔ |e q 1| = roundedAbs (bigonGap (e q 0))))
    (hoff : ∀ q, (q ∈ e.source → e q ∉ bigonWindow) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q) :
    DiagramSkeinModule.mk R A D' = DiagramSkeinModule.mk R A D :=
  LoopSkein.mk_eq_of_bigon R A hB (fun _ h => h.isContractibleCurve) he hW hD' hδ hm₁ hm₂ hD hoff

/-- **A kink in the skein module.**  Let `e` be smooth plane coordinates of the surface whose
image contains the window `-7 < x < 23`, `|y| < 34`.  Let the link diagram `K` be, in the
window, a strand with a kink: the two graphs of `bigonGap` and of `-bigonGap` over `0 ≤ x`,
which cross at `(6, 0)`, joined over `x < 0` by the rounded corner
`|bigonGap x| = roundedAbs y` with its tip at `(-5, 0)`.  Let the link diagram `D` be, in the
window, the same strand without the kink, with the two disjoint graphs of
`roundedAbs ∘ bigonGap` and of its negative over `0 ≤ x`, and let it coincide with `K` outside
the window.  Then the class of `K` is `-A³` times the class of `D` if `K` marks the corners
above and below its crossing (`δ = 1`), and `-A⁻³` times the class of `D` if it marks the
corners to the left and to the right, one of which is the inside of the kink (`δ = -1`). -/
theorem mk_eq_of_kink [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hW : bigonKinkWindow ⊆ e.target) {D K : SurfaceDiagram B}
    (hK : ∀ q ∈ e.source, e q ∈ bigonKinkWindow →
      (q ∈ K.carrier ↔ (e q 0 < 0 ∧ |bigonGap (e q 0)| = roundedAbs (e q 1)) ∨
        (0 ≤ e q 0 ∧ |e q 1| = |bigonGap (e q 0)|)))
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hm : K.mark (e.symm !₂[6, 0]) =
      ((fun q => 0 < δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[6, 0])) Prop))
    (hD : ∀ q ∈ e.source, e q ∈ bigonKinkWindow →
      (q ∈ D.carrier ↔ (e q 0 < 0 ∧ |bigonGap (e q 0)| = roundedAbs (e q 1)) ∨
        (0 ≤ e q 0 ∧ |e q 1| = roundedAbs (bigonGap (e q 0)))))
    (hoff : ∀ q, (q ∈ e.source → e q ∉ bigonKinkWindow) →
      (q ∈ D.carrier ↔ q ∈ K.carrier) ∧ D.mark q = K.mark q) :
    DiagramSkeinModule.mk R A K =
      (if δ = 1 then -((A : R) ^ 3) else -(((A⁻¹ : Rˣ) : R) ^ 3)) •
        DiagramSkeinModule.mk R A D :=
  LoopSkein.mk_eq_of_kink R A hB (fun _ h => h.isContractibleCurve) he hW hK hδ hm hD hoff

/-! ### The third Reidemeister move, in a chart of the surface

Three strands which cross pairwise in a window of smooth plane coordinates `(x, y)`, each the
graph of a smooth function of `x`: `Skein.SurfaceDiagram.IsGraphPicture e z₀ r₁ r₂ f δ D` says
that in the window `|x - z₀ 0| ≤ r₁`, `|y - z₀ 1| ≤ r₂` the diagram `D` is the union of the
graphs of the `f i` and marks, at a common point of the `i`-th and the `j`-th graph, the corners
above and below both graphs if the sign `δ i j` is `1` and the corners between them if it is
`-1`; `Skein.SurfaceDiagram.IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂` says that over
`|x - c| ≤ r₁` the three graphs cross pairwise exactly once, transversally, over the abscissae
`a₀₁`, `a₀₂`, `a₁₂` within `|x - c| < r`, the later graph being the steeper one at each
crossing.  The proof is in `Canon.Lemmas.SurfaceDiagram.TripleGraphs`: the crossing of two of
the strands is smoothed by the Kauffman relation on both sides of the move, one of the two
smoothings gives isotopic diagrams, and the other gives diagrams which differ by two second
Reidemeister moves. -/

/-- **The third Reidemeister move holds in the skein module.**  Let `e` be smooth plane
coordinates of the surface whose image contains the window `|x - z₀ 0| ≤ r₁`,
`|y - z₀ 1| ≤ r₂`.  Let the link diagram `D` be, in the window, the union of the graphs of three
functions `f 0`, `f 1`, `f 2` which cross pairwise once, at three different points, and the link
diagram `D'` the union of the graphs of three such functions `g 0`, `g 1`, `g 2`, which are the
`f i` near the two sides `r ≤ |x - z₀ 0|` of the window.  Let both diagrams mark their three
crossings by the same signs `δ i j`, and let these be the signs of three strands at three
different heights: `δ 0 2` is `δ 0 1` or `δ 1 2`, so that one strand is over the two others or
under both.  If `D` and `D'` coincide outside the window, they have the same class, whether the
three crossings of `D'` come in the order of those of `D`, or one strand has been moved across
the crossing of the two others. -/
theorem mk_eq_of_isTripleCrossing [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]
    (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r r₁ r₂ : ℝ} (hr : r < r₁)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {f g : Fin 3 → ℝ → ℝ} {δ : Fin 3 → Fin 3 → ℝ} {D D' : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f (fun i j _ => δ i j) D)
    (hD' : IsGraphPicture e z₀ r₁ r₂ g (fun i j _ => δ i j) D')
    (hoff : AgreeOff e z₀ r₁ r₂ D D')
    (hside : ∀ i x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → f i x = g i x)
    {a₀₁ a₀₂ a₁₂ b₀₁ b₀₂ b₁₂ : ℝ} (hf : IsTripleCrossing (z₀ 0) r r₁ f a₀₁ a₀₂ a₁₂)
    (hg : IsTripleCrossing (z₀ 0) r r₁ g b₀₁ b₀₂ b₁₂) (ha : a₀₁ ≠ a₀₂) (hb : b₀₁ ≠ b₀₂)
    (hδ : ∀ i j, i < j → δ i j = 1 ∨ δ i j = -1) (hδc : δ 0 2 = δ 0 1 ∨ δ 0 2 = δ 1 2) :
    DiagramSkeinModule.mk R A D = DiagramSkeinModule.mk R A D' :=
  LoopSkein.mk_eq_of_isTripleCrossing R A hB (fun _ h => h.isContractibleCurve) he hr hW hD hD'
    hoff hside hf hg ha hb hδ hδc

/-! ### The two kinks: a figure-eight curve with either marking at its crossing

The skein module is presented by link diagrams up to isotopy of the surface, with no Reidemeister
moves among the relations.  The first move changes the framing, and its two values `-A³` and
`-A⁻³` are consequences of the two relations: here they are on a figure-eight curve. -/

/-- The two figure-eight diagrams have the same curve and the same single crossing, the point
`(7, 0)` of the open half-plane. -/
theorem crossings_figureEight (B : Set (EuclideanHalfSpace 2)) :
    (FigureEight.inner B).carrier = (FigureEight.outer B).carrier ∧
      (FigureEight.inner B).crossings = {FigureEight.node} ∧
      (FigureEight.outer B).crossings = {FigureEight.node} :=
  ⟨rfl, FigureEight.crossings_figureEight _ _ B, FigureEight.crossings_figureEight _ _ B⟩

/-- The first figure-eight marks at its crossing `(7, 0)` the two corners `|x₁| < |x₀ - 7|`,
inside the lobes of the curve; the second marks the two corners `|x₀ - 7| < |x₁|`, above and
below the crossing, outside the lobes. -/
theorem mark_figureEight (B : Set (EuclideanHalfSpace 2)) :
    (FigureEight.inner B).mark FigureEight.node =
        ((fun q : EuclideanHalfSpace 2 => |q.1 1| < |q.1 0 - 7| : EuclideanHalfSpace 2 → Prop) :
          Filter.Germ (𝓝 FigureEight.node) Prop) ∧
      (FigureEight.outer B).mark FigureEight.node =
        ((fun q : EuclideanHalfSpace 2 => |q.1 0 - 7| < |q.1 1| : EuclideanHalfSpace 2 → Prop) :
          Filter.Germ (𝓝 FigureEight.node) Prop) :=
  ⟨FigureEight.mark_inner B, FigureEight.mark_outer B⟩

/-- A kink: the figure-eight marked inside a lobe is `-A⁻³` times a round circle. -/
theorem mk_figureEight_inner (B : Set (EuclideanHalfSpace 2)) (a : ℝ) :
    DiagramSkeinModule.mk R A (FigureEight.inner B) =
      (-(((A⁻¹ : Rˣ) : R) ^ 3)) • DiagramSkeinModule.mk R A (Circle.circleDiagram B a) :=
  FigureEight.mk_inner B R A a

/-- The opposite kink: the figure-eight marked outside the lobes is `-A³` times a round
circle. -/
theorem mk_figureEight_outer (B : Set (EuclideanHalfSpace 2)) (a : ℝ) :
    DiagramSkeinModule.mk R A (FigureEight.outer B) =
      (-((A : R) ^ 3)) • DiagramSkeinModule.mk R A (Circle.circleDiagram B a) :=
  FigureEight.mk_outer B R A a

/-- The marking matters: the two figure-eights, one curve with its two markings, are not
isotopic. -/
theorem not_isotopic_figureEight (B : Set (EuclideanHalfSpace 2))
    (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    ¬ (FigureEight.inner B).IsotopicB (FigureEight.outer B) :=
  FigureEight.not_isotopic_inner_outer B hB

/-- The classes of the link diagrams span the skein module. -/
theorem span_range_mk [IsManifold (𝓡∂ 2) ∞ F] :
    Submodule.span R (Set.range (DiagramSkeinModule.mk R A (B := B))) = ⊤ :=
  DiagramSkeinModule.span_range_mk R A

/-- Over a nontrivial ring the class of a link diagram without curves, the empty link, is not
zero in the skein module of a marked surface. -/
theorem mk_ne_zero_of_carrier_eq_empty [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [Nontrivial R]
    (hB : B ⊆ (𝓡∂ 2).boundary F) (D : SurfaceDiagram B) (hD : D.carrier = ∅) :
    DiagramSkeinModule.mk R A D ≠ 0 :=
  DiagramSkeinModule.mk_ne_zero R A hB (isMulticurve_of_carrier_eq_empty hD)

/-- Over a nontrivial ring multicurves with the same class in the skein module are isotopic. -/
theorem isotopic_of_mk_eq [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] [Nontrivial R] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {D D' : SurfaceDiagram B} (hD : D.IsMulticurve) (hD' : D'.IsMulticurve)
    (h : DiagramSkeinModule.mk R A D = DiagramSkeinModule.mk R A D') : D.IsotopicB D' :=
  DiagramSkeinModule.isotopic_of_mk_eq R A hB hD hD' h

/-- Over a nontrivial ring the class of one arc is not the class of the empty diagram. -/
theorem mk_oneArc_ne_mk_of_carrier_eq_empty [Nontrivial R] (D : SurfaceDiagram Parabolas.B₀)
    (hD : D.carrier = ∅) :
    DiagramSkeinModule.mk R A Parabolas.oneArc ≠ DiagramSkeinModule.mk R A D := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  intro h
  obtain ⟨Φ, -, -, -, him, -⟩ := DiagramSkeinModule.isotopic_of_mk_eq R A
    Parabolas.B₀_subset_boundary Parabolas.isMulticurve_oneArc
    (isMulticurve_of_carrier_eq_empty hD) h
  rw [hD, Set.image_eq_empty] at him
  exact Parabolas.oneArc_carrier_nonempty.ne_empty him

/-- A boundary-parallel arc is a basis vector of its own: over a nontrivial ring the class of one
arc in the half-plane is not a multiple of the class of the empty diagram. -/
theorem mk_oneArc_ne_smul_mk [Nontrivial R] (D : SurfaceDiagram Parabolas.B₀)
    (hD : D.carrier = ∅) (r : R) :
    DiagramSkeinModule.mk R A Parabolas.oneArc ≠ r • DiagramSkeinModule.mk R A D := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass R A Parabolas.B₀_subset_boundary
  have hE := SurfaceDiagram.isMulticurve_of_carrier_eq_empty hD
  intro h
  rw [← hb _ Parabolas.isMulticurve_oneArc, ← hb D hE] at h
  have hne : MulticurveClass.of Parabolas.oneArc Parabolas.isMulticurve_oneArc ≠
      MulticurveClass.of D hE := by
    intro hc
    obtain ⟨Φ, -, -, -, him, -⟩ := (MulticurveClass.of_eq_of_iff _ _).1 hc
    rw [hD, Set.image_eq_empty] at him
    exact Parabolas.oneArc_carrier_nonempty.ne_empty him
  have h1 := congrArg (fun x => b.repr x
    (MulticurveClass.of Parabolas.oneArc Parabolas.isMulticurve_oneArc)) h
  simp only [Module.Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne, smul_zero] at h1
  exact one_ne_zero h1

/-- The classes in the skein module of multicurves, one chosen in each isotopy class, are
linearly independent. -/
theorem linearIndependent_mk [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (s : MulticurveClass B → SurfaceDiagram B) (hs : ∀ c, s c ∈ c) :
    LinearIndependent R fun c => DiagramSkeinModule.mk R A (s c) :=
  DiagramSkeinModule.linearIndependent_mk R A hB s hs

/-- The skein module is free on the isotopy classes of multicurves, the basis vector of a class
being the class of any multicurve in it. -/
theorem exists_basis [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F) :
    ∃ b : Module.Basis (MulticurveClass B) R (DiagramSkeinModule R A B),
      ∀ (c : MulticurveClass B) (D : SurfaceDiagram B), D ∈ c →
        b c = DiagramSkeinModule.mk R A D := by
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass R A hB
  refine ⟨b, fun c D hD => ?_⟩
  obtain ⟨hD', rfl⟩ := MulticurveClass.exists_of_eq_of_mem hD
  exact hb D hD'

/-- **The second relation in the form of the source.**  Let the link diagram `E` be the link
diagram `D` together with a disjoint trivial component `T`: a simple closed curve which carries
no crossing of `E` and which bounds a disc in the surface that does not meet `D`.  Then the class
of `E` is `-(A² + A⁻²)` times the class of `D`. -/
theorem mk_eq_of_boundsDisk [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {D E : SurfaceDiagram B}
    {T : Set F} (f : Metric.closedBall (0 : ℂ) 1 → F) (hf : Topology.IsEmbedding f)
    (hT : f '' {z | ‖(z : ℂ)‖ = 1} = T) (hfD : Disjoint (Set.range f) D.carrier)
    (hE : E.carrier = T ∪ D.carrier) (hmark : E.mark = D.mark)
    (hcross : Disjoint T E.crossings) :
    DiagramSkeinModule.mk R A E =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        DiagramSkeinModule.mk R A D := by
  have hc : Surface.IsContractibleCurve T := Surface.BoundsDisk.isContractibleCurve ⟨f, hf, hT⟩
  obtain ⟨p, hp⟩ := hc.isSimpleClosedCurve.isConnected.nonempty
  have hTD : Disjoint T D.carrier := hfD.mono_left (hT ▸ Set.image_subset_range _ _)
  have hcomp : connectedComponentIn E.carrier p = T := by
    rw [hE]
    exact connectedComponentIn_union_left hc.isSimpleClosedCurve.isConnected.isPreconnected
      hc.isSimpleClosedCurve.isCompact.isClosed D.isCompact_carrier.isClosed hTD hp
  refine DiagramSkeinModule.mk_eq_of_isLoopRemoval R A ⟨p, hE ▸ Or.inl hp, ?_, ?_, ?_, hmark.symm⟩
  · rw [hcomp]
    exact hc
  · rw [hcomp]
    exact hcross
  · rw [hcomp, hE, Set.union_sdiff_cancel_left hTD.le_bot]

/-- **The second relation may be imposed for fewer components.**  The skein module is divided by
the second relation for every trivial component, also when the disc that the component bounds
contains other components of the diagram, whereas the source adjoins a trivial component away
from the diagram.  Nothing is lost by this: let `N` be a submodule of the free module on the
isotopy classes of diagrams that is contained in the submodule of relations of the skein module,
and such that modulo `N` every element is a combination of multicurves; then `N` is the whole
submodule of relations.  So relations that hold in the skein module and still reduce every
diagram to multicurves define the same module. -/
theorem span_relators_eq_of_le [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
    (hB : B ⊆ (𝓡∂ 2).boundary F) (N : Submodule R (DiagramClass B →₀ R))
    (hN : N ≤ Submodule.span R (relators R A B))
    (hspan : N ⊔ Submodule.span R {x : DiagramClass B →₀ R |
      ∃ D : SurfaceDiagram B, D.IsMulticurve ∧ x = Finsupp.single (Quot.mk IsotopicB D) 1} = ⊤) :
    N = Submodule.span R (relators R A B) := by
  classical
  refine le_antisymm hN fun x hx => ?_
  obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.1 (hspan ▸ Submodule.mem_top (x := x))
  have hmW : m ∈ Submodule.span R (relators R A B) := by
    simpa using Submodule.sub_mem _ hx (hN hn)
  -- the quotient map onto the skein module, and the coordinates in the basis of multicurves
  obtain ⟨π, hπ, hπD⟩ : ∃ π : (DiagramClass B →₀ R) →ₗ[R] DiagramSkeinModule R A B,
      (∀ y ∈ Submodule.span R (relators R A B), π y = 0) ∧
        ∀ D : SurfaceDiagram B, π (D.single R) = DiagramSkeinModule.mk R A D :=
    ⟨(Submodule.span R (relators R A B)).mkQ,
      fun y hy => (Submodule.Quotient.mk_eq_zero _).2 hy, fun D => rfl⟩
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass R A hB
  choose rep hrep hrep' using fun c : MulticurveClass B => MulticurveClass.exists_of_eq c
  -- a linear map back, which sends a class of multicurves to one of its members
  set θ : (MulticurveClass B →₀ R) →ₗ[R] (DiagramClass B →₀ R) :=
    Finsupp.lmapDomain R R fun c => DiagramClass.mk (rep c) with hθ
  have hgen : ∀ D : SurfaceDiagram B, D.IsMulticurve →
      θ (b.repr (π (D.single R))) = D.single R := by
    intro D hD
    rw [hπD, ← hb D hD, b.repr_self, hθ, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact congrArg (fun c => Finsupp.single c (1 : R))
      (Quot.sound ((MulticurveClass.of_eq_of_iff (hrep _) hD).1 (hrep' _)))
  have hid : ∀ y ∈ Submodule.span R {x : DiagramClass B →₀ R |
      ∃ D : SurfaceDiagram B, D.IsMulticurve ∧ x = Finsupp.single (Quot.mk IsotopicB D) 1},
      θ (b.repr (π y)) = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, hD, rfl⟩ := hy
      exact hgen D hD
    | zero => rw [map_zero, map_zero, map_zero]
    | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz]
    | smul r y _ hy => rw [map_smul, map_smul, map_smul, hy]
  have hm0 : m = 0 := by
    rw [← hid m hm, hπ m hmW, map_zero, map_zero]
  rw [hm0, add_zero]
  exact hn

/-- The sheared arc `x₀ = 1 - (x₁ - x₀)²` and the parabola arc `x₀ = 1 - x₁²` are different
diagrams with the same class in the skein module: an isotopy of the half-plane that fixes its
boundary carries one to the other. -/
theorem mk_shearedArc :
    Parabolas.shearedArc ≠ Parabolas.oneArc ∧
      DiagramSkeinModule.mk R A Parabolas.shearedArc =
        DiagramSkeinModule.mk R A Parabolas.oneArc :=
  ⟨Parabolas.shearedArc_ne_oneArc,
    (DiagramSkeinModule.mk_eq_of_isotopic R A Parabolas.isotopic_oneArc_shearedArc).symm⟩

/-- The ends of an arc slide along the boundary.  Stretching the half-plane by the factor `2`
about the line `x₁ = 5` through the marked point sends the boundary point `(0, s)` to
`(0, 2 s - 5)`, so it moves every point of the boundary but the marked one, and it carries the
parabola arc `x₀ = 1 - x₁²`, with ends `(0, -1)` and `(0, 1)`, onto the arc
`x₀ = 1 - ((x₁ + 5) / 2)²`, with ends `(0, -7)` and `(0, -3)`.  The two arcs are disjoint and
have the same class in the skein module. -/
theorem mk_stretchedArc :
    (∀ s : ℝ, Parabolas.stretchTwo (Parabolas.pt 0 s le_rfl) =
        Parabolas.pt 0 (2 * s - 5) le_rfl) ∧
      Parabolas.stretchedArc.carrier =
        {x : EuclideanHalfSpace 2 | x.1 0 = 1 - ((x.1 1 + 5) / 2) ^ 2} ∧
      Disjoint Parabolas.stretchedArc.carrier Parabolas.oneArc.carrier ∧
      DiagramSkeinModule.mk R A Parabolas.stretchedArc =
        DiagramSkeinModule.mk R A Parabolas.oneArc :=
  ⟨Parabolas.stretchTwo_pt, Parabolas.stretchedArc_carrier,
    Parabolas.disjoint_stretchedArc_oneArc,
    (DiagramSkeinModule.mk_eq_of_isotopic R A Parabolas.isotopic_oneArc_stretchedArc).symm⟩

/-- The marked point is seen by the skein module.  Sliding the half-plane along its boundary
carries the parabola arc with ends `(0, -1)` and `(0, 1)` onto the parabola arc with ends
`(0, 9)` and `(0, 11)`, but this isotopy moves the marked point `(0, 5)`; over a nontrivial ring
the two arcs have different classes in the skein module of the half-plane marked at `(0, 5)`. -/
theorem mk_oneArc_ne_mk_highArc [Nontrivial R] :
    (∃ Φ : (ℝ × EuclideanHalfSpace 2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯
        (ℝ × EuclideanHalfSpace 2), (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧
        (fun p => (Φ (1, p)).2) '' Parabolas.oneArc.carrier = Parabolas.highArc.carrier) ∧
      DiagramSkeinModule.mk R A Parabolas.oneArc ≠
        DiagramSkeinModule.mk R A Parabolas.highArc := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  refine ⟨⟨slide !₂[0, 10] (by simp), fun _ => rfl, fun p => ?_, ?_⟩, fun h => ?_⟩
  · refine Prod.ext rfl (Subtype.ext ?_)
    show p.1 + (0 : ℝ) • (!₂[0, 10] : EuclideanSpace ℝ (Fin 2)) = p.1
    simp
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y.1 0 = 1 - (y.1 1 - 0) ^ 2 := hy
      show (y.1 + (1 : ℝ) • (!₂[0, 10] : EuclideanSpace ℝ (Fin 2))) 0 =
        1 - ((y.1 + (1 : ℝ) • (!₂[0, 10] : EuclideanSpace ℝ (Fin 2))) 1 - 10) ^ 2
      simp only [one_smul, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
      rw [hy']
      ring
    · intro hx
      have hx' : x.1 0 = 1 - (x.1 1 - 10) ^ 2 := hx
      refine ⟨(slideMap (-!₂[0, 10]) (by simp) (1, x)).2, ?_, ?_⟩
      · show (x.1 + (1 : ℝ) • -(!₂[0, 10] : EuclideanSpace ℝ (Fin 2))) 0 =
          1 - ((x.1 + (1 : ℝ) • -(!₂[0, 10] : EuclideanSpace ℝ (Fin 2))) 1 - 0) ^ 2
        simp only [one_smul, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, neg_zero, add_zero]
        rw [hx']
        ring
      · exact congrArg Prod.snd ((slide !₂[0, 10] (by simp)).apply_symm_apply (1, x))
  · exact Parabolas.not_isotopic_oneArc_highArc
      (DiagramSkeinModule.isotopic_of_mk_eq R A Parabolas.B₀_subset_boundary
        Parabolas.isMulticurve_oneArc Parabolas.isMulticurve_highArc h)

/-! ### Multicurves -/

/-- The empty set is a multicurve: a link diagram without curves is a multicurve. -/
theorem isMulticurve_of_carrier_eq_empty [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) (hD : D.carrier = ∅) :
    D.IsMulticurve :=
  SurfaceDiagram.isMulticurve_of_carrier_eq_empty hD

/-- One arc from the boundary to the boundary is a multicurve, also when, as here, the arc and
a segment of the boundary without marked point enclose a disc: arcs are not restricted. -/
theorem isMulticurve_oneArc : Parabolas.oneArc.IsMulticurve :=
  Parabolas.isMulticurve_oneArc

/-- Two arcs that cross are not a multicurve. -/
theorem not_isMulticurve_twoArcs : ¬ Parabolas.twoArcs.IsMulticurve :=
  Parabolas.not_isMulticurve_twoArcs

/-- A round circle in the half-plane is not a multicurve: it is a contractible loop. -/
theorem not_isMulticurve_circleDiagram (B : Set (EuclideanHalfSpace 2)) (a : ℝ) :
    ¬ (Circle.circleDiagram B a).IsMulticurve :=
  Circle.not_isMulticurve_circleDiagram B a

/-- On a surface without marked points a multicurve has no ends: near each of its points it is
an arc, so that it consists of closed curves only. -/
theorem isArcAt_of_isMulticurve [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram (∅ : Set F)) (hD : D.IsMulticurve) {p : F}
    (hp : p ∈ D.carrier) : IsArcAt D.carrier p := by
  rcases D.local_model p hp with h | h | h
  · exact h
  · exact absurd (show p ∈ D.crossings from h) (by rw [hD.1]; exact Set.notMem_empty p)
  · obtain ⟨-, b, hb, -⟩ := D.end_mem p hp (isBoundaryPoint_of_isEndAt h)
    exact absurd hb (Set.notMem_empty b)

/-- A link diagram isotopic to a multicurve is a multicurve. -/
theorem isMulticurve_of_isotopic [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (hD : D.IsMulticurve)
    (h : D.IsotopicB D') : D'.IsMulticurve :=
  hD.of_isotopic h

/-- A multicurve is a link diagram without crossings from which no trivial loop can be
removed. -/
theorem isMulticurve_iff [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) :
    D.IsMulticurve ↔ D.crossings = ∅ ∧ ∀ D' : SurfaceDiagram B, ¬ D.IsLoopRemoval D' := by
  constructor
  · exact fun h => ⟨h.1, fun D' h' => h'.not_isMulticurve h⟩
  · rintro ⟨hc, hl⟩
    refine SurfaceDiagram.isMulticurve_iff.2 ⟨hc, Set.not_nonempty_iff_eq_empty.1 fun hne => ?_⟩
    obtain ⟨D', hD'⟩ := exists_isLoopRemovalOf hne
    exact hl D' hD'

/-! ### An essential loop: the circle about a puncture of the half-plane -/

/-- The punctured half-plane is the half-plane without its point `(2, 0)`. -/
theorem mem_puncturedPlane_iff {z : EuclideanHalfSpace 2} :
    z ∈ PuncturedPlane.surface ↔ ¬ (z.1 0 = 2 ∧ z.1 1 = 0) := by
  rw [PuncturedPlane.mem_surface_iff, not_iff_not]
  constructor
  · rintro rfl
    exact ⟨by simp [PuncturedPlane.centre], by simp [PuncturedPlane.centre]⟩
  · rintro ⟨h0, h1⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · simpa [PuncturedPlane.centre] using h0
    · simpa [PuncturedPlane.centre] using h1

/-- The curve of the diagram about the puncture is the round circle of radius `1` about the
removed point `(2, 0)`. -/
theorem core_carrier :
    PuncturedPlane.core.carrier =
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 0) ^ 2 = 1} :=
  rfl

/-- A closed curve that is a multicurve: on the punctured half-plane the circle about the
puncture is a multicurve, for this loop is essential.  In the whole half-plane the same circle
is a trivial loop and no multicurve. -/
theorem isMulticurve_core : PuncturedPlane.core.IsMulticurve :=
  PuncturedPlane.isMulticurve_core

/-- The loop about the puncture cannot be removed as a trivial loop. -/
theorem not_isLoopRemoval_core (D' : SurfaceDiagram (∅ : Set PuncturedPlane.surface)) :
    ¬ PuncturedPlane.core.IsLoopRemoval D' := fun h =>
  h.not_isMulticurve PuncturedPlane.isMulticurve_core

/-- No isotopy class of multicurves contains both the loop about the puncture and a diagram
without curves. -/
theorem notMem_of_core_mem {c : MulticurveClass (∅ : Set PuncturedPlane.surface)}
    (h : PuncturedPlane.core ∈ c) (D : SurfaceDiagram (∅ : Set PuncturedPlane.surface))
    (hD : D.carrier = ∅) : D ∉ c := by
  intro h'
  obtain ⟨hc, rfl⟩ := MulticurveClass.exists_of_eq_of_mem h
  exact PuncturedPlane.not_isotopic_core_empty D hD ((MulticurveClass.mem_of_iff hc).1 h').2

/-- An essential loop is a basis vector of its own: over a nontrivial ring the class of the loop
about the puncture, in the skein module of the punctured half-plane, is not a multiple of the
class of the empty diagram.  In the whole half-plane the class of the same circle is
`-(A² + A⁻²)` times the class of the empty diagram. -/
theorem mk_core_ne_smul_mk [Nontrivial R] (D : SurfaceDiagram (∅ : Set PuncturedPlane.surface))
    (hD : D.carrier = ∅) (r : R) :
    DiagramSkeinModule.mk R A PuncturedPlane.core ≠ r • DiagramSkeinModule.mk R A D := by
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass R A
    (Set.empty_subset ((𝓡∂ 2).boundary PuncturedPlane.surface))
  have hE := SurfaceDiagram.isMulticurve_of_carrier_eq_empty hD
  intro h
  rw [← hb _ PuncturedPlane.isMulticurve_core, ← hb D hE] at h
  have hne : MulticurveClass.of PuncturedPlane.core PuncturedPlane.isMulticurve_core ≠
      MulticurveClass.of D hE := fun hc =>
    PuncturedPlane.not_isotopic_core_empty D hD ((MulticurveClass.of_eq_of_iff _ _).1 hc)
  have h1 := congrArg (fun x => b.repr x
    (MulticurveClass.of PuncturedPlane.core PuncturedPlane.isMulticurve_core)) h
  simp only [Module.Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne, smul_zero] at h1
  exact one_ne_zero h1

/-! ### Isotopy classes of multicurves -/

/-- The members of an isotopy class of multicurves are multicurves. -/
theorem isMulticurve_of_mem [IsManifold (𝓡∂ 2) ∞ F]
    {c : MulticurveClass B} {D : SurfaceDiagram B} (h : D ∈ c) :
    D.IsMulticurve := by
  obtain ⟨hD, -⟩ := MulticurveClass.exists_of_eq_of_mem h
  exact hD

/-- Every isotopy class of multicurves has a member. -/
theorem exists_mem [IsManifold (𝓡∂ 2) ∞ F]
    (c : MulticurveClass B) : ∃ D : SurfaceDiagram B, D ∈ c := by
  obtain ⟨D, hD, rfl⟩ := MulticurveClass.exists_of_eq c
  exact ⟨D, (MulticurveClass.mem_of_iff hD).2 ⟨hD, IsotopicB.refl D⟩⟩

/-- Every multicurve is a member of exactly one isotopy class of multicurves: the classes
partition the set of multicurves. -/
theorem existsUnique_mem [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) (hD : D.IsMulticurve) :
    ∃! c : MulticurveClass B, D ∈ c := by
  refine ⟨MulticurveClass.of D hD, (MulticurveClass.mem_of_iff hD).2 ⟨hD, IsotopicB.refl D⟩,
    fun c hc => ?_⟩
  obtain ⟨-, rfl⟩ := MulticurveClass.exists_of_eq_of_mem hc
  rfl

/-- The members of one isotopy class are isotopic to one another. -/
theorem isotopic_of_mem [IsManifold (𝓡∂ 2) ∞ F]
    {c : MulticurveClass B} {D D' : SurfaceDiagram B} (h : D ∈ c)
    (h' : D' ∈ c) : D.IsotopicB D' := by
  obtain ⟨hD, rfl⟩ := MulticurveClass.exists_of_eq_of_mem h
  exact ((MulticurveClass.mem_of_iff hD).1 h').2

/-- An isotopy class is closed under isotopy: a link diagram isotopic to a member of the class
is a member of the class. -/
theorem mem_of_isotopic [IsManifold (𝓡∂ 2) ∞ F]
    {c : MulticurveClass B} {D D' : SurfaceDiagram B} (h : D ∈ c)
    (h' : D.IsotopicB D') : D' ∈ c := by
  obtain ⟨hD, rfl⟩ := MulticurveClass.exists_of_eq_of_mem h
  exact (MulticurveClass.mem_of_iff hD).2 ⟨hD.of_isotopic h', h'⟩

/-- Two isotopy classes of multicurves with a common member are equal. -/
theorem eq_of_mem [IsManifold (𝓡∂ 2) ∞ F]
    {c c' : MulticurveClass B} {D : SurfaceDiagram B} (h : D ∈ c) (h' : D ∈ c') :
    c = c' :=
  (existsUnique_mem D (isMulticurve_of_mem h)).unique h h'

/-- Isotopy classes of multicurves with the same members are equal. -/
theorem ext [IsManifold (𝓡∂ 2) ∞ F]
    {c c' : MulticurveClass B} (h : ∀ D : SurfaceDiagram B, D ∈ c ↔ D ∈ c') : c = c' :=
  MulticurveClass.ext h

/-- Every marked surface has a multicurve, the empty one, and it lies in an isotopy class, so
that the set of classes is not empty. -/
theorem exists_mem_of_carrier_eq_empty [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) (hD : D.carrier = ∅) :
    ∃ c : MulticurveClass B, D ∈ c :=
  (existsUnique_mem D (SurfaceDiagram.isMulticurve_of_carrier_eq_empty hD)).exists

/-- The class of one arc is not the class of the empty multicurve: no isotopy class of
multicurves contains both the parabola arc and a diagram without curves. -/
theorem notMem_of_oneArc_mem {c : MulticurveClass Parabolas.B₀} (h : Parabolas.oneArc ∈ c)
    (D : SurfaceDiagram Parabolas.B₀) (hD : D.carrier = ∅) : D ∉ c := by
  intro h'
  obtain ⟨Φ, -, -, -, him, -⟩ := isotopic_of_mem h h'
  rw [hD, Set.image_eq_empty] at him
  exact Parabolas.oneArc_carrier_nonempty.ne_empty him

/-- Isotopy is not equality: the sheared arc `x₀ = 1 - (x₁ - x₀)²` is another diagram than the
parabola arc `x₀ = 1 - x₁²`, and it lies in the same isotopy class of multicurves. -/
theorem shearedArc_mem {c : MulticurveClass Parabolas.B₀} (h : Parabolas.oneArc ∈ c) :
    Parabolas.shearedArc.carrier =
        {x : EuclideanHalfSpace 2 | x.1 0 = 1 - (x.1 1 - x.1 0) ^ 2} ∧
      Parabolas.shearedArc ≠ Parabolas.oneArc ∧ Parabolas.shearedArc ∈ c :=
  ⟨Parabolas.shearedArc_carrier, Parabolas.shearedArc_ne_oneArc,
    mem_of_isotopic h Parabolas.isotopic_oneArc_shearedArc⟩

/-- The isotopies need not fix the boundary: the arc `x₀ = 1 - ((x₁ + 5) / 2)²`, with ends
`(0, -7)` and `(0, -3)`, is disjoint from the parabola arc with ends `(0, -1)` and `(0, 1)` and
lies in its isotopy class of multicurves. -/
theorem stretchedArc_mem {c : MulticurveClass Parabolas.B₀} (h : Parabolas.oneArc ∈ c) :
    Parabolas.pt 0 (-7) le_rfl ∈ Parabolas.stretchedArc.carrier ∧
      Parabolas.pt 0 (-3) le_rfl ∈ Parabolas.stretchedArc.carrier ∧
      Disjoint Parabolas.stretchedArc.carrier Parabolas.oneArc.carrier ∧
      Parabolas.stretchedArc ∈ c :=
  ⟨Parabolas.pt_mem_stretchedArc.1, Parabolas.pt_mem_stretchedArc.2,
    Parabolas.disjoint_stretchedArc_oneArc,
    mem_of_isotopic h Parabolas.isotopic_oneArc_stretchedArc⟩

/-- The isotopies fix the marked points: the parabola arc with ends `(0, 9)` and `(0, 11)`,
beyond the marked point `(0, 5)`, is a multicurve which does not lie in the isotopy class of
the parabola arc with ends `(0, -1)` and `(0, 1)`. -/
theorem highArc_notMem {c : MulticurveClass Parabolas.B₀} (h : Parabolas.oneArc ∈ c) :
    Parabolas.highArc.IsMulticurve ∧ Parabolas.highArc ∉ c :=
  ⟨Parabolas.isMulticurve_highArc, fun h' =>
    Parabolas.not_isotopic_oneArc_highArc (isotopic_of_mem h h')⟩

/-- The parabola arc lies in an isotopy class of multicurves, with the sheared arc and without
the arc beyond the marked point and the empty diagram. -/
theorem exists_oneArc_mem :
    ∃ c : MulticurveClass Parabolas.B₀, Parabolas.oneArc ∈ c ∧ Parabolas.shearedArc ∈ c ∧
      Parabolas.highArc ∉ c ∧ Circle.emptyDiagram Parabolas.B₀ ∉ c := by
  obtain ⟨c, hc⟩ := (existsUnique_mem _ Parabolas.isMulticurve_oneArc).exists
  exact ⟨c, hc, (shearedArc_mem hc).2.2, (highArc_notMem hc).2,
    notMem_of_oneArc_mem hc _ (Circle.emptyDiagram_carrier _)⟩

/-! ### Multicurves as subsets of the surface

`Surface.IsMulticurve` is the notion of a multicurve as a subset of a surface without marked
points: a finite disjoint union of simple closed curves none of which bounds a disc.  The
tests below tie it to the multicurve diagrams of this module. -/

/-- A diagram is a multicurve exactly when it has no crossing and none of its components is a
contractible simple closed curve of the surface, in the sense of `Surface.IsContractibleCurve`. -/
theorem isMulticurve_iff_not_isContractibleCurve [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) :
    D.IsMulticurve ↔ D.crossings = ∅ ∧
      ∀ p ∈ D.carrier, ¬ Surface.IsContractibleCurve (connectedComponentIn D.carrier p) :=
  Iff.rfl

/-- A multicurve diagram whose curve is a single simple closed curve has a multicurve of the
surface in the sense of subsets, a simple closed curve that bounds no disc, as its curve. -/
theorem surface_isMulticurve_carrier [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) (hD : D.IsMulticurve)
    (hC : Surface.IsSimpleClosedCurve D.carrier) : Surface.IsMulticurve D.carrier := by
  refine Surface.IsSimpleClosedCurve.isMulticurve_of_not_isContractibleCurve hC ?_
  rintro ⟨γ, hγ, hr, hn⟩
  have hne : D.carrier.Nonempty := by
    rw [← hr]
    exact Set.range_nonempty _
  obtain ⟨p, hp⟩ := hne
  have hconn : IsConnected D.carrier := by
    rw [← hr]
    exact isConnected_range γ.continuous
  refine hD.2 p hp ⟨γ, hγ, ?_, hn⟩
  rw [hr]
  exact (hconn.isPreconnected.connectedComponentIn hp).symm

/-- Both notions accept the empty diagram: its curve is the empty multicurve of the surface. -/
theorem surface_isMulticurve_emptyDiagram (B : Set (EuclideanHalfSpace 2)) :
    (Circle.emptyDiagram B).IsMulticurve ∧ Surface.IsMulticurve (Circle.emptyDiagram B).carrier :=
  ⟨Circle.isMulticurve_emptyDiagram B, Surface.isMulticurve_empty⟩

/-- The round circle of the half-plane bounds a disc. -/
theorem boundsDisk_circle (a : ℝ) : Surface.BoundsDisk (Circle.circle a) := by
  have hT : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hpos : ∀ z : Metric.closedBall (0 : ℂ) 1, 0 ≤ 2 + (z : ℂ).re := fun z => by
    have h1 := Complex.abs_re_le_norm (z : ℂ)
    have h3 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h2 := (abs_le.1 (h1.trans h3)).1
    linarith
  let f : Metric.closedBall (0 : ℂ) 1 → EuclideanHalfSpace 2 := fun z =>
    ⟨!₂[2 + (z : ℂ).re, a + (z : ℂ).im], by
      simp only [Matrix.cons_val_zero]
      exact hpos z⟩
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hinj : Function.Injective f := by
    intro z w hzw
    have h := congrArg Subtype.val hzw
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Subtype.ext (Complex.ext (by linarith) (by linarith))
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨f, (hf.isClosedEmbedding hinj).isEmbedding, ?_⟩
  ext x
  rw [Circle.mem_circle_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖(z : ℂ)‖ = 1 := hz
    have h := Complex.sq_norm (z : ℂ)
    rw [hz', Complex.normSq_apply] at h
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · intro hx
    have hz : ‖(⟨x.1 0 - 2, x.1 1 - a⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only
      rw [hx, Real.sqrt_one]
    refine ⟨⟨⟨x.1 0 - 2, x.1 1 - a⟩, mem_closedBall_zero_iff.2 hz.le⟩, hz, ?_⟩
    apply Subtype.ext
    change (!₂[2 + (x.1 0 - 2), a + (x.1 1 - a)] : EuclideanSpace ℝ (Fin 2)) = x.1
    ext i
    fin_cases i <;> simp

/-- Both notions reject the trivial loop: the round circle of the half-plane is a multicurve
neither as a link diagram nor as a subset of the surface. -/
theorem not_surface_isMulticurve_circleDiagram (B : Set (EuclideanHalfSpace 2)) (a : ℝ) :
    ¬ (Circle.circleDiagram B a).IsMulticurve ∧
      ¬ Surface.IsMulticurve (Circle.circleDiagram B a).carrier := by
  have hT : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  exact ⟨Circle.not_isMulticurve_circleDiagram B a,
    Surface.BoundsDisk.not_isMulticurve (boundsDisk_circle a)⟩

/-- Isotopic link diagrams have isotopic curves, in the sense of `Surface.IsotopicB`: the time
slices of an isotopy of the surface are homeomorphisms, and they move the first curve onto the
second through embeddings. -/
theorem isotopic_carrier [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B} (h : D.IsotopicB D') :
    Surface.IsotopicB D.carrier D'.carrier := by
  obtain ⟨Φ, h1, h0, -, himg, -⟩ := h
  have hsymm : ∀ x, (Φ.symm x).1 = x.1 := fun x => by
    have := h1 (Φ.symm x)
    simpa using this.symm
  refine ⟨fun p => (Φ ((p.1 : ℝ), (p.2 : F))).2, ?_, ?_, ?_, ?_⟩
  · exact continuous_snd.comp (Φ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  · intro t
    let e : F ≃ₜ F :=
      { toFun := fun p => (Φ ((t : ℝ), p)).2
        invFun := fun q => (Φ.symm ((t : ℝ), q)).2
        left_inv := fun p => by
          have : Φ ((t : ℝ), p) = ((t : ℝ), (Φ ((t : ℝ), p)).2) := Prod.ext (h1 _) rfl
          simp only
          rw [← this]
          simp
        right_inv := fun q => by
          have : Φ.symm ((t : ℝ), q) = ((t : ℝ), (Φ.symm ((t : ℝ), q)).2) :=
            Prod.ext (hsymm _) rfl
          simp only
          rw [← this]
          simp
        continuous_toFun := continuous_snd.comp
          (Φ.continuous.comp (continuous_const.prodMk continuous_id))
        continuous_invFun := continuous_snd.comp
          (Φ.symm.continuous.comp (continuous_const.prodMk continuous_id)) }
    exact e.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  · intro x
    simp [h0]
  · rw [← himg]
    ext q
    simp [Set.mem_image]

/-- Taking curves is compatible with the two notions of class: two members of one class of
multicurve diagrams whose curves are multicurves of the surface in the sense of subsets have
curves of the same class in `Surface.MulticurveClass`. -/
theorem surface_mk_carrier_eq_of_mem [IsManifold (𝓡∂ 2) ∞ F]
    {c : MulticurveClass B} {D D' : SurfaceDiagram B}
    (h : D ∈ c) (h' : D' ∈ c) (hC : Surface.IsMulticurve D.carrier)
    (hC' : Surface.IsMulticurve D'.carrier) :
    Surface.MulticurveClass.mk D.carrier hC = Surface.MulticurveClass.mk D'.carrier hC' :=
  (Surface.MulticurveClass.mk_eq_mk_iff hC hC').2
    (isotopic_carrier (isotopic_of_mem h h'))

/-! ### The skein module presented by links

`Skein.MarkedSkeinModule` presents the skein module of a marked surface by the framed links of
the thickened surface, this module presents it by link diagrams.  The first two tests below
compare the two on the closed half-plane with the two marked points `(0, -1)` and `(0, 1)`.

For a surface without marked points the two presentations are tied by a linear map
(`exists_linearMap_skeinModule`): the skein module `Skein.SkeinModule` of an oriented
three-manifold which is an `I`-bundle over the surface, presented by the framed links of the
three-manifold, maps to this module, and a framed link in the zero section goes to a power of
`-A³` times the class of a diagram of the link. -/

/-- The trivial loop in the two presentations: the class of a trivial framed knot is
`-(A² + A⁻²)` times the class of the empty link, the unit of the skein algebra, and the class of
a round circle is `-(A² + A⁻²)` times the class of the empty diagram. -/
theorem mk_loopLink_and_mk_circleDiagram (R : Type*) [CommRing R] (A : Rˣ) (a : ℝ) :
    MarkedSkeinModule.mk HalfPlaneBand.halfPlaneOrientation R A MarkedSkeinSanity.loopLink =
        -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          (1 : MarkedSkeinModule HalfPlaneBand.halfPlaneOrientation HalfPlaneBand.markedPair
            R A) ∧
      DiagramSkeinModule.mk R A (Circle.circleDiagram HalfPlaneBand.markedPair a) =
        -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          DiagramSkeinModule.mk R A (Circle.emptyDiagram HalfPlaneBand.markedPair) :=
  ⟨MarkedSkeinSanity.mk_loopLink R A, mk_circleDiagram R A HalfPlaneBand.markedPair a⟩

/-- The framing relation in the two presentations, with the same sign: the class of the kink, a
trivial framed knot with one more twist of the framing, is `-A³` times the class of the trivial
framed knot, and the class of the figure-eight diagram marked outside its lobes is `-A³` times
the class of a round circle. -/
theorem mk_kinkLink_and_mk_figureEight (R : Type*) [CommRing R] (A : Rˣ) (a : ℝ) :
    MarkedSkeinModule.mk HalfPlaneBand.halfPlaneOrientation R A MarkedSkeinSanity.kinkLink =
        -((A : R) ^ 3 •
          MarkedSkeinModule.mk HalfPlaneBand.halfPlaneOrientation R A
            MarkedSkeinSanity.loopLink) ∧
      DiagramSkeinModule.mk R A (FigureEight.outer HalfPlaneBand.markedPair) =
        -((A : R) ^ 3 •
          DiagramSkeinModule.mk R A (Circle.circleDiagram HalfPlaneBand.markedPair a)) :=
  ⟨(MarkedSkeinSanity.mk_kinkLink R A).2, by
    rw [mk_figureEight_outer R A HalfPlaneBand.markedPair a, neg_smul]⟩

/-- **The diagram map from the skein module of links.**  Let `M` be an oriented three-manifold
which is a smooth `I`-bundle over the surface `F`, with projection `p` and zero section `s`; the
thickened surface `F × [0, 1]` is one.  There is a linear map from the Kauffman bracket skein
module of `M`, which is presented by the framed links of `M`, to the skein module of the link
diagrams of `F`, without marked points, under which the class of every framed link that frames
the copy `s '' C` in the zero section of a subset `C` of `F` goes to a power of `-A³` times the
class of a link diagram without crossings whose underlying subset is `C`.  The map is the one
of `Skein.Fibred.exists_linearMap_shadow`, which sends the class of every framed link in
general position with respect to `p` to a power of `-A³` times the class of its diagram. -/
theorem exists_linearMap_skeinModule
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} (hE : Module.finrank ℝ E = 3)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation I M) (p : M → F) (s : F → M)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ Φ : SkeinModule o R A →ₗ[R] DiagramSkeinModule R A (∅ : Set F),
      ∀ (C : Set F) (L : FramedLink I M), L.IsFramingOf (s '' C) →
        ∃ (D : SurfaceDiagram (∅ : Set F)) (k : ℤ), D.carrier = C ∧ D.crossings = ∅ ∧
          Φ (SkeinModule.mk o R A L) =
            (((-(A ^ 3)) ^ k : Rˣ) : R) • DiagramSkeinModule.mk R A D := by
  have hp := Skein.Fibred.isSmoothlyFibred_of_isIBundleWithZeroSection hE hps o
  obtain ⟨Φ, -, hΦ⟩ := Skein.Fibred.exists_linearMap_shadow hp R A
    (T := fun C => ∃ γ : C(Circle, F), Topology.IsEmbedding γ ∧ Set.range γ = C ∧ γ.Nullhomotopic)
    (fun C hC => hC.isContractibleCurve)
  exact ⟨Φ, fun C L hL => Skein.Fibred.exists_surfaceDiagram_of_isFramingOf hE hps o hΦ hL⟩

end Skein.DiagramSkeinSanity
