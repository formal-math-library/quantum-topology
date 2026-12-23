import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Slide
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Strands
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Slabs and the straightening of strands in them

Strands are admissible at a level of a band when they cross its line transversally, upright and at
different heights. A slab is a closed strip of a band with finitely many gates, open convex sets of
places, each with a target and a branch of the angle. A tangle is good for a slab when its points in
the strip run through the gates transversally, one strand through each. Such strands are slid to
the targets and turned upright on the middle line.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

variable (F) in
/-- A strip of a band with gates, each with a target and a branch of the angle. -/
structure Slab where
  /-- The band. -/
  band : LevelBand F
  /-- The middle level. -/
  centre : ℝ
  /-- Half the width. -/
  width : ℝ
  width_pos : 0 < width
  /-- The number of gates. -/
  numGates : ℕ
  /-- The gates, sets of places `t + i h`. -/
  gate : Fin numGates → Set ℂ
  /-- The targets. -/
  target : Fin numGates → ℂ
  /-- A vector near which the framing of the strand points. -/
  branch : Fin numGates → ℂ
  isOpen_gate : ∀ j, IsOpen (gate j)
  convex_gate : ∀ j, Convex ℝ (gate j)
  disjoint_gate : Pairwise (Disjoint on gate)
  target_mem : ∀ j, target j ∈ gate j
  height_mem : ∀ j, ∀ P ∈ gate j, P.im ∈ Ioo (0 : ℝ) 1
  branch_ne : ∀ j, branch j ≠ 0
  target_injective : Injective fun j => (target j).im

namespace Slab

variable (D : Slab F)

/-- The closed strip of a slab. -/
def region : Set F := D.band.strip (D.centre - D.width) (D.centre + D.width)

/-- The strip of a slab is closed. -/
lemma isClosed_region : IsClosed D.region := D.band.isClosed_strip _ _

/-- The middle line lies in the strip. -/
lemma line_subset_region : D.band.strip D.centre D.centre ⊆ D.region :=
  D.band.strip_mono (by linarith [D.width_pos]) (by linarith [D.width_pos])

/-- The cut-off function of the levels. -/
def cutoff : ContDiffBump D.centre :=
  ⟨D.width / 2, D.width, by linarith [D.width_pos], by linarith [D.width_pos]⟩

/-- The cut-off is one at the middle level. -/
lemma cutoff_centre : D.cutoff D.centre = 1 :=
  D.cutoff.one_of_mem_closedBall (Metric.mem_closedBall_self D.cutoff.rIn_pos.le)

/-- Outside the strip the cut-off and its derivative vanish. -/
lemma cutoff_eq_zero {x : ℝ} (hx : x ∉ Icc (D.centre - D.width) (D.centre + D.width)) :
    D.cutoff x = 0 ∧ deriv D.cutoff x = 0 := by
  have hev : (D.cutoff : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    refine D.cutoff.zero_of_le_dist (le_of_not_gt fun h => hy ?_)
    rw [Real.dist_eq, abs_lt] at h
    change -D.width < _ ∧ _ < D.width at h
    exact ⟨by linarith, by linarith⟩
  exact ⟨hev.self_of_nhds, hev.deriv_eq.trans (deriv_const _ _)⟩

/-- A fraction of the cut-off lies in the unit interval. -/
lemma cutoff_mul_mem {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    l * D.cutoff x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hl.1 D.cutoff.nonneg, mul_le_one₀ hl.2 D.cutoff.nonneg D.cutoff.le_one⟩

end Slab

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- A framed point is upright: its vector is vertical upwards. -/
def IsUpright (p : FramedPoint F) : Prop := ∃ c > (0 : ℝ), p.vector = (0, c)

/-- The velocity of a strand in the coordinates of a band. -/
def coordVelocity (b : LevelBand F) (γ : ℝ → FramedPoint F) (s : ℝ) : ℝ × ℂ :=
  deriv (fun u => (b.coords (γ u)).1) s

/-- The strands cross the line of the level `r` transversally. -/
def IsTransverseAt (b : LevelBand F) (r : ℝ) (γ : Strands F n m) : Prop :=
  ∀ c, ∀ s ∈ times c, (γ c s).proj.1 ∈ b.strip r r → (coordVelocity b (γ c) s).1 ≠ 0

/-- The strands cross the line of the level `r` transversally, upright and at different heights. -/
structure IsAdmissibleAt (b : LevelBand F) (r : ℝ) (γ : Strands F n m) : Prop where
  transverse : IsTransverseAt b r γ
  upright : ∀ c, ∀ s ∈ times c, (γ c s).proj.1 ∈ b.strip r r → IsUpright (γ c s)
  heights : ∀ c c', ∀ s ∈ times c, ∀ s' ∈ times c', (γ c s).proj.1 ∈ b.strip r r →
    (γ c' s').proj.1 ∈ b.strip r r → (γ c s).proj.2 = (γ c' s').proj.2 → SameTime c s c' s'

namespace Slab

variable (D : Slab F)

/-- The condition on a strand of coordinates `e` and velocity `v` to pass through the gate `j`. -/
def Passes (j : Fin D.numGates) (e : (ℝ × ℂ) × (ℝ × ℂ)) (v : ℝ × ℂ) : Prop :=
  e.1.2 ∈ D.gate j ∧ v.1 ≠ 0 ∧ residual v.1 v.2 e.2 / D.branch j ∈ Complex.slitPlane

/-- The strands in the strip run transversally through the gates, one through each. -/
structure IsGood (γ : Strands F n m) : Prop where
  covered : ∀ c, ∀ s ∈ times c, (γ c s).proj.1 ∈ D.region →
    ∃ j, D.Passes j (D.band.coords (γ c s)) (coordVelocity D.band (γ c) s)
  separated : ∀ c c', ∀ s ∈ times c, ∀ s' ∈ times c', ∀ j, (γ c s).proj.1 ∈ D.region →
    (γ c' s').proj.1 ∈ D.region → (D.band.coords (γ c s)).1.2 ∈ D.gate j →
    (D.band.coords (γ c' s')).1.2 ∈ D.gate j →
    D.band.level (γ c s).proj.1 = D.band.level (γ c' s').proj.1 → SameTime c s c' s'

/-- The coordinates of a point slid in the gate `j` by the fraction `l` of the cut-off. -/
def slidCoords (l : ℝ) (j : Fin D.numGates) (e : (ℝ × ℂ) × (ℝ × ℂ)) (v : ℝ × ℂ) :
    (ℝ × ℂ) × (ℝ × ℂ) :=
  ((e.1.1, slidePlace (l * D.cutoff e.1.1) (D.target j) e.1.2),
    slideVector (l * D.cutoff e.1.1) (l * deriv D.cutoff e.1.1) (D.target j) (D.branch j)
      v.1 e.1.2 v.2 e.2)

/-- A strand slid in the gate `j`. -/
def slidBy (l : ℝ) (j : Fin D.numGates) (γ : ℝ → FramedPoint F) (s : ℝ) : FramedPoint F :=
  D.band.point (D.slidCoords l j (D.band.coords (γ s)) (coordVelocity D.band γ s))

open scoped Classical in
/-- A strand slid in whichever gate it is. -/
def slid (l : ℝ) (γ : ℝ → FramedPoint F) (s : ℝ) : FramedPoint F :=
  if h : ∃ j, (D.band.coords (γ s)).1.2 ∈ D.gate j then D.slidBy l h.choose γ s else γ s

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A place lies in one gate at most. -/
lemma gate_unique {j k : Fin D.numGates} {P : ℂ} (hj : P ∈ D.gate j) (hk : P ∈ D.gate k) :
    j = k :=
  by_contra fun h => (D.disjoint_gate h).notMem_of_mem_left hj hk

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A strand in a gate is slid by that gate. -/
lemma slid_eq_slidBy {l : ℝ} {γ : ℝ → FramedPoint F} {s : ℝ} {j : Fin D.numGates}
    (hj : (D.band.coords (γ s)).1.2 ∈ D.gate j) : D.slid l γ s = D.slidBy l j γ s := by
  have h : ∃ k, (D.band.coords (γ s)).1.2 ∈ D.gate k := ⟨j, hj⟩
  rw [slid, dif_pos h, D.gate_unique h.choose_spec hj]

/-- Nothing moves where the fraction of the cut-off vanishes. -/
lemma slidBy_eq_self {l : ℝ} {j : Fin D.numGates} {γ : ℝ → FramedPoint F} {s : ℝ}
    (hr : (γ s).proj.1 ∈ D.band.range)
    (hW : residual (coordVelocity D.band γ s).1 (coordVelocity D.band γ s).2
      (D.band.coords (γ s)).2 ≠ 0)
    (h : l * D.cutoff (D.band.coords (γ s)).1.1 = 0 ∧
      l * deriv D.cutoff (D.band.coords (γ s)).1.1 = 0) : D.slidBy l j γ s = γ s := by
  rw [slidBy, slidCoords, h.1, h.2, slidePlace_zero, slideVector_zero _ _ _ _ (D.branch_ne j) hW]
  exact D.band.point_coords hr

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Sliding keeps a point in the band at its level. -/
lemma level_slidBy (l : ℝ) (j : Fin D.numGates) (γ : ℝ → FramedPoint F) (s : ℝ) :
    (D.slidBy l j γ s).proj.1 ∈ D.band.range ∧
      D.band.level (D.slidBy l j γ s).proj.1 = D.band.level (γ s).proj.1 :=
  ⟨⟨_, rfl⟩, D.band.level_toFun _⟩

/-- The coordinates of a slid point. -/
lemma coords_slidBy (l : ℝ) (j : Fin D.numGates) (γ : ℝ → FramedPoint F) (s : ℝ) :
    D.band.coords (D.slidBy l j γ s) =
      D.slidCoords l j (D.band.coords (γ s)) (coordVelocity D.band γ s) :=
  D.band.coords_point _

end Slab

variable {κ : Type*}

open scoped Classical in
/-- A strand slid in the slabs `D` by the fractions `l`. -/
def slideStrand (D : κ → Slab F) (l : κ → ℝ) (γ : ℝ → FramedPoint F) (s : ℝ) : FramedPoint F :=
  if h : ∃ k, (γ s).proj.1 ∈ (D k).region then (D h.choose).slid (l h.choose) γ s else γ s

/-- All strands slid in the slabs. -/
def slideStrands (D : κ → Slab F) (l : κ → ℝ) (γ : Strands F n m) : Strands F n m :=
  fun c => slideStrand D l (γ c)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A point outside all the strips stays. -/
lemma slideStrand_of_notMem {D : κ → Slab F} {l : κ → ℝ} {γ : ℝ → FramedPoint F} {s : ℝ}
    (h : ∀ k, (γ s).proj.1 ∉ (D k).region) : slideStrand D l γ s = γ s := by
  rw [slideStrand, dif_neg (not_exists.2 h)]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A point in a strip and a gate is slid by them. -/
lemma slideStrand_of_mem {D : κ → Slab F} (hD : Pairwise (Disjoint on fun k => (D k).region))
    {l : κ → ℝ} {γ : ℝ → FramedPoint F} {s : ℝ} {k : κ} (hk : (γ s).proj.1 ∈ (D k).region)
    {j : Fin (D k).numGates} (hj : ((D k).band.coords (γ s)).1.2 ∈ (D k).gate j) :
    slideStrand D l γ s = (D k).slidBy (l k) j γ s := by
  have h : ∃ k', (γ s).proj.1 ∈ (D k').region := ⟨k, hk⟩
  have he : h.choose = k := by_contra fun hne => (hD hne).notMem_of_mem_left h.choose_spec hk
  rw [slideStrand, dif_pos h, he, (D k).slid_eq_slidBy hj]

end Canon.Skein
