/-
The collapse of the cube onto the shadow inside a loop.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopCollapse
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopSpace
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.DiagramCollapse

/-!
# The cube over a diagram inside a loop

The cube of `ℝ⁴` collapses onto the sheared shadow of the diagram, whose rectangle collapses onto
the region inside the loop, the walls and collars lying over that region.

* `HandleCalculus.Shadow.IsLoopDiagram.polyhedronCollapses_cube`: the collapse.
-/

noncomputable section

open Set Function Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines

namespace HandleCalculus.Shadow

variable {σ ρ : ℝ} {c : Fin 7 → ℝ × ℝ} {S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)}
  {g : ℝ × ℝ → ℝ}

/-- The sheared copy of the plane in `ℝ⁴`. -/
def plateLift (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  heightShear g ![p.1, p.2, 0, 0]

/-- It is a piecewise affine embedding. -/
theorem isPLEmbeddingOn_plateLift (hg : IsPiecewiseAffineOn g univ) {Z : Set (ℝ × ℝ)}
    (hZ : IsCompactPolyhedron Z) : IsPLEmbeddingOn Z (plateLift g) := by
  have h : IsPiecewiseAffineOn (fun p : ℝ × ℝ => (![p.1, p.2, 0, 0] : Fin 4 → ℝ)) Z :=
    isPiecewiseAffineOn_pi fun i => by
      fin_cases i
      exacts [isPiecewiseAffineOn_fst.mono (subset_univ _),
        isPiecewiseAffineOn_snd.mono (subset_univ _), isPiecewiseAffineOn_const _ _,
        isPiecewiseAffineOn_const _ _]
  refine isPLEmbeddingOn_of_injOn hZ ((isPLAut_heightShear hg).1.comp h (mapsTo_univ _ _))
    fun p _ q _ e => ?_
  have e' := (heightShear g).injective e
  exact Prod.ext (by simpa using congrFun e' 0) (by simpa using congrFun e' 1)

/-- The sheared images of plane sets in the rectangle and in the region. -/
theorem plateLift_image (g : ℝ × ℝ → ℝ) (Z : Set (ℝ × ℝ)) :
    plateLift g '' Z = heightShear g '' {y | planePos y ∈ Z ∧ y 2 = 0 ∧ y 3 = 0} := by
  show (fun p => heightShear g ![p.1, p.2, 0, 0]) '' Z = _
  rw [← image_image (heightShear g) (fun p : ℝ × ℝ => (![p.1, p.2, 0, 0] : Fin 4 → ℝ))]
  congr 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨by simpa [planePos] using hp, rfl, rfl⟩
  · rintro ⟨hy, h2, h3⟩
    refine ⟨planePos y, hy, ?_⟩
    ext i
    fin_cases i <;> simp [planePos, h2, h3]

variable (h : IsLoopDiagram σ ρ c S)

include h

/-- The shadow inside the loop lies in that of the diagram. -/
theorem IsLoopDiagram.loopSpace_subset : loopSpace c S ⊆ diagramSpace σ ρ S := by
  refine union_subset_union_left _ fun y hy => ?_
  obtain ⟨a, b⟩ := h.shape.abs_lt hy.1
  exact ⟨a.le.trans h.le_σ, b.le.trans h.le_ρ, hy.2⟩

/-- The sheared shadow inside the loop is a compact polyhedron. -/
theorem IsLoopDiagram.isCompactPolyhedron (hg : IsPiecewiseAffineOn g univ) :
    IsCompactPolyhedron (heightShear g '' loopSpace c S) := by
  rw [loopSpace, image_union]
  refine isCompactPolyhedron_union ?_ ?_
  · rw [show loopPlate c = {y | planePos y ∈ loopRegion c ∧ y 2 = 0 ∧ y 3 = 0} from rfl,
      ← plateLift_image]
    exact isCompactPolyhedron_image h.shape.isCompactPolyhedron
      (isPiecewiseAffineOn_of_isPLEmbeddingOn
        (isPLEmbeddingOn_plateLift hg h.shape.isCompactPolyhedron))
  · simp only [image_iUnion]
    exact isCompactPolyhedron_biUnion S fun e _ => isCompactPolyhedron_image
      (isCompactPolyhedron_pieceOver_liftedEdge e (by unfold edgeTop; split <;> norm_num))
      ((isPLAut_heightShear hg).1.mono (subset_univ _))

/-- The cube collapses onto the sheared shadow inside the loop and any polyhedron in its top that
collapses onto the sheared graph. -/
theorem IsLoopDiagram.polyhedronCollapses_cube (hσ : σ < 1) (hρ : ρ < 1)
    (hg : IsPiecewiseAffineOn g univ) (hg1 : ∀ q, |g q| < 1)
    (hS : ∀ e ∈ S, ∀ q ∈ liftedEdge e, |q.2 + g q.1| < 1) {A : Set (Fin 3 → ℝ)}
    (hA1 : A ⊆ Icc (-1) 1) (hA : PolyhedronCollapses A (highGraph S g)) :
    PolyhedronCollapses (Icc (-1 : Fin 4 → ℝ) 1)
      (heightShear g '' loopSpace c S ∪ {p | p 3 = 1 ∧ Fin.init p ∈ A}) := by
  have hcube := h.diagram.polyhedronCollapses_cube hσ hρ hg hg1 hS hA1 hA
  set rect : Set (ℝ × ℝ) := {p | |p.1| ≤ σ ∧ |p.2| ≤ ρ}
  have hrect := h.shape.polyhedronCollapses_rectangle h.le_σ h.le_ρ
  have hrectc := (isCompactPolyhedron_of_collapse hrect).1
  have hcol := polyhedronCollapses_image (isPLEmbeddingOn_plateLift hg hrectc) subset_rfl hrect
  rw [plateLift_image, plateLift_image] at hcol
  have hplate : {y : Fin 4 → ℝ | planePos y ∈ rect ∧ y 2 = 0 ∧ y 3 = 0} = plate σ ρ := by
    ext y
    simp [rect, plate, planePos, and_assoc]
  rw [hplate] at hcol
  set P := ⋃ e ∈ S, pieceOver (liftedEdge e) (edgeTop e.2) with hP
  have hAc := (isCompactPolyhedron_of_collapse hA).1
  have hPc : IsCompactPolyhedron (heightShear g '' P) := by
    simp only [P, image_iUnion]
    exact isCompactPolyhedron_biUnion S fun e _ => isCompactPolyhedron_image
      (isCompactPolyhedron_pieceOver_liftedEdge e (by unfold edgeTop; split <;> norm_num))
      ((isPLAut_heightShear hg).1.mono (subset_univ _))
  have htop : IsCompactPolyhedron {p : Fin 4 → ℝ | p 3 = 1 ∧ Fin.init p ∈ A} := by
    convert isCompactPolyhedron_band hAc (le_refl (1 : ℝ)) using 1
    ext p
    simp only [band, mem_ofPred_eq]
    exact ⟨fun ⟨a, b⟩ => ⟨b, a.ge, a.le⟩, fun ⟨b, a, a'⟩ => ⟨le_antisymm a' a, b⟩⟩
  have := collapse_union hcol (isCompactPolyhedron_union hPc htop) ?_
  · rw [diagramSpace, image_union, union_assoc] at hcube
    rw [loopSpace, image_union, union_assoc]
    exact polyhedronCollapses_trans hcube this
  rintro _ ⟨⟨y, hy, rfl⟩, hy'⟩
  obtain ⟨-, -, h2, h3⟩ := hy
  rcases hy' with ⟨z, hz, hzy⟩ | ⟨htop, -⟩
  · obtain rfl := (heightShear g).injective hzy
    obtain ⟨e, he, r, hr, -⟩ : ∃ e ∈ S, z ∈ pieceOver (liftedEdge e) (edgeTop e.2) := by
      simpa [P] using hz
    refine ⟨z, ⟨h.segment_subset he ?_, h2, h3⟩, rfl⟩
    obtain ⟨t, ht, htr⟩ := mem_liftedEdge_iff.1 hr
    rw [segment_eq_image']
    exact ⟨t, ht, congrArg Prod.fst htr⟩
  · simp [heightShear_apply, h3] at htop

end HandleCalculus.Shadow
