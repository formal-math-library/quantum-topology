import Canon.Topology.Plane.JordanSchoenflies.Log
import Canon.Topology.Plane.JordanSchoenflies.Jordan
import Canon.Topology.Plane.JordanSchoenflies.Theta
import Canon.Topology.Plane.JordanSchoenflies.Access
import Canon.Topology.Plane.JordanSchoenflies.Cut
import Canon.Topology.Plane.JordanSchoenflies.Cells
import Canon.Topology.Plane.JordanSchoenflies.Mesh
import Canon.Topology.Plane.JordanSchoenflies.Limit
import Canon.Topology.Plane.JordanSchoenflies.Forms

/-!
# Jordan curves and the Schoenflies theorem in the plane

The imported files prove each step under hypotheses supplied by earlier steps. Here those
hypotheses are discharged in order, which gives the final statements on Jordan curves, arcs and
discs with no conditions left over.
-/

noncomputable section
open Set Topology Metric

namespace Schoenflies

/-- The Jordan curve theorem, in the form used by the later steps. -/
theorem jct_holds : JCT :=
  unique_jct logCrit (by
    intro C hC h₁ h₂ h₃
    exact Jordan.exists_exists logCrit crossing hC h₁ h₂ h₃)

/-- The lemma on theta curves, in the form used by the later steps. -/
theorem theta_holds : Theta :=
  theta logCrit jct_holds

/-- Repeatedly cutting along lines comes to an end. -/
theorem cutInd_holds : CutInd :=
  Cut.sep_cutInd jct_holds theta_holds
    (Cut.hfin jct_holds theta_holds)
    (Cut.hex jct_holds theta_holds)

/-- The region inside a Jordan curve can be subdivided as finely as desired. -/
theorem mesh_holds : Mesh := by
  have acc := access jct_holds
  exact Grid.mesh_of_nice jct_holds theta_holds acc cutInd_holds sqFacts
    (splitStep jct_holds theta_holds)
    (Grid.nice_niceV logCrit jct_holds theta_holds acc)
    (Grid.nice_niceH logCrit jct_holds theta_holds acc)

/-- Any homeomorphism between a Jordan curve and the square can be extended across the inside. -/
theorem schoen_holds : Schoen :=
  schoen jct_holds sqFacts (splitStep jct_holds theta_holds) mesh_holds

/-- For a compact set `L` and a point `p` off `L`, the function `u - p` has a continuous logarithm
on `L` exactly when `p` does not lie in a bounded hole of `L`. -/
theorem log_criterion
    (L : Set ℂ) (p : ℂ)
    (compact : IsCompact L) (off : p ∉ L) :
    p ∉ ins L ↔
      ∃ lg : ℂ → ℂ,
        ContinuousOn lg L ∧
          ∀ u : ℂ, u ∈ L → Complex.exp (lg u) = u - p := by
  apply logCrit
  all_goals assumption

/-- The inside and the outside of a Jordan curve are connected, and each has the curve as its
frontier. -/
theorem jordan_curve
    {C : Set ℂ} (jordan : IsJordan C) :
    IsOpen (ins C) ∧
      IsConnected (ins C) ∧
      IsConnected (Cᶜ \ ins C) ∧
      frontier (ins C) = C ∧
      frontier (Cᶜ \ ins C) = C := by
  apply jct_holds
  assumption

/-- Two distinct points split a Jordan curve into two arcs, and a crosscut between them separates
the inside into two pieces. -/
theorem theta_curve :
    (∀ (C : Set ℂ) (p q : ℂ),
      IsJordan C → p ∈ C → q ∈ C → p ≠ q →
        ∃ S T : Set ℂ, IsSplit C S T p q) ∧
    ∀ (C X S T : Set ℂ) (p q : ℂ),
      IsJordan C → IsCrosscut C X p q → IsSplit C S T p q →
        IsJordan (S ∪ X) ∧
        IsJordan (T ∪ X) ∧
        Disjoint (ins (S ∪ X)) (ins (T ∪ X)) ∧
        ins C =
          ins (S ∪ X) ∪ ins (T ∪ X) ∪ (X \ {p, q}) ∧
        ∀ u : ℂ, u ∈ S → u ≠ p → u ≠ q →
          Accessible C u → Accessible (S ∪ X) u :=
  theta_holds

/-- The complement of an arc is connected, and an arc has no inside. -/
theorem arc_not_separating
    {X : Set ℂ} {p q : ℂ} (arc : IsArc X p q) :
    IsConnected Xᶜ ∧ ins X = ∅ :=
  ⟨Jordan.arc_compl_conn logCrit arc, Jordan.arc_ins logCrit arc⟩

/-- Every embedding of the circle in the plane extends to an embedding of the closed disc, whose
image is the curve together with its inside. -/
theorem schoenflies_disc
    (f : Circle → ℂ)
    (cont : Continuous f) (inj : Function.Injective f) :
    ∃ F : closedBall (0 : ℂ) 1 → ℂ,
      IsEmbedding F ∧ range F = ins (range f) ∪ range f ∧
        ∀ u : Circle,
          F ⟨u, by simp [Circle.norm_coe]⟩ = f u := by
  apply discTheorem jct_holds sqFacts schoen_holds
  all_goals assumption

/-- Every embedding of the circle in the plane is the restriction of a homeomorphism of the plane,
which carries the open disc onto the inside of the curve. -/
theorem schoenflies_plane
    (f : Circle → ℂ)
    (cont : Continuous f) (inj : Function.Injective f) :
    ∃ H : ℂ ≃ₜ ℂ,
      (∀ u : Circle, H u = f u) ∧
        H '' ball 0 1 = ins (range f) := by
  apply planeTheorem jct_holds sqFacts schoen_holds
  all_goals assumption

/-- An embedded circle in the closed half plane extends to an embedded disc in the closed half
plane. -/
theorem schoenflies_halfPlane
    (f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      EuclideanHalfSpace 2) (emb : IsEmbedding f) :
    ∃ F : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        EuclideanHalfSpace 2,
      IsEmbedding F ∧
        ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, F
          ⟨u, sphere_subset_closedBall u.2⟩ = f u := by
  apply halfPlane jct_holds sqFacts schoen_holds <;> assumption

/-- If an arc has its ends on the real line and is otherwise in the upper half plane, then together
with the segment between its ends it bounds a disc. -/
theorem arc_bounds_disc
    (X : Set ℂ) (p q : ℂ)
    (arc : IsArc X p q)
    (hp : p.im = 0) (hq : q.im = 0)
    (above : X \ {p, q} ⊆ {u : ℂ | 0 < u.im}) :
    IsJordan (X ∪ segment ℝ p q) ∧
    ins (X ∪ segment ℝ p q) ⊆ {u : ℂ | 0 < u.im} ∧
    ∃ F : closedBall (0 : ℂ) 1 → ℂ,
      IsEmbedding F ∧
      range F =
        ins (X ∪ segment ℝ p q) ∪ (X ∪ segment ℝ p q) ∧
      range (fun u : Circle =>
        F ⟨u, by simp [Circle.norm_coe]⟩) =
          X ∪ segment ℝ p q := by
  apply arcTheorem jct_holds sqFacts schoen_holds
  all_goals assumption

/-- A continuous injection of the closed disc into the plane maps the open disc onto an open set,
namely the inside of the image of the boundary circle. -/
theorem invariance_of_domain
    (F : closedBall (0 : ℂ) 1 → ℂ)
    (cont : Continuous F) (inj : Function.Injective F) :
    IsOpen (F '' (Subtype.val ⁻¹' ball 0 1)) ∧
      F '' (Subtype.val ⁻¹' ball 0 1) =
        ins (F '' (Subtype.val ⁻¹' sphere 0 1)) := by
  apply planeDomain jct_holds logCrit
  all_goals assumption

end Schoenflies
