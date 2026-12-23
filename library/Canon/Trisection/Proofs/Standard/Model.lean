/-
Models of the standard surface: spheres with handles in space.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Maximal
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.LevelSides
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.MeridianSystem
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurfaceHandles

/-!
# Models of the standard surface

A model of the surface of genus `g` is a bounded regular level in space which is a sphere with
`g` standard handles. The rims bound discs where the function is not negative and the meridians
where it is not positive; both are maximal cut systems, and a meridian meets the rim of its own
handle once and misses the others.

## Main definitions and results

* `HandleCalculus.Standard.HandleModel`: the models.
* `HandleCalculus.Standard.HandleModel.rimSystem`, `…meridianSystem`: the two systems.
* `HandleCalculus.Standard.HandleModel.exists_rimDisc`, `…exists_meridianDisc`: their discs.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Standard

open Canon Canon.SurgeryDiagram

/-- A bounded regular level in space which is a sphere with `g` handles, the function being a
positive multiple of that of the standard handle in the boxes. -/
structure HandleModel (g : ℕ) where
  /-- The function whose zero set is the surface. -/
  f : RegularFunction
  /-- The handles. -/
  sphere : HandledSphere f g
  /-- The surface is bounded. -/
  bounded_zeroSet : Bornology.IsBounded {p | f.toFun p = 0}
  /-- The negative side is bounded. -/
  bounded_lowSide : Bornology.IsBounded f.lowSide
  /-- In a box the function is a positive multiple of that of the standard handle. -/
  sign : ∀ t, ∀ P ∈ handleBox, ∃ c > 0,
    f.toFun (sphere.handle t P) = c * (bump P.1 P.2.1 P.2.2 - P.2.2)

namespace HandleModel

variable {g : ℕ} (m : HandleModel g)

instance compactSpace : CompactSpace m.f.ZeroSet :=
  RegularFunction.compactSpace_zeroSet m.bounded_zeroSet

instance connectedSpace : ConnectedSpace m.f.ZeroSet :=
  m.sphere.connectedSpace

/-- A collar of the surface. -/
def collar : m.f.LevelCollar :=
  (m.f.nonempty_levelCollar m.bounded_zeroSet).some

/-- The orientation of the surface which is positive with the increase of the function. -/
def orientation : ManifoldOrientation (𝓡 2) m.f.ZeroSet :=
  m.collar.exists_orientation.choose

/-- The surface with its orientation. -/
def surface : ClosedOrientedManifold 2 :=
  { carrier := m.f.ZeroSet, orientation := m.orientation }

/-- The collar is positive. -/
theorem preserves_collar :
    IsOrientationPreserving (m.orientation.prod ManifoldOrientation.real) (standardOrientation 3)
      m.collar.toFun :=
  m.collar.exists_orientation.choose_spec

/-- A meridian misses the rims of the other handles. -/
theorem disjoint_meridian_rim {i j : Fin g} (h : i ≠ j) :
    Disjoint (m.sphere.meridian i).range (m.sphere.rim j).range :=
  m.sphere.disjoint_of_ne h (m.sphere.incl_meridian_mem i) (m.sphere.incl_rim_mem j)

/-- The rims as a maximal cut system. -/
def rimSystem : CutVertex g m.f.ZeroSet :=
  m.sphere.rimVertex m.orientation

/-- The meridians as a maximal cut system. -/
def meridianSystem : CutVertex g m.f.ZeroSet :=
  CutVertex.ofCutSystem m.orientation m.rimSystem
    (isCutSystem_of_meetsOnce m.orientation
      (fun _ _ h => m.sphere.disjoint_of_ne h (m.sphere.incl_meridian_mem _)
        (m.sphere.incl_meridian_mem _))
      m.sphere.meetsOnce_meridian_rim fun _ _ h => m.disjoint_meridian_rim h)

/-- The curves of the system of meridians. -/
theorem meridianSystem_curve : m.meridianSystem.curve = m.sphere.meridian := rfl

/-- A rim bounds a disc where the function is not negative. -/
theorem exists_rimDisc (i : Fin g) :
    ∃ D : ℂ → EuclideanSpace ℝ (Fin 3), Continuous D ∧ (∀ z, 0 ≤ m.f.toFun (D z)) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) =
        RegularFunction.incl (m.rimSystem.curve i t) := by
  refine ⟨fun z => m.sphere.handle i (rimDisc (toClosedDisc z)),
    (m.sphere.contDiff_handle i).continuous.comp
      (contDiff_rimDisc.continuous.comp continuous_toClosedDisc), fun z => ?_, fun t => ?_⟩
  · obtain ⟨c, hc, e⟩ := m.sign i _ (handleCore_subset
      (rimDisc_mem_core (norm_toClosedDisc_le z)))
    rw [e]
    exact mul_nonneg hc.le (rimDisc_side (norm_toClosedDisc_le z))
  · rw [unitLoop_eq_exp]
    simp only [toClosedDisc, norm_unitLoop, max_self, inv_one, one_smul]
    rfl

/-- A meridian bounds a disc in the closed negative side. -/
theorem exists_meridianDisc (i : Fin g) :
    ∃ D : ℂ → EuclideanSpace ℝ (Fin 3), ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, D z ∈ closure m.f.lowSide) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) =
        RegularFunction.incl (m.meridianSystem.curve i t) := by
  refine ⟨fun z => m.sphere.handle i (meridianDisc z),
    ((m.sphere.contDiff_handle i).continuous.comp contDiff_meridianDisc.continuous).continuousOn,
    fun z hz => ?_, fun t => ?_⟩
  · rw [mem_closedBall_zero_iff] at hz
    obtain ⟨c, hc, e⟩ := m.sign i _ (handleCore_subset (meridianDisc_mem_core hz))
    rcases hz.lt_or_eq with hlt | heq
    · refine subset_closure (show m.f.toFun _ < 0 from ?_)
      rw [e, bump_sub_eq (by linarith [sq_meridianDisc_le hz]),
        show (meridianDisc z).1 = 0 from rfl, meridianDisc_sub hz]
      exact mul_neg_of_pos_of_neg hc (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (sub_neg.2 (pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero)) (meridianFactor_pos _))
        (by norm_num))
    · refine frontier_subset_closure ?_
      rw [RegularFunction.frontier_lowSide]
      exact ⟨⟨_, e.trans (by rw [bump_meridianDisc_rim heq, sub_self, mul_zero])⟩, rfl⟩
  · rw [unitLoop_eq_exp]
    rfl

end HandleModel

end HandleCalculus.Standard

end
