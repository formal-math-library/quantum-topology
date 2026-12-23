import Canon.TangleGeneral.Assembly.Proofs.BandFibre
import Canon.TangleGeneral.Assembly.Proofs.RegularDescent
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Reading on spheres over the planes

A sphere is covered by its pieces cut out by finite nonempty sets of open half-spaces through the
origin; these pieces are closed under intersection, and each is contractible or empty.  So in the
truncation of a target reading theories on a sphere over the planes is a weak equivalence, by
descent from a point.

## Main results

* `TangleGeneral.isWeakEquivalence_reading_sphere`: reading on a sphere over the planes.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat (IsNFoldSegal NUpleSimplicialSpace)
open TopologicalSpace (Opens)
open TangleGeneral.Glued
open TangleGeneral.Descent (Planes)
open scoped RealInnerProductSpace unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {m : ℕ}

/-- The unit sphere. -/
private abbrev unitSphere (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1

/-- The part of a sphere in open half-spaces through the origin. -/
def sphericalPiece (s : {s : Finset (EuclideanSpace ℝ (Fin m)) // s.Nonempty}) :
    Opens (unitSphere m) where
  carrier := ⋂ v ∈ s.1, {y | 0 < ⟪v, (y : EuclideanSpace ℝ (Fin m))⟫}
  is_open' := isOpen_biInter_finset fun _ _ ↦
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)

/-- A nonempty piece is contractible. -/
theorem contractibleSpace_sphericalPiece
    (s : {s : Finset (EuclideanSpace ℝ (Fin m)) // s.Nonempty})
    (h : (sphericalPiece s : Set (unitSphere m)).Nonempty) :
    ContractibleSpace (sphericalPiece s : Set (unitSphere m)) := by
  obtain ⟨x₀, hx₀⟩ := h
  have hmem : ∀ {y : unitSphere m}, y ∈ (sphericalPiece s : Set (unitSphere m)) ↔
      ∀ v ∈ s.1, 0 < ⟪v, (y : EuclideanSpace ℝ (Fin m))⟫ := by simp [sphericalPiece]
  let line : I × (sphericalPiece s : Set (unitSphere m)) → EuclideanSpace ℝ (Fin m) :=
    fun w ↦ (1 - (w.1 : ℝ)) • w.2.1.1 + (w.1 : ℝ) • x₀.1
  have hline : ∀ w, ∀ v ∈ s.1, 0 < ⟪v, line w⟫ := fun w v hv ↦ by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact convex_Ioi (0 : ℝ) (hmem.1 w.2.2 v hv) (hmem.1 hx₀ v hv)
      (sub_nonneg.2 w.1.2.2) w.1.2.1 (sub_add_cancel _ _)
  have hne : ∀ w, line w ≠ 0 := fun w h ↦ by
    obtain ⟨v, hv⟩ := s.2
    simpa [h] using hline w v hv
  have hcont : Continuous line := by fun_prop
  let H : C(I × (sphericalPiece s : Set (unitSphere m)),
      (sphericalPiece s : Set (unitSphere m))) :=
    ⟨fun w ↦ ⟨⟨‖line w‖⁻¹ • line w, by simp [norm_smul, hne w]⟩, hmem.2 fun v hv ↦ by
        rw [real_inner_smul_right]
        exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hne w))) (hline w v hv)⟩,
      by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (hcont.norm.inv₀ fun w ↦ norm_ne_zero_iff.2 (hne w)).smul hcont⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨x₀, hx₀⟩, ⟨⟨H, fun y ↦ ?_, fun y ↦ ?_⟩⟩⟩
  · refine Subtype.ext (Subtype.ext ?_)
    simp [H, line]
  · refine Subtype.ext (Subtype.ext ?_)
    simp [H, line]

variable {e n : ℕ} {C : Local.Diagram (e + n + 1)} (hC : ∀ K, SSet.KanComplex (C.obj K))
  (hS : IsNFoldSegal C) (x : NUpleSimplicialSpace.Obj C)

include hC hS

/-- **Reading on a sphere over the planes in the truncation is a weak equivalence.** -/
theorem isWeakEquivalence_reading_sphere (π : C(unitSphere m, Planes 0 e n)) :
    Canon.IsWeakEquivalence (Descent.reading (truncatedBase C x) π) := by
  classical
  have hZ := (Local.isTarget_replacement hS.1 hC).appendZero
  have := Descent.fibration_proj 0 (truncatedBase C x) hZ
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2 ?_
  rcases isEmpty_or_nonempty (unitSphere m) with h | ⟨⟨p⟩⟩
  · exact Descent.isWeakEquivalence_reading_of_isEmpty _ _
  have : Nonempty {s : Finset (EuclideanSpace ℝ (Fin m)) // s.Nonempty} :=
    ⟨⟨{p.1}, Finset.singleton_nonempty _⟩⟩
  refine Descent.isWeakEquivalence_reading_of_cover _ (W := sphericalPiece (m := m))
    (Descent.isExcisive_theoriesPresheaf_truncated _ hC hS x)
    (Descent.isExcisive_valueSections_of_isTarget _ _ hZ) (fun z ↦ ?_) (fun s s' ↦ ?_) fun s ↦ ?_
  · refine ⟨⟨{z.1}, Finset.singleton_nonempty _⟩, ?_⟩
    simp [sphericalPiece, ← SetLike.mem_coe]
  · refine ⟨⟨s.1 ∪ s'.1, s.2.mono Finset.subset_union_left⟩, Opens.ext ?_⟩
    ext y
    simp [sphericalPiece, or_imp, forall_and]
  · by_cases h : (sphericalPiece s : Set (unitSphere m)).Nonempty
    · have := contractibleSpace_sphericalPiece s h
      exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
        (Descent.isWeakEquivalence_reading_of_contractible _ hZ.fibrant _ fun _ ↦
          Descent.isWeakEquivalence_reading_point _ _ hZ)
    · have : IsEmpty (sphericalPiece s : Set (unitSphere m)) := ⟨fun z ↦ h ⟨z.1, z.2⟩⟩
      exact Descent.isWeakEquivalence_reading_of_isEmpty _ _

end TangleGeneral
