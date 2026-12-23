/-
The second colour as the image of meridians and rims under one isotopy.
-/
import Canon.Trisection.Proofs.Flat.Avoid
import Canon.Trisection.Proofs.Flat.Colours

/-!
# The second colour up to isotopy

One isotopy of the surface, supported in the dotted handles, carries their meridians to the
parallels and fixes the rims of the dual handles.

## Main results

* `HandleCalculus.Flat.exists_isotopy_secondCurve`: the isotopy.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl)

variable {n : ℕ} {w : BraidWord (n + 1)} {p q : ℕ} {σ : Fin (p + q) → Fin (codeWord w).length}
  {δ : ℝ}

/-- The second colour is the image of the meridians of the dotted handles and the rims of the dual
ones under an isotopy. -/
theorem exists_isotopy_secondCurve (hσ : Injective σ) (hδ : |δ| ≤ 1 / 8)
    (o : ManifoldOrientation (𝓡 2) (surfaceFunction w).ZeroSet) :
    ∃ f : (surfaceFunction w).ZeroSet → (surfaceFunction w).ZeroSet,
      IsCompactlyIsotopicToId (𝓡 2) f ∧
        (∀ i : Fin q, (secondCurve w σ hδ (dottedHandle i)).range =
          f '' ((handledSphere w).meridian (σ (dottedHandle i))).range) ∧
        ∀ i : Fin p, (secondCurve w σ hδ (dualHandle i)).range =
          f '' ((handledSphere w).rim (σ (dualHandle i))).range := by
  set U : Fin q → Set (surfaceFunction w).ZeroSet :=
    fun i => incl ⁻¹' (handlePoint w (σ (dottedHandle i)) '' handleCore)
  have hbox : ∀ {i : Fin q} {z}, z ∈ U i →
      incl z ∈ (handledSphere w).handle (σ (dottedHandle i)) '' handleBox :=
    fun {i z} hz => image_mono handleCore_subset hz
  have hU : Pairwise (Disjoint on U) := fun i j hij => disjoint_left.2 fun z hz hz' =>
    disjoint_left.1 ((handledSphere w).disjoint
      (hσ.ne ((Fin.natAdd_injective _ _).ne hij))) (hbox hz) (hbox hz')
  choose h hh hmove using fun i : Fin q =>
    exists_isIsotopicToIdIn_parallel w (σ (dottedHandle i)) o (abs_lt_half hδ)
  obtain ⟨f, hf, he⟩ := exists_isIsotopicToIdIn_iUnion hU hh
  refine ⟨f, hf.isCompactlyIsotopicToId, fun i => ?_, fun i => ?_⟩
  · rw [secondCurve_dotted, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    rw [comp_apply, he i ⟨_, meridianDisc_mem_core (RegularFunction.norm_unitLoop t).le, rfl⟩]
    exact (hmove i t).symm
  · rw [secondCurve_dual, range_revRim]
    refine ((image_congr fun z hz => hf.apply_of_notMem fun hm => ?_).trans (image_id' _)).symm
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    obtain ⟨s, rfl⟩ := hz
    exact disjoint_left.1 ((handledSphere w).disjoint
      (hσ.ne fun e : dualHandle i = dottedHandle j => by
        have := congrArg Fin.val e
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega)) ((handledSphere w).incl_rim_mem _ s) (hbox hj)

end HandleCalculus.Flat

end
