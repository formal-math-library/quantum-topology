/-
The mirror image of a string link in the middle level of the thickened surface.
-/
import Canon.Clasper.StringLink
import Canon.Clasper.StringLinkMonoid
import Canon.Lemmas.Links2.StringLinkReflection.Thickened

/-!
# The mirror image of a string link

The reflection `(y, t) ↦ (y, 1 - t)` of the thickened surface `S × [0, 1]` exchanges its bottom and
its top.  It turns a string link into one whose strands run downwards, so each strand is also run
backwards.

## Main definitions

* `Published2.StringLink.reflect γ`: the mirror image of a string link.
* `Published2.StringLink.reflectVertical γ`: the same for string links in vertical position.
-/

open scoped Manifold ContDiff
open unitInterval (symm)

noncomputable section

namespace Published2.StringLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The **mirror image** of a string link in the middle level of the thickened surface `S × [0, 1]`:
it is reflected by `(y, t) ↦ (y, 1 - t)`, and every strand is run backwards, so that it runs again
from the bottom to the top.

See more: standard notion (Habegger and Lin, The classification of links up to link-homotopy, the inverse of a string link) -/
def reflect {x : Fin n → S} (γ : Clasper.StringLink I x) : Clasper.StringLink I x where
  toLink := γ.toLink
  arc i t := Prod.map id symm (γ.arc i (symm t))
  arc_zero' i := by simp [γ.arc_one i]
  arc_one' i := by simp [γ.arc_zero i]
  arc_contMDiff' i :=
    unitInterval.contMDiff_map_symm.comp ((γ.arc_contMDiff i).comp unitInterval.contMDiff_symm)
  arc_mfderiv_ne_zero' i _ :=
    unitInterval.mfderiv_map_symm_ne_zero ((γ.arc_contMDiff i).comp unitInterval.contMDiff_symm)
      (unitInterval.mfderiv_comp_symm_ne_zero (γ.arc_contMDiff i) (γ.arc_mfderiv_ne_zero i _))
  arc_injective' i i' t t' h := by
    have h' := γ.arc_injective (Function.injective_id.prodMap unitInterval.symm_bijective.1 h)
    exact ⟨h'.1, unitInterval.symm_bijective.1 h'.2⟩
  arc_ne_circle' _ _ j := j.elim0
  arc_mem_boundary_iff' i t := by
    rw [unitInterval.map_symm_mem_boundary_iff, γ.arc_mem_boundary_iff, unitInterval.coe_symm_eq,
      sub_eq_zero, sub_eq_self, or_comm, eq_comm (a := 1)]
  arc_transverse' i t ht := by
    obtain ⟨f, hf, hf0, hd⟩ := γ.arc_transverse' i (symm t) (by
      rwa [unitInterval.coe_symm_eq, sub_eq_zero, sub_eq_self, or_comm, eq_comm (a := 1)])
    refine ⟨fun p => f (Prod.map id symm p), hf.comp unitInterval.contMDiff_map_symm,
      fun p hp => hf0 _ (unitInterval.map_symm_mem_boundary_iff.2 hp), ?_⟩
    have h : (fun s => f (Prod.map id symm (Prod.map id symm (γ.arc i (symm s))))) =
        fun s => f (γ.arc i (symm s)) := by
      funext s
      exact congrArg f (Prod.ext rfl (by simp))
    rw [h]
    exact unitInterval.mfderiv_comp_symm_ne_zero (hf.comp (γ.arc_contMDiff i)) hd
  circle_mem_interior' j := j.elim0

/-- The curves of a string link in vertical position, reflected in the middle level and run
backwards, form a string link in vertical position. -/
theorem isVerticalStringLink_reflect {x : Fin n ↪ I.interior S}
    (γ : Clasper.VerticalStringLink I x) :
    Clasper.IsVerticalStringLink I x (fun i t => γ.strand i (1 - t))
      fun i t => 1 - γ.height i (1 - t) := by
  obtain ⟨ε, hε, -, h⟩ := γ.exists_collar
  refine ⟨fun i => (γ.contMDiff_strand i).comp (contDiff_const.sub contDiff_id).contMDiff,
    fun i => contDiff_const.sub ((γ.contDiff_height i).comp (contDiff_const.sub contDiff_id)),
    ⟨ε, hε, fun i t ht => ?_⟩, fun i t => γ.strand_mem_interior i _, fun i t h0 h1 => ?_,
    fun i t => (γ.velocity_ne_zero i (1 - t)).imp (fun hd => ?_) fun hd => ?_,
    fun i j t t' hs hh => ?_⟩
  · obtain ⟨h1, h2⟩ := h i (1 - t) (ht.symm.imp (by intro; linarith) (by intro; linarith))
    exact ⟨h1, (congrArg (1 - ·) h2).trans (sub_sub_cancel 1 t)⟩
  · obtain ⟨h2, h3⟩ := γ.height_mem_Ioo i (t := 1 - t) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · have e : (fun t : ℝ => (t - 1) / -1) = fun t => 1 - t := funext fun t => by ring
    have h1 : mfderiv 𝓘(ℝ, ℝ) I (γ.strand i ∘ fun t => (t - 1) / -1) t ≠ 0 :=
      Clasper.VerticalStringLink.mfderiv_comp_affine_ne_zero (γ.contMDiff_strand i) (by norm_num)
        (by rwa [show (t - 1) / -1 = 1 - t from congrFun e t])
    rwa [e] at h1
  · rwa [deriv_const_sub, deriv_comp_const_sub, neg_neg]
  · obtain ⟨hi, ht⟩ := γ.eq_of_eq hs (sub_right_injective hh)
    exact ⟨hi, sub_right_injective ht⟩

/-- The **mirror image** of a string link in vertical position: its `i`-th strand is at the time `t`
over the place of the `i`-th strand of `γ` at the time `1 - t`, at the reflected height.

See more: standard notion (Habegger and Lin, The classification of links up to link-homotopy, the inverse of a string link) -/
def reflectVertical {x : Fin n ↪ I.interior S} (γ : Clasper.VerticalStringLink I x) :
    Clasper.VerticalStringLink I x :=
  ⟨(fun i t => γ.strand i (1 - t), fun i t => 1 - γ.height i (1 - t)),
    isVerticalStringLink_reflect γ⟩

end Published2.StringLink
