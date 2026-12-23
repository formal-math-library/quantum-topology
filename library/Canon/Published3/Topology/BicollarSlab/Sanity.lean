/-
Tests for the slabs in a product neighbourhood.
-/
import Canon.Published3.Topology.BicollarSlab
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for `Published3.Bicollar.slab`

* The slab over `R` is homeomorphic to `F × R`, and the slab over `{0}` is the surface.
* Slabs over disjoint sets are disjoint, and slabs over open sets are open.
* For a compact surface the frontier of `νΣ` consists of the two copies `Σ⁺` and `Σ⁻`.
* Around the unit sphere of Euclidean space the slabs of the radial product neighbourhood are
  spherical shells.
-/

namespace Published3.BicollarSlabSanity

open Set Metric Bicollar

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {f : C(F, M)} (C : f.Bicollar)
  (R R' : Set ℝ)

/-- **Property of the source.** The slab over `R` is a copy of `F × R`. -/
theorem homeomorph_prod : Nonempty (F × R ≃ₜ slab C R) := by
  have e := C.isOpenEmbedding.isEmbedding.homeomorphImage (univ ×ˢ R)
  exact ⟨((Homeomorph.Set.univ F).symm.prodCongr (.refl R)).trans
    ((Homeomorph.Set.prod univ R).symm.trans e)⟩

/-- **Value.** The slab over `{0}` is the surface itself. -/
theorem slab_zero : slab C {0} = range f := by
  rw [slab, prod_singleton, image_image, image_univ]
  exact congrArg range (funext C.zero)

variable {R R'} in
/-- **Property of the source.** Slabs over disjoint sets are disjoint: `νΣ` does not meet the two
copies of the surface. -/
theorem disjoint_slab (h : Disjoint R R') : Disjoint (slab C R) (slab C R') :=
  (disjoint_image_iff C.isOpenEmbedding.injective).2 (Disjoint.set_prod_right h _ _)

variable {R} in
/-- **Property of the source.** The slab over an open set, for example `νΣ`, is open. -/
theorem isOpen_slab (hR : IsOpen R) : IsOpen (slab C R) :=
  C.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod hR)

/-- **Property of the source.** For a compact surface the frontier of `νΣ` consists of the two
copies `Σ × {±1}` of the surface. -/
theorem frontier_slab [CompactSpace F] [T2Space M] :
    frontier (slab C (Ioo (-1) 1)) = slab C {-1, 1} := by
  have hcl : closure (slab C (Ioo (-1) 1)) = slab C (Icc (-1) 1) := by
    refine Subset.antisymm (closure_minimal (image_mono (prod_mono_right Ioo_subset_Icc_self))
      ((isCompact_univ.prod isCompact_Icc).image C.toFun.continuous).isClosed) ?_
    have h : univ ×ˢ Icc (-1) 1 = closure ((univ : Set F) ×ˢ Ioo (-1 : ℝ) 1) := by
      rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]
    rw [slab, h]
    exact image_closure_subset_closure_image C.toFun.continuous
  rw [(isOpen_slab C isOpen_Ioo).frontier_eq, hcl, slab, slab,
    ← image_sdiff C.isOpenEmbedding.injective, slab, ← Icc_sdiff_Ioo_same (by norm_num)]
  congr 1
  ext ⟨x, t⟩
  simp only [mem_sdiff, mem_prod, mem_univ, true_and]

/-- **Value.** For a point of the line, with the heights of its product neighbourhood given by the
coordinate, the slab over `R` is `R`. -/
theorem slab_line (C : (ContinuousMap.const Unit (0 : ℝ)).Bicollar)
    (hC : ∀ t, C.toFun ((), t) = t) (R : Set ℝ) : slab C R = R := by
  ext t
  simp [slab, hC]

/-- **Example.** The unit sphere of Euclidean space has the radial product neighbourhood, in which
the point `x` has the copy `eᵗ x` at the height `t`. -/
theorem exists_radial : ∃ C : (⟨Subtype.val, continuous_subtype_val⟩ :
      C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 3))).Bicollar,
    ∀ x t, C.toFun (x, t) = Real.exp t • (x : EuclideanSpace ℝ (Fin 3)) := by
  let e := ((Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).prodCongr
    Real.expOrderIso.toHomeomorph).trans (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm
  exact ⟨⟨⟨fun p => e p, continuous_subtype_val.comp e.continuous⟩,
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, fun x => by
      simp [e]⟩, fun x t => by simp [e]⟩

/-- **Value.** In the radial product neighbourhood of the unit sphere the slab over `(a, b)` is the
spherical shell of the points with a norm between `eᵃ` and `eᵇ`. -/
theorem slab_radial (C : (⟨Subtype.val, continuous_subtype_val⟩ :
      C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 3))).Bicollar)
    (hC : ∀ x t, C.toFun (x, t) = Real.exp t • (x : EuclideanSpace ℝ (Fin 3))) (a b : ℝ) :
    slab C (Ioo a b) = {y | Real.exp a < ‖y‖ ∧ ‖y‖ < Real.exp b} := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
    have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
    rw [hC, mem_ofPred_eq, norm_smul, hx, mul_one, Real.norm_eq_abs, Real.abs_exp]
    exact ⟨Real.exp_lt_exp.2 ht.1, Real.exp_lt_exp.2 ht.2⟩
  · rintro ⟨h1, h2⟩
    have h0 : 0 < ‖y‖ := (Real.exp_pos a).trans h1
    refine ⟨(⟨‖y‖⁻¹ • y, by simp [norm_smul, h0.ne']⟩, Real.log ‖y‖), ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · exact (Real.lt_log_iff_exp_lt h0).2 h1
    · exact (Real.log_lt_iff_lt_exp h0).2 h2
    · rw [hC, Real.exp_log h0, smul_inv_smul₀ h0.ne']

end Published3.BicollarSlabSanity
