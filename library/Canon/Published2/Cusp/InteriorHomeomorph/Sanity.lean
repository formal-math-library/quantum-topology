/-
Tests for the interior of a truncated hyperbolic 3-manifold.
-/
import Canon.Lemmas.Hyperbolic.EqualVolumeSystem
import Canon.Lemmas.Links2.Cusp.SmoothTruncation
import Canon.Published2.Cusp.InteriorHomeomorph

/-!
# Tests for the interior of a truncated hyperbolic manifold

* The interior of the truncation consists of the points below the tori that bound it.
* The points of an end are moved along vertical lines, and the points outside the ends are fixed.
* The truncation is a compact manifold bounded by tori, and the whole manifold is its interior.
* A manifold with six cusps is an example.
-/

noncomputable section

namespace Published2.CuspInteriorSanity

open Published2.Cusp CuspPush Hyperbolic Hyperbolic.CoordinateModels MulAction Set
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {B : S.CuspBasis k}
  {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {r : ℝ}

/-- A point of the height `t < r` in one of the ends goes to the point of the height
`(r - 1) / (r - t)` above it. -/
theorem interiorHomeomorph_proj_smul (hr : 1 < r)
    (hg : B.IsHoroballSystem fun i => g i * dilationMatrix r (one_pos.trans hr))
    (hd : ∀ γ ∈ S.Γ, ∀ i j, γ '' horoball (g i) = horoball (g j) ∨
      Disjoint (γ '' horoball (g i)) (horoball (g j)))
    (i : Fin k) (p q : UpperHalfSpace) (hp : 1 < p.t) (hp' : p.t < r) (hz : q.z = p.z)
    (ht : q.t = (r - 1) / (r - p.t)) (h : S.proj (g i • p) ∈ interior (S.truncation hg)) :
    interiorHomeomorph hr hg hd ⟨_, h⟩ = S.proj (g i • q) := by
  refine S.homeomorph.symm_apply_eq.2 ?_
  have e (p) : S.homeomorph (S.proj p) = Quotient.mk _ p := S.homeomorph.apply_symm_apply _
  rw [e, e]
  refine congrArg (Quotient.mk _) ?_
  have hT : (moebius (g i))⁻¹ ∈ coordinates S.Γ g := ⟨1, one_mem _, i, (mul_one _).symm⟩
  have h1 : (moebius (g i))⁻¹ (g i • p) = p := (moebius (g i)).symm_apply_apply p
  have h2 := apply_push (HasDisjointTranslates.isDisjoint hd) (one_lt_stretch (heights hr)) hT
    (p := g i • p) (by rwa [h1])
  rw [h1] at h2
  have h3 : raise (stretch (heights hr)) p = q := by
    refine UpperHalfSpace.ext hz.symm ?_
    change max 1 (stretch (heights hr) p.t) = _
    rw [stretch_of_mem _ ⟨hp.le, hp'⟩, ht]
    exact max_eq_right (heights hr ⟨p.t, hp.le, hp'⟩).2
  rw [h3] at h2
  exact (moebius (g i)).symm_apply_eq.1 h2

/-- The points outside the ends are fixed. -/
theorem interiorHomeomorph_of_forall (hr : 1 < r)
    (hg : B.IsHoroballSystem fun i => g i * dilationMatrix r (one_pos.trans hr))
    (hd : ∀ γ ∈ S.Γ, ∀ i j, γ '' horoball (g i) = horoball (g j) ∨
      Disjoint (γ '' horoball (g i)) (horoball (g j)))
    (x : interior (S.truncation hg)) (hx : ∀ i, (x : X) ∉ S.proj '' horoball (g i)) :
    interiorHomeomorph hr hg hd x = x := by
  obtain ⟨x, h⟩ := x
  obtain ⟨p, rfl⟩ := S.proj_surj x
  refine S.homeomorph.symm_apply_eq.2 ?_
  have e : S.homeomorph (S.proj p) = Quotient.mk _ p := S.homeomorph.apply_symm_apply _
  rw [e]
  refine congrArg (Quotient.mk _) (push_of_forall ?_)
  rintro _ ⟨γ, hγ, i, rfl⟩
  refine not_lt.1 fun h1 => hx i ⟨γ p, (mem_horoball_iff (g i) (γ p)).2 h1, ?_⟩
  exact (S.proj_eq_iff_exists_mem.2 ⟨γ, hγ, rfl⟩).symm

/-- A point of an end lies in the interior of the truncation exactly if it is below the torus along
which the end is cut off. -/
theorem proj_smul_mem_interior_iff (hr : 1 < r)
    (hg : B.IsHoroballSystem fun i => g i * dilationMatrix r (one_pos.trans hr))
    (hd : ∀ γ ∈ S.Γ, ∀ i j, γ '' horoball (g i) = horoball (g j) ∨
      Disjoint (γ '' horoball (g i)) (horoball (g j))) (i : Fin k) {p : UpperHalfSpace}
    (hp : 1 < p.t) : S.proj (g i • p) ∈ interior (S.truncation hg) ↔ p.t < r := by
  have e : S.homeomorph (S.proj (g i • p)) = Quotient.mk _ (g i • p) :=
    S.homeomorph.apply_symm_apply _
  have hT : (moebius (g i))⁻¹ ∈ coordinates S.Γ g := ⟨1, one_mem _, i, (mul_one _).symm⟩
  have h1 : (moebius (g i))⁻¹ (g i • p) = p := (moebius (g i)).symm_apply_apply p
  rw [mem_interior_truncation_iff hr hg hd, e, mk_mem_image_iff]
  refine ⟨fun h => h1 ▸ h _ hT, fun h T hT' => ?_⟩
  by_cases h2 : 1 < (T (g i • p)).t
  · rwa [t_eq_of_one_lt (HasDisjointTranslates.isDisjoint hd) hT' hT h2 (h1.symm ▸ hp), h1]
  · exact (not_lt.1 h2).trans_lt hr

/-- The interior of the truncation is what is left of it without the tori. -/
theorem interior_truncation_eq (hr : 1 < r)
    (hg : B.IsHoroballSystem fun i => g i * dilationMatrix r (one_pos.trans hr))
    (hd : ∀ γ ∈ S.Γ, ∀ i j, γ '' horoball (g i) = horoball (g j) ∨
      Disjoint (γ '' horoball (g i)) (horoball (g j))) :
    interior (S.truncation hg) = S.truncation hg \ ⋃ i, S.horotorus hg i := by
  refine Subset.antisymm (fun x hx => ⟨interior_subset hx, fun h => ?_⟩) fun x hx =>
    mem_interior_truncation hg hx.1 fun i hi => hx.2 (mem_iUnion.2 ⟨i, hi⟩)
  obtain ⟨i, _, ⟨p, hp, rfl⟩, rfl⟩ := mem_iUnion.1 h
  have hp' : (dilationMatrix r (one_pos.trans hr) • p).t = r := by
    rw [dilationMatrix_smul_t, show p.t = 1 from hp, mul_one]
  refine ((proj_smul_mem_interior_iff hr hg hd i (hp'.symm ▸ hr)).1 ?_).ne hp'
  rw [← mul_smul]
  exact hx

/-- **An oriented hyperbolic manifold with cusps is the interior of a compact manifold bounded by
tori.** -/
theorem exists_boundaryTori_homeomorph (hS : S.IsOriented) (hr : 1 < r)
    (hg : B.IsHoroballSystem fun i => g i * dilationMatrix r (one_pos.trans hr))
    (hd : ∀ γ ∈ S.Γ, ∀ i j, γ '' horoball (g i) = horoball (g j) ∨
      Disjoint (γ '' horoball (g i)) (horoball (g j))) :
    CompactSpace (S.truncation hg) ∧
      ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (S.truncation hg))
        (_ : IsManifold (𝓡∂ 3) ∞ (S.truncation hg))
        (_ : Manifold3.BoundaryTori (S.truncation hg) k)
        (h : ∀ x : (𝓡∂ 3).interior (S.truncation hg), (x : X) ∈ interior (S.truncation hg))
        (e : (𝓡∂ 3).interior (S.truncation hg) ≃ₜ X),
        ∀ x, e x = interiorHomeomorph hr hg hd ⟨x, h x⟩ := by
  obtain ⟨_, hm, T, -, hT, -, hc, -⟩ := exists_boundaryTori_truncation hS hg
  have hb : ∀ x : S.truncation hg, x ∈ (𝓡∂ 3).interior (S.truncation hg) ↔
      (x : X) ∈ interior (S.truncation hg) := fun x => by
    rw [interior_truncation_eq hr hg hd, ← ModelWithCorners.compl_boundary, ← T.iUnion_range]
    simp only [← hT, ← image_iUnion, mem_compl_iff, mem_sdiff, x.2, true_and,
      Subtype.val_injective.mem_set_image]
  let f : (𝓡∂ 3).interior (S.truncation hg) ≃ₜ interior (S.truncation hg) :=
    { toFun := fun x => ⟨x.1.1, (hb _).1 x.2⟩
      invFun := fun y => ⟨⟨y.1, interior_subset y.2⟩, (hb _).2 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨hc, _, hm, T, fun x => (hb _).1 x.2, f.trans (interiorHomeomorph hr hg hd), fun _ => rfl⟩

/-- Any horoball system can be taken, and any height at which the ends are cut off. -/
theorem isHoroballSystem_mul_dilationMatrix (hg : B.IsHoroballSystem g) (hr : 1 < r) :
    (B.IsHoroballSystem fun i => g i * dilationMatrix r (one_pos.trans hr)) ∧
      ∀ γ ∈ S.Γ, ∀ i j, γ '' horoball (g i) = horoball (g j) ∨
        Disjoint (γ '' horoball (g i)) (horoball (g j)) :=
  ⟨hg.mul_dilationMatrix (fun _ => r) fun _ => hr, hasDisjointTranslates hg⟩

/-- A hyperbolic manifold with six cusps is an example. -/
theorem exists_picardModel (hr : 1 < r) : ∃ (B : picardModel.CuspBasis 6)
    (g : Fin 6 → Matrix.SpecialLinearGroup (Fin 2) ℂ),
    (B.IsHoroballSystem fun i => g i * dilationMatrix r (one_pos.trans hr)) ∧
      ∀ γ ∈ picardModel.Γ, ∀ i j, γ '' horoball (g i) = horoball (g j) ∨
        Disjoint (γ '' horoball (g i)) (horoball (g j)) :=
  let ⟨B, g, hg⟩ := exists_isHoroballSystem_picardModel.2
  ⟨B, g, isHoroballSystem_mul_dilationMatrix hg hr⟩

end Published2.CuspInteriorSanity

end
