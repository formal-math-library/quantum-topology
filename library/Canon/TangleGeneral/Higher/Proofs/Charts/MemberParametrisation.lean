import Canon.TangleGeneral.Higher.Proofs.Charts.MemberCoordinates
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Parametrisations of one member of a family

A parametrisation of a member of a family, an injective immersion of an open set of coordinates,
is a homeomorphism onto an open part of the member and has, on each compact set of coordinates, a
left inverse which is smooth on all positions.

## Main results

* `TangleGeneral.Higher.exists_leftInverse_nhds`: smooth left inverses of an immersion locally.
* `TangleGeneral.Higher.exists_leftInverse_of_compact`: on compact sets, smooth on everything.
* `TangleGeneral.Higher.exists_compact_preimage_member`: compact sets have compact preimages.
-/

open Set Filter Metric Function HigherBord
open scoped ContDiff Topology Manifold

noncomputable section

namespace TangleGeneral.Higher

variable {n d l : ℕ} {K : Fin d → ℕ} {D : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → Fin d → ℝ}

/-- An immersion has, near each of its points, a smooth left inverse. -/
theorem exists_leftInverse_nhds (hD : IsOpen D) (hφ : ContDiffOn ℝ ∞ φ D) {e : Fin n → ℝ}
    (he : e ∈ D) (himm : Injective (fderiv ℝ φ e)) :
    ∃ (W : Set (Fin n → ℝ)) (P : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → Fin n → ℝ),
      IsOpen W ∧ e ∈ W ∧ W ⊆ D ∧ IsOpen P ∧ ContDiffOn ℝ ∞ g P ∧
      (∀ u ∈ W, φ u ∈ P ∧ g (φ u) = u) ∧ ∀ y ∈ P, g y ∈ W := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ φ e).toLinearMap
    (LinearMap.ker_eq_bot.2 himm)
  let q : (Fin d → ℝ) →L[ℝ] Fin n → ℝ := L.toContinuousLinearMap
  have hd : fderiv ℝ (fun u ↦ q (φ u)) e = ContinuousLinearMap.id ℝ _ := by
    have h := q.hasFDerivAt.comp e
      ((hφ.contDiffAt (hD.mem_nhds he)).differentiableAt (by simp)).hasFDerivAt
    exact h.fderiv.trans (ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun hL v)
  obtain ⟨W, P, inv, hW, heW, hWD, hP, -, hinv, hleft, hright⟩ :=
    exists_smoothLocalInverse hD (q.contDiff.comp_contDiffOn hφ) he (by
      show Bijective (fderiv ℝ (fun u ↦ q (φ u)) e)
      rw [hd]
      exact bijective_id)
  exact ⟨W, q ⁻¹' P, fun y ↦ inv (q y), hW, heW, hWD, hP.preimage q.continuous,
    hinv.comp q.contDiff.contDiffOn fun y hy ↦ hy, fun u hu ↦ hleft u hu,
    fun y hy ↦ (hright _ hy).1⟩

/-- An injective immersion has on each compact set a left inverse smooth on all positions. -/
theorem exists_leftInverse_of_compact (hD : IsOpen D) (hφ : ContDiffOn ℝ ∞ φ D)
    (hinj : InjOn φ D) (himm : ∀ e ∈ D, Injective (fderiv ℝ φ e)) {C : Set (Fin n → ℝ)}
    (hC : IsCompact C) (hCD : C ⊆ D) :
    ∃ r : (Fin d → ℝ) → Fin n → ℝ, ContDiff ℝ ∞ r ∧ ∀ e ∈ C, r (φ e) = e := by
  let t : (Fin d → ℝ) → Set (Fin n → ℝ) := fun y ↦ {w | ∀ e ∈ C, φ e = y → w = e}
  have ht : ∀ y, Convex ℝ (t y) := fun y w hw w' hw' a b ha hb hab e he hye ↦ by
    rw [hw e he hye, hw' e he hye, ← add_smul, hab, one_smul]
  obtain ⟨r, hr⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Fin d → ℝ)
    (n := (⊤ : ℕ∞)) ht fun y ↦ by
      by_cases hy : y ∈ φ '' C
      · obtain ⟨e, he, rfl⟩ := hy
        obtain ⟨W, P, g, hW, heW, hWD, hP, hg, hWP, -⟩ :=
          exists_leftInverse_nhds hD hφ (hCD he) (himm e (hCD he))
        have hcl : IsClosed (φ '' (C \ W)) :=
          ((hC.diff hW).image_of_continuousOn
            (hφ.continuousOn.mono (sdiff_subset.trans hCD))).isClosed
        refine ⟨P ∩ (φ '' (C \ W))ᶜ, (hP.inter hcl.isOpen_compl).mem_nhds
          ⟨(hWP e heW).1, fun ⟨u, hu, hue⟩ ↦ hu.2 ?_⟩, g,
          (hg.mono inter_subset_left).contMDiffOn, fun z hz u hu hzu ↦ ?_⟩
        · rwa [hinj (hCD hu.1) (hCD he) hue]
        · by_cases hWu : u ∈ W
          · rw [← hzu, (hWP u hWu).2]
          · exact absurd ⟨u, ⟨hu, hWu⟩, hzu⟩ hz.2
      · exact ⟨(φ '' C)ᶜ, ((hC.image_of_continuousOn
          (hφ.continuousOn.mono hCD)).isClosed.isOpen_compl).mem_nhds hy, fun _ ↦ 0,
          contMDiffOn_const, fun z hz u hu hzu ↦ absurd ⟨u, hu, hzu⟩ hz⟩
  exact ⟨r, contMDiff_iff_contDiff.1 r.contMDiff, fun e he ↦ hr _ e he rfl⟩

/-- A compact set of points in a parametrised part of a member is the image of a compact set of
coordinates. -/
theorem exists_compact_preimage_member (σ : PBordSimplex 0 n d K l) {s : ExtSimplex l}
    (hD : IsOpen D) (hφ : ContDiffOn ℝ ∞ φ D)
    (hM : ∀ e ∈ D, ((0 : Fin 0 → ℝ), φ e, s) ∈ σ.M) (himm : ∀ e ∈ D, Injective (fderiv ℝ φ e))
    {C : Set (Fin d → ℝ)} (hC : IsCompact C)
    (hCM : ∀ y ∈ C, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M) (hCD : C ⊆ φ '' D) :
    ∃ C' : Set (Fin n → ℝ), IsCompact C' ∧ C' ⊆ D ∧ C ⊆ φ '' C' := by
  refine hC.induction_on (p := fun T ↦ ∃ C', IsCompact C' ∧ C' ⊆ D ∧ T ∩ C ⊆ φ '' C')
    ⟨∅, isCompact_empty, empty_subset _, by simp⟩
    (fun T T' hT ⟨C', h₁, h₂, h₃⟩ ↦
      ⟨C', h₁, h₂, (inter_subset_inter_left _ hT).trans h₃⟩)
    (fun T T' ⟨C₁, h₁, h₂, h₃⟩ ⟨C₂, g₁, g₂, g₃⟩ ↦ ⟨C₁ ∪ C₂, h₁.union g₁, union_subset h₂ g₂, by
      rw [union_inter_distrib_right, image_union]; exact union_subset_union h₃ g₃⟩)
    (fun y hy ↦ ?_) |>.imp fun C' h ↦ ⟨h.1, h.2.1, by simpa using h.2.2⟩
  obtain ⟨e, he, rfl⟩ := hCD hy
  obtain ⟨W, P, g, hW, heW, hWD, hP, hg, hWP, hPW⟩ :=
    exists_leftInverse_nhds hD hφ he (himm e he)
  have hgat := hg.contDiffAt (hP.mem_nhds (hWP e heW).1)
  obtain ⟨-, Y, -, -, -, hY, hxY, -, -, -, hinj⟩ := exists_memberCoordinates_point σ
    (x := ((0 : Fin 0 → ℝ), φ e, s)) (hM e he) hP (hWP e heW).1 hg
    (bijective_domRestrict_verticalSpace σ hW (hφ.mono hWD) (fun u hu ↦ hM u (hWD hu)) heW
      (hgat.differentiableAt (by simp)) fun u hu ↦ (hWP u hu).2)
  let Y' : Set (Fin d → ℝ) := (fun z ↦ ((0 : Fin 0 → ℝ), z, s)) ⁻¹' Y
  have hY' : IsOpen Y' :=
    hY.preimage (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hn : W ∩ φ ⁻¹' Y' ∈ 𝓝 e := inter_mem (hW.mem_nhds heW)
    ((hφ.continuousOn.continuousAt (hD.mem_nhds he)).preimage_mem_nhds (hY'.mem_nhds hxY))
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
  refine ⟨P ∩ Y' ∩ g ⁻¹' closedBall e ε, mem_nhdsWithin_of_mem_nhds
    (inter_mem ((hP.inter hY').mem_nhds ⟨(hWP e heW).1, hxY⟩)
      (hgat.continuousAt.preimage_mem_nhds (by
        rw [(hWP e heW).2]; exact closedBall_mem_nhds e hε))),
    closedBall e ε, isCompact_closedBall e ε, fun u hu ↦ hWD (hball hu).1,
    fun z ⟨⟨⟨hzP, hzY⟩, hzg⟩, hzC⟩ ↦ ⟨g z, hzg, ?_⟩⟩
  have := hinj (x₁ := ((0 : Fin 0 → ℝ), φ (g z), s)) ⟨hM _ (hWD (hPW z hzP)), (hball hzg).2⟩
    (x₂ := ((0 : Fin 0 → ℝ), z, s)) ⟨hCM z hzC, hzY⟩
    (Prod.ext (hWP _ (hPW z hzP)).2 rfl)
  exact congrArg (fun w : Total 0 d l ↦ w.2.1) this

end TangleGeneral.Higher
