/-
Small displacements in a chart which keep a subset that is a subspace there.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Displace
import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.CutAlong
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Displacements keeping a set that is flat in a chart

A displacement with small Lipschitz constant supported in a compact part of a chart of a compact
space is the end of an isotopy supported there. If a set meets the domain of the chart in a linear
subspace which the displacement keeps, so does its end keep the set. The cut-off displacement
towards a secant map keeps the subspace when the complex is cut along the set.

## Main results

* `SpineCalculus.exists_homeomorph_isotopic_displacement`
* `SpineCalculus.eventually_displacement_mem`
-/

open Set Filter Geometry Metric Function
open scoped Topology NNReal unitInterval

namespace SpineCalculus

open Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]

/-- A translation by a contraction which carries a closed subspace into itself carries only its
points into it. -/
theorem mem_of_add_mem_of_lipschitzWith [CompleteSpace F] {D : F → F} {δ : ℝ≥0}
    (hD : LipschitzWith δ D) (hδ : δ < 1) {Λ : Submodule ℝ F} (hΛ : IsClosed (Λ : Set F))
    (hDΛ : ∀ q ∈ Λ, D q ∈ Λ) {x : F} (hx : x + D x ∈ Λ) : x ∈ Λ := by
  have hT : ContractingWith δ fun z => (x + D x) - D z := by
    refine ⟨hδ, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [dist_eq_norm, dist_eq_norm,
      show (x + D x) - D a - ((x + D x) - D b) = -(D a - D b) by abel, norm_neg]
    exact hD.norm_sub_le a b
  have hfix : x = ContractingWith.fixedPoint _ hT :=
    hT.fixedPoint_unique (show (x + D x) - D x = x by abel)
  rw [hfix]
  refine hΛ.mem_of_tendsto (hT.tendsto_iterate_fixedPoint 0) (Eventually.of_forall fun n => ?_)
  induction n with
  | zero => exact Λ.zero_mem
  | succ n ih =>
    rw [iterate_succ_apply']
    exact Λ.sub_mem hx (hDΛ _ ih)

/-- A small Lipschitz displacement supported in a compact part of a chart gives a homeomorphism
isotopic to the identity relative to the complement. It keeps a set which misses the chart, or is
a subspace there kept by the displacement. -/
theorem exists_homeomorph_isotopic_displacement [T2Space M] [CompactSpace M]
    [FiniteDimensional ℝ F] (φ : OpenPartialHomeomorph M F) {A : Set F} (hA : IsCompact A)
    (hAt : A ⊆ φ.target) {D : F → F} {δ : ℝ≥0} (hD : LipschitzWith δ D) (hδ : δ < 1)
    (hzero : ∀ q ∉ A, D q = 0) {X : Set M}
    (hX : Disjoint φ.source X ∨ ∃ Λ : Submodule ℝ F,
      (∀ p ∈ φ.source, p ∈ X ↔ φ p ∈ Λ) ∧ ∀ q ∈ φ.target, q ∈ Λ → D q ∈ Λ) :
    ∃ Ψ : M ≃ₜ M, (∀ p ∉ φ.symm '' A, Ψ p = p) ∧
      (∀ p ∈ φ.source, Ψ p ∈ φ.source ∧ φ (Ψ p) = φ p + D (φ p)) ∧
      IsIsotopicToIdRel (φ.symm '' A)ᶜ Ψ ∧ ∀ p, Ψ p ∈ X ↔ p ∈ X := by
  classical
  have := FiniteDimensional.complete ℝ F
  have hle : ∀ t : I, LipschitzWith δ fun q => (t : ℝ) • D q := fun t =>
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (hD.norm_sub_le a b)
  choose Θ hΘ using fun t => exists_homeomorph_add_of_lipschitzWith (hle t) hδ
  choose P hP hPid using fun t => exists_homeomorph_extend_chart φ hA hAt (Θ t)
    fun q hq => by rw [hΘ, hzero q hq, smul_zero, add_zero]
  have hval : ∀ t, ∀ p ∈ φ.source, φ (P t p) = φ p + (t : ℝ) • D (φ p) := fun t p hp => by
    rw [(hP t p hp).2, hΘ]
  have hclosed : IsClosed (φ.symm '' A) :=
    (hA.image_of_continuousOn (φ.continuousOn_symm.mono hAt)).isClosed
  have hcont : Continuous fun z : I × M => P z.1 z.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨t, p⟩ => ?_
    by_cases hp : p ∈ φ.source
    · have hopen : IsOpen ((univ : Set I) ×ˢ φ.source) := isOpen_univ.prod φ.open_source
      have hφc : ContinuousOn (fun z : I × M => φ z.2) (univ ×ˢ φ.source) :=
        φ.continuousOn.comp continuous_snd.continuousOn fun z hz => hz.2
      have h : ContinuousOn (fun z : I × M => φ.symm (φ z.2 + (z.1 : ℝ) • D (φ z.2)))
          (univ ×ˢ φ.source) :=
        φ.continuousOn_symm.comp (hφc.add
          ((continuous_subtype_val.comp continuous_fst).continuousOn.smul
            (hD.continuous.comp_continuousOn hφc)))
          fun z hz => hval z.1 _ hz.2 ▸ φ.map_source (hP z.1 _ hz.2).1
      exact (h.continuousAt (hopen.mem_nhds ⟨mem_univ _, hp⟩)).congr
        (eventually_of_mem (hopen.mem_nhds ⟨mem_univ _, hp⟩) fun z hz => by
          simp only [← hval z.1 _ hz.2, φ.left_inv (hP z.1 _ hz.2).1])
    · have hpA : p ∉ φ.symm '' A := fun ⟨a, ha, hap⟩ => hp (hap ▸ φ.map_target (hAt ha))
      exact continuousAt_snd.congr (eventually_of_mem
        ((isOpen_univ.prod hclosed.isOpen_compl).mem_nhds ⟨mem_univ t, hpA⟩)
        fun z hz => (hPid z.1 z.2 hz.2).symm)
  refine ⟨P 1, hPid 1, fun p hp => ⟨(hP 1 p hp).1, by rw [hval 1 p hp]; simp⟩,
    IsIsotopicToIdRel.of_bijective (fun t p => P t p) hcont (fun t => (P t).bijective)
      (fun p => ?_) (fun p => rfl) (fun t p hp => hPid t p hp), fun p => ?_⟩
  · by_cases hp : p ∈ φ.source
    · refine φ.injOn (hP 0 p hp).1 hp ?_
      rw [hval 0 p hp]
      simp
    · exact hPid 0 p fun ⟨a, ha, hap⟩ => hp (hap ▸ φ.map_target (hAt ha))
  by_cases hp : p ∈ φ.source
  swap
  · rw [hPid 1 p fun ⟨a, ha, hap⟩ => hp (hap ▸ φ.map_target (hAt ha))]
  obtain hd | ⟨Λ, hΛ, hDΛ⟩ := hX
  · exact iff_of_false (fun h => disjoint_left.1 hd (hP 1 p hp).1 h)
      fun h => disjoint_left.1 hd hp h
  have hDΛ' : ∀ q ∈ Λ, D q ∈ Λ := fun q hq => by
    by_cases hqA : q ∈ A
    · exact hDΛ q (hAt hqA) hq
    · simp [hzero q hqA]
  rw [hΛ _ (hP 1 p hp).1, hΛ p hp, hval 1 p hp, show ((1 : I) : ℝ) = 1 from rfl, one_smul]
  exact ⟨mem_of_add_mem_of_lipschitzWith hD hδ Λ.closed_of_finiteDimensional hDΛ',
    fun h => Λ.add_mem h (hDΛ' _ h)⟩

variable [FiniteDimensional ℝ F]
  {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E} {h : E → M}
  {φ : OpenPartialHomeomorph M F} {N : ℕ} {e : Fin N → E} {X : Set M}

/-- For fine lattices the cut-off displacement of the chart towards the secant map of a complex
cut along a set carries into itself every subspace which is that set in the chart. -/
theorem eventually_displacement_mem [T2Space M] (hh : IsC1Complex 𝔄 K h)
    (he : IsVertexNumbering K e) (hcut : IsCutAlong K h X) {β : F → ℝ}
    (hβc : HasCompactSupport β) (hβt : tsupport β ⊆ φ.target)
    (hcov : φ.symm '' tsupport β ⊆ h '' K.space) :
    ∀ᶠ n : ℕ in atTop, ∀ Λ : Submodule ℝ F, (∀ p ∈ φ.source, p ∈ X ↔ φ p ∈ Λ) →
      ∀ q ∈ φ.target, q ∈ Λ → β q • (secantMap K e n (fun y => φ (h y))
        (invFunOn h K.space (φ.symm q)) - q) ∈ Λ := by
  classical
  have := FiniteDimensional.complete ℝ F
  obtain ⟨W, hW, hWeq⟩ := continuousOn_iff'.1 hh.continuousOn φ.source φ.open_source
  have hS : IsCompact (φ.symm '' tsupport β) :=
    hβc.image_of_continuousOn (φ.continuousOn_symm.mono hβt)
  have hZ : IsCompact (K.space ∩ h ⁻¹' (φ.symm '' tsupport β)) :=
    hh.isCompact_space.of_isClosed_subset (hh.continuousOn.preimage_isClosed_of_isClosed
      hh.isCompact_space.isClosed hS.isClosed) inter_subset_left
  obtain ⟨ρ, hρ, hρW⟩ := hZ.exists_cthickening_subset_open hW fun x hx => by
    obtain ⟨hxK, q, hq, hqx⟩ := hx
    exact (hWeq.subset ⟨show h x ∈ φ.source from hqx ▸ φ.map_target (hβt hq), hxK⟩).1
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (∑ i, 2 * ‖e i‖)).eventually_le_const hρ]
    with n hn hnρ Λ hΛ q hq hqΛ
  by_cases hqs : q ∈ tsupport β
  swap
  · simp [image_eq_zero_of_notMem_tsupport hqs]
  refine Λ.smul_mem _ (Λ.sub_mem ?_ hqΛ)
  obtain ⟨x, hx, hxq⟩ := hcov (mem_image_of_mem _ hqs)
  rw [← hxq, hh.injOn.leftInvOn_invFunOn hx]
  have hxX : h x ∈ X := by
    rw [hxq, hΛ _ (φ.map_target hq), φ.right_inv hq]
    exact hqΛ
  obtain ⟨t, ht, hxt, htX⟩ := hcut x hx hxX
  obtain ⟨R, hR⟩ := Submodule.ClosedComplemented.of_finiteDimensional Λ
  have hint := intervalIntegrable_comp_roundedPoint (n := n) he (fun y => φ (h y)) hx
  have hkey : Λ.subtypeL.comp R (secantMap K e n (fun y => φ (h y)) x) =
      secantMap K e n (fun y => φ (h y)) x := by
    rw [secantMap, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
    refine intervalIntegral.integral_congr_uIoo fun τ hτ => ?_
    rw [uIoo_of_le zero_le_one] at hτ
    have hr := roundedPoint_mem he hn ht hxt (Ioo_subset_Ico_self hτ)
    have hd : roundedPoint K e n x τ ∈ cthickening ρ (K.space ∩ h ⁻¹' (φ.symm '' tsupport β)) :=
      mem_cthickening_of_dist_le _ x _ _ ⟨hx, q, hqs, hxq.symm⟩
        ((dist_eq_norm _ _).trans_le ((norm_roundedPoint_sub_le he hn hx).trans hnρ))
    have hsrc : h (roundedPoint K e n x τ) ∈ φ.source :=
      (hWeq.superset ⟨hρW hd, K.convexHull_subset_space ht hr⟩).1
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact congrArg Subtype.val (hR ⟨_, (hΛ _ hsrc).1 (htX hr)⟩)
  rw [← hkey]
  exact (R _).2

end SpineCalculus
