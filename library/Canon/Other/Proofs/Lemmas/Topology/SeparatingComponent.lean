import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Components of a separating zero set

In a simply connected space every component of the compact zero set of a continuous function is
itself the zero set of a function with the same germ along it: a map to the circle lifts to the
line. If neither side of the whole zero set is compact and free of a given set, then the same
holds of one of the components.
-/

open Set Topology Filter

namespace Canon

variable {X : Type*} [TopologicalSpace X] {h H G : X → ℝ}

/-- Two real numbers give one point of a circle when they differ by a multiple of its length. -/
theorem addCircle_coe_eq_coe_iff {p x y : ℝ} :
    (x : AddCircle p) = y ↔ ∃ k : ℤ, (k : ℝ) * p = x - y := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

/-- Two continuous functions with one zero set, equal near it, have the same sign everywhere in a
connected space. -/
theorem pos_iff_of_eventuallyEq [PreconnectedSpace X] [LocallyConnectedSpace X]
    (hH : Continuous H) (hG : Continuous G) (hzero : ∀ z, H z = 0 ↔ G z = 0)
    (hne : ∃ z, H z = 0) (heq : ∀ z, H z = 0 → H =ᶠ[𝓝 z] G) (z : X) : 0 < H z ↔ 0 < G z := by
  rcases eq_or_ne (H z) 0 with hz | hz
  · simp [hz, (hzero z).1 hz]
  set C := connectedComponentIn {y | H y ≠ 0} z with hC
  have hopen : IsOpen {y | H y ≠ 0} := isOpen_ne_fun hH continuous_const
  have hzC : z ∈ C := mem_connectedComponentIn hz
  obtain ⟨x, hx⟩ : (frontier C).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨z, hzC⟩, fun hu ↦ ?_⟩
    obtain ⟨y, hy⟩ := hne
    exact (connectedComponentIn_subset _ _ (hu.symm ▸ mem_univ y : y ∈ C) : H y ≠ 0) hy
  rw [hopen.connectedComponentIn.frontier_eq] at hx
  have hxz : H x = 0 := by
    by_contra hne'
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hx.1 (connectedComponentIn {y | H y ≠ 0} x)
      (hopen.connectedComponentIn.mem_nhds (mem_connectedComponentIn hne'))
    refine hx.2 ?_
    rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hne'
  obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.1 hx.1 _ (heq x hxz)
  have hy' : H y = G y := hy
  have hconn := isPreconnected_connectedComponentIn (F := {y | H y ≠ 0}) (x := z)
  have key : ∀ {F : X → ℝ}, Continuous F → (∀ w ∈ C, F w ≠ 0) → (0 < F z ↔ 0 < F y) := by
    intro F hF hFC
    constructor <;> intro hpos <;> by_contra hle
    · obtain ⟨w, hw, hw0⟩ := hconn.intermediate_value hyC hzC hF.continuousOn
        ⟨not_lt.1 hle, hpos.le⟩
      exact hFC w hw hw0
    · obtain ⟨w, hw, hw0⟩ := hconn.intermediate_value hzC hyC hF.continuousOn
        ⟨not_lt.1 hle, hpos.le⟩
      exact hFC w hw hw0
  have hCH : ∀ w ∈ C, H w ≠ 0 := fun w hw ↦ connectedComponentIn_subset _ _ hw
  rw [key hH hCH, key hG fun w hw h0 ↦ hCH w hw ((hzero w).2 h0), hy']

/-- A connected piece of a zero set, alone in an open set on whose frontier the function is at
least `η` in size, is the zero set of a function with the same germ, constantly `η` or `-η` outside
the open set. -/
theorem exists_slab_function [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hh : Continuous h) {O L₀ : Set X} {η : ℝ} (hη : 0 < η) (hO : IsOpen O)
    (hfr : ∀ z ∈ frontier O, η ≤ |h z|) (hL₀ : _root_.IsConnected L₀)
    (heq : O ∩ {z | h z = 0} = L₀) :
    ∃ H : X → ℝ, Continuous H ∧ {z | H z = 0} = L₀ ∧ (∀ z ∈ L₀, H =ᶠ[𝓝 z] h) ∧
      (∀ z ∉ O, H z = η ∨ H z = -η) ∧
      ∀ z ∈ O, ∃ k : ℤ, H z = max (-η) (min η (h z)) + k * (2 * η) := by
  classical
  have hc : Continuous fun z ↦ max (-η) (min η (h z)) := by fun_prop
  set u : X → AddCircle (2 * η) := fun z ↦
    if z ∈ O then ((max (-η) (min η (h z)) : ℝ) : AddCircle (2 * η)) else (η : AddCircle (2 * η))
  have hfrontier : ∀ z ∈ frontier O,
      ((max (-η) (min η (h z)) : ℝ) : AddCircle (2 * η)) = (η : AddCircle (2 * η)) := by
    intro z hz
    rcases le_abs.1 (hfr z hz) with h' | h'
    · rw [min_eq_left h', max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), addCircle_coe_eq_coe_iff]
      exact ⟨-1, by push_cast; ring⟩
  have hu : Continuous u := continuous_if hfrontier
    ((AddCircle.continuous_mk' _).comp hc).continuousOn continuousOn_const
  obtain ⟨a, ha⟩ := hL₀.nonempty
  have haO : a ∈ O ∧ h a = 0 := heq.symm.subset ha
  obtain ⟨H, ⟨hHa, hH⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (2 * η)).existsUnique_continuousMap_lifts ⟨u, hu⟩ a 0 (by
      simp [u, haO.1, haO.2, hη.le])
  have hHu : ∀ z, ((H z : ℝ) : AddCircle (2 * η)) = u z := congrFun hH
  have hmem : ∀ z, (∃ k : ℤ, H z = k * (2 * η)) ↔ z ∈ L₀ := by
    intro z
    have : (∃ k : ℤ, H z = k * (2 * η)) ↔ u z = 0 := by
      rw [← hHu, AddCircle.coe_eq_zero_iff]
      simp [zsmul_eq_mul, eq_comm]
    rw [this, ← heq]
    by_cases hz : z ∈ O
    · simp only [u, hz, if_true, mem_inter_iff, true_and, mem_ofPred_eq]
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0, hη.le]⟩
      rw [AddCircle.coe_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      rw [zsmul_eq_mul] at hk
      have h₁ : -η ≤ max (-η) (min η (h z)) := le_max_left _ _
      have h₂ : max (-η) (min η (h z)) ≤ η := max_le (by linarith) (min_le_left _ _)
      have hk0 : k = 0 := by
        by_contra hk0
        rcases lt_or_gt_of_ne hk0 with hlt | hlt
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hlt
          nlinarith
      subst hk0
      simp only [Int.cast_zero, zero_mul] at hk
      rcases le_total η (h z) with h' | h'
      · rw [min_eq_left h', max_eq_right (by linarith)] at hk; linarith
      · rw [min_eq_right h'] at hk
        rcases le_total (h z) (-η) with h'' | h''
        · rw [max_eq_left h''] at hk; linarith
        · rw [max_eq_right h''] at hk; linarith
    · simp only [u, hz, if_false, mem_inter_iff, false_and, iff_false]
      rw [AddCircle.coe_eq_zero_iff]
      rintro ⟨k, hk⟩
      rw [zsmul_eq_mul] at hk
      have h2k : 2 * k = 1 := by
        have : ((2 * k : ℤ) : ℝ) = 1 := by
          push_cast
          exact mul_right_cancel₀ hη.ne' (by linarith)
        exact_mod_cast this
      omega
  have hzero : ∀ z ∈ L₀, H z = 0 := by
    intro z hz
    obtain ⟨k, hk⟩ := (hmem z).2 hz
    by_contra hne
    have hk1 : 2 * η ≤ |H z| := by
      rw [hk, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * η)]
      have hk0 : k ≠ 0 := fun h0 ↦ hne (by simp [hk, h0])
      exact le_mul_of_one_le_left (by linarith) (by exact_mod_cast Int.one_le_abs hk0)
    rcases le_abs.1 hk1 with h' | h'
    · obtain ⟨w, hw, hw'⟩ := hL₀.isPreconnected.intermediate_value ha hz H.continuous.continuousOn
        (show η ∈ Icc (H a) (H z) by rw [hHa]; exact ⟨hη.le, by linarith⟩)
      obtain ⟨j, hj⟩ := (hmem w).2 hw
      have h2j : ((2 * j : ℤ) : ℝ) = 1 := by
        push_cast; exact mul_right_cancel₀ hη.ne' (by linarith)
      have : 2 * j = 1 := by exact_mod_cast h2j
      omega
    · obtain ⟨w, hw, hw'⟩ := hL₀.isPreconnected.intermediate_value hz ha H.continuous.continuousOn
        (show -η ∈ Icc (H z) (H a) by rw [hHa]; exact ⟨by linarith, by linarith⟩)
      obtain ⟨j, hj⟩ := (hmem w).2 hw
      have h2j : ((2 * j : ℤ) : ℝ) = -1 := by
        push_cast; exact mul_right_cancel₀ hη.ne' (by linarith)
      have : 2 * j = -1 := by exact_mod_cast h2j
      omega
  have hrange : ∀ z, |H z| < 2 * η := by
    intro z
    by_contra hge
    rcases le_abs.1 (not_lt.1 hge) with h' | h'
    · obtain ⟨w, hw⟩ := intermediate_value_univ a z H.continuous
        (show 2 * η ∈ Icc (H a) (H z) by rw [hHa]; exact ⟨by linarith, h'⟩)
      have := hzero w ((hmem w).1 ⟨1, by simpa using hw⟩)
      linarith
    · obtain ⟨w, hw⟩ := intermediate_value_univ z a H.continuous
        (show -(2 * η) ∈ Icc (H z) (H a) by rw [hHa]; exact ⟨by linarith, by linarith⟩)
      have := hzero w ((hmem w).1 ⟨-1, by simpa using hw⟩)
      linarith
  have hval : ∀ z ∈ O, ∃ k : ℤ, H z = max (-η) (min η (h z)) + k * (2 * η) := by
    intro z hz
    have := hHu z
    simp only [u, hz, if_true] at this
    rw [addCircle_coe_eq_coe_iff] at this
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by linarith⟩
  refine ⟨H, H.continuous, ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, hval⟩
  · ext z
    exact ⟨fun h0 ↦ (hmem z).1 ⟨0, by simpa using h0⟩, hzero z⟩
  · have hzO : z ∈ O ∧ h z = 0 := heq.symm.subset hz
    have h₁ := (H.continuous.tendsto z).eventually_mem
      (IsOpen.mem_nhds isOpen_Ioo (show H z ∈ Ioo (-(η / 2)) (η / 2) by
        rw [hzero z hz]; constructor <;> linarith))
    have h₂ := (hh.tendsto z).eventually_mem
      (IsOpen.mem_nhds isOpen_Ioo (show h z ∈ Ioo (-(η / 2)) (η / 2) by
        rw [hzO.2]; constructor <;> linarith))
    filter_upwards [h₁, h₂, hO.mem_nhds hzO.1] with y hy₁ hy₂ hyO
    obtain ⟨k, hk⟩ := hval y hyO
    rw [min_eq_right (by linarith [hy₂.2]), max_eq_right (by linarith [hy₂.1])] at hk
    have hk0 : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hlt | hlt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [hy₁.1, hy₂.2]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hlt
        nlinarith [hy₁.2, hy₂.1]
    subst hk0
    simpa using hk
  · have := hHu z
    simp only [u, hz, if_false] at this
    rw [addCircle_coe_eq_coe_iff] at this
    obtain ⟨k, hk⟩ := this
    have hr := abs_lt.1 (hrange z)
    have hk' : k = 0 ∨ k = -1 := by
      have h₁ : (k : ℝ) < 1 := by nlinarith
      have h₂ : (-2 : ℝ) < k := by nlinarith
      have h₁' : k < 1 := by exact_mod_cast h₁
      have h₂' : -2 < k := by exact_mod_cast h₂
      omega
    rcases hk' with rfl | rfl
    · exact .inl (by simp at hk; linarith)
    · exact .inr (by simp at hk; linarith)

/-- If each side of a compact zero set in a simply connected space meets `B` or is not compact,
then some component of it is the zero set of a function, equal to the given one near it, with the
same property. -/
theorem exists_large_component [T2Space X] [LocallyCompactSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (hh : Continuous h) (hL : IsCompact {z | h z = 0})
    (hloc : ∀ z, h z = 0 →
      ∀ᶠ y in 𝓝 z, h y = 0 → y ∈ connectedComponentIn {z | h z = 0} z)
    {B : Set X} (hB : Disjoint (closure B) {z | h z = 0})
    (hpos : IsCompact {z | 0 ≤ h z} → ∃ z, 0 ≤ h z ∧ z ∈ B)
    (hneg : IsCompact {z | h z ≤ 0} → ∃ z, h z ≤ 0 ∧ z ∈ B) :
    ∃ H : X → ℝ, Continuous H ∧ IsCompact {z | H z = 0} ∧ _root_.IsConnected {z | H z = 0} ∧
      {z | H z = 0} ⊆ {z | h z = 0} ∧ (∀ z, H z = 0 → H =ᶠ[𝓝 z] h) ∧
      (∀ g : X ≃ₜ X, (∀ z, h (g z) = h z) → (∃ z, H z = 0 ∧ H (g z) = 0) →
        ∀ z, 0 < H (g z) ↔ 0 < H z) ∧
      (IsCompact {z | 0 ≤ H z} → ∃ z, 0 ≤ H z ∧ z ∈ B) ∧
      (IsCompact {z | H z ≤ 0} → ∃ z, H z ≤ 0 ∧ z ∈ B) := by
  classical
  set L := {z | h z = 0} with hLdef
  obtain ⟨F, hFL, hFcov⟩ :=
    hL.elim_nhds_subcover (fun z ↦ {y | h y = 0 → y ∈ connectedComponentIn L z}) hloc
  set P : Finset (Set X) := F.image (connectedComponentIn L) with hP
  have hPsub : ∀ C ∈ P, C ⊆ L := by
    intro C hC
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hC
    exact connectedComponentIn_subset L z
  have hcover : ∀ y ∈ L, ∃ C ∈ P, y ∈ C := fun y hy ↦ by
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hFcov hy)
    exact ⟨_, Finset.mem_image_of_mem _ hz, hyz hy⟩
  have hPdisj : ∀ C ∈ P, ∀ C' ∈ P, C ≠ C' → Disjoint C C' := by
    intro C hC C' hC' hne
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 hC'
    exact disjoint_left.2 fun y hy hy' ↦
      hne ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm)
  have hPconn : ∀ C ∈ P, _root_.IsConnected C := fun C hC ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hC
    exact isConnected_connectedComponentIn_iff.2 (hFL z hz)
  have hPcompact : ∀ C ∈ P, IsCompact C := fun C hC ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hC
    refine hL.of_isClosed_subset ?_ (connectedComponentIn_subset _ _)
    refine isClosed_iff_clusterPt.2 fun y hy ↦ ?_
    have hyL : y ∈ L := hL.isClosed.closure_subset
      (closure_mono (connectedComponentIn_subset L z) (mem_closure_iff_clusterPt.2 hy))
    obtain ⟨w, hw, hwC⟩ := mem_closure_iff_nhds.1 (mem_closure_iff_clusterPt.2 hy) _ (hloc y hyL)
    rw [connectedComponentIn_eq hwC,
      ← connectedComponentIn_eq (hw (connectedComponentIn_subset L z hwC))]
    exact mem_connectedComponentIn hyL
  have hK : ∀ C ∈ P, ∃ Q, IsCompact Q ∧ C ⊆ interior Q ∧ Disjoint Q (closure B) ∧
      ∀ C' ∈ P, C' ≠ C → Disjoint Q C' := by
    intro C hC
    obtain ⟨Q, hQ, hCQ, hQsub⟩ := exists_compact_between (hPcompact C hC)
      (isClosed_closure.union ((P.erase C).finite_toSet.isClosed_biUnion fun C' hC' ↦
        (hPcompact C' (Finset.mem_of_mem_erase hC')).isClosed)).isOpen_compl fun y hy ↦ by
        simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
        refine ⟨disjoint_right.1 hB (hPsub C hC hy), fun C' hC' hy' ↦ ?_⟩
        exact disjoint_left.1 (hPdisj C hC C' (Finset.mem_of_mem_erase hC')
          (Ne.symm (Finset.ne_of_mem_erase hC'))) hy hy'
    refine ⟨Q, hQ, hCQ, disjoint_left.2 fun y hy hyB ↦ hQsub hy (.inl hyB),
      fun C' hC' hne ↦ disjoint_left.2 fun y hy hyC ↦
        hQsub hy (.inr (mem_iUnion₂.2 ⟨C', Finset.mem_erase.2 ⟨hne, hC'⟩, hyC⟩))⟩
  choose! Q hQc hQi hQB hQC using hK
  set O : Set X → Set X := fun C ↦ interior (Q C) \ ⋃ C' ∈ P.erase C, Q C' with hOdef
  have hOopen : ∀ C, IsOpen (O C) := fun C ↦ isOpen_interior.sdiff
    ((P.erase C).finite_toSet.isClosed_biUnion fun C' hC' ↦
      (hQc C' (Finset.mem_of_mem_erase hC')).isClosed)
  have hOQ : ∀ C ∈ P, closure (O C) ⊆ Q C := fun C hC ↦
    closure_minimal (sdiff_subset.trans interior_subset) (hQc C hC).isClosed
  have hCO : ∀ C ∈ P, C ⊆ O C := fun C hC y hy ↦ ⟨hQi C hC hy, fun hy' ↦ by
    obtain ⟨C', hC', hy'⟩ := mem_iUnion₂.1 hy'
    exact disjoint_left.1 (hQC C' (Finset.mem_of_mem_erase hC') C hC
      (Ne.symm (Finset.ne_of_mem_erase hC'))) hy' hy⟩
  have hOdisj : ∀ C ∈ P, ∀ C' ∈ P, C ≠ C' → ∀ y ∈ O C, y ∉ O C' := fun C hC C' _ hne y hy hy' ↦
    hy'.2 (mem_iUnion₂.2 ⟨C, Finset.mem_erase.2 ⟨hne, hC⟩, interior_subset hy.1⟩)
  have hOL : ∀ C ∈ P, O C ∩ L = C := by
    intro C hC
    refine Subset.antisymm (fun y ⟨hyO, hyL⟩ ↦ ?_) (subset_inter (hCO C hC) (hPsub C hC))
    obtain ⟨C', hC', hyC'⟩ := hcover y hyL
    rcases eq_or_ne C C' with rfl | hne
    · exact hyC'
    · exact absurd (hCO C' hC' hyC') (hOdisj C hC C' hC' hne y hyO)
  obtain ⟨η, hη, hηfr⟩ : ∃ η > 0, ∀ C ∈ P, ∀ z ∈ frontier (O C), η ≤ |h z| := by
    have hcomp : IsCompact (⋃ C ∈ P, frontier (O C)) := P.finite_toSet.isCompact_biUnion
      fun C hC ↦ (hQc C hC).of_isClosed_subset isClosed_frontier
        (frontier_subset_closure.trans (hOQ C hC))
    have hne : ∀ z ∈ ⋃ C ∈ P, frontier (O C), |h z| ≠ 0 := by
      intro z hz h0
      obtain ⟨C, hC, hzC⟩ := mem_iUnion₂.1 hz
      rw [(hOopen C).frontier_eq] at hzC
      obtain ⟨C', hC', hzC'⟩ := hcover z (abs_eq_zero.1 h0)
      rcases eq_or_ne C' C with rfl | hne
      · exact hzC.2 (hCO _ hC hzC')
      · exact disjoint_left.1 (hQC C hC C' hC' hne) (hOQ C hC hzC.1) hzC'
    obtain ⟨η, hη, hle⟩ := hcomp.exists_forall_le' hh.abs.continuousOn
      (a := 0) fun z hz ↦ (abs_nonneg (h z)).lt_of_ne' (hne z hz)
    exact ⟨η, hη, fun C hC z hz ↦ hle z (mem_iUnion₂.2 ⟨C, hC, hz⟩)⟩
  choose! Hf hHc hHzero hHeq hHout hHval using fun C (hC : C ∈ P) ↦
    exists_slab_function hh hη (hOopen C) (hηfr C hC) (hPconn C hC) (hOL C hC)
  by_contra hcon
  have hsmall : ∀ C ∈ P, (IsCompact {z | 0 ≤ Hf C z} ∧ ∀ z, 0 ≤ Hf C z → z ∉ B) ∨
      (IsCompact {z | Hf C z ≤ 0} ∧ ∀ z, Hf C z ≤ 0 → z ∉ B) := by
    intro C hC
    by_contra hno
    rw [not_or, not_and, not_and] at hno
    push Not at hno
    refine hcon ⟨Hf C, hHc C hC, ?_, ?_, ?_, fun z hz ↦ hHeq C hC z ((hHzero C hC).subset hz),
      ?_, hno.1, hno.2⟩
    · rw [hHzero C hC]; exact hPcompact C hC
    · rw [hHzero C hC]; exact hPconn C hC
    · rw [hHzero C hC]; exact hPsub C hC
    intro g hg hmeet z
    have hz0 : ∀ z, Hf C z = 0 ↔ z ∈ C := fun z ↦ Set.ext_iff.1 (hHzero C hC) z
    obtain ⟨z₁, hz₁, hgz₁⟩ := hmeet
    rw [hz0] at hz₁ hgz₁
    have hmap : ∀ f : X ≃ₜ X, (∀ z, h (f z) = h z) → ∀ a ∈ C, f a ∈ C → f '' C ⊆ C := by
      intro f hf a ha hfa
      obtain ⟨z', -, hz'⟩ := Finset.mem_image.1 hC
      rw [← hz'] at ha hfa ⊢
      conv_rhs => rw [connectedComponentIn_eq hfa]
      refine ((isPreconnected_connectedComponentIn).image f f.continuous.continuousOn
        ).subset_connectedComponentIn ⟨a, ha, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact (hf w).trans (connectedComponentIn_subset L z' hw)
    have hinv : ∀ z, Hf C (g z) = 0 ↔ Hf C z = 0 := fun z ↦ by
      rw [hz0, hz0]
      refine ⟨fun hz ↦ ?_, fun hz ↦ hmap g hg z₁ hz₁ hgz₁ ⟨z, hz, rfl⟩⟩
      exact hmap g.symm (fun w ↦ by rw [← hg (g.symm w), g.apply_symm_apply]) (g z₁) hgz₁
        (by simpa using hz₁) ⟨g z, hz, g.symm_apply_apply z⟩
    refine pos_iff_of_eventuallyEq (H := fun z ↦ Hf C (g z)) ((hHc C hC).comp g.continuous)
      (hHc C hC) hinv ⟨z₁, (hz0 _).2 hgz₁⟩ (fun w hw ↦ ?_) z
    filter_upwards [g.continuous.continuousAt.eventually (hHeq C hC (g w) ((hz0 _).1 hw)),
      hHeq C hC w ((hz0 _).1 ((hinv w).1 hw))] with y hy hy'
    rw [hy, hg, hy']
  choose! s hs using fun C (hC : C ∈ P) ↦ show ∃ b : Bool,
      IsCompact {z | 0 ≤ (if b then Hf C z else -Hf C z)} ∧
        ∀ z, 0 ≤ (if b then Hf C z else -Hf C z) → z ∉ B by
    rcases hsmall C hC with h' | h'
    · exact ⟨true, by simpa using h'⟩
    · exact ⟨false, by simpa using h'⟩
  set Z : Set X := (⋃ C ∈ P, Q C) ∪
    ⋃ C ∈ P, {z | 0 ≤ (if s C then Hf C z else -Hf C z)} with hZdef
  have hZ : IsCompact Z := (P.finite_toSet.isCompact_biUnion hQc).union
    (P.finite_toSet.isCompact_biUnion fun C hC ↦ (hs C hC).1)
  have hZB : ∀ z ∈ B, z ∉ Z := by
    rintro z hz (h' | h') <;> obtain ⟨C, hC, hzC⟩ := mem_iUnion₂.1 h'
    · exact disjoint_left.1 (hQB C hC) hzC (subset_closure hz)
    · exact (hs C hC).2 z hzC hz
  set U : Set X := ⋃ C ∈ P, O C with hUdef
  set h' : X → ℝ := fun z ↦ if z ∈ U then max (-η) (min η (h z)) else if 0 < h z then η else -η
    with hh'
  have hUfr : ∀ z ∈ closure U, z ∉ U → η ≤ |h z| := by
    intro z hz hzU
    rw [hUdef, Finset.closure_biUnion] at hz
    obtain ⟨C, hC, hzC⟩ := mem_iUnion₂.1 hz
    refine hηfr C hC z ?_
    rw [(hOopen C).frontier_eq]
    exact ⟨hzC, fun h'' ↦ hzU (mem_iUnion₂.2 ⟨C, hC, h''⟩)⟩
  have hh'c : Continuous h' := by
    have hUo : IsOpen U := isOpen_biUnion fun C _ ↦ hOopen C
    refine continuous_if (fun z hz ↦ ?_) (by fun_prop) ?_
    · rw [show {a | a ∈ U} = U from rfl, hUo.frontier_eq] at hz
      rcases le_abs.1 (hUfr z hz.1 hz.2) with h'' | h''
      · rw [min_eq_left h'', max_eq_right (by linarith), if_pos (by linarith)]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), if_neg (by linarith)]
    · rw [show {a | a ∉ U} = Uᶜ from rfl, hUo.isClosed_compl.closure_eq]
      intro z hz
      have hne : h z ≠ 0 := fun h0 ↦ by
        obtain ⟨C, hC, hzC⟩ := hcover z h0
        exact hz (mem_iUnion₂.2 ⟨C, hC, hCO C hC hzC⟩)
      refine (continuousAt_const (y := if 0 < h z then η else -η)).congr ?_ |>.continuousWithinAt
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · filter_upwards [(hh.tendsto z).eventually_lt_const hlt] with y hy
        rw [if_neg (not_lt.2 hlt.le), if_neg (not_lt.2 hy.le)]
      · filter_upwards [(hh.tendsto z).eventually_const_lt hlt] with y hy
        rw [if_pos hlt, if_pos hy]
  set D : X → ℝ := fun z ↦ h' z - η - ∑ C ∈ P, (Hf C z - η) with hD
  have hDint : ∀ z, ∃ k : ℤ, D z = k * (2 * η) := by
    intro z
    have hone : ∀ C ∈ P, z ∉ O C → ∃ k : ℤ, Hf C z - η = k * (2 * η) := fun C hC hzC ↦ by
      rcases hHout C hC z hzC with e | e
      · exact ⟨0, by simp [e]⟩
      · exact ⟨-1, by simp [e]; ring⟩
    have hsum : ∀ S : Finset (Set X), (∀ C ∈ S, ∃ k : ℤ, Hf C z - η = k * (2 * η)) →
        ∃ k : ℤ, ∑ C ∈ S, (Hf C z - η) = k * (2 * η) := by
      intro S hS
      choose! k hk using hS
      exact ⟨∑ C ∈ S, k C, by rw [Finset.sum_congr rfl hk, Int.cast_sum, Finset.sum_mul]⟩
    by_cases hz : z ∈ U
    · obtain ⟨C, hC, hzC⟩ := mem_iUnion₂.1 hz
      obtain ⟨k, hk⟩ := hsum (P.erase C) fun C' hC' ↦ hone C' (Finset.mem_of_mem_erase hC')
        (hOdisj C hC C' (Finset.mem_of_mem_erase hC') (Ne.symm (Finset.ne_of_mem_erase hC')) z hzC)
      obtain ⟨j, hj⟩ := hHval C hC z hzC
      refine ⟨-j - k, ?_⟩
      simp only [hD]
      rw [← Finset.add_sum_erase P _ hC]
      simp only [hh', if_pos hz]
      push_cast
      linarith
    · obtain ⟨k, hk⟩ := hsum P fun C hC ↦ hone C hC fun h'' ↦ hz (mem_iUnion₂.2 ⟨C, hC, h''⟩)
      simp only [hD, hh', if_neg hz]
      split_ifs
      · exact ⟨-k, by push_cast; linarith⟩
      · exact ⟨-1 - k, by push_cast; linarith⟩
  have hDconst : ∀ z w, D z = D w := by
    intro z w
    have hDc : Continuous D :=
      (hh'c.sub continuous_const).sub (continuous_finsetSum _ fun C hC ↦
        (hHc C hC).sub continuous_const)
    wlog hle : D z ≤ D w generalizing z w
    · exact (this w z (le_of_not_ge hle)).symm
    by_contra hne
    obtain ⟨k, hk⟩ := hDint z
    obtain ⟨j, hj⟩ := hDint w
    have hlt : k < j := by
      have : (k : ℝ) < j := by
        have := lt_of_le_of_ne hle hne
        rw [hk, hj] at this
        exact lt_of_mul_lt_mul_right this (by linarith)
      exact_mod_cast this
    obtain ⟨y, hy⟩ := intermediate_value_univ z w hDc
      (show D z + η ∈ Icc (D z) (D w) by
        refine ⟨by linarith, ?_⟩
        rw [hk, hj]
        have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        nlinarith)
    obtain ⟨i, hi⟩ := hDint y
    have h2 : ((2 * (i - k) : ℤ) : ℝ) = 1 := by
      push_cast
      exact mul_right_cancel₀ hη.ne' (by linarith)
    have : 2 * (i - k) = 1 := by exact_mod_cast h2
    omega
  have hout : ∀ z ∉ Z, ∀ w ∉ Z, (0 < h z ↔ 0 < h w) := by
    intro z hz w hw
    have key : ∀ y ∉ Z, y ∉ U ∧ ∀ C ∈ P, Hf C y = if s C then -η else η := fun y hy ↦ by
      have hyU : y ∉ U := fun h'' ↦ hy (.inl (by
        obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.1 h''
        exact mem_iUnion₂.2 ⟨C, hC, interior_subset hyC.1⟩))
      refine ⟨hyU, fun C hC ↦ ?_⟩
      have hneg : ¬ 0 ≤ (if s C then Hf C y else -Hf C y) := fun h'' ↦
        hy (.inr (mem_iUnion₂.2 ⟨C, hC, h''⟩))
      rcases hHout C hC y fun h'' ↦ hyU (mem_iUnion₂.2 ⟨C, hC, h''⟩) with e | e <;>
        cases hb : s C <;> simp [e, hb, hη.le] at hneg ⊢
    obtain ⟨hzU, hzH⟩ := key z hz
    obtain ⟨hwU, hwH⟩ := key w hw
    have := hDconst z w
    simp only [hD] at this
    rw [Finset.sum_congr rfl fun C hC ↦ by rw [hzH C hC],
      Finset.sum_congr (rfl : P = P) (f := fun C ↦ Hf C w - η) fun C hC ↦ by rw [hwH C hC]] at this
    simp only [hh', if_neg hzU, if_neg hwU] at this
    split_ifs at this with h₁ h₂ h₂
    exacts [iff_of_true h₁ h₂, absurd this (by linarith), absurd this (by linarith),
      iff_of_false h₁ h₂]
  by_cases hall : ∃ z ∉ Z, 0 < h z
  · obtain ⟨z, hz, hzpos⟩ := hall
    have hsub : {y | h y ≤ 0} ⊆ Z := fun y hy ↦ by
      by_contra hyZ
      exact not_lt.2 hy ((hout z hz y hyZ).1 hzpos)
    obtain ⟨y, hy, hyB⟩ := hneg (hZ.of_isClosed_subset (isClosed_le hh continuous_const) hsub)
    exact hZB y hyB (hsub hy)
  · push Not at hall
    have hsub : {y | 0 ≤ h y} ⊆ Z := fun y hy ↦ by
      by_contra hyZ
      have hne : h y ≠ 0 := fun h0 ↦ by
        obtain ⟨C, hC, hyC⟩ := hcover y h0
        exact hyZ (.inl (mem_iUnion₂.2 ⟨C, hC, interior_subset (hQi C hC hyC) |> id⟩))
      exact absurd (hall y hyZ) (not_le.2 (lt_of_le_of_ne hy hne.symm))
    obtain ⟨y, hy, hyB⟩ := hpos (hZ.of_isClosed_subset (isClosed_le continuous_const hh) hsub)
    exact hZB y hyB (hsub hy)

end Canon
