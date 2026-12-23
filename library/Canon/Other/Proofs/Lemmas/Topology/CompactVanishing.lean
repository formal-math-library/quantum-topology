import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Vanishing on compact sets from vanishing at points

A local theory of classes on the compact subsets of a space says when a class is a cycle and when
it is null on a set, so that being null spreads to nearby compact sets and passes to a union of
two sets when a lower obstruction vanishes on their intersection. Then vanishing at points gives
vanishing on compact sets: either if the obstruction vanishes on all smaller compact sets, or if
it is the vanishing itself and the space embeds into a Euclidean space near each point, by cutting
along coordinate hyperplanes.

## Main results

* `Canon.VanishingTheory.isNull_of_forall_singleton`
* `Canon.VanishingTheory.isAcyclicOn_of_forall_singleton`
-/

open Set Filter Topology

namespace Canon

universe u v

/-- Classes on the compact subsets of a space, with the Mayer–Vietoris and continuity properties
needed to propagate their vanishing from points. -/
structure VanishingTheory (X : Type u) [TopologicalSpace X] where
  /-- The classes. -/
  Cls : Type v
  /-- A class is a cycle on a set. -/
  IsCycle : Set X → Cls → Prop
  /-- A class is null on a set. -/
  IsNull : Set X → Cls → Prop
  /-- The obstruction on an intersection. -/
  Lower : Set X → Prop
  isCycle_mono : ∀ ⦃K L c⦄, K ⊆ L → IsCycle L c → IsCycle K c
  isNull_mono : ∀ ⦃K L c⦄, K ⊆ L → IsNull L c → IsNull K c
  isNull_empty : ∀ c, IsNull ∅ c
  isNull_nhds : ∀ ⦃K c⦄, IsCompact K → IsNull K c →
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ L, IsCompact L → L ⊆ U → IsCycle L c → IsNull L c
  isNull_union : ∀ ⦃K L c⦄, IsCompact K → IsCompact L → IsCycle (K ∪ L) c →
    IsNull K c → IsNull L c → Lower (K ∩ L) → IsNull (K ∪ L) c

namespace VanishingTheory

variable {X : Type u} [TopologicalSpace X] (T : VanishingTheory.{u, v} X)

/-- Every cycle on the set is null there. -/
def IsAcyclicOn (K : Set X) : Prop :=
  ∀ c, T.IsCycle K c → T.IsNull K c

variable [T2Space X] {K : Set X}

/-- Nullity passes to finite unions if the obstruction vanishes on all compact subsets. -/
lemma isNull_biUnion {ι : Type*} (s : Finset ι) (C : ι → Set X) (hC : ∀ i ∈ s, IsCompact (C i))
    {c : T.Cls} (hcyc : T.IsCycle (⋃ i ∈ s, C i) c) (hnull : ∀ i ∈ s, T.IsNull (C i) c)
    (hlow : ∀ L, IsCompact L → L ⊆ ⋃ i ∈ s, C i → T.Lower L) :
    T.IsNull (⋃ i ∈ s, C i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using T.isNull_empty c
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert] at hcyc hlow ⊢
    simp only [Finset.forall_mem_insert] at hC hnull
    have hK := s.finite_toSet.isCompact_biUnion hC.2
    exact T.isNull_union hC.1 hK hcyc hnull.1
      (ih hC.2 (T.isCycle_mono subset_union_right hcyc) hnull.2 fun L hL hLs ↦
        hlow L hL (hLs.trans subset_union_right))
      (hlow _ (hC.1.inter hK) (inter_subset_left.trans subset_union_left))

/-- A class null at every point of a compact set is null on it, if the obstruction vanishes on
its compact subsets. -/
theorem isNull_of_forall_singleton (hK : IsCompact K) {c : T.Cls} (hcyc : T.IsCycle K c)
    (hpt : ∀ x ∈ K, T.IsNull {x} c) (hlow : ∀ L, IsCompact L → L ⊆ K → T.Lower L) :
    T.IsNull K c := by
  classical
  choose! U hUo hxU hU using fun x (hx : x ∈ K) ↦ T.isNull_nhds isCompact_singleton (hpt x hx)
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover U fun x hx ↦
    (hUo x hx).mem_nhds (singleton_subset_iff.1 (hxU x hx))
  obtain ⟨C, hCc, hCU, rfl⟩ := hK.finite_compact_cover t U (fun x hx ↦ hUo x (htK x hx)) ht
  exact T.isNull_biUnion t C (fun i _ ↦ hCc i) hcyc
    (fun i hi ↦ hU i (htK i hi) _ (hCc i) (hCU i)
      (T.isCycle_mono (subset_biUnion_of_mem (u := C) hi) hcyc)) hlow

/-- Cutting along coordinate hyperplanes: the induction on the coordinates which vary. -/
lemma isAcyclicOn_of_injOn_pi {n : ℕ} (f : X → Fin n → ℝ)
    (hlow : ∀ L, IsCompact L → T.IsAcyclicOn L → T.Lower L)
    (s : Finset (Fin n)) : ∀ K : Set X, IsCompact K → ContinuousOn f K → InjOn f K →
      (∀ i ∉ s, ∀ x ∈ K, ∀ y ∈ K, f x i = f y i) → (∀ x ∈ K, T.IsAcyclicOn {x}) →
      T.IsAcyclicOn K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro K _ _ hinj hconst hpt
    rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact fun c _ ↦ T.isNull_empty c
    · rw [show K = {x} from eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy ↦
        hinj hy hx (funext fun i ↦ hconst i (Finset.notMem_empty i) y hy x hx)⟩]
      exact hpt x hx
  | insert i s _ ih =>
    intro K hK hf hinj hconst hpt c hc
    have hfi : ContinuousOn (fun x ↦ f x i) K := (continuous_apply i).comp_continuousOn hf
    have hcl : ∀ S : Set ℝ, IsClosed S → IsCompact (K ∩ (fun x ↦ f x i) ⁻¹' S) := fun S hS ↦
      hK.of_isClosed_subset (hfi.preimage_isClosed_of_isClosed hK.isClosed hS) inter_subset_left
    have hslice : ∀ a, T.IsAcyclicOn (K ∩ (fun x ↦ f x i) ⁻¹' {a}) := fun a ↦
      ih _ (hcl _ isClosed_singleton) (hf.mono inter_subset_left) (hinj.mono inter_subset_left)
        (fun j hj x hx y hy ↦ by
          by_cases h : j = i
          · subst h
            exact (show f x j = a from hx.2).trans (show f y j = a from hy.2).symm
          · exact hconst j (by simp [h, hj]) x hx.1 y hy.1)
        fun x hx ↦ hpt x hx.1
    have hslab : ∀ a : ℝ, ∃ δ > 0, ∀ L, IsCompact L → L ⊆ K →
        MapsTo (fun x ↦ f x i) L (Metric.ball a δ) → T.IsNull L c := fun a ↦ by
      obtain ⟨U, hUo, hsub, hU⟩ := T.isNull_nhds (hcl _ isClosed_singleton)
        (hslice a c (T.isCycle_mono inter_subset_left hc))
      have ha : ((fun x ↦ f x i) '' (K \ U))ᶜ ∈ 𝓝 a := by
        refine ((hK.diff hUo).image_of_continuousOn
          (hfi.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds ?_
        rintro ⟨x, ⟨hxK, hxU⟩, hxa⟩
        exact hxU (hsub ⟨hxK, hxa⟩)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ha
      refine ⟨δ, hδ, fun L hL hLK hmaps ↦ hU L hL (fun x hx ↦ ?_) (T.isCycle_mono hLK hc)⟩
      by_contra hxU
      exact hball (hmaps hx) ⟨x, ⟨hLK hx, hxU⟩, rfl⟩
    choose δ hδ hnull using hslab
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hfi).isBounded.subset_closedBall 0
    obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := -M) (b := M))
      (c := fun a ↦ Metric.ball a (δ a)) (fun _ ↦ Metric.isOpen_ball)
      fun a _ ↦ mem_iUnion.2 ⟨a, Metric.mem_ball_self (hδ a)⟩
    have hbound : ∀ x ∈ K, f x i ∈ Icc (-M) M := fun x hx ↦ by
      simpa [abs_le, Real.dist_eq] using hM ⟨x, hx, rfl⟩
    have step : ∀ t ∈ Icc (-M) M, ∀ L, IsCompact L → L ⊆ K →
        MapsTo (fun x ↦ f x i) L (Icc t (t + ε / 2)) → T.IsNull L c := fun t ht L hL hLK hmaps ↦ by
      obtain ⟨a, ha⟩ := hball t ht
      exact hnull a L hL hLK fun x hx ↦ ha (by
        have := hmaps hx
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [this.1, this.2])
    have key : ∀ m : ℕ, T.IsNull (K ∩ (fun x ↦ f x i) ⁻¹' Iic (-M + m * (ε / 2))) c := by
      intro m
      induction m with
      | zero =>
        rcases lt_or_ge M (-M) with h | h
        · refine T.isNull_mono (L := ∅) (fun x hx ↦ ?_) (T.isNull_empty c)
          exact absurd ((hbound x hx.1).1.trans (hbound x hx.1).2) (not_le.2 h)
        · exact step (-M) ⟨le_rfl, h⟩ _ (hcl _ isClosed_Iic) inter_subset_left fun x hx ↦
            ⟨(hbound x hx.1).1, le_trans (show f x i ≤ _ from hx.2) (by simp; linarith)⟩
      | succ m ihm =>
        set t := -M + m * (ε / 2) with ht
        have ht' : -M + ((m + 1 : ℕ) : ℝ) * (ε / 2) = t + ε / 2 := by rw [ht]; push_cast; ring
        rw [ht']
        by_cases htM : t ≤ M
        · have hIc : K ∩ (fun x ↦ f x i) ⁻¹' Iic (t + ε / 2) =
              (K ∩ (fun x ↦ f x i) ⁻¹' Iic t) ∪ (K ∩ (fun x ↦ f x i) ⁻¹' Icc t (t + ε / 2)) := by
            ext x
            simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_union]
            constructor
            · intro h
              rcases le_total (f x i) t with h' | h'
              · exact .inl ⟨h.1, h'⟩
              · exact .inr ⟨h.1, h', h.2⟩
            · rintro (⟨h, h'⟩ | ⟨h, -, h'⟩) <;> refine ⟨h, ?_⟩ <;> linarith
          have hint : (K ∩ (fun x ↦ f x i) ⁻¹' Iic t) ∩ (K ∩ (fun x ↦ f x i) ⁻¹' Icc t (t + ε / 2))
              = K ∩ (fun x ↦ f x i) ⁻¹' {t} := by
            ext x
            simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_singleton_iff]
            constructor
            · rintro ⟨⟨h, h'⟩, -, h'', -⟩
              exact ⟨h, le_antisymm h' h''⟩
            · rintro ⟨h, h'⟩
              exact ⟨⟨h, h'.le⟩, h, h'.ge, by linarith⟩
          rw [hIc]
          refine T.isNull_union (hcl _ isClosed_Iic) (hcl _ isClosed_Icc)
            (T.isCycle_mono (union_subset inter_subset_left inter_subset_left) hc) ihm
            (step t ⟨?_, htM⟩ _ (hcl _ isClosed_Icc) inter_subset_left fun x hx ↦ hx.2) ?_
          · rw [ht]; simp; positivity
          · rw [hint]; exact hlow _ (hcl _ isClosed_singleton) (hslice t)
        · refine T.isNull_mono (fun x hx ↦ ?_) ihm
          exact ⟨hx.1, show f x i ≤ t by linarith [(hbound x hx.1).2, not_le.1 htM]⟩
    obtain ⟨m, hm⟩ := exists_nat_gt ((M - -M) / (ε / 2))
    refine T.isNull_mono ?_ (key m)
    intro x hx
    refine ⟨hx, ?_⟩
    have := (div_lt_iff₀ (by positivity)).1 hm
    show f x i ≤ _
    linarith [(hbound x hx).2]

/-- If the obstruction is implied by acyclicity and every cycle is null at each point, the theory
is acyclic on every compact set that embeds into a Euclidean space near each of its points. -/
theorem isAcyclicOn_of_forall_singleton
    (hlow : ∀ L, IsCompact L → T.IsAcyclicOn L → T.Lower L) (hK : IsCompact K)
    (hpt : ∀ x ∈ K, T.IsAcyclicOn {x})
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ (n : ℕ) (f : X → Fin n → ℝ),
      ContinuousOn f U ∧ InjOn f U) :
    T.IsAcyclicOn K := by
  classical
  choose! U hU n f hf hinj using hloc
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x ↦ interior (U x)) fun x hx ↦
    interior_mem_nhds.2 (hU x hx)
  obtain ⟨C, hCc, hCU, hKC⟩ := hK.finite_compact_cover t (fun x ↦ interior (U x))
    (fun x _ ↦ isOpen_interior) ht
  suffices ∀ s ⊆ t, ∀ L, IsCompact L → L ⊆ ⋃ x ∈ s, C x → T.IsAcyclicOn L from
    this t subset_rfl K hK hKC.subset
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ L _ hL c _
    rw [subset_empty_iff.1 (hL.trans (by simp))]
    exact T.isNull_empty c
  | insert i s _ ih =>
    intro hst L hL hLs c hc
    rw [Finset.insert_subset_iff] at hst
    rw [Finset.set_biUnion_insert] at hLs
    have hchart : ∀ L', IsCompact L' → L' ⊆ C i → T.IsAcyclicOn L' := fun L' hL' hsub ↦
      T.isAcyclicOn_of_injOn_pi (f i) hlow Finset.univ L' hL'
        ((hf i (htK i hst.1)).mono ((hsub.trans (hCU i)).trans interior_subset))
        ((hinj i (htK i hst.1)).mono ((hsub.trans (hCU i)).trans interior_subset))
        (fun j hj ↦ absurd (Finset.mem_univ j) hj) fun x hx ↦
          hpt x (hKC.ge (mem_iUnion₂.2 ⟨i, hst.1, hsub hx⟩))
    have hs : IsCompact (⋃ x ∈ s, C x) := s.finite_toSet.isCompact_biUnion fun x _ ↦ hCc x
    have e : L = (L ∩ C i) ∪ (L ∩ ⋃ x ∈ s, C x) := by
      rw [← inter_union_distrib_left, inter_eq_left.2 hLs]
    rw [e] at hc ⊢
    refine T.isNull_union (hL.inter (hCc i)) (hL.inter hs) hc
      (hchart _ (hL.inter (hCc i)) inter_subset_right c (T.isCycle_mono subset_union_left hc))
      (ih hst.2 _ (hL.inter hs) inter_subset_right c (T.isCycle_mono subset_union_right hc)) ?_
    exact hlow _ ((hL.inter (hCc i)).inter (hL.inter hs))
      (hchart _ ((hL.inter (hCc i)).inter (hL.inter hs))
        (inter_subset_left.trans inter_subset_right))

end VanishingTheory

end Canon
