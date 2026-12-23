import Mathlib.Topology.PartitionOfUnity

noncomputable section

open Set Function

namespace CompletionFurtherChecks

/-- A family `f : ι → X → ℝ` is the family of functions of a partition of unity on `X` (Mathlib's
`PartitionOfUnity ι X`, on the whole space) if and only if each `f i` is continuous with values
in `[0, 1]`, the closed supports `tsupport (f i)` form a locally finite family, and
`∑ᶠ i, f i x = 1` at every point. Mathlib asks local finiteness of the open supports and no upper
bound `f i x ≤ 1`; the passage's closed supports and values in `[0, 1]` give the same notion.
Original citation: Hatcher (2017), Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I - VI, §2.13, Definition (2)-(3); Lemma 2.78; Robbin–Salamon,
Introduction to Differential Topology; Etingof, Lie groups and Lie algebras, arXiv:2201.09397,
Definition 33.3.
Catalogue: ht-def-partition-of-unity. -/
theorem partitionOfUnity_exists_coe_eq_iff {ι X : Type*} [TopologicalSpace X]
    (f : ι → X → ℝ) :
    (∃ ρ : PartitionOfUnity ι X, (fun i => ⇑(ρ i)) = f) ↔
      (∀ i, Continuous (f i)) ∧ (∀ i x, f i x ∈ Icc (0 : ℝ) 1) ∧
        LocallyFinite (fun i => tsupport (f i)) ∧ ∀ x, ∑ᶠ i, f i x = 1 := by
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ⟨fun i => (ρ i).continuous, fun i x => ⟨ρ.nonneg i x, ρ.le_one i x⟩,
      ρ.locallyFinite_tsupport, fun x => ρ.sum_eq_one (mem_univ x)⟩
  · rintro ⟨hc, hI, hlf, hsum⟩
    refine ⟨{ toFun := fun i => ⟨f i, hc i⟩
              locallyFinite' := hlf.subset fun i => subset_tsupport (f i)
              nonneg' := fun i => ContinuousMap.le_def.2 fun x => (hI i x).1
              sum_eq_one' := fun x _ => hsum x
              sum_le_one' := fun x => (hsum x).le }, rfl⟩

/-- Let `U : α → Set X` be a family of sets and `ρ` a partition of unity on `X` each of whose
closed supports lies in some `U a` (the passage's subordination,
`IsSubordinateToCover`, written out). Then there is a partition of unity indexed by `α` that is
precisely subordinate to `U` in Mathlib's sense, `tsupport (σ a) ⊆ U a`: choose `c i` with
`tsupport (ρ i) ⊆ U (c i)` and put `σ a = ∑ᶠ i with c i = a, ρ i`. The sets `U a` need not be
open: the passage's open cover is the case of open sets, and nothing here uses openness.
Original citation: Hatcher (2017), Vector Bundles and K-Theory, §1.1.
See more: Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Definition 33.3; Friedl, Algebraic
topology I-VI, §2.13, Definition (2)-(3); Lemma 2.78.
Catalogue: ht-def-partition-of-unity. -/
theorem partitionOfUnity_exists_isSubordinate_of_cover {ι α X : Type*} [TopologicalSpace X]
    (U : α → Set X) (ρ : PartitionOfUnity ι X) (hρ : ∀ i, ∃ a, tsupport (ρ i) ⊆ U a) :
    ∃ σ : PartitionOfUnity α X, σ.IsSubordinate U := by
  classical
  choose c hc using hρ
  let g : α → ι → X → ℝ := fun a i x => if c i = a then ρ i x else 0
  have hg_cont : ∀ a i, Continuous (g a i) := fun a i =>
    (ρ i).continuous.if_const _ continuous_const
  have hg_supp : ∀ a i, support (g a i) ⊆ support (ρ i) := by
    intro a i x hx
    by_cases h : c i = a
    · rw [mem_support] at hx ⊢
      rwa [show g a i x = ρ i x from if_pos h] at hx
    · exact absurd (show g a i x = 0 from if_neg h) hx
  have hg_lf : ∀ a, LocallyFinite fun i => support (g a i) := fun a =>
    ρ.locallyFinite.subset (hg_supp a)
  have hg_tsupp : ∀ a i, tsupport (g a i) ⊆ U a := by
    intro a i
    by_cases h : c i = a
    · have e : g a i = ρ i := funext fun x => if_pos h
      rw [e, ← h]
      exact hc i
    · have e : g a i = 0 := funext fun x => if_neg h
      rw [e, tsupport_zero]
      exact empty_subset _
  have hg_nonneg : ∀ a i x, 0 ≤ g a i x := by
    intro a i x
    by_cases h : c i = a
    · rw [show g a i x = ρ i x from if_pos h]
      exact ρ.nonneg i x
    · rw [show g a i x = 0 from if_neg h]
  have hg_ne : ∀ a y, ∑ᶠ i, g a i y ≠ 0 → ∃ i, c i = a ∧ ρ i y ≠ 0 := by
    intro a y hy
    by_contra hne
    refine hy (finsum_eq_zero_of_forall_eq_zero fun i => ?_)
    by_cases h : c i = a
    · rw [show g a i y = ρ i y from if_pos h]
      by_contra hy'
      exact hne ⟨i, h, hy'⟩
    · exact if_neg h
  let F : α → C(X, ℝ) := fun a =>
    ⟨fun x => ∑ᶠ i, g a i x, continuous_finsum (hg_cont a) (hg_lf a)⟩
  have hF : ∀ a x, F a x = ∑ᶠ i, g a i x := fun _ _ => rfl
  have hF_supp : ∀ a, support (F a) ⊆ ⋃ i, support (g a i) := by
    intro a y hy
    rw [mem_support, hF] at hy
    obtain ⟨i, hia, hiy⟩ := hg_ne a y hy
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [mem_support, show g a i y = ρ i y from if_pos hia]
    exact hiy
  have hsum : ∀ x, ∑ᶠ a, F a x = 1 := by
    intro x
    set t := ρ.finsupport x with ht
    have h1 : ∀ a, F a x = ∑ i ∈ t, g a i x := by
      intro a
      rw [hF]
      refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
      rw [Finset.mem_coe, ht, ρ.mem_finsupport]
      exact hg_supp a i hi
    have h2 : support (fun a => F a x) ⊆ ↑(t.image c) := by
      intro a ha
      rw [mem_support, h1] at ha
      obtain ⟨i, hit, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      have hia : c i = a := by
        by_contra h
        exact hi (if_neg h)
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨i, hit, hia⟩
    rw [finsum_eq_sum_of_support_subset _ h2, Finset.sum_congr rfl fun a _ => h1 a,
      Finset.sum_comm]
    have h3 : ∀ i ∈ t, ∑ a ∈ t.image c, g a i x = ρ i x := by
      intro i hi
      rw [Finset.sum_ite_eq (t.image c) (c i) (fun _ => ρ i x),
        if_pos (Finset.mem_image_of_mem c hi)]
    rw [Finset.sum_congr rfl h3, ht]
    exact ρ.sum_finsupport (mem_univ x)
  refine ⟨⟨F, ?_, fun a => ContinuousMap.le_def.2 fun x => ?_, fun x _ => hsum x,
    fun x => (hsum x).le⟩, fun a => ?_⟩
  · intro x
    obtain ⟨V, hV, hfin⟩ := ρ.locallyFinite x
    refine ⟨V, hV, (hfin.image c).subset ?_⟩
    rintro a ⟨y, hya, hyV⟩
    rw [mem_support, hF] at hya
    obtain ⟨i, hia, hiy⟩ := hg_ne a y hya
    exact ⟨i, ⟨y, hiy, hyV⟩, hia⟩
  · rw [hF]
    exact finsum_nonneg fun i => hg_nonneg a i x
  · show closure (support (F a)) ⊆ U a
    refine (closure_mono (hF_supp a)).trans ?_
    rw [(hg_lf a).closure_iUnion]
    exact iUnion_subset fun i => hg_tsupp a i

end CompletionFurtherChecks
