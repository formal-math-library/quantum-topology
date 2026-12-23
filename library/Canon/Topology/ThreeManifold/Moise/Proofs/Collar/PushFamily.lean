/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.DisjointlySupportedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Pushing a manifold out along the attached collar over a locally finite family

A manifold with boundary, compact or not, is carried by a homeomorphism of the manifold with an
attached collar onto the manifold with the collar up to height one, so the boundary is collared.

Route: Brown's collaring theorem in Connelly's proof.  Heights supported in pairwise disjoint
open sets of a locally finite family are added at once, and a manifold is covered by the shells of
a compact exhaustion, in three such families.

## Main results

* `Canon.OpenCollarExtension.exists_push_one`: the push to height one;
* `Canon.OpenCollarExtension.nonempty_homeomorph_below_one`: a manifold is homeomorphic to the
  manifold with the collar up to height one.
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.OpenCollarExtension

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- A height with compact support is added to the height of a graph over the boundary by a
homeomorphism of the extension with compact support. -/
theorem exists_push_from (h : IsTopologicalManifoldWithBoundary n M) {σ τ : M → ℝ}
    (hσ : Continuous σ) (hσ0 : ∀ x, 0 ≤ σ x) (hτ : Continuous τ) (hτ0 : ∀ x, 0 ≤ τ x)
    (hτc : HasCompactSupport τ) :
    ∃ Ψ : OpenCollarExtension n M ≃ₜ OpenCollarExtension n M,
      (∃ K, IsCompact K ∧ ∀ z ∉ K, Ψ z = z) ∧
        (∀ z, z.1.1 ∈ manifoldBoundary n M → z.1.2 = σ z.1.1 →
          (Ψ z).1 = (z.1.1, σ z.1.1 + τ z.1.1)) ∧
        ∀ z, Ψ z ∈ below n (fun x ↦ σ x + τ x) ↔ z ∈ below n σ := by
  classical
  have := h.t2Space
  have := h.locallyCompactSpace
  choose e he using h.exists_chart
  obtain ⟨t, ht⟩ := hτc.isCompact.elim_finite_subcover (fun x ↦ (e x).source)
    (fun x ↦ (e x).open_source) fun x _ ↦ mem_iUnion.2 ⟨x, he x⟩
  obtain ⟨g, hgs, hgsum, hg01, hgc⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun i : Fin t.card ↦ (e (t.equivFin.symm i : M)).source)
    (fun i ↦ (e _).open_source) hτc.isCompact (ht.trans fun x hx ↦ by
      simp only [mem_iUnion] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      exact ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩)
  have hsum : ∀ x, ∑ i, τ x * g i x = τ x := fun x ↦ by
    by_cases hx : x ∈ tsupport τ
    · have := hgsum hx
      simp only [Finset.sum_apply, Pi.one_apply] at this
      rw [← Finset.mul_sum, this, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  suffices key : ∀ s : Finset (Fin t.card),
      ∃ Ψ : OpenCollarExtension n M ≃ₜ OpenCollarExtension n M,
        (∃ K, IsCompact K ∧ ∀ z ∉ K, Ψ z = z) ∧
          (∀ z, z.1.1 ∈ manifoldBoundary n M → z.1.2 = σ z.1.1 →
            (Ψ z).1 = (z.1.1, σ z.1.1 + ∑ i ∈ s, τ z.1.1 * g i z.1.1)) ∧
          ∀ z, Ψ z ∈ below n (fun x ↦ σ x + ∑ i ∈ s, τ x * g i x) ↔ z ∈ below n σ by
    obtain ⟨Ψ, hK, hb, hr⟩ := key Finset.univ
    simp only [hsum] at hb hr
    exact ⟨Ψ, hK, hb, hr⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    refine ⟨Homeomorph.refl _, ⟨∅, isCompact_empty, fun _ _ ↦ rfl⟩, fun z _ hz ↦ ?_, fun z ↦ ?_⟩
    · simp [← hz]
    · simp
  | insert i s his ih =>
    obtain ⟨Ψ, ⟨K, hK, hΨK⟩, hb, hr⟩ := ih
    obtain ⟨Φ, ⟨L, hL, hΦL⟩, hΦb, hΦr⟩ := exists_push_step h
      (σ := fun x ↦ σ x + ∑ j ∈ s, τ x * g j x) (τ := fun x ↦ τ x * g i x)
      (hσ.add (continuous_finsetSum s fun j _ ↦ hτ.mul (g j).continuous))
      (fun x ↦ add_nonneg (hσ0 x) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hτ0 x) (hg01 j x).1))
      (hτ.mul (g i).continuous) (fun x ↦ mul_nonneg (hτ0 x) (hg01 i x).1)
      hτc.mul_right (tsupport_mul_subset_right.trans (hgs i))
    refine ⟨Ψ.trans Φ, ⟨K ∪ L, hK.union hL, fun z hz ↦ ?_⟩, fun z hz hz' ↦ ?_, fun z ↦ ?_⟩
    · rw [Homeomorph.trans_apply, hΨK z fun h' ↦ hz (Or.inl h'),
        hΦL z fun h' ↦ hz (Or.inr h')]
    · have hx' := hb z hz hz'
      rw [Homeomorph.trans_apply, hΦb _ (by rwa [hx']) (by rw [hx']), hx',
        Finset.sum_insert his, add_assoc, add_comm (τ _ * g i _)]
    · rw [← hr, Homeomorph.trans_apply, ← hΦr]
      simp only [below, Finset.sum_insert his, add_assoc, add_comm (τ _ * g i _)]

omit [NeZero n] in
/-- Inside an open set the boundary is that of the manifold. -/
theorem mem_manifoldBoundary_subtype_iff {U : Set M} (hU : IsOpen U) (x : U) :
    x ∈ manifoldBoundary n U ↔ (x : M) ∈ manifoldBoundary n M := by
  have : Nonempty U := ⟨x⟩
  have h := OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := n)
    (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → M)) (x := x) (by simp)
  simpa using h

/-- A height with compact support in an open set is added by a homeomorphism of the extension
which moves only points over a compact part of that set. -/
theorem exists_push_on (h : IsTopologicalManifoldWithBoundary n M) {U : Set M} (hU : IsOpen U)
    {σ τ : M → ℝ} (hσ : Continuous σ) (hσ0 : ∀ x, 0 ≤ σ x) (hτ : Continuous τ)
    (hτ0 : ∀ x, 0 ≤ τ x) (hτc : HasCompactSupport τ) (hτU : tsupport τ ⊆ U) :
    ∃ (Ψ : OpenCollarExtension n M ≃ₜ OpenCollarExtension n M) (C : Set M),
      IsCompact C ∧ C ⊆ U ∧ (∀ z, z.1.1 ∉ C → Ψ z = z) ∧
        (∀ z, z.1.1 ∈ manifoldBoundary n M → z.1.2 = σ z.1.1 →
          (Ψ z).1 = (z.1.1, σ z.1.1 + τ z.1.1)) ∧
        ∀ z, Ψ z ∈ below n (fun x ↦ σ x + τ x) ↔ z ∈ below n σ := by
  have := h.t2Space
  have hUm := h.of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal
  have hsupp : HasCompactSupport fun x : U ↦ τ x := by
    refine HasCompactSupport.intro (K := (Subtype.val : U → M) ⁻¹' tsupport τ) ?_ fun x hx ↦
      image_eq_zero_of_notMem_tsupport (f := τ) hx
    exact Subtype.isCompact_iff.2 (by
      rw [image_preimage_eq_of_subset (hτU.trans Subtype.range_coe.ge)]
      exact hτc.isCompact)
  obtain ⟨r, ⟨K, hK, hrK⟩, hrb, hrr⟩ := exists_push_from hUm
    (σ := fun x : U ↦ σ x) (τ := fun x : U ↦ τ x) (hσ.comp continuous_subtype_val)
    (fun x ↦ hσ0 x) (hτ.comp continuous_subtype_val) (fun x ↦ hτ0 x) hsupp
  let j : OpenCollarExtension n U → OpenCollarExtension n M := fun z ↦
    ⟨(z.1.1.1, z.1.2), z.2.imp id fun h' ↦ ⟨(mem_manifoldBoundary_subtype_iff hU _).1 h'.1, h'.2⟩⟩
  have hjr : range j = {z | z.1.1 ∈ U} := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨⟨(⟨z.1.1, hz⟩, z.1.2), z.2.imp id fun h' ↦
      ⟨(mem_manifoldBoundary_subtype_iff hU ⟨z.1.1, hz⟩).2 h'.1, h'.2⟩⟩, rfl⟩⟩
    rintro ⟨w, rfl⟩
    exact w.1.1.2
  have hj : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.of_comp ?_ continuous_subtype_val ?_, ?_⟩
    · fun_prop
    · exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
    · rw [hjr]
      exact hU.preimage (continuous_fst.comp continuous_subtype_val)
  obtain ⟨Ψ, hΨj, hΨK⟩ := exists_homeomorph_extend hj r hK hrK
  refine ⟨Ψ, (fun z : OpenCollarExtension n U ↦ (z.1.1 : M)) '' K,
    hK.image (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)),
    by rintro _ ⟨w, -, rfl⟩; exact w.1.1.2, fun z hz ↦ hΨK z ?_, fun z hz hz' ↦ ?_, fun z ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact hz ⟨w, hw, rfl⟩
  · by_cases hzU : z.1.1 ∈ U
    · obtain ⟨w, rfl⟩ := hjr.ge hzU
      rw [hΨj]
      have h1 := hrb w ((mem_manifoldBoundary_subtype_iff hU _).2 hz) hz'
      show ((r w).1.1.1, (r w).1.2) = _
      rw [h1]
    · have hτz : τ z.1.1 = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ hzU (hτU hx)
      rw [hΨK z fun ⟨w, _, hw⟩ ↦ hzU (hw ▸ w.1.1.2), hτz, add_zero, ← hz']
  · by_cases hzU : z.1.1 ∈ U
    · obtain ⟨w, rfl⟩ := hjr.ge hzU
      rw [hΨj]
      exact hrr w
    · have hτz : τ z.1.1 = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ hzU (hτU hx)
      rw [hΨK z fun ⟨w, _, hw⟩ ↦ hzU (hw ▸ w.1.1.2)]
      simp [below, hτz]

/-- Heights with compact supports in pairwise disjoint open sets of a locally finite family are
added at once. -/
theorem exists_push_family (h : IsTopologicalManifoldWithBoundary n M) {ι : Type*}
    {U : ι → Set M} (hU : ∀ i, IsOpen (U i)) (hfin : LocallyFinite U)
    (hd : Pairwise (Disjoint on U)) {σ : M → ℝ} (hσ : Continuous σ) (hσ0 : ∀ x, 0 ≤ σ x)
    {τ : ι → M → ℝ} (hτ : ∀ i, Continuous (τ i)) (hτ0 : ∀ i x, 0 ≤ τ i x)
    (hτc : ∀ i, HasCompactSupport (τ i)) (hτU : ∀ i, tsupport (τ i) ⊆ U i) :
    ∃ Ψ : OpenCollarExtension n M ≃ₜ OpenCollarExtension n M,
      (∀ z, z.1.1 ∈ manifoldBoundary n M → z.1.2 = σ z.1.1 →
        (Ψ z).1 = (z.1.1, σ z.1.1 + ∑ᶠ i, τ i z.1.1)) ∧
      ∀ z, Ψ z ∈ below n (fun x ↦ σ x + ∑ᶠ i, τ i x) ↔ z ∈ below n σ := by
  have := h.t2Space
  choose T C hC hCU hTfix hTb hTr using fun i ↦
    exists_push_on h (hU i) hσ hσ0 (hτ i) (hτ0 i) (hτc i) (hτU i)
  let proj : OpenCollarExtension n M → M := fun z ↦ z.1.1
  have hproj : Continuous proj := continuous_fst.comp continuous_subtype_val
  obtain ⟨H, hH, hH'⟩ := Homeomorph.exists_eq_of_disjoint_supports T
    (C := fun i ↦ proj ⁻¹' C i) (fun i ↦ (hC i).isClosed.preimage hproj)
    ((hfin.subset hCU).preimage_continuous hproj)
    (fun i j hij ↦ ((hd hij).mono (hCU i) (hCU j)).preimage proj) hTfix
  have hzero : ∀ {x : M} i, x ∉ U i → τ i x = 0 := fun i hx ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hτU i h')
  have hval : ∀ {x : M} i, x ∈ U i → ∑ᶠ j, τ j x = τ i x := fun i hx ↦
    finsum_eq_single _ i fun j hj ↦ hzero j fun h' ↦ disjoint_left.1 (hd hj) h' hx
  -- over a member of the family the glued map is the push there
  have hmem : ∀ z i, z.1.1 ∈ U i → H z = T i z ∧ (T i z).1.1 ∈ U i := fun z i hz ↦ by
    refine ⟨hH i z fun j hj h' ↦ disjoint_left.1 (hd hj) (hCU j h') hz, ?_⟩
    by_cases hzC : z.1.1 ∈ C i
    · exact hCU i (Homeomorph.apply_mem_of_eq_id_off (C := proj ⁻¹' C i) (hTfix i) hzC)
    · rwa [hTfix i z hzC]
  refine ⟨H, fun z hz hz' ↦ ?_, fun z ↦ ?_⟩
  · by_cases hex : ∃ i, z.1.1 ∈ U i
    · obtain ⟨i, hi⟩ := hex
      rw [(hmem z i hi).1, hTb i z hz hz', hval i hi]
    · push Not at hex
      rw [hH' z fun i hi ↦ hex i (hCU i hi), finsum_eq_zero_of_forall_eq_zero
        fun i ↦ hzero i (hex i), add_zero, ← hz']
  · by_cases hex : ∃ i, z.1.1 ∈ U i
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨h1, h2⟩ := hmem z i hi
      rw [h1, ← hTr i z]
      show (T i z).1.2 ≤ σ (T i z).1.1 + ∑ᶠ j, τ j (T i z).1.1 ↔ _
      rw [hval i h2]
      rfl
    · push Not at hex
      rw [hH' z fun i hi ↦ hex i (hCU i hi)]
      show z.1.2 ≤ σ z.1.1 + ∑ᶠ j, τ j z.1.1 ↔ z.1.2 ≤ σ z.1.1
      rw [finsum_eq_zero_of_forall_eq_zero fun i ↦ hzero i (hex i), add_zero]

/-- **The manifold pushed out to height one.** A homeomorphism of the extension carries the
manifold onto the manifold with the collar up to height one, and each boundary point to height one
above it. -/
theorem exists_push_one (h : IsTopologicalManifoldWithBoundary n M) :
    ∃ Ψ : OpenCollarExtension n M ≃ₜ OpenCollarExtension n M,
      (∀ x ∈ manifoldBoundary n M, (Ψ (incl n M x)).1 = (x, 1)) ∧
        Ψ '' range (incl n M) = below n (fun _ : M ↦ (1 : ℝ)) := by
  classical
  have := h.t2Space
  have := h.secondCountable
  have := h.locallyCompactSpace
  set L : CompactExhaustion M := (CompactExhaustion.choice M).shiftr
  let U : ℕ → Set M := fun k ↦ interior (L (k + 2)) \ L (k - 1)
  have hUo : ∀ k, IsOpen (U k) := fun k ↦ isOpen_interior.sdiff (L.isCompact _).isClosed
  have hfin : LocallyFinite U := by
    intro x
    obtain ⟨k, hk⟩ := L.exists_mem x
    refine ⟨interior (L (k + 1)), isOpen_interior.mem_nhds (L.subset_interior_succ _ hk),
      (finite_Iic (k + 1)).subset fun m hm ↦ ?_⟩
    obtain ⟨y, hyU, hy⟩ := hm
    by_contra hmk
    exact hyU.2 (L.subset (show k + 1 ≤ m - 1 by simp only [mem_Iic] at hmk; omega)
      (interior_subset hy))
  have hdis : ∀ a b, a + 3 ≤ b → Disjoint (U a) (U b) := fun a b hab ↦
    disjoint_left.2 fun x hx hx' ↦ hx'.2 (L.subset (show a + 2 ≤ b - 1 by omega)
      (interior_subset hx.1))
  have hcov : univ ⊆ ⋃ k, U k := fun x _ ↦ by
    have hex := L.exists_mem x
    have h0 : L 0 = ∅ := rfl
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
      rcases hk : Nat.find hex with _ | m
      · exact absurd (hk ▸ Nat.find_spec hex) (by simp [h0])
      · exact ⟨m, rfl⟩
    refine mem_iUnion.2 ⟨m, L.subset_interior_succ (m + 1) (hm ▸ Nat.find_spec hex), ?_⟩
    rcases m with _ | m
    · simp [h0]
    · exact fun hx ↦ Nat.find_min hex (by omega : m < Nat.find hex) hx
  obtain ⟨g, hg⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ U hUo
    hfin hcov
  have hgc : ∀ k, HasCompactSupport (g k) := fun k ↦ (L.isCompact (k + 2)).of_isClosed_subset
    isClosed_closure ((hg k).trans fun x hx ↦ interior_subset hx.1)
  let σ : ℕ → M → ℝ := fun c x ↦ ∑ᶠ k ∈ {k : ℕ | k % 3 < c}, g k x
  have hσc : ∀ c, Continuous (σ c) := fun c ↦ by
    simp only [σ, finsum_mem_def]
    refine continuous_finsum (fun k ↦ ?_) (hfin.subset fun k x hx ↦ hg k (subset_tsupport _ ?_))
    · by_cases hk : k ∈ {k : ℕ | k % 3 < c}
      · simp only [indicator_of_mem hk]; exact (g k).continuous
      · simp only [indicator_of_notMem hk]; exact continuous_const
    · rw [mem_support] at hx ⊢
      exact fun h0 ↦ hx (indicator_apply_eq_zero.2 fun _ ↦ h0)
  have hσ0 : ∀ c x, 0 ≤ σ c x := fun c x ↦
    finsum_nonneg fun k ↦ finsum_nonneg fun _ ↦ g.nonneg k x
  have hσ3 : ∀ x, σ 3 x = 1 := fun x ↦ by
    simp only [σ, show {k : ℕ | k % 3 < 3} = univ from
      eq_univ_of_forall fun k ↦ Nat.mod_lt k (by norm_num), finsum_mem_univ]
    exact g.sum_eq_one (mem_univ x)
  have hstep : ∀ c, c < 3 → ∀ x, σ (c + 1) x = σ c x + ∑ᶠ j, g (3 * j + c) x := fun c hc x ↦ by
    have hset : {k : ℕ | k % 3 < c + 1} = {k | k % 3 < c} ∪ range fun j ↦ 3 * j + c := by
      ext k
      simp only [mem_ofPred_eq, mem_union, mem_range]
      constructor
      · intro hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · exact Or.inl hk
        · exact Or.inr ⟨k / 3, by omega⟩
      · rintro (hk | ⟨j, rfl⟩) <;> omega
    have hpf : (support fun k ↦ g k x).Finite := g.locallyFinite.point_finite x
    show ∑ᶠ k ∈ {k : ℕ | k % 3 < c + 1}, g k x = _
    rw [hset, finsum_mem_union' (disjoint_left.2 ?_) (hpf.inter_of_right _) (hpf.inter_of_right _),
      finsum_mem_range fun a b (hab : 3 * a + c = 3 * b + c) ↦ by omega]
    rintro k hk ⟨j, rfl⟩
    simp only [mem_ofPred_eq] at hk
    omega
  suffices key : ∀ c, c ≤ 3 → ∃ Ψ : OpenCollarExtension n M ≃ₜ OpenCollarExtension n M,
      (∀ x ∈ manifoldBoundary n M, (Ψ (incl n M x)).1 = (x, σ c x)) ∧
        ∀ z, Ψ z ∈ below n (σ c) ↔ z ∈ range (incl n M) by
    obtain ⟨Ψ, hb, hr⟩ := key 3 le_rfl
    simp only [funext hσ3] at hb hr
    refine ⟨Ψ, hb, Set.ext fun z ↦ ?_⟩
    obtain ⟨w, rfl⟩ := Ψ.surjective z
    rw [Ψ.injective.mem_set_image, ← hr]
  intro c
  induction c with
  | zero =>
    intro _
    have hz : ∀ x, σ 0 x = 0 := fun x ↦ by simp [σ]
    refine ⟨Homeomorph.refl _, fun x _ ↦ by simp [incl, hz], fun z ↦ ?_⟩
    rw [funext hz, range_incl]
    rfl
  | succ c ih =>
    intro hc
    obtain ⟨Ψ, hb, hr⟩ := ih (by omega)
    obtain ⟨Φ, hΦb, hΦr⟩ := exists_push_family h (U := fun j ↦ U (3 * j + c))
      (fun j ↦ hUo _)
      (hfin.comp_injective (g := fun j ↦ 3 * j + c) fun a b (hab : 3 * a + c = 3 * b + c) ↦ by
        omega)
      (fun a b hab ↦ by
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · exact hdis _ _ (by omega)
        · exact (hdis _ _ (by omega)).symm)
      (hσc c) (hσ0 c) (τ := fun j ↦ g (3 * j + c)) (fun j ↦ (g _).continuous)
      (fun j x ↦ g.nonneg _ x) (fun j ↦ hgc _) fun j ↦ hg _
    simp only [← hstep c (by omega)] at hΦb hΦr
    refine ⟨Ψ.trans Φ, fun x hx ↦ ?_, fun z ↦ by rw [← hr, ← hΦr]; rfl⟩
    have hx' := hb x hx
    rw [Homeomorph.trans_apply, hΦb _ (by rwa [hx']) (by rw [hx']), hx']

/-- **Collaring.** A manifold with boundary is homeomorphic to the manifold with the attached
collar up to height one. -/
theorem nonempty_homeomorph_below_one (h : IsTopologicalManifoldWithBoundary n M) :
    Nonempty (M ≃ₜ below n (fun _ : M ↦ (1 : ℝ))) := by
  obtain ⟨Ψ, -, hΨ⟩ := exists_push_one h
  have hie : IsEmbedding (incl n M) :=
    IsEmbedding.of_leftInverse (f := fun z : OpenCollarExtension n M ↦ z.1.1) (fun _ ↦ rfl)
      (continuous_fst.comp continuous_subtype_val) (incl n M).continuous
  exact ⟨hie.toHomeomorph.trans ((Ψ.image _).trans (Homeomorph.setCongr hΨ))⟩

end Canon.OpenCollarExtension

end
