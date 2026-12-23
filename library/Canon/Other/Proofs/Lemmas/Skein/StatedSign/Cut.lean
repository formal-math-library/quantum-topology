import Canon.Other.Proofs.Lemmas.Skein.StatedSign.Pieces
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Cutting an open segment out of a set of arcs and circles

When the pieces of a set are injective arcs and simple closed curves, what is left after an open
segment is taken away is again of this kind, the two ends of the segment being marked in addition.
-/

noncomputable section

open Set Function

namespace Canon.Skein.StatedSign

variable {M : Type*} [TopologicalSpace M]

/-- An injective segment on a curve is the image of an interval of parameters. -/
lemma exists_interval [T2Space M] {γ δ : ℝ → M} (hγ : ContinuousOn γ (Icc 0 1))
    (hinj : InjOn γ (Ioo 0 1)) (hδ : ContinuousOn δ (Icc 0 1)) (hδi : InjOn δ (Icc 0 1))
    (hsub : δ '' Icc 0 1 ⊆ γ '' Icc 0 1) (h0 : γ 0 ∉ δ '' Icc 0 1) (h1 : γ 1 ∉ δ '' Icc 0 1) :
    ∃ m N : ℝ, 0 < m ∧ m < N ∧ N < 1 ∧ δ '' Ioo 0 1 = γ '' Ioo m N ∧
      ({δ 0, δ 1} : Set M) = {γ m, γ N} := by
  set C := Icc (0 : ℝ) 1 ∩ γ ⁻¹' (δ '' Icc 0 1)
  have hC : IsCompact C := isCompact_Icc.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn hδ).isClosed) inter_subset_left
  have hCI : C ⊆ Ioo 0 1 := fun t ⟨ht, hm⟩ =>
    ⟨lt_of_le_of_ne ht.1 (by rintro rfl; exact h0 hm),
      lt_of_le_of_ne ht.2 (by rintro rfl; exact h1 hm)⟩
  have := isCompact_iff_compactSpace.1 hC
  let g : C → M := fun t => γ t
  have hgc : Continuous g :=
    hγ.comp_continuous continuous_subtype_val fun t => t.2.1
  have hgi : Injective g := fun s t e => Subtype.ext (hinj (hCI s.2) (hCI t.2) e)
  have hin : ∀ t : Icc (0 : ℝ) 1, ∃ s : C, g s = δ t := fun t => by
    obtain ⟨s, hs, e⟩ := hsub (mem_image_of_mem δ t.2)
    exact ⟨⟨s, hs, show γ s ∈ δ '' Icc 0 1 from e ▸ mem_image_of_mem δ t.2⟩, e⟩
  choose hs hhs using hin
  have hsc : Continuous hs := (hgc.isClosedEmbedding hgi).isInducing.continuous_iff.2 (by
    rw [show g ∘ hs = fun t : Icc (0 : ℝ) 1 => δ t from funext hhs]
    exact hδ.domRestrict)
  set h : ℝ → ℝ := fun t => ((IccExtend zero_le_one hs t : C) : ℝ) with hdef
  have hh : ContinuousOn h (Icc 0 1) :=
    (continuous_subtype_val.comp hsc.Icc_extend').continuousOn
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, γ (h t) = δ t := fun t ht => by
    simp only [hdef, IccExtend_of_mem _ _ ht]
    exact hhs ⟨t, ht⟩
  have hmem : ∀ t, h t ∈ Ioo (0 : ℝ) 1 := fun t => hCI (IccExtend zero_le_one hs t).2
  have hhi : InjOn h (Icc 0 1) := fun s hs' t ht e => hδi hs' ht (by
    rw [← hval s hs', ← hval t ht, e])
  have himg : δ '' Ioo 0 1 = γ '' (h '' Ioo 0 1) := by
    rw [image_image]
    exact image_congr fun t ht => (hval t (Ioo_subset_Icc_self ht)).symm
  have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have l1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases hh.strictMonoOn_of_injOn_Icc' zero_le_one hhi with hm | hm
  · refine ⟨h 0, h 1, (hmem 0).1, hm l0 l1 one_pos, (hmem 1).2, ?_, by rw [hval 0 l0, hval 1 l1]⟩
    rw [himg, (show h '' Ioo 0 1 = Ioo (h 0) (h 1) from subset_antisymm
      (fun y ⟨t, ht, e⟩ => e ▸ ⟨hm l0 (Ioo_subset_Icc_self ht) ht.1,
        hm (Ioo_subset_Icc_self ht) l1 ht.2⟩) (intermediate_value_Ioo zero_le_one hh))]
  · refine ⟨h 1, h 0, (hmem 1).1, hm l0 l1 one_pos, (hmem 0).2, ?_,
      by rw [hval 0 l0, hval 1 l1, pair_comm]⟩
    rw [himg, (show h '' Ioo 0 1 = Ioo (h 1) (h 0) from subset_antisymm
      (fun y ⟨t, ht, e⟩ => e ▸ ⟨hm (Ioo_subset_Icc_self ht) l1 ht.2,
        hm l0 (Ioo_subset_Icc_self ht) ht.1⟩) (intermediate_value_Ioo' zero_le_one hh))]

/-- An injective segment does not fill a simple closed curve. -/
lemma exists_notMem_segment [T2Space M] {γ δ : ℝ → M} (hγ : Continuous γ)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) (hper : Periodic γ 1)
    (hδ : ContinuousOn δ (Icc 0 1)) (hδi : InjOn δ (Icc 0 1)) : ∃ s, γ s ∉ δ '' Icc 0 1 := by
  by_contra hc
  push Not at hc
  let g : Icc (0 : ℝ) 1 → M := fun t => δ t
  have hg : Topology.IsClosedEmbedding g := hδ.domRestrict.isClosedEmbedding
    fun s t e => Subtype.ext (hδi s.2 t.2 e)
  choose k hk hkv using hc
  let k' : ℝ → Icc (0 : ℝ) 1 := fun t => ⟨k t, hk t⟩
  have hkc : Continuous k' := hg.isInducing.continuous_iff.2 (by
    rw [show g ∘ k' = γ from funext hkv]
    exact hγ)
  have hc' : Continuous k := continuous_subtype_val.comp hkc
  have hki : ∀ s t, k s = k t → ∃ n : ℤ, t = s + n := fun s t e =>
    hinj s t (by rw [← hkv s, ← hkv t, e])
  have h01 : k 0 = k 1 := hδi (hk 0) (hk 1) (by rw [hkv 0, hkv 1, ← hper 0, zero_add])
  have hne : k 0 ≠ k (1 / 2) := fun e => by
    obtain ⟨n, hn⟩ := hki _ _ e
    have h2 : (2 * n : ℝ) = 1 := by linarith
    have : 2 * n = 1 := by exact_mod_cast h2
    omega
  have key : ∀ y, y ∈ uIcc (k 0) (k (1 / 2)) → y ≠ k 0 → y = k (1 / 2) := by
    intro y hy hy0
    obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc hc'.continuousOn hy
    rw [uIcc_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at hs
    obtain ⟨t, ht, e⟩ := intermediate_value_uIcc (a := (1 : ℝ)) (b := 1 / 2) hc'.continuousOn
      (h01 ▸ hy)
    rw [uIcc_of_ge (show (1 / 2 : ℝ) ≤ 1 by norm_num)] at ht
    obtain ⟨n, hn⟩ := hki _ _ e.symm
    have : n = 0 ∨ n = 1 := by
      have h1 : -1 < (n : ℝ) := by linarith [hs.2, ht.1]
      have h2 : (n : ℝ) < 2 := by linarith [hs.1, ht.2]
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (2 : ℤ) := by exact_mod_cast h2
      omega
    rcases this with rfl | rfl
    · rw [show s = 1 / 2 by simp at hn; linarith [hs.2, ht.1]]
    · exact absurd (by rw [show s = 0 by simp at hn; linarith [hs.1, ht.2]]) hy0
  refine absurd (key ((k 0 + k (1 / 2)) / 2) ?_ ?_) ?_
  · rcases le_total (k 0) (k (1 / 2)) with h | h
    · rw [uIcc_of_le h]; constructor <;> linarith
    · rw [uIcc_of_ge h]; constructor <;> linarith
  · intro e; exact hne (by linarith)
  · intro e; exact hne (by linarith)

namespace Pieces

variable {X : Set M}

/-- The pieces are injective arcs between their marked points and simple closed curves. -/
def IsParam (P : Pieces X) : Prop :=
  (∀ i, ∃ γ : ℝ → M, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
    γ '' Icc 0 1 = P.piece (.inr i) ∧ γ 0 = P.endAt (i, false) ∧ γ 1 = P.endAt (i, true)) ∧
  ∀ l, ∃ γ : ℝ → M, Continuous γ ∧ Periodic γ 1 ∧
    (∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) ∧ range γ = P.piece (.inl l)

/-- A part of an injective arc, with its two ends. -/
lemma param_restrict {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hc : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) :
    ∃ δ : ℝ → M, ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
      δ '' Icc 0 1 = γ '' Icc a b ∧ δ 0 = γ a ∧ δ 1 = γ b := by
  set f : ℝ → ℝ := fun t => (b - a) * t + a with hf
  have himg : f '' Icc 0 1 = Icc a b := by
    rw [hf, image_affine_Icc' (sub_pos.2 hab)]
    congr 1 <;> ring
  have hmem : MapsTo f (Icc 0 1) (Icc a b) := mapsTo_iff_image_subset.2 himg.subset
  have hinj : InjOn f (Icc 0 1) := fun s _ t _ e =>
    mul_left_cancel₀ (sub_pos.2 hab).ne' (by simpa [hf] using e)
  exact ⟨γ ∘ f, hc.comp (by fun_prop) hmem, hi.comp hinj hmem, by rw [image_comp, himg],
    by simp [hf], by simp [hf]⟩

/-- Taking away an open segment leaves arcs and circles with the ends of the segment marked. -/
theorem exists_cut [T2Space M] (P : Pieces X) (hP : P.IsParam) {δ : ℝ → M}
    (hδ : ContinuousOn δ (Icc 0 1)) (hδi : InjOn δ (Icc 0 1)) (hsub : δ '' Icc 0 1 ⊆ X)
    (hfree : ∀ p, P.endAt p ∉ δ '' Icc 0 1) :
    ∃ Q : Pieces (X \ δ '' Ioo 0 1), Q.IsParam ∧
      range Q.endAt = range P.endAt ∪ {δ 0, δ 1} := by
  classical
  obtain ⟨c₀, hc₀⟩ := exists_subset_of_iUnion P.isClosed P.disjoint
    (isPreconnected_Icc.image δ hδ) ((nonempty_Icc.2 zero_le_one).image δ)
    (hsub.trans P.iUnion_piece.symm.subset)
  have hio : δ '' Ioo 0 1 ⊆ δ '' Icc 0 1 := image_mono Ioo_subset_Icc_self
  have hoff : ∀ c, c ≠ c₀ → P.piece c \ δ '' Ioo 0 1 = P.piece c := fun c hc =>
    sdiff_eq_left.2 (Set.disjoint_left.2 fun x hx hx' => hc (P.eq_of_mem hx (hc₀ (hio hx'))))
  have hδmem : ∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ P.piece c₀ := fun t ht => hc₀ (mem_image_of_mem δ ht)
  rcases c₀ with l₀ | i₀
  · -- a circle opens into an arc
    obtain ⟨γ₀, hγ₀, hper, hinj₀, himg₀⟩ := hP.2 l₀
    obtain ⟨s₀, hs₀⟩ := exists_notMem_segment hγ₀ hinj₀ hper hδ hδi
    set γ : ℝ → M := fun t => γ₀ (s₀ + t) with hγdef
    have hγ : Continuous γ := hγ₀.comp (by fun_prop)
    have hper' : Periodic γ 1 := fun t => by
      simp only [hγdef, ← add_assoc]; exact hper _
    have hinjγ : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k := fun s t e =>
      let ⟨k, hk⟩ := hinj₀ _ _ e
      ⟨k, by linarith⟩
    have hrange : range γ = P.piece (.inl l₀) := by
      rw [← himg₀]
      exact Surjective.range_comp (fun y => ⟨y - s₀, by simp⟩) γ₀
    have hIcc : γ '' Icc 0 1 = P.piece (.inl l₀) := by
      rw [← hrange]
      simpa using hper'.image_Icc one_pos 0
    have hIoo : InjOn γ (Ioo 0 1) := fun s hs t ht e => by
      obtain ⟨k, hk⟩ := hinjγ _ _ e
      have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith [hs.2, ht.1])
      have h2 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hs.1, ht.2])
      rw [show k = 0 by omega] at hk
      simpa using hk.symm
    have h0 : γ 0 ∉ δ '' Icc 0 1 := by simpa [hγdef] using hs₀
    have h1 : γ 1 ∉ δ '' Icc 0 1 := by
      rwa [show γ 1 = γ 0 from (by simpa using hper' 0)]
    obtain ⟨m, N, hm, hmN, hN, hopen, hends⟩ :=
      exists_interval hγ.continuousOn hIoo hδ hδi (hc₀.trans hIcc.symm.subset) h0 h1
    have hinjN : InjOn γ (Icc N (1 + m)) := fun s hs t ht e => by
      obtain ⟨k, hk⟩ := hinjγ _ _ e
      have h1 : (-1 : ℤ) < k := by
        exact_mod_cast (show (-1 : ℝ) < k by linarith [hs.2, ht.1])
      have h2 : k < (1 : ℤ) := by
        exact_mod_cast (show (k : ℝ) < 1 by linarith [hs.1, ht.2])
      rw [show k = 0 by omega] at hk
      simpa using hk.symm
    have hcompl : P.piece (.inl l₀) \ δ '' Ioo 0 1 = γ '' Icc N (1 + m) := by
      rw [hopen]
      refine subset_antisymm ?_ ?_
      · rintro x ⟨hx, hx'⟩
        rw [← hIcc] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        rcases le_or_gt t m with h | h
        · exact ⟨t + 1, ⟨by linarith [ht.1], by linarith⟩, hper' t⟩
        rcases le_or_gt N t with h' | h'
        · exact ⟨t, ⟨h', by linarith [ht.2]⟩, rfl⟩
        exact absurd (mem_image_of_mem γ (show t ∈ Ioo m N from ⟨h, h'⟩)) hx'
      · rintro x ⟨t, ht, rfl⟩
        refine ⟨hrange ▸ mem_range_self t, fun ⟨s, hs, e⟩ => ?_⟩
        obtain ⟨k, hk⟩ := hinjγ _ _ e
        have h1 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith [hs.2, ht.1])
        have h2 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hs.1, ht.2])
        omega
    have hxy : γ N ≠ γ (1 + m) := fun e => by
      have := hinjN (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) e
      linarith
    obtain ⟨α, hα, hαi, hαimg, hα0, hα1⟩ :=
      param_restrict (show N < 1 + m by linarith) hγ.continuousOn hinjN
    let piece : {l // l ≠ l₀} ⊕ Option P.Arc → Set M := Sum.elim (fun l => P.piece (.inl l.1))
      fun o => o.elim (γ '' Icc N (1 + m)) fun i => P.piece (.inr i)
    let Q : Pieces (X \ δ '' Ioo 0 1) :=
      { Loop := {l // l ≠ l₀}
        Arc := Option P.Arc
        finLoop := inferInstance
        finArc := inferInstance
        piece := piece
        endAt := fun p => p.1.elim (cond p.2 (γ (1 + m)) (γ N)) fun i => P.endAt (i, p.2)
        isClosed := by
          rintro (l | (_ | i))
          exacts [P.isClosed _, (isCompact_Icc.image hγ).isClosed, P.isClosed _]
        isPreconnected := by
          rintro (l | (_ | i))
          exacts [P.isPreconnected _, isPreconnected_Icc.image _ hγ.continuousOn,
            P.isPreconnected _]
        nonempty := by
          rintro (l | (_ | i))
          exacts [P.nonempty _, (nonempty_Icc.2 (by linarith)).image γ, P.nonempty _]
        disjoint := by
          have h : ∀ c, c ≠ Sum.inl l₀ → Disjoint (γ '' Icc N (1 + m)) (P.piece c) := fun c hc =>
            ((P.disjoint hc.symm).mono_left sdiff_subset :
              Disjoint (P.piece (.inl l₀) \ δ '' Ioo 0 1) _) |> fun h => hcompl ▸ h
          rintro (l | (_ | i)) (l' | (_ | j)) hne
          · exact P.disjoint (by simpa [Subtype.ext_iff] using hne)
          · exact (h _ (by simpa using l.2)).symm
          · exact P.disjoint (by simp)
          · exact h _ (by simpa using l'.2)
          · exact absurd rfl hne
          · exact h _ (by simp)
          · exact P.disjoint (by simp)
          · exact (h _ (by simp)).symm
          · exact P.disjoint (by simpa using hne)
        iUnion_piece := by
          refine subset_antisymm (iUnion_subset ?_) ?_
          · rintro (l | (_ | i))
            · exact (hoff _ (by simpa using l.2)).symm.subset.trans
                (sdiff_subset_sdiff_left (P.piece_subset _))
            · exact hcompl.symm.subset.trans (sdiff_subset_sdiff_left (P.piece_subset _))
            · exact (hoff _ (by simp)).symm.subset.trans
                (sdiff_subset_sdiff_left (P.piece_subset _))
          · rintro x ⟨hx, hx'⟩
            obtain ⟨(l | i), hc⟩ := mem_iUnion.1 (P.iUnion_piece.symm.subset hx)
            · rcases eq_or_ne l l₀ with rfl | hl
              · exact mem_iUnion.2 ⟨.inr none, hcompl.subset ⟨hc, hx'⟩⟩
              · exact mem_iUnion.2 ⟨.inl ⟨l, hl⟩, hc⟩
            · exact mem_iUnion.2 ⟨.inr (some i), hc⟩
        endAt_mem := by
          rintro ⟨_ | i, b⟩
          · cases b
            exacts [mem_image_of_mem γ ⟨le_rfl, by linarith⟩,
              mem_image_of_mem γ ⟨by linarith, le_rfl⟩]
          · exact P.endAt_mem (i, b)
        endAt_injective := by
          have h : ∀ p t, P.endAt p ≠ γ t := fun p t e => by
            have := P.eq_of_mem (P.endAt_mem p) (show P.endAt p ∈ P.piece (.inl l₀) from
              e ▸ hrange ▸ mem_range_self t)
            simp at this
          rintro ⟨_ | i, b⟩ ⟨_ | j, b'⟩ e
          · cases b <;> cases b' <;> first | rfl | exact absurd e hxy | exact absurd e.symm hxy
          · cases b <;> exact absurd e.symm (h _ _)
          · cases b' <;> exact absurd e (h _ _)
          · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 (P.endAt_injective e)
            rfl }
    refine ⟨Q, ⟨fun o => ?_, fun l => hP.2 l.1⟩, ?_⟩
    · cases o with
      | none => exact ⟨α, hα, hαi, hαimg, hα0, hα1⟩
      | some i => exact hP.1 i
    · rw [hends]
      show range (fun p : Option P.Arc × Bool =>
        p.1.elim (cond p.2 (γ (1 + m)) (γ N)) fun i => P.endAt (i, p.2)) = _
      rw [show γ (1 + m) = γ m by rw [add_comm]; exact hper' m]
      ext x
      constructor
      · rintro ⟨⟨_ | i, b⟩, rfl⟩
        · cases b <;> simp
        · exact .inl ⟨_, rfl⟩
      · rintro (⟨⟨i, b⟩, rfl⟩ | rfl | rfl)
        exacts [⟨(some i, b), rfl⟩, ⟨(none, true), rfl⟩, ⟨(none, false), rfl⟩]
  · -- an arc splits in two
    obtain ⟨γ, hγ, hinj, himg, hg0, hg1⟩ := hP.1 i₀
    obtain ⟨m, N, hm, hmN, hN, hopen, hends⟩ := exists_interval hγ
      (hinj.mono Ioo_subset_Icc_self) hδ hδi (hc₀.trans himg.symm.subset)
      (hg0 ▸ hfree _) (hg1 ▸ hfree _)
    have hA : Icc 0 m ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by linarith)
    have hB : Icc N 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by linarith) le_rfl
    have hcompl : P.piece (.inr i₀) \ δ '' Ioo 0 1 = γ '' Icc 0 m ∪ γ '' Icc N 1 := by
      rw [hopen, ← himg, ← hinj.image_sdiff_subset (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc hm.le hN.le)), ← image_union]
      congr 1
      ext t
      simp only [mem_sdiff, mem_Icc, mem_Ioo, mem_union, not_and, not_lt]
      constructor
      · rintro ⟨ht, h⟩
        rcases le_or_gt t m with h' | h'
        exacts [.inl ⟨ht.1, h'⟩, .inr ⟨h h', ht.2⟩]
      · rintro (h | h)
        exacts [⟨⟨h.1, by linarith [h.2]⟩, fun h' => by linarith [h.2]⟩,
          ⟨⟨by linarith [h.1], h.2⟩, fun _ => h.1⟩]
    obtain ⟨α, hα, hαi, hαimg, hα0, hα1⟩ := param_restrict hm (hγ.mono hA) (hinj.mono hA)
    obtain ⟨β, hβ, hβi, hβimg, hβ0, hβ1⟩ := param_restrict hN (hγ.mono hB) (hinj.mono hB)
    let piece : P.Loop ⊕ Option P.Arc → Set M := Sum.elim (fun l => P.piece (.inl l))
      fun o => o.elim (γ '' Icc N 1)
        fun i => if i = i₀ then γ '' Icc 0 m else P.piece (.inr i)
    let en : Option P.Arc × Bool → M := fun p => p.1.elim (cond p.2 (γ 1) (γ N))
      fun i => if i = i₀ then cond p.2 (γ m) (γ 0) else P.endAt (i, p.2)
    have hsubA : ∀ o, piece (.inr o) ⊆ P.piece (.inr (o.getD i₀)) := by
      rintro (_ | i)
      · exact (image_mono hB).trans himg.subset
      · simp only [piece, Sum.elim_inr, Option.elim_some, Option.getD_some]
        split_ifs with h
        exacts [h ▸ (image_mono hA).trans himg.subset, subset_rfl]
    let Q : Pieces (X \ δ '' Ioo 0 1) :=
      { Loop := P.Loop
        Arc := Option P.Arc
        finLoop := inferInstance
        finArc := inferInstance
        piece := piece
        endAt := en
        isClosed := by
          have h := fun a b (hab : Icc a b ⊆ Icc (0 : ℝ) 1) =>
            (isCompact_Icc.image_of_continuousOn (hγ.mono hab)).isClosed
          rintro (l | (_ | i))
          · exact P.isClosed _
          · exact h _ _ hB
          · simp only [piece, Sum.elim_inr, Option.elim_some]
            split_ifs
            exacts [h _ _ hA, P.isClosed _]
        isPreconnected := by
          rintro (l | (_ | i))
          · exact P.isPreconnected _
          · exact isPreconnected_Icc.image _ (hγ.mono hB)
          · simp only [piece, Sum.elim_inr, Option.elim_some]
            split_ifs
            exacts [isPreconnected_Icc.image _ (hγ.mono hA), P.isPreconnected _]
        nonempty := by
          rintro (l | (_ | i))
          · exact P.nonempty _
          · exact (nonempty_Icc.2 hN.le).image γ
          · simp only [piece, Sum.elim_inr, Option.elim_some]
            split_ifs
            exacts [(nonempty_Icc.2 hm.le).image γ, P.nonempty _]
        disjoint := by
          have hmn : Disjoint (γ '' Icc N 1) (γ '' Icc 0 m) :=
            (Set.disjoint_left.2 fun t ht ht' => by linarith [ht.1, ht'.2]).image hinj hB hA
          rintro (l | o) (l' | o') hne
          · exact P.disjoint (by simpa using hne)
          · exact (P.disjoint (by simp)).mono_right (hsubA o')
          · exact (P.disjoint (by simp)).mono_left (hsubA o)
          · by_cases h : o.getD i₀ = o'.getD i₀
            · rcases o with _ | i <;> rcases o' with _ | j <;>
                simp only [Option.getD_none, Option.getD_some] at h
              · exact absurd rfl hne
              · simpa [onFun, piece, ← h] using hmn
              · simpa [onFun, piece, h] using hmn.symm
              · exact absurd (by rw [h]) hne
            · exact (P.disjoint (by simpa using h)).mono (hsubA o) (hsubA o')
        iUnion_piece := by
          refine subset_antisymm (iUnion_subset ?_) ?_
          · rintro (l | (_ | i))
            · exact (hoff _ (by simp)).symm.subset.trans
                (sdiff_subset_sdiff_left (P.piece_subset _))
            · exact subset_union_right.trans
                (hcompl.symm.subset.trans (sdiff_subset_sdiff_left (P.piece_subset _)))
            · simp only [piece, Sum.elim_inr, Option.elim_some]
              split_ifs with h
              · exact subset_union_left.trans
                  (hcompl.symm.subset.trans (sdiff_subset_sdiff_left (P.piece_subset _)))
              · exact (hoff _ (by simpa using h)).symm.subset.trans
                  (sdiff_subset_sdiff_left (P.piece_subset _))
          · rintro x ⟨hx, hx'⟩
            obtain ⟨(l | i), hc⟩ := mem_iUnion.1 (P.iUnion_piece.symm.subset hx)
            · exact mem_iUnion.2 ⟨.inl l, hc⟩
            rcases eq_or_ne i i₀ with rfl | hi
            · rcases hcompl.subset ⟨hc, hx'⟩ with h | h
              · exact mem_iUnion.2 ⟨.inr (some i), by simpa [piece] using h⟩
              · exact mem_iUnion.2 ⟨.inr none, h⟩
            · exact mem_iUnion.2 ⟨.inr (some i), by simpa [piece, hi] using hc⟩
        endAt_mem := by
          rintro ⟨_ | i, b⟩
          · cases b
            exacts [mem_image_of_mem γ ⟨le_rfl, hN.le⟩, mem_image_of_mem γ ⟨hN.le, le_rfl⟩]
          · simp only [piece, en, Sum.elim_inr, Option.elim_some]
            split_ifs
            · cases b
              exacts [mem_image_of_mem γ ⟨le_rfl, hm.le⟩, mem_image_of_mem γ ⟨hm.le, le_rfl⟩]
            · exact P.endAt_mem (i, b)
        endAt_injective := by
          have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → γ s ≠ γ t :=
            fun s hs t ht h e => h.ne (hinj hs ht e)
          have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
          have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
          have im : m ∈ Icc (0 : ℝ) 1 := hA ⟨hm.le, le_rfl⟩
          have iN : N ∈ Icc (0 : ℝ) 1 := hB ⟨le_rfl, hN.le⟩
          have hoff' : ∀ i, i ≠ i₀ → ∀ b t, t ∈ Icc (0 : ℝ) 1 → P.endAt (i, b) ≠ γ t :=
            fun i hi b t ht e => hi (Sum.inr.inj (P.eq_of_mem (P.endAt_mem (i, b))
              (e ▸ himg.subset (mem_image_of_mem γ ht))))
          rintro ⟨_ | i, b⟩ ⟨_ | j, b'⟩ e
          · cases b <;> cases b' <;>
              simp only [en, Option.elim_none, cond_true, cond_false] at e <;>
              first | rfl | exact absurd e (hne _ iN _ i1 hN) |
                exact absurd e.symm (hne _ iN _ i1 hN)
          · rcases eq_or_ne j i₀ with rfl | hj
            · cases b <;> cases b' <;>
                simp only [en, Option.elim_none, Option.elim_some, if_pos, cond_true,
                  cond_false] at e
              · exact absurd e.symm (hne _ i0 _ iN (by linarith))
              · exact absurd e.symm (hne _ im _ iN hmN)
              · exact absurd e.symm (hne _ i0 _ i1 one_pos)
              · exact absurd e.symm (hne _ im _ i1 (by linarith))
            · cases b <;> simp only [en, Option.elim_none, Option.elim_some, if_neg hj,
                cond_true, cond_false] at e
              exacts [absurd e.symm (hoff' j hj _ _ iN), absurd e.symm (hoff' j hj _ _ i1)]
          · rcases eq_or_ne i i₀ with rfl | hi
            · cases b <;> cases b' <;>
                simp only [en, Option.elim_none, Option.elim_some, if_pos, cond_true,
                  cond_false] at e
              · exact absurd e (hne _ i0 _ iN (by linarith))
              · exact absurd e (hne _ i0 _ i1 one_pos)
              · exact absurd e (hne _ im _ iN hmN)
              · exact absurd e (hne _ im _ i1 (by linarith))
            · cases b' <;> simp only [en, Option.elim_none, Option.elim_some, if_neg hi,
                cond_true, cond_false] at e
              exacts [absurd e (hoff' i hi _ _ iN), absurd e (hoff' i hi _ _ i1)]
          · rcases eq_or_ne i i₀ with rfl | hi <;> rcases eq_or_ne j i with rfl | hij
            · cases b <;> cases b' <;>
                simp only [en, Option.elim_some, if_pos, cond_true, cond_false] at e <;>
                first | rfl | exact absurd e (hne _ i0 _ im hm) |
                  exact absurd e.symm (hne _ i0 _ im hm)
            · cases b <;> simp only [en, Option.elim_some, if_pos, if_neg hij, cond_true,
                cond_false] at e
              exacts [absurd e.symm (hoff' j hij _ _ i0), absurd e.symm (hoff' j hij _ _ im)]
            · simp only [en, Option.elim_some, if_neg hi] at e
              obtain ⟨-, rfl⟩ := Prod.mk_inj.1 (P.endAt_injective e)
              rfl
            · rcases eq_or_ne j i₀ with rfl | hj
              · cases b' <;> simp only [en, Option.elim_some, if_pos, if_neg hi, cond_true,
                  cond_false] at e
                exacts [absurd e (hoff' i hi _ _ i0), absurd e (hoff' i hi _ _ im)]
              · simp only [en, Option.elim_some, if_neg hi, if_neg hj] at e
                exact absurd (congrArg Prod.fst (P.endAt_injective e)).symm hij }
    refine ⟨Q, ⟨fun o => ?_, fun l => hP.2 l⟩, ?_⟩
    · rcases o with _ | i
      · exact ⟨β, hβ, hβi, hβimg, hβ0, hβ1⟩
      · rcases eq_or_ne i i₀ with rfl | hi
        · exact ⟨α, hα, hαi, hαimg.trans (by simp [Q, piece]), hα0.trans (by simp [Q, en]),
            hα1.trans (by simp [Q, en])⟩
        · obtain ⟨g, g1, g2, g3, g4, g5⟩ := hP.1 i
          exact ⟨g, g1, g2, g3.trans (by simp [Q, piece, hi]), g4.trans (by simp [Q, en, hi]),
            g5.trans (by simp [Q, en, hi])⟩
    · rw [hends]
      show range en = _
      ext x
      constructor
      · rintro ⟨⟨_ | i, b⟩, rfl⟩
        · cases b
          exacts [.inr (.inr rfl), .inl ⟨(i₀, true), hg1.symm⟩]
        · by_cases hi : i = i₀
          · cases b <;> simp only [en, Option.elim_some, if_pos hi, cond_true, cond_false]
            exacts [.inl ⟨(i₀, false), hg0.symm⟩, .inr (.inl rfl)]
          · exact .inl ⟨(i, b), by simp [en, hi]⟩
      · rintro (⟨⟨i, b⟩, rfl⟩ | rfl | rfl)
        · rcases eq_or_ne i i₀ with rfl | hi
          · cases b
            exacts [⟨(some i, false), by simp [en, hg0]⟩, ⟨(none, true), by simp [en, hg1]⟩]
          · exact ⟨(some i, b), by simp [en, hi]⟩
        · exact ⟨(some i₀, true), by simp [en]⟩
        · exact ⟨(none, false), rfl⟩

end Pieces

end Canon.Skein.StatedSign

end
