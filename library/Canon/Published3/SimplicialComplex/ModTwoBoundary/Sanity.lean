/-
Tests of the boundary modulo 2 of infinite chains, `Published3.modTwoBoundary`.
-/
import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Canon.Published3.SimplicialComplex.ModTwoBoundary
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

namespace Published3

open Set

variable {V : Type*}

/-- In a locally finite complex the boundary of a boundary vanishes. -/
theorem modTwoBoundary_modTwoBoundary (K : PreAbstractSimplicialComplex V)
    (hK : ∀ s : K.faces, {t : K.faces | s.1 ⊆ t.1}.Finite) (c : K.faces → ZMod 2) :
    modTwoBoundary K (modTwoBoundary K c) = 0 := by
  classical
  ext s
  obtain ⟨S, hS⟩ : ∃ S : K.faces → ℕ → Finset K.faces, ∀ s n t,
      t ∈ S s n ↔ s.1 ⊆ t.1 ∧ t.1.card = s.1.card + n :=
    ⟨fun s n => (hK s).toFinset.filter fun t => t.1.card = s.1.card + n, fun s n t => by simp⟩
  have hb : ∀ (c : K.faces → ZMod 2) (s : K.faces), modTwoBoundary K c s = ∑ t ∈ S s 1, c t := by
    intro c s
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext t
    simp [hS]
  rw [hb]
  simp only [hb]
  rw [Finset.sum_comm' (t' := S s 2) (s' := fun u => (S s 1).filter fun t => t.1 ⊆ u.1)]
  · refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.sum_const]
    suffices h : ((S s 1).filter fun t => t.1 ⊆ u.1).card = 2 by
      rw [h, two_nsmul, CharTwo.add_self_eq_zero]
    obtain ⟨h1, h2⟩ := (hS s 2 u).1 hu
    have h3 : (((S s 1).filter fun t => t.1 ⊆ u.1).image Subtype.val) =
        (u.1 \ s.1).image fun v => insert v s.1 := by
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, hS, Finset.mem_sdiff]
      constructor
      · rintro ⟨t, ⟨⟨h4, h5⟩, h6⟩, rfl⟩
        obtain ⟨v, hv, hvt⟩ := Finset.exists_eq_insert_iff.2 ⟨h4, h5.symm⟩
        exact ⟨v, ⟨h6 (hvt ▸ Finset.mem_insert_self _ _), hv⟩, hvt⟩
      · rintro ⟨v, ⟨hv, hvs⟩, rfl⟩
        have h7 : insert v s.1 ⊆ u.1 := Finset.insert_subset hv h1
        exact ⟨⟨_, (K.isRelLowerSet_faces u.2).2 h7 (Finset.insert_nonempty _ _)⟩,
          ⟨⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hvs⟩, h7⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, h3, Finset.card_image_of_injOn,
      Finset.card_sdiff_of_subset h1, h2, Nat.add_sub_cancel_left]
    intro v hv w hw h
    have h4 : v ∈ insert w s.1 := (show insert v s.1 = insert w s.1 from h) ▸
      Finset.mem_insert_self v s.1
    exact (Finset.mem_insert.1 h4).resolve_right (Finset.mem_sdiff.1 hv).2
  · intro t u
    rw [Finset.mem_filter, hS, hS, hS]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h1.trans h3, by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, -, h4⟩
      exact ⟨⟨h1, h2⟩, h3, by omega⟩

/-- For a finite chain the boundary is that of the simplicial chain complex with coefficients
modulo 2. -/
theorem modTwoBoundary_eq_simplicialBoundaryMap [LinearOrder V] (K : AbstractSimplicialComplex V)
    {q : ℕ} (c : K.Simplex (q + 1) →₀ ZMod 2) (c' : K.faces → ZMod 2)
    (h : ∀ t : K.Simplex (q + 1), c' ⟨t.vertices, t.mem⟩ = c t) (s : K.Simplex q) :
    modTwoBoundary K.toPreAbstractSimplicialComplex c' ⟨s.vertices, s.mem⟩ =
      AbstractSimplicialComplex.simplicialBoundaryMap K (ZMod 2) q c s := by
  classical
  have h1 : ∀ (m : ℕ) (x : ZMod 2), ((-1) ^ m : ℤ) • x = x := by
    intro m x
    rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h]
    · exact one_smul _ _
    · rw [neg_smul, one_smul, CharTwo.neg_eq]
  have h2 : ∀ t : K.Simplex (q + 1), (∑ m : Fin (q + 2),
      ((-1) ^ (m : ℕ) : ℤ) • Finsupp.single (t.deleteVertex m) (1 : ZMod 2)) s =
        if s.vertices ⊆ t.vertices then 1 else 0 := by
    intro t
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, h1, Finsupp.single_apply]
    split_ifs with hst
    · obtain ⟨v, hv, hvt⟩ := Finset.exists_eq_insert_iff.2 ⟨hst, by rw [s.card_eq, t.card_eq]⟩
      obtain ⟨m, hm⟩ : ∃ m, t.vertex m = v := by
        have : v ∈ range t.vertex := by
          rw [AbstractSimplicialComplex.Simplex.vertex, Finset.range_orderEmbOfFin, ← hvt]
          exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
        exact this
      rw [Finset.sum_eq_single m, if_pos]
      · refine AbstractSimplicialComplex.Simplex.ext ?_
        change t.vertices.erase (t.vertex m) = s.vertices
        rw [hm, ← hvt, Finset.erase_insert hv]
      · intro m' _ hne
        refine if_neg fun h => hv ?_
        rw [← h, AbstractSimplicialComplex.Simplex.deleteVertex, Finset.mem_erase, ← hm]
        exact ⟨fun h' => hne (t.vertex.injective h').symm, t.vertex_mem m⟩
      · exact fun h => absurd (Finset.mem_univ m) h
    · refine Finset.sum_eq_zero fun m _ => if_neg fun h => hst ?_
      rw [← h]
      exact Finset.erase_subset _ _
  have h3 : AbstractSimplicialComplex.simplicialBoundaryMap K (ZMod 2) q c s =
      ∑ t ∈ c.support, c t * if s.vertices ⊆ t.vertices then 1 else 0 := by
    rw [AbstractSimplicialComplex.simplicialBoundaryMap, Finsupp.linearCombination_apply,
      Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finsupp.smul_apply, h2, smul_eq_mul]
  have hinj : Function.Injective fun t : K.Simplex (q + 1) => (⟨t.vertices, t.mem⟩ : K.faces) :=
    fun t t' h => AbstractSimplicialComplex.Simplex.ext (congrArg Subtype.val h)
  rw [h3, modTwoBoundary, finsum_mem_eq_sum_of_inter_support_eq
    (t := (c.support.filter fun t => s.vertices ⊆ t.vertices).map ⟨_, hinj⟩)]
  · rw [Finset.sum_map, Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ => by simp [h]
  · ext t
    simp only [mem_inter_iff, mem_ofPred_eq, Function.mem_support, Finset.coe_map,
      Function.Embedding.coeFn_mk, mem_image, Finset.mem_coe, Finset.mem_filter,
      Finsupp.mem_support_iff]
    constructor
    · rintro ⟨⟨h4, h5⟩, h6⟩
      refine ⟨⟨⟨t.1, t.2, by rw [h5, s.card_eq]⟩, ⟨?_, h4⟩, rfl⟩, h6⟩
      rwa [← h]
    · rintro ⟨⟨u, ⟨h4, h5⟩, rfl⟩, h6⟩
      exact ⟨⟨h5, by rw [u.card_eq, s.card_eq]⟩, h6⟩

/-- The sum of all edges `{n, n + 1}` of a half-line is an infinite chain, and its boundary is the
end point `0`. -/
theorem modTwoBoundary_halfLine (K : PreAbstractSimplicialComplex ℕ)
    (hK : K.faces = {s | s.Nonempty ∧ ∃ n, s ⊆ {n, n + 1}}) (s : K.faces) :
    modTwoBoundary K 1 s = 1 ↔ s.1 = {0} := by
  have hedge : ∀ t : K.faces, t.1.card = 2 → ∃ n, t.1 = {n, n + 1} := by
    intro t ht
    obtain ⟨-, n, hn⟩ := (Set.ext_iff.1 hK _).1 t.2
    exact ⟨n, Finset.eq_of_subset_of_card_le hn (by rw [ht]; exact Finset.card_le_two)⟩
  have hmem : ∀ n : ℕ, ({n, n + 1} : Finset ℕ) ∈ K.faces := fun n => by
    rw [hK]
    exact ⟨by simp, n, Finset.Subset.refl _⟩
  obtain ⟨h0, n, hn⟩ := (Set.ext_iff.1 hK _).1 s.2
  obtain h1 | h1 : s.1.card = 1 ∨ s.1.card = 2 := by
    have h2 := Finset.card_le_card hn
    have h3 := h0.card_pos
    rw [Finset.card_pair (by simp)] at h2
    omega
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h1
    rcases k with - | k
    · have hT : {t : K.faces | s.1 ⊆ t.1 ∧ t.1.card = s.1.card + 1} = {⟨_, hmem 0⟩} := by
        ext t
        rw [mem_singleton_iff, mem_ofPred_eq, h1, hk, Finset.singleton_subset_iff]
        constructor
        · rintro ⟨h2, h3⟩
          obtain ⟨m, hm⟩ := hedge t h3
          rw [hm] at h2
          obtain rfl : m = 0 := by
            simp at h2
            omega
          exact Subtype.ext hm
        · rintro rfl
          simp
      rw [modTwoBoundary, hT, finsum_mem_singleton, hk]
      simp
    · have hne : (⟨_, hmem k⟩ : K.faces) ≠ ⟨_, hmem (k + 1)⟩ := fun h => by
        have := congrArg (fun t : K.faces => k ∈ t.1) h
        simp at this
        omega
      have hT : {t : K.faces | s.1 ⊆ t.1 ∧ t.1.card = s.1.card + 1} =
          {⟨_, hmem k⟩, ⟨_, hmem (k + 1)⟩} := by
        ext t
        rw [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, h1, hk, Finset.singleton_subset_iff]
        constructor
        · rintro ⟨h2, h3⟩
          obtain ⟨m, hm⟩ := hedge t h3
          rw [hm] at h2
          obtain rfl | rfl : m = k ∨ m = k + 1 := by
            simp at h2
            omega
          · exact Or.inl (Subtype.ext hm)
          · exact Or.inr (Subtype.ext hm)
        · rintro (rfl | rfl) <;> simp
      rw [modTwoBoundary, hT, finsum_mem_pair hne, hk]
      simp [CharTwo.add_self_eq_zero]
  · have hT : {t : K.faces | s.1 ⊆ t.1 ∧ t.1.card = s.1.card + 1} = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      obtain ⟨-, m, hm⟩ := (Set.ext_iff.1 hK _).1 t.2
      have h2 := (Finset.card_le_card hm).trans Finset.card_le_two
      rw [ht.2, h1] at h2
      omega
    rw [modTwoBoundary, hT, finsum_mem_empty]
    refine ⟨fun h => absurd h zero_ne_one, fun h => ?_⟩
    rw [h, Finset.card_singleton] at h1
    omega

end Published3
