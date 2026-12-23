import Canon.Topology.SequentialColimit


open Function

namespace Topology

namespace IsSeqUnion

open Set

variable {X : Type*} [TopologicalSpace X] {Xs : ℕ → Type*} [∀ n, TopologicalSpace (Xs n)]
  {ι : ∀ n, Xs n → X}

theorem continuous (h : IsSeqUnion Xs ι) (n : ℕ) : Continuous (ι n) :=
  ⟨fun U hU ↦ (h.isOpen_iff U).1 hU n⟩

theorem continuous_iff {Y : Type*} [TopologicalSpace Y] (h : IsSeqUnion Xs ι) {f : X → Y} :
    Continuous f ↔ ∀ n, Continuous (f ∘ ι n) :=
  ⟨fun hf n ↦ hf.comp (h.continuous n), fun hf ↦
    ⟨fun U hU ↦ (h.isOpen_iff _).2 fun n ↦ (hf n).isOpen_preimage U hU⟩⟩

theorem range_mono (h : IsSeqUnion Xs ι) {m n : ℕ} (hmn : m ≤ n) :
    range (ι m) ⊆ range (ι n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    obtain ⟨u, -, hu⟩ := h.exists_comp n
    exact ih.trans fun _ ⟨y, hy⟩ ↦ ⟨u y, by rw [← hy, ← hu]; rfl⟩

theorem isOpen_preimage_image (h : IsSeqUnion Xs ι) {m n : ℕ} (hmn : m ≤ n) {S : Set (Xs n)}
    (hS : IsOpen S) : IsOpen (ι m ⁻¹' (ι n '' S)) := by
  induction n, hmn using Nat.le_induction with
  | base => rwa [(h.injective m).preimage_image]
  | succ n hmn ih =>
    obtain ⟨u, hu, hcomp⟩ := h.exists_comp n
    convert ih (hS.preimage hu) using 1
    ext z; constructor
    · rintro ⟨s, hs, hz⟩
      obtain ⟨w, hw⟩ := h.range_mono hmn ⟨z, rfl⟩
      refine ⟨w, ?_, hw⟩
      have : ι (n + 1) (u w) = ι (n + 1) s := by rw [hz, ← hw, ← hcomp]; rfl
      rw [mem_preimage, h.injective _ this]; exact hs
    · rintro ⟨w, hw, hz⟩
      exact ⟨u w, hw, by rw [← hz, ← hcomp]; rfl⟩

theorem shift (h : IsSeqUnion Xs ι) (k : ℕ) :
    IsSeqUnion (fun n ↦ Xs (k + n)) fun n ↦ ι (k + n) where
  injective n := h.injective _
  exists_comp n := h.exists_comp (k + n)
  exists_eq x := by
    obtain ⟨n, y, rfl⟩ := h.exists_eq x
    obtain ⟨z, hz⟩ := h.range_mono (Nat.le_add_left n k) ⟨y, rfl⟩
    exact ⟨n, z, hz⟩
  isOpen_iff U := by
    refine ⟨fun hU n ↦ (h.isOpen_iff U).1 hU _, fun hU ↦ (h.isOpen_iff U).2 fun n ↦ ?_⟩
    have key : ∀ d m, IsOpen (ι (m + d) ⁻¹' U) → IsOpen (ι m ⁻¹' U) := by
      intro d
      induction d with
      | zero => exact fun _ h ↦ h
      | succ d ih =>
        intro m hm
        refine ih m ?_
        obtain ⟨u, hu, hcomp⟩ := h.exists_comp (m + d)
        rw [← hcomp, preimage_comp]; exact hm.preimage hu
    exact key k n (by rw [Nat.add_comm]; exact hU n)

theorem homeomorph (h : IsSeqUnion Xs ι) {X' : Type*} [TopologicalSpace X']
    {Xs' : ℕ → Type*} [∀ n, TopologicalSpace (Xs' n)] {ι' : ∀ n, Xs' n → X'} (e : X ≃ₜ X')
    (es : ∀ n, Xs n ≃ₜ Xs' n) (he : ∀ n y, ι' n (es n y) = e (ι n y)) :
    IsSeqUnion Xs' ι' := by
  have hι : ∀ n, ι' n = e ∘ ι n ∘ (es n).symm := fun n ↦ funext fun y ↦ by
    simp only [comp_apply, ← he, Homeomorph.apply_symm_apply]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun x ↦ ?_, fun U ↦ ?_⟩
  · rw [hι]; exact e.injective.comp ((h.injective n).comp (es n).symm.injective)
  · obtain ⟨u, hu, hcomp⟩ := h.exists_comp n
    refine ⟨es (n + 1) ∘ u ∘ (es n).symm, by fun_prop, funext fun y ↦ ?_⟩
    simp only [hι, comp_apply, Homeomorph.symm_apply_apply]
    rw [← comp_apply (f := ι (n + 1)), hcomp]
  · obtain ⟨n, y, hy⟩ := h.exists_eq (e.symm x)
    exact ⟨n, es n y, by rw [he, hy, Homeomorph.apply_symm_apply]⟩
  · rw [← e.isOpen_preimage, h.isOpen_iff]
    refine forall_congr' fun n ↦ ?_
    rw [← (es n).symm.isOpen_preimage, hι]; rfl

omit [TopologicalSpace X] in
theorem image_subset_image_interior {K : ∀ n, Set (Xs n)}
    (hK : ∀ n, ι n '' K n ⊆ ι (n + 1) '' interior (K (n + 1))) {m n : ℕ} (hmn : m < n) :
    ι m '' K m ⊆ ι n '' interior (K n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact hK m
  | succ n _ ih => exact ih.trans ((image_mono interior_subset).trans (hK n))

theorem isOpen_iUnion_image_interior (h : IsSeqUnion Xs ι) {K : ∀ n, Set (Xs n)}
    (hK : ∀ n, ι n '' K n ⊆ ι (n + 1) '' interior (K (n + 1))) :
    IsOpen (⋃ n, ι n '' interior (K n)) := by
  refine (h.isOpen_iff _).2 fun m ↦ isOpen_iff_forall_mem_open.2 fun z hz ↦ ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 hz
  have hN : ι m z ∈ ι (max m n + 1) '' interior (K (max m n + 1)) :=
    image_subset_image_interior hK (Nat.lt_succ_of_le (le_max_right m n))
      ((image_mono interior_subset) hn)
  exact ⟨_, fun w hw ↦ mem_iUnion.2 ⟨_, hw⟩,
    h.isOpen_preimage_image ((le_max_left m n).trans (Nat.le_succ _)) isOpen_interior, hN⟩

variable {Y : Type*} [TopologicalSpace Y] {Ys : ℕ → Type*} [∀ n, TopologicalSpace (Ys n)]
  {κ : ∀ n, Ys n → Y}

theorem exists_open_prod_subset [∀ n, LocallyCompactSpace (Xs n)]
    [∀ n, LocallyCompactSpace (Ys n)] (h : IsSeqUnion Xs ι) (h' : IsSeqUnion Ys κ)
    {U : Set (X × Y)} (hU : ∀ n, IsOpen (Prod.map (ι n) (κ n) ⁻¹' U)) (x₀ : Xs 0) (y₀ : Ys 0)
    (hp : (ι 0 x₀, κ 0 y₀) ∈ U) :
    ∃ V W, IsOpen V ∧ IsOpen W ∧ ι 0 x₀ ∈ V ∧ κ 0 y₀ ∈ W ∧ V ×ˢ W ⊆ U := by
  choose u hu hcomp using h.exists_comp
  choose v hv hcomp' using h'.exists_comp
  have step : ∀ n (K : Set (Xs n)) (L : Set (Ys n)), IsCompact K → IsCompact L →
      K ×ˢ L ⊆ Prod.map (ι n) (κ n) ⁻¹' U → ∃ K' L', IsCompact K' ∧ IsCompact L' ∧
        K' ×ˢ L' ⊆ Prod.map (ι (n + 1)) (κ (n + 1)) ⁻¹' U ∧
        u n '' K ⊆ interior K' ∧ v n '' L ⊆ interior L' := by
    intro n K L hK hL hKL
    obtain ⟨V, W, hV, hW, hKV, hLW, hVW⟩ := generalized_tube_lemma (hK.image (hu n))
      (hL.image (hv n)) (hU (n + 1)) (by
        rintro ⟨_, _⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
        have := hKL (mk_mem_prod ha hb)
        simp only [mem_preimage, Prod.map_apply] at this ⊢
        rwa [← comp_apply (f := ι (n + 1)), hcomp, ← comp_apply (f := κ (n + 1)), hcomp'])
    obtain ⟨K', hK', hKK', hK'V⟩ := exists_compact_between (hK.image (hu n)) hV hKV
    obtain ⟨L', hL', hLL', hL'W⟩ := exists_compact_between (hL.image (hv n)) hW hLW
    exact ⟨K', L', hK', hL', (prod_mono hK'V hL'W).trans hVW, hKK', hLL'⟩
  choose K' L' hK' hL' hsub hKK' hLL' using step
  let S : ∀ n, {p : Set (Xs n) × Set (Ys n) // IsCompact p.1 ∧ IsCompact p.2 ∧
      p.1 ×ˢ p.2 ⊆ Prod.map (ι n) (κ n) ⁻¹' U} := fun n ↦
    Nat.rec ⟨({x₀}, {y₀}), isCompact_singleton, isCompact_singleton, by
      rintro ⟨_, _⟩ ⟨rfl, rfl⟩; exact hp⟩
      (fun n q ↦ ⟨(K' n _ _ q.2.1 q.2.2.1 q.2.2.2, L' n _ _ q.2.1 q.2.2.1 q.2.2.2),
        hK' .., hL' .., hsub ..⟩) n
  have hSK : ∀ n, ι n '' (S n).1.1 ⊆ ι (n + 1) '' interior (S (n + 1)).1.1 := by
    rintro n _ ⟨a, ha, rfl⟩
    exact ⟨u n a, hKK' n _ _ _ _ _ (mem_image_of_mem _ ha), congrFun (hcomp n) a⟩
  have hSL : ∀ n, κ n '' (S n).1.2 ⊆ κ (n + 1) '' interior (S (n + 1)).1.2 := by
    rintro n _ ⟨a, ha, rfl⟩
    exact ⟨v n a, hLL' n _ _ _ _ _ (mem_image_of_mem _ ha), congrFun (hcomp' n) a⟩
  refine ⟨_, _, h.isOpen_iUnion_image_interior hSK, h'.isOpen_iUnion_image_interior hSL,
    mem_iUnion.2 ⟨0 + 1, hSK 0 (mem_image_of_mem _ (mem_singleton x₀))⟩,
    mem_iUnion.2 ⟨0 + 1, hSL 0 (mem_image_of_mem _ (mem_singleton y₀))⟩, ?_⟩
  rintro ⟨_, _⟩ ⟨ha, hb⟩
  obtain ⟨m, a, ha1, rfl⟩ := mem_iUnion.1 ha
  obtain ⟨m', b, hb1, rfl⟩ := mem_iUnion.1 hb
  obtain ⟨a', ha', ha2⟩ := image_subset_image_interior hSK
    (Nat.lt_succ_of_le (le_max_left m m')) (mem_image_of_mem _ (interior_subset ha1))
  obtain ⟨b', hb', hb2⟩ := image_subset_image_interior hSL
    (Nat.lt_succ_of_le (le_max_right m m')) (mem_image_of_mem _ (interior_subset hb1))
  have := (S _).2.2.2 (mk_mem_prod (interior_subset ha') (interior_subset hb'))
  simp only [mem_preimage, Prod.map_apply] at this
  rwa [ha2, hb2] at this

theorem prod [∀ n, LocallyCompactSpace (Xs n)] [∀ n, LocallyCompactSpace (Ys n)]
    (h : IsSeqUnion Xs ι) (h' : IsSeqUnion Ys κ) :
    IsSeqUnion (fun n ↦ Xs n × Ys n) fun n ↦ Prod.map (ι n) (κ n) := by
  have hex : ∀ p : X × Y, ∃ n x y, ι n x = p.1 ∧ κ n y = p.2 := fun p ↦ by
    obtain ⟨a, x, hx⟩ := h.exists_eq p.1
    obtain ⟨b, y, hy⟩ := h'.exists_eq p.2
    obtain ⟨x', hx'⟩ := h.range_mono (le_max_left a b) ⟨x, rfl⟩
    obtain ⟨y', hy'⟩ := h'.range_mono (le_max_right a b) ⟨y, rfl⟩
    exact ⟨max a b, x', y', hx'.trans hx, hy'.trans hy⟩
  refine ⟨fun n ↦ (h.injective n).prodMap (h'.injective n), fun n ↦ ?_, fun p ↦ ?_,
    fun U ↦ ⟨fun hU n ↦ hU.preimage ((h.continuous n).prodMap (h'.continuous n)), fun hU ↦ ?_⟩⟩
  · obtain ⟨u, hu, hcomp⟩ := h.exists_comp n
    obtain ⟨v, hv, hcomp'⟩ := h'.exists_comp n
    exact ⟨Prod.map u v, hu.prodMap hv, by rw [Prod.map_comp_map, hcomp, hcomp']⟩
  · obtain ⟨n, x, y, hx, hy⟩ := hex p
    exact ⟨n, (x, y), Prod.ext hx hy⟩
  refine isOpen_iff_forall_mem_open.2 fun p hp ↦ ?_
  obtain ⟨k, x, y, hx, hy⟩ := hex p
  have hp' : (ι (k + 0) x, κ (k + 0) y) ∈ U := by
    rw [← Prod.mk.eta (p := p), ← hx, ← hy] at hp; exact hp
  obtain ⟨V, W, hV, hW, hxV, hyW, hVW⟩ := exists_open_prod_subset (h.shift k) (h'.shift k)
    (fun n ↦ hU (k + n)) x y hp'
  refine ⟨V ×ˢ W, hVW, hV.prod hW, ?_⟩
  rw [← Prod.mk.eta (p := p), ← hx, ← hy]; exact ⟨hxV, hyW⟩


theorem pi : ∀ {k : ℕ} {X : Fin k → Type*} [∀ i, TopologicalSpace (X i)]
    {Xs : Fin k → ℕ → Type*} [∀ i n, TopologicalSpace (Xs i n)]
    [∀ i n, LocallyCompactSpace (Xs i n)] {ι : ∀ i n, Xs i n → X i},
    (∀ i, IsSeqUnion (Xs i) (ι i)) → IsSeqUnion (fun n ↦ ∀ i, Xs i n) fun n f i ↦ ι i n (f i)
  | 0, X, _, Xs, _, _, ι, _ => by
    refine ⟨fun n _ _ _ ↦ funext fun i ↦ i.elim0, fun n ↦ ⟨fun _ i ↦ i.elim0,
      continuous_pi fun i ↦ i.elim0, funext fun _ ↦ funext fun i ↦ i.elim0⟩,
      fun x ↦ ⟨0, fun i ↦ i.elim0, funext fun i ↦ i.elim0⟩, fun U ↦ ?_⟩
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [isOpen_empty, preimage_empty, implies_true]
    · obtain rfl : U = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
      simp only [isOpen_univ, preimage_univ, implies_true]
  | k + 1, X, _, Xs, _, _, ι, h => by
    refine ((h 0).prod (pi fun i ↦ h i.succ)).homeomorph (consHomeomorph X)
      (fun n ↦ consHomeomorph fun i ↦ Xs i n) fun n y ↦ funext fun i ↦ ?_
    cases i using Fin.cases <;> rfl


end IsSeqUnion

end Topology
