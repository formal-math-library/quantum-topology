import Canon.Published2.SpaceDouble
import Canon.TopManifold.Double

/-!
# Tests for doubles

The two copies are embedded, meet exactly in the subspace and are folded onto the space. For the
boundary of a manifold one gets the double of the manifold. The two copies of a simplicial complex
are subcomplexes of its double that meet exactly in the full subcomplex.
-/

namespace Published2.SpaceDoubleTests

open SpaceDouble Set Topology

section Space

variable {X : Type*} {A : Set X}

/-- The two copies of a point of the subspace are equal, and no other points. -/
theorem inl_eq_inr_iff {x y : X} : inl A x = inr A y ↔ x = y ∧ x ∈ A := by
  constructor
  · intro h
    let φ : SpaceDouble A → X × Prop :=
      Quot.lift (Sum.elim (fun x => (x, x ∈ A)) fun x => (x, True)) fun _ _ ⟨x, hx, hp, hq⟩ => by
        rw [hp, hq]
        exact Prod.ext rfl (eq_true hx)
    have := Prod.ext_iff.1 (congrArg φ h)
    exact ⟨this.1, of_eq_true this.2⟩
  · rintro ⟨rfl, hx⟩
    exact Quot.sound ⟨x, hx, rfl, rfl⟩

/-- The fold map is the identity on each copy, and the two copies fill the double. -/
theorem fold_copies : (∀ x, fold A (inl A x) = x ∧ fold A (inr A x) = x) ∧
    range (inl A) ∪ range (inr A) = univ := by
  refine ⟨fun x => ⟨rfl, rfl⟩, eq_univ_of_forall fun p => ?_⟩
  obtain ⟨x | x, rfl⟩ := Quot.exists_rep p
  exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]

variable [TopologicalSpace X]

/-- The fold map is continuous, and each copy of the space is embedded. -/
theorem continuous_fold : Continuous (fold A) ∧ IsEmbedding (inl A) ∧ IsEmbedding (inr A) := by
  have hf : Continuous (fold A) := continuous_quot_lift _ (continuous_id.sumElim continuous_id)
  exact ⟨hf, Function.LeftInverse.isEmbedding (fun x => rfl) hf
    (continuous_quot_mk.comp continuous_inl),
    Function.LeftInverse.isEmbedding (fun x => rfl) hf (continuous_quot_mk.comp continuous_inr)⟩

/-- Maps out of the double are pairs of maps of the space that agree on the subspace. -/
theorem existsUnique_desc {Y : Type*} [TopologicalSpace Y] {f g : X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : EqOn f g A) :
    ∃! k : SpaceDouble A → Y, Continuous k ∧ k ∘ inl A = f ∧ k ∘ inr A = g := by
  refine ⟨Quot.lift (Sum.elim f g) fun _ _ ⟨x, hx, hp, hq⟩ => by rw [hp, hq]; exact h hx,
    ⟨continuous_quot_lift _ (hf.sumElim hg), rfl, rfl⟩, fun k ⟨_, h₁, h₂⟩ => funext fun p => ?_⟩
  obtain ⟨x | x, rfl⟩ := Quot.exists_rep p
  exacts [congrFun h₁ x, congrFun h₂ x]

/-- For a closed subspace the two copies are closed. -/
theorem isClosedEmbedding_copies (hA : IsClosed A) :
    IsClosedEmbedding (inl A) ∧ IsClosedEmbedding (inr A) := by
  have hq : IsQuotientMap (Quot.mk _ : X ⊕ X → SpaceDouble A) := isQuotientMap_quot_mk
  refine ⟨.of_isEmbedding_isClosedMap continuous_fold.2.1 fun C hC => ?_,
    .of_isEmbedding_isClosedMap continuous_fold.2.2 fun C hC => ?_⟩ <;>
    refine hq.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, ?_⟩)
  · convert hC using 1
    exact preimage_image_eq _ continuous_fold.2.1.injective
  · convert hC.inter hA using 1
    ext y
    exact ⟨fun ⟨x, hx, h⟩ => (inl_eq_inr_iff.1 h).1 ▸ ⟨hx, (inl_eq_inr_iff.1 h).2⟩,
      fun h => ⟨y, h.1, inl_eq_inr_iff.2 ⟨rfl, h.2⟩⟩⟩
  · convert hC.inter hA using 1
    ext y
    exact ⟨fun ⟨x, hx, h⟩ => ⟨(inl_eq_inr_iff.1 h.symm).1 ▸ hx, (inl_eq_inr_iff.1 h.symm).2⟩,
      fun h => ⟨y, h.1, (inl_eq_inr_iff.2 ⟨rfl, h.2⟩).symm⟩⟩
  · convert hC using 1
    exact preimage_image_eq _ continuous_fold.2.2.injective

/-- A space which is the union of two closed copies that meet in the subspace is the double. -/
theorem exists_homeomorph_iff {N : Type*} [TopologicalSpace N] (hA : IsClosed A) {j₁ j₂ : X → N} :
    (∃ e : SpaceDouble A ≃ₜ N, e ∘ inl A = j₁ ∧ e ∘ inr A = j₂) ↔
      IsClosedEmbedding j₁ ∧ IsClosedEmbedding j₂ ∧ range j₁ ∪ range j₂ = univ ∧
        ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ A := by
  constructor
  · rintro ⟨e, rfl, rfl⟩
    refine ⟨e.isClosedEmbedding.comp (isClosedEmbedding_copies hA).1,
      e.isClosedEmbedding.comp (isClosedEmbedding_copies hA).2, ?_,
      fun x y => e.injective.eq_iff.trans inl_eq_inr_iff⟩
    rw [range_comp, range_comp, ← image_union, fold_copies.2, image_univ, e.range_coe]
  · rintro ⟨h₁, h₂, hN, h⟩
    obtain ⟨k, ⟨hk, hk₁, hk₂⟩, -⟩ := existsUnique_desc h₁.continuous h₂.continuous
      fun x hx => (h x x).2 ⟨rfl, hx⟩
    have hk₁' : ∀ x, k (inl A x) = j₁ x := congrFun hk₁
    have hk₂' : ∀ x, k (inr A x) = j₂ x := congrFun hk₂
    have hki : Function.Bijective k := by
      refine ⟨fun p q hpq => ?_, fun y => ?_⟩
      · obtain ⟨x | x, rfl⟩ := Quot.exists_rep p <;> obtain ⟨y | y, rfl⟩ := Quot.exists_rep q
        · exact congrArg (inl A) (h₁.injective ((hk₁' x).symm.trans (hpq.trans (hk₁' y))))
        · exact inl_eq_inr_iff.2 ((h x y).1 ((hk₁' x).symm.trans (hpq.trans (hk₂' y))))
        · exact (inl_eq_inr_iff.2 ((h y x).1 ((hk₁' y).symm.trans (hpq.symm.trans (hk₂' x))))).symm
        · exact congrArg (inr A) (h₂.injective ((hk₂' x).symm.trans (hpq.trans (hk₂' y))))
      · rcases hN.superset (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
        exacts [⟨inl A x, hk₁' x⟩, ⟨inr A x, hk₂' x⟩]
    refine ⟨(Equiv.ofBijective k hki).toHomeomorphOfContinuousClosed hk fun C hC => ?_, hk₁, hk₂⟩
    have : k '' C = j₁ '' (inl A ⁻¹' C) ∪ j₂ '' (inr A ⁻¹' C) := by
      rw [← hk₁, ← hk₂, image_comp, image_comp, ← image_union, image_preimage_eq_inter_range,
        image_preimage_eq_inter_range, ← inter_union_distrib_left, fold_copies.2, inter_univ]
    exact this ▸ (h₁.isClosedMap _ (hC.preimage continuous_fold.2.1.continuous)).union
      (h₂.isClosedMap _ (hC.preimage continuous_fold.2.2.continuous))

/-- The double of a manifold along its boundary is the double of the manifold. -/
theorem isGluedDouble_iff {n : ℕ} [NeZero n] (hX : IsClosed (TopManifold.boundary n X))
    {N : Type*} [TopologicalSpace N] {j₁ j₂ : X → N} : TopManifold.IsGluedDouble n j₁ j₂ ↔
      ∃ e : SpaceDouble (TopManifold.boundary n X) ≃ₜ N, e ∘ inl _ = j₁ ∧ e ∘ inr _ = j₂ :=
  (exists_homeomorph_iff hX).symm

end Space

section Complex

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {W : Set V}

open Classical in
/-- The simplices of the double are the sets of vertices of one copy that are folded onto a simplex
of the complex. -/
theorem mem_complex_iff {s : Finset (SpaceDouble W)} : s ∈ complex K W ↔
    s.image (fold W) ∈ K ∧ ((s : Set _) ⊆ range (inl W) ∨ (s : Set _) ⊆ range (inr W)) := by
  have h : ∀ i : V → SpaceDouble W, (∀ v, fold W (i v) = v) →
      (s ∈ (K.map i).faces ↔ s.image (fold W) ∈ K ∧ (s : Set _) ⊆ range i) := fun i hi => by
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, fun p hp => ?_⟩
      · rwa [Finset.image_image, show fold W ∘ i = id from funext hi, Finset.image_id]
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hp
        exact ⟨v, rfl⟩
    · rintro ⟨ht, hs⟩
      refine ⟨_, ht, ?_⟩
      show (s.image (fold W)).image i = s
      rw [Finset.image_image]
      refine (Finset.image_congr fun p hp => ?_).trans Finset.image_id
      obtain ⟨v, rfl⟩ := hs hp
      exact congrArg i (hi v)
  exact (or_congr (h (inl W) fun v => rfl) (h (inr W) fun v => rfl)).trans and_or_left.symm

open Classical in
/-- A simplex lies in both copies exactly when it belongs to the full subcomplex. -/
theorem image_inl_eq_image_inr_iff {s t : Finset V} :
    s.image (inl W) = t.image (inr W) ↔ s = t ∧ ∀ v ∈ s, v ∈ W := by
  constructor
  · intro h
    have h' := congrArg (Finset.image (fold W)) h
    rw [Finset.image_image, Finset.image_image] at h'
    refine ⟨Finset.image_id.symm.trans (h'.trans Finset.image_id), fun v hv => ?_⟩
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem (inl W) hv)
    exact (inl_eq_inr_iff.1 hw.symm).2
  · rintro ⟨rfl, h⟩
    exact Finset.image_congr fun v hv => inl_eq_inr_iff.2 ⟨rfl, h v hv⟩

open Classical in
/-- The double of a simplex along one of its vertices `b`: each of the two copies of another vertex
`a` is joined to `b` by an edge, but not to the other copy. -/
theorem complex_simplex {a b : V} (hab : a ≠ b) :
    ({inl {b} a, inl {b} b} : Finset (SpaceDouble {b})) ∈ complex ⊤ {b} ∧
      ({inr {b} a, inl {b} b} : Finset (SpaceDouble {b})) ∈ complex ⊤ {b} ∧
      ({inl {b} a, inr {b} a} : Finset (SpaceDouble {b})) ∉ complex ⊤ {b} := by
  have h : inl {b} b = inr {b} b := inl_eq_inr_iff.2 ⟨rfl, rfl⟩
  have hn : ∀ p q : SpaceDouble ({b} : Set V),
      Finset.image (fold {b}) {p, q} ∈ (⊤ : PreAbstractSimplicialComplex V) := fun p q =>
    (Finset.insert_nonempty p {q}).image _
  refine ⟨mem_complex_iff.2 ⟨hn _ _, Or.inl ?_⟩, mem_complex_iff.2 ⟨hn _ _, Or.inr ?_⟩,
    fun hs => ?_⟩
  · simp [insert_subset_iff]
  · simp [insert_subset_iff, h]
  · rcases (mem_complex_iff.1 hs).2 with h' | h'
    · obtain ⟨x, hx⟩ := h' (Finset.mem_coe.2
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have := inl_eq_inr_iff.1 hx
      exact hab (this.1 ▸ this.2)
    · obtain ⟨x, hx⟩ := h' (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
      exact hab (inl_eq_inr_iff.1 hx.symm).2

end Complex

end Published2.SpaceDoubleTests
