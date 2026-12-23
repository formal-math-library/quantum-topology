import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Mutation

/-!
# Reordering the indices of a quantum seed

A permutation preserving the mutable indices reorders a seed in exactly one way, and this commutes
with mutation. So mutation equivalence is reachability by a sequence of mutations and reorderings.
-/

namespace Canon.QuantumSeed

open Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {S T U : QuantumSeed v F ex} {σ τ : Equiv.Perm ι}

omit [DecidableEq ι] [Fintype ι] in
lemma mem_symm_iff (hσ : ∀ j, σ j ∈ ex ↔ j ∈ ex) (j : ι) : σ.symm j ∈ ex ↔ j ∈ ex := by
  conv_rhs => rw [← σ.apply_symm_apply j, hσ]

/-- The seed with indices reordered by a permutation preserving the mutable ones. -/
def reindex (S : QuantumSeed v F ex) (σ : Equiv.Perm ι) (hσ : ∀ j, σ j ∈ ex ↔ j ∈ ex) :
    QuantumSeed v F ex where
  B := Matrix.of fun j l => S.B (σ.symm j) ⟨σ.symm l, (mem_symm_iff hσ l).2 l.2⟩
  Λ := S.Λ.submatrix σ.symm σ.symm
  M α := S.M (α ∘ σ)
  B_skew j l := S.B_skew ⟨σ.symm j, _⟩ ⟨σ.symm l, _⟩
  Λ_skew _ _ := S.Λ_skew _ _
  compatible := by
    obtain ⟨d, hd, h⟩ := S.compatible
    refine ⟨d ∘ σ.symm, fun j => hd _, fun j l => ?_⟩
    rw [mul_apply, ← Equiv.sum_comp σ]
    simp only [submatrix_apply, of_apply, Equiv.symm_apply_apply, Function.comp_apply]
    rw [← mul_apply, h]
    simp only [σ.symm.injective.eq_iff]
  M_mul α β := by
    rw [S.M_mul, submatrix_mulVec_equiv, Equiv.symm_symm, dotProduct_comp_equiv_symm]
    rfl
  linearIndependent_M :=
    LinearIndependent.comp S.linearIndependent_M _ σ.surjective.injective_comp_right
  exists_fraction x := by
    have h : Set.range (fun α : ι → ℤ => S.M (α ∘ σ)) = Set.range S.M :=
      Function.Surjective.range_comp (fun β => ⟨β ∘ σ.symm, by ext; simp⟩) S.M
    rw [h]
    exact S.exists_fraction x

lemma isReindexing_reindex (S : QuantumSeed v F ex) (σ : Equiv.Perm ι)
    (hσ : ∀ j, σ j ∈ ex ↔ j ∈ ex) : IsReindexing σ S (S.reindex σ hσ) where
  mem_iff := hσ
  exchangeMatrix_eq j l h := by
    simp only [reindex, of_apply, Equiv.symm_apply_apply, Subtype.coe_eta]
  compatibilityMatrix_eq j l := by simp [reindex]
  frame_eq α := by simp [reindex, Function.comp_assoc]

lemma IsReindexing.eq_reindex (h : IsReindexing σ S T) : T = S.reindex σ h.mem_iff := by
  refine QuantumSeed.ext (Matrix.ext fun j l => ?_) (Matrix.ext fun j l => ?_) (funext fun α => ?_)
  · have := h.exchangeMatrix_eq (σ.symm j) ⟨σ.symm l, (mem_symm_iff h.mem_iff l).2 l.2⟩
      (by simp)
    simpa [reindex] using this
  · have := h.compatibilityMatrix_eq (σ.symm j) (σ.symm l)
    simpa [reindex] using this
  · have := h.frame_eq (α ∘ σ)
    simpa [reindex, Function.comp_assoc] using this

theorem IsReindexing.refl (S : QuantumSeed v F ex) : IsReindexing (Equiv.refl ι) S S where
  mem_iff _ := Iff.rfl
  exchangeMatrix_eq _ _ _ := rfl
  compatibilityMatrix_eq _ _ := rfl
  frame_eq _ := rfl

theorem IsReindexing.symm (h : IsReindexing σ S T) : IsReindexing σ.symm T S where
  mem_iff := mem_symm_iff h.mem_iff
  exchangeMatrix_eq j l hl := by
    have := h.exchangeMatrix_eq (σ.symm j) ⟨σ.symm l, hl⟩ (by simp)
    simpa using this.symm
  compatibilityMatrix_eq j l := by
    have := h.compatibilityMatrix_eq (σ.symm j) (σ.symm l)
    simpa using this.symm
  frame_eq α := by
    have := h.frame_eq (α ∘ σ)
    simpa [Function.comp_assoc] using this.symm

theorem IsReindexing.trans (h : IsReindexing σ S T) (h' : IsReindexing τ T U) :
    IsReindexing (σ.trans τ) S U where
  mem_iff j := (h'.mem_iff _).trans (h.mem_iff j)
  exchangeMatrix_eq j l hl := by
    have hl' : σ l ∈ ex := (h.mem_iff _).2 l.2
    exact (h'.exchangeMatrix_eq (σ j) ⟨σ l, hl'⟩ hl).trans (h.exchangeMatrix_eq j l hl')
  compatibilityMatrix_eq j l :=
    (h'.compatibilityMatrix_eq _ _).trans (h.compatibilityMatrix_eq j l)
  frame_eq α := by
    have := h'.frame_eq (α ∘ σ.symm)
    rw [h.frame_eq] at this
    simpa [Function.comp_assoc] using this

lemma reindex_apply_frame (h : IsReindexing σ S T) (α : ι → ℤ) : T.M α = S.M (α ∘ σ) := by
  rw [h.eq_reindex]
  rfl

theorem IsMutationAt.reindex {S' : QuantumSeed v F ex} {i : ex} (hm : IsMutationAt i S S')
    (h : IsReindexing σ S T) :
    IsMutationAt ⟨σ i, (h.mem_iff i).2 i.2⟩ T (S'.reindex σ h.mem_iff) := by
  have hB : ∀ (j : ι) (l : ex), T.B (σ j) ⟨σ l, (h.mem_iff l).2 l.2⟩ = S.B j l := fun j l =>
    h.exchangeMatrix_eq j l _
  have hs : (Pi.single (σ i) 1 : ι → ℤ) ∘ σ = Pi.single (i : ι) 1 := by
    ext j; simp [Pi.single_apply]
  have hpos : T.exchangePos ⟨σ i, (h.mem_iff i).2 i.2⟩ ∘ σ = S.exchangePos i := by
    ext j; simp [exchangePos, hB, Pi.single_apply]
  have hneg : T.exchangeNeg ⟨σ i, (h.mem_iff i).2 i.2⟩ ∘ σ = S.exchangeNeg i := by
    ext j; simp [exchangeNeg, hB, Pi.single_apply]
  refine ⟨Matrix.ext fun j l => ?_, fun α hα => ?_, ?_, fun j l hj hl => ?_, fun j hj => ?_⟩
  · obtain ⟨j, rfl⟩ := σ.surjective j
    obtain ⟨l, hl, rfl⟩ : ∃ m, ∃ hm : m ∈ ex, (⟨σ m, (h.mem_iff m).2 hm⟩ : ex) = l :=
      ⟨σ.symm l, (mem_symm_iff h.mem_iff l).2 l.2, Subtype.ext (by simp)⟩
    change S'.B _ _ = _
    have hB' := hB j ⟨l, hl⟩
    have hB₁ := hB j i
    have hB₂ := hB i ⟨l, hl⟩
    simp only at hB' hB₁ hB₂
    simp [hm.exchangeMatrix_eq, mutateExchangeMatrix, hB', hB₁, hB₂, Subtype.ext_iff]
  · change S'.M (α ∘ σ) = _
    rw [hm.eq_of_apply_eq_zero _ hα, reindex_apply_frame h]
  · change S'.M (_ ∘ σ) = _
    rw [hs, hm.clusterRelation, reindex_apply_frame h, reindex_apply_frame h, hpos, hneg]
  · obtain ⟨j, rfl⟩ := σ.surjective j
    obtain ⟨l, rfl⟩ := σ.surjective l
    change S'.Λ (σ.symm _) (σ.symm _) = _
    rw [h.compatibilityMatrix_eq, σ.symm_apply_apply, σ.symm_apply_apply]
    exact hm.compatibilityMatrix_eq_of_ne j l (fun e => hj (by rw [e])) fun e => hl (by rw [e])
  · obtain ⟨j, rfl⟩ := σ.surjective j
    change S'.Λ (σ.symm _) (σ.symm _) = _
    rw [σ.symm_apply_apply, σ.symm_apply_apply,
      hm.compatibilityMatrix_eq j fun e => hj (by rw [e]), mulVec, mulVec, dotProduct, dotProduct,
      ← Equiv.sum_comp σ (fun x => T.Λ (σ j) x * _)]
    exact Finset.sum_congr rfl fun x _ => by rw [h.compatibilityMatrix_eq, ← hneg]; rfl

theorem mutationEquivalent_iff_reflTransGen :
    MutationEquivalent S T ↔ Relation.ReflTransGen
      (fun P Q : QuantumSeed v F ex => (∃ i, IsMutationAt i P Q) ∨ ∃ π, IsReindexing π P Q)
      S T := by
  constructor
  · intro h
    induction h with
    | rel P Q h => exact .single h
    | refl P => exact .refl
    | symm P Q _ ih =>
      have : Std.Symm fun A B : QuantumSeed v F ex =>
          (∃ i, IsMutationAt i A B) ∨ ∃ π, IsReindexing π A B :=
        ⟨fun _ _ hAB => hAB.imp (fun ⟨i, hi⟩ => ⟨i, hi.symm⟩) fun ⟨π, hπ⟩ => ⟨π.symm, hπ.symm⟩⟩
      exact Relation.ReflTransGen.stdSymm.symm _ _ ih
    | trans P Q R _ _ h₁ h₂ => exact h₁.trans h₂
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ hbc ih => exact ih.trans _ _ _ (.rel _ _ hbc)

end Canon.QuantumSeed
