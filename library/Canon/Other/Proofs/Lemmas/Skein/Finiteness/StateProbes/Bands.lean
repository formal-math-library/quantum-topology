import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily

/-!
# Reducing the loops of many bands

When rows of straight strands in disjoint boxes each carry a polynomial in loops, the reductions of
the boxes apply one after another: the product of the polynomials becomes the product of the
combinations of split tangles.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M} {R : Type*} [CommRing R]
  {A : Rˣ}

/-- Outside the boxes the link consists of the framed points `C`; in each box it consists of those
of its set of framed points of space. -/
def HoldsInBoxes {ι : Type*} (φ : ι → Space → M) (C : Set (TangentBundle I M))
    (Q : ι → Set (Space × Space)) (L : FramedLink I M) : Prop :=
  (∀ e, Disjoint (TotalSpace.proj '' C) (φ e '' modelBox)) ∧
    L.support = C ∪ ⋃ e, framed I (φ e) '' inBox (Q e)

omit [FiniteDimensional ℝ E] in
lemma HoldsInBoxes.comp_equiv {ι ι' : Type*} (f : ι' ≃ ι) {φ : ι → Space → M}
    {C : Set (TangentBundle I M)} {Q : ι → Set (Space × Space)} {L : FramedLink I M} :
    HoldsInBoxes (φ ∘ f) C (Q ∘ f) L ↔ HoldsInBoxes φ C Q L := by
  simp only [HoldsInBoxes, comp_apply, f.surjective.iUnion_comp
    (fun e => framed I (φ e) '' inBox (Q e)),
    f.forall_congr_right (q := fun e => Disjoint (TotalSpace.proj '' C) (φ e '' modelBox))]

/-- Reductions in disjoint boxes, numbered, apply one after another. -/
private theorem exists_sum_reduce_fin (q : Polynomial R) {k : ℕ} {φ : Fin k → Space → M}
    (hφ : ∀ e, IsPositiveEmbedding o (φ e))
    (hd : Pairwise fun e e' => Disjoint (φ e '' modelBox) (φ e' '' modelBox))
    {n : Fin k → ℕ} {x : ∀ e, Fin (n e) → ℝ} {κ : Fin k → Type} [∀ e, Fintype (κ e)]
    {coef : ∀ e, κ e → R} {T : ∀ e, κ e → SplitTangle (x e)}
    (hT : ∀ e, Reduces o A (x e) q (coef e) (T e)) {τ : Fin k → ℕ → Finset ℝ}
    (hτ : ∀ e, ∀ j ≤ q.natDegree, (τ e j).card = j ∧ ∀ t ∈ τ e j, |t| < 3 / 4)
    {C : Set (TangentBundle I M)} {L : (Fin k → Fin (q.natDegree + 1)) → FramedLink I M}
    (hL : ∀ j, HoldsInBoxes φ C (fun e => loopedRow (x e) (τ e (j e))) (L j)) :
    ∃ L' : (∀ e, κ e) → FramedLink I M,
      (∀ i, HoldsInBoxes φ C (fun e => (T e (i e)).framedPoints) (L' i)) ∧
      ∑ j, (∏ e, q.coeff (j e)) • SkeinModule.mk o R A (L j) =
        ∑ i, (∏ e, coef e (i e)) • SkeinModule.mk o R A (L' i) := by
  induction k generalizing C with
  | zero =>
    refine ⟨fun _ => L default, fun i => ⟨(hL default).1, ?_⟩, ?_⟩
    · rw [(hL default).2]
      congr 1
      exact iUnion_congr fun e => e.elim0
    · simp
      congr 2
      exact Subsingleton.elim _ _
  | succ k ih =>
    have hbox : ∀ (e : Fin (k + 1)) (Q : Set (Space × Space)),
        TotalSpace.proj '' (framed I (φ e) '' inBox Q) ⊆ φ e '' modelBox := by
      rintro e Q _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact mem_image_of_mem _ hr.2
    have hU : ∀ f : Fin (k + 1) → Set (TangentBundle I M),
        ⋃ e, f e = f 0 ∪ ⋃ e : Fin k, f e.succ := fun f => by
      ext z
      simp [Fin.exists_fin_succ]
    -- the first box, for each choice in the others
    have hfirst : ∀ j : Fin k → Fin (q.natDegree + 1), ∃ L₁ : κ 0 → FramedLink I M,
        (∀ a, HoldsInBoxes (fun e : Fin k => φ e.succ)
          (C ∪ framed I (φ 0) '' inBox (T 0 a).framedPoints)
          (fun e => loopedRow (x e.succ) (τ e.succ (j e))) (L₁ a)) ∧
        ∑ j₀ : Fin (q.natDegree + 1), q.coeff j₀ • SkeinModule.mk o R A (L (Fin.cons j₀ j)) =
          ∑ a, coef 0 a • SkeinModule.mk o R A (L₁ a) := fun j => by
      set D := C ∪ ⋃ e : Fin k, framed I (φ e.succ) '' inBox (loopedRow (x e.succ) (τ e.succ (j e)))
        with hD
      have hdD : Disjoint (TotalSpace.proj '' D) (φ 0 '' modelBox) := by
        rw [hD, image_union, image_iUnion, disjoint_union_left, disjoint_iUnion_left]
        exact ⟨(hL default).1 0, fun e => (hd e.succ_ne_zero).mono_left (hbox _ _)⟩
      obtain ⟨L₁, hL₁, hsum⟩ := hT 0 (φ 0) (hφ 0) D
        (fun i => L (Fin.cons ⟨min i q.natDegree, by omega⟩ j)) (τ 0) fun i hi =>
          ⟨(hτ 0 i hi).1, (hτ 0 i hi).2, hdD, by
            rw [(hL _).2, hU]
            simp only [Fin.cons_zero, Fin.cons_succ, min_eq_left hi, hD]
            ac_rfl⟩
      refine ⟨L₁, fun a => ⟨fun e => ?_, ?_⟩, ?_⟩
      · rw [image_union, disjoint_union_left]
        exact ⟨(hL default).1 _, (hd e.succ_ne_zero.symm).mono_left (hbox _ _)⟩
      · rw [(hL₁ a).2, hD]
        ac_rfl
      · rw [← hsum, Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 4
        exact Fin.ext (min_eq_left (Nat.lt_succ_iff.1 i.2)).symm
    choose L₁ hL₁ hsum₁ using hfirst
    -- the other boxes, for each tangle in the first
    have hrest : ∀ a : κ 0, ∃ L₂ : (∀ e : Fin k, κ e.succ) → FramedLink I M,
        (∀ i, HoldsInBoxes (fun e : Fin k => φ e.succ)
          (C ∪ framed I (φ 0) '' inBox (T 0 a).framedPoints)
          (fun e => (T e.succ (i e)).framedPoints) (L₂ i)) ∧
        ∑ j : Fin k → Fin (q.natDegree + 1), (∏ e, q.coeff (j e)) •
            SkeinModule.mk o R A (L₁ j a) =
          ∑ i, (∏ e, coef e.succ (i e)) • SkeinModule.mk o R A (L₂ i) := fun a =>
      ih (fun e => hφ e.succ) (fun e e' h => hd fun he => h (Fin.succ_injective _ he))
        (fun e => hT e.succ) (fun e => hτ e.succ) fun j => hL₁ j a
    choose L₂ hL₂ hsum₂ using hrest
    refine ⟨fun i => L₂ (i 0) fun e => i e.succ, fun i => ⟨(hL default).1, ?_⟩, ?_⟩
    · rw [(hL₂ _ _).2, hU fun e => framed I (φ e) '' inBox (T e (i e)).framedPoints, union_assoc]
    · rw [← (Fin.consEquiv fun _ => Fin (q.natDegree + 1)).sum_comp,
        ← (Fin.consEquiv κ).sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_smul,
        ← Finset.smul_sum]
      calc _ = ∑ j : Fin k → Fin (q.natDegree + 1), (∏ e, q.coeff (j e)) •
            ∑ j₀ : Fin (q.natDegree + 1), q.coeff j₀ • SkeinModule.mk o R A (L (Fin.cons j₀ j)) :=
          Finset.sum_congr rfl fun j _ => by
            simp only [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j₀ _ => smul_comm _ _ _
        _ = _ := by
          simp only [hsum₁, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.smul_sum, ← hsum₂, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- Reductions in disjoint boxes apply one after another: the product of the polynomials in the
loops of the boxes becomes the product of the combinations of their tangles. -/
theorem exists_sum_reduce {ι : Type} [Fintype ι] [DecidableEq ι] (q : Polynomial R)
    {φ : ι → Space → M} (hφ : ∀ e, IsPositiveEmbedding o (φ e))
    (hd : Pairwise fun e e' => Disjoint (φ e '' modelBox) (φ e' '' modelBox))
    {n : ι → ℕ} {x : ∀ e, Fin (n e) → ℝ} {κ : ι → Type} [∀ e, Fintype (κ e)]
    {coef : ∀ e, κ e → R} {T : ∀ e, κ e → SplitTangle (x e)}
    (hT : ∀ e, Reduces o A (x e) q (coef e) (T e)) {τ : ι → ℕ → Finset ℝ}
    (hτ : ∀ e, ∀ j ≤ q.natDegree, (τ e j).card = j ∧ ∀ t ∈ τ e j, |t| < 3 / 4)
    {C : Set (TangentBundle I M)} {L : (ι → Fin (q.natDegree + 1)) → FramedLink I M}
    (hL : ∀ j, HoldsInBoxes φ C (fun e => loopedRow (x e) (τ e (j e))) (L j)) :
    ∃ L' : (∀ e, κ e) → FramedLink I M,
      (∀ i, HoldsInBoxes φ C (fun e => (T e (i e)).framedPoints) (L' i)) ∧
      ∑ j, (∏ e, q.coeff (j e)) • SkeinModule.mk o R A (L j) =
        ∑ i, (∏ e, coef e (i e)) • SkeinModule.mk o R A (L' i) := by
  set f := (Fintype.equivFin ι).symm
  set g := (f.piCongrLeft κ)
  obtain ⟨L', hL', hsum⟩ := exists_sum_reduce_fin q (φ := φ ∘ f) (fun e => hφ (f e))
    (fun e e' h => hd (f.injective.ne h)) (fun e => hT (f e)) (fun e => hτ (f e))
    (L := fun j => L (j ∘ f.symm)) (C := C) fun j => by
      have := HoldsInBoxes.comp_equiv f (φ := φ) (C := C) (L := L (j ∘ f.symm))
        (Q := fun e => loopedRow (x e) (τ e (j (f.symm e))))
      simpa [comp_def] using this.2 (hL _)
  refine ⟨fun i => L' fun e => i (f e), fun i => ?_, ?_⟩
  · have := HoldsInBoxes.comp_equiv f (φ := φ) (C := C) (L := L' fun e => i (f e))
      (Q := fun e => (T e (i e)).framedPoints)
    exact this.1 (hL' _)
  · calc _ = ∑ j : Fin (Fintype.card ι) → Fin (q.natDegree + 1),
          (∏ e, q.coeff (j e)) • SkeinModule.mk o R A (L (j ∘ f.symm)) := by
          rw [← (f.arrowCongr (Equiv.refl _)).sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← f.prod_comp]
          simp [Equiv.arrowCongr, comp_def]
      _ = _ := hsum
      _ = _ := by
          rw [← g.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← f.prod_comp]
          simp [g, Equiv.piCongrLeft_apply_apply]

end Canon.Skein.Encircling

end
