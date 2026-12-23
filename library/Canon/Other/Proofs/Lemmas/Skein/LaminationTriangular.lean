import Canon.Other.Proofs.Lemmas.LinearAlgebra.TriangularBasis
import Canon.Other.Proofs.Lemmas.Skein.MarkedDiagram
import Canon.Other.Proofs.Skein.Marked.Lamination

/-!
# Bands and bracelets are triangular in the bangles

The classical elements of an integer lamination depend on its isotopy class only. The band and the
bracelet of a lamination differ from its bangle by a combination of bangles of laminations of
smaller total weight, so if the bangles form a basis then so do the bands and the bracelets.
-/

noncomputable section

open Set Polynomial
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- Isotopic diagrams have the same class. -/
lemma ClassicalSkeinAlgebra.mk_eq_of_isIsotopic {D D' : CurveDiagram S} (h : D.IsIsotopic D') :
    mk D = mk D' :=
  Ideal.Quotient.eq.2 (Ideal.subset_span (.inl ⟨D, D', h, rfl⟩))

/-- Some of the curves of a transverse multicurve form a transverse multicurve. -/
lemma IsTransverseMulticurve.comp_injective {n m : ℕ} {isArc : Fin n → Bool}
    {c : Fin n → ℝ → S.carrier} (h : IsTransverseMulticurve S isArc c) {f : Fin m → Fin n}
    (hf : Function.Injective f) :
    IsTransverseMulticurve S (fun i => isArc (f i)) fun i => c (f i) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  refine ⟨fun i => h₁ _, fun i => h₂ _, fun i => h₃ _, fun i => h₄ _, fun i => h₅ _,
    fun i j s hs t ht he hne => h₆ _ _ s hs t ht he fun h => hne ⟨hf h.1, h.2⟩,
    fun i j k r hr s hs t ht hrs hst => ?_,
    fun i j hi hj a b hab hne => h₈ _ _ hi hj a b hab fun h => hne ⟨hf h.1, h.2⟩⟩
  simpa only [hf.eq_iff] using h₇ _ _ _ r hr s hs t ht hrs hst

namespace IntegerLamination

/-- The curves matched by an isotopy of laminations are both arcs or both loops. -/
lemma isArc_eq_of_image_eq {μ ν : IntegerLamination S}
    {Φ : Fin μ.numCurves → ℝ → ℝ → S.carrier} (hΦ : μ.IsFamilyFrom Φ)
    {i : Fin μ.numCurves} {j : Fin ν.numCurves}
    (h : Φ i 1 '' paramDomain (μ.isArc i) = ν.component j) : μ.isArc i = ν.isArc j := by
  refine Bool.eq_iff_iff.2 ⟨fun hi => ?_, fun hj => ?_⟩
  · obtain ⟨t, ht, hte⟩ : Φ i 1 (endParam false) ∈ ν.component j :=
      h ▸ mem_image_of_mem _ (by rw [hi]; exact endParam_mem_paramDomain false)
    exact ((ν.isTransverse.mem_marked_iff ht).1
      (hte ▸ (hΦ.2.1 1).end_mem_marked (i := i) hi false)).1
  · obtain ⟨t, ht, hte⟩ : ν.curve j (endParam false) ∈ Φ i 1 '' paramDomain (μ.isArc i) :=
      h ▸ mem_image_of_mem _ (by rw [hj]; exact endParam_mem_paramDomain false)
    exact (((hΦ.2.1 1).mem_marked_iff ht).1
      (hte ▸ ν.isTransverse.end_mem_marked (i := j) hj false)).1

/-- An isotopy of laminations carries each curve to an isotopic one. -/
lemma single_isIsotopic {μ ν : IntegerLamination S}
    {Φ : Fin μ.numCurves → ℝ → ℝ → S.carrier} (hΦ : μ.IsFamilyFrom Φ)
    {i : Fin μ.numCurves} {j : Fin ν.numCurves}
    (h : Φ i 1 '' paramDomain (μ.isArc i) = ν.component j) :
    CurveDiagram.IsIsotopic (μ.single i) (ν.single j) :=
  .rel _ _ ⟨fun _ => Φ i, ⟨fun _ => hΦ.1 i, fun s =>
      (hΦ.2.1 s).comp_injective (f := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _),
      fun _ => hΦ.2.2 i⟩,
    (iUnion_const (ι := Fin 1) _).trans (h.trans (iUnion_const (ι := Fin 1) _).symm)⟩

/-- The products over the curves depend on the isotopy class of a lamination only. -/
lemma classicalProduct_eq_of_isIsotopic (p : ℕ → ℤ[X]) {μ ν : IntegerLamination S}
    (h : μ.IsIsotopic ν) : classicalProduct p μ = classicalProduct p ν := by
  induction h with
  | rel μ ν hst =>
    obtain ⟨Φ, e, hΦ, he⟩ := hst
    refine Fintype.prod_equiv e _ _ fun i => ?_
    rw [ClassicalSkeinAlgebra.mk_eq_of_isIsotopic (single_isIsotopic hΦ (he i).1),
      isArc_eq_of_image_eq hΦ (he i).1, (he i).2]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The sum of the integers of a lamination. -/
def totalWeight (μ : IntegerLamination S) : ℕ := ∑ i, μ.weight i

/-- Isotopic laminations have the same total weight. -/
lemma totalWeight_eq_of_isIsotopic {μ ν : IntegerLamination S} (h : μ.IsIsotopic ν) :
    μ.totalWeight = ν.totalWeight := by
  induction h with
  | rel μ ν hst =>
    obtain ⟨Φ, e, -, he⟩ := hst
    exact Fintype.sum_equiv e _ _ fun i => (he i).2.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Giving the curves of a lamination new integers, possibly zero, gives a lamination, whose
bangle is the product of the new powers. -/
lemma exists_reweight (μ : IntegerLamination S) (w : Fin μ.numCurves → ℕ) :
    ∃ ν : IntegerLamination S, ν.totalWeight = ∑ i, w i ∧
      ν.bangle = ∏ i, ClassicalSkeinAlgebra.mk (μ.single i) ^ w i := by
  classical
  let e : Fin _ ≃ {i : Fin μ.numCurves // 0 < w i} := (Fintype.equivFin _).symm
  have hinj : Function.Injective fun k => (e k).1 := Subtype.val_injective.comp e.injective
  let ν : IntegerLamination S :=
    { numCurves := _
      isArc := fun k => μ.isArc (e k).1
      curve := fun k => μ.curve (e k).1
      isTransverse := μ.isTransverse.comp_injective hinj
      isIrreducible := ⟨fun k l s hs t ht h =>
          ⟨hinj (μ.isIrreducible.1 _ _ s hs t ht h).1, (μ.isIrreducible.1 _ _ s hs t ht h).2⟩,
        fun k => μ.isIrreducible.2 (e k).1⟩
      weight := fun k => w (e k).1
      weight_pos := fun k => (e k).2
      not_isotopic := fun k l hkl => μ.not_isotopic _ _ fun h => hkl (hinj h) }
  refine ⟨ν, ?_, ?_⟩
  · rw [← Finset.sum_filter_of_ne (p := fun i => 0 < w i) fun i _ h => Nat.pos_of_ne_zero h,
      Finset.sum_subtype _ (p := fun i => 0 < w i) (fun i => by simp)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · have hfac : ∀ k, aeval (ClassicalSkeinAlgebra.mk (ν.single k))
        (bif ν.isArc k then X ^ ν.weight k else X ^ ν.weight k : ℤ[X]) =
          ClassicalSkeinAlgebra.mk (μ.single (e k).1) ^ w (e k).1 := fun k => by
      rw [Bool.cond_self, aeval_X_pow]; rfl
    rw [← Finset.prod_filter_of_ne (p := fun i => 0 < w i) fun i _ h =>
        Nat.pos_of_ne_zero fun h0 => h (by rw [h0, pow_zero]),
      Finset.prod_subtype _ (p := fun i => 0 < w i) (fun i => by simp)]
    exact (Finset.prod_congr rfl fun k _ => hfac k).trans
      (Fintype.prod_equiv e _ _ fun _ => rfl)

/-- A product in which the polynomial of weight `a` is monic of degree `a` differs from the bangle
by a combination of bangles of smaller total weight. -/
lemma classicalProduct_sub_bangle_mem (p : ℕ → ℤ[X]) (hdeg : ∀ a, 0 < a → (p a).natDegree ≤ a)
    (hlead : ∀ a, 0 < a → (p a).coeff a = 1) (μ : IntegerLamination S) :
    classicalProduct p μ - μ.bangle ∈ Submodule.span ℤ
      (bangle '' {ν : IntegerLamination S | ν.totalWeight < μ.totalWeight}) := by
  classical
  set q : Fin μ.numCurves → ℤ[X] :=
    fun i => bif μ.isArc i then X ^ μ.weight i else p (μ.weight i) with hq
  have hqd : ∀ i, (q i).natDegree ≤ μ.weight i ∧ (q i).coeff (μ.weight i) = 1 := fun i => by
    cases h : μ.isArc i
    · simpa [hq, h] using And.intro (hdeg _ (μ.weight_pos i)) (hlead _ (μ.weight_pos i))
    · simp [hq, h]
  set z := fun i => ClassicalSkeinAlgebra.mk (μ.single i) with hz
  have hexp : classicalProduct p μ =
      ∑ w ∈ Fintype.piFinset fun i => Finset.range (μ.weight i + 1),
        (∏ i, (q i).coeff (w i)) • ∏ i, z i ^ w i := by
    refine (Finset.prod_congr rfl fun i _ =>
      aeval_eq_sum_range' (Nat.lt_succ_of_le (hqd i).1) (z i)).trans ?_
    rw [Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun w _ => by
      simp only [zsmul_eq_mul, Finset.prod_mul_distrib, Int.cast_prod]
  have htop : μ.bangle = ∏ i, z i ^ μ.weight i := by
    unfold bangle classicalProduct
    exact Finset.prod_congr rfl fun i _ => by rw [Bool.cond_self, aeval_X_pow]
  have hmem : μ.weight ∈ Fintype.piFinset fun i => Finset.range (μ.weight i + 1) := by simp
  rw [hexp, ← Finset.sum_erase_add _ _ hmem, Finset.prod_eq_one fun i _ => (hqd i).2, one_smul,
    htop, add_sub_cancel_right]
  refine sum_mem fun w hw => ?_
  obtain ⟨hne, hw⟩ := Finset.mem_erase.1 hw
  obtain ⟨ν, hν, hνb⟩ := μ.exists_reweight w
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, ?_, hνb⟩)
  have hle : ∀ i, w i ≤ μ.weight i := fun i =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hw i))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  rw [mem_ofPred_eq, hν]
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ i, (hle i).lt_of_ne hi⟩

/-- If the bangles form a basis, then so does every family given by monic polynomials whose
degree is the weight. -/
lemma exists_basis_classicalProduct
    (b : Module.Basis (Quot (IsIsotopic (S := S))) ℤ (ClassicalSkeinAlgebra S))
    (hb : ∀ μ, b (Quot.mk _ μ) = μ.bangle) (p : ℕ → ℤ[X])
    (hdeg : ∀ a, 0 < a → (p a).natDegree ≤ a) (hlead : ∀ a, 0 < a → (p a).coeff a = 1) :
    ∃ c : Module.Basis (Quot (IsIsotopic (S := S))) ℤ (ClassicalSkeinAlgebra S),
      ∀ μ, c (Quot.mk _ μ) = classicalProduct p μ := by
  let w : Quot (IsIsotopic (S := S)) → ClassicalSkeinAlgebra S :=
    Quot.lift (classicalProduct p) fun _ _ h => classicalProduct_eq_of_isIsotopic p h
  let deg : Quot (IsIsotopic (S := S)) → ℕ :=
    Quot.lift totalWeight fun _ _ h => totalWeight_eq_of_isIsotopic h
  obtain ⟨c, hc⟩ := b.exists_eq_of_sub_mem_span deg (w := w) fun x => by
    induction x using Quot.ind with
    | mk μ =>
      refine Submodule.span_mono ?_ (hb μ ▸ classicalProduct_sub_bangle_mem p hdeg hlead μ)
      rintro - ⟨ν, hν, rfl⟩
      exact ⟨Quot.mk _ ν, hν, hb ν⟩
  exact ⟨c, fun μ => hc (Quot.mk _ μ)⟩

end IntegerLamination

/-- The rescaled Chebyshev polynomial of the first kind of positive degree is monic. -/
lemma chebyshevC_monic_natDegree : ∀ {a : ℕ}, 0 < a →
    (Chebyshev.C ℤ a).natDegree ≤ a ∧ (Chebyshev.C ℤ a).coeff a = 1
  | 1, _ => by simp
  | 2, _ => by
    rw [Nat.cast_ofNat, Chebyshev.C_two]
    exact ⟨by compute_degree, by simp⟩
  | a + 3, _ => by
    obtain ⟨hd, hc⟩ := chebyshevC_monic_natDegree (a := a + 2) (by omega)
    obtain ⟨hd', -⟩ := chebyshevC_monic_natDegree (a := a + 1) (by omega)
    have h : Chebyshev.C ℤ ((a + 3 : ℕ) : ℤ) =
        X * Chebyshev.C ℤ ((a + 2 : ℕ) : ℤ) - Chebyshev.C ℤ ((a + 1 : ℕ) : ℤ) := by
      have := Chebyshev.C_add_two ℤ ((a + 1 : ℕ) : ℤ)
      push_cast at this ⊢
      rw [show (a : ℤ) + 3 = a + 1 + 2 by ring, this, show (a : ℤ) + 1 + 1 = a + 2 by ring]
    rw [h]
    constructor
    · refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (by omega))
      rw [natDegree_X]; omega
    · rw [coeff_sub, coeff_X_mul, hc, coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]

/-- The rescaled Chebyshev polynomial of the second kind is monic. -/
lemma chebyshevS_monic_natDegree : ∀ a : ℕ,
    (Chebyshev.S ℤ a).natDegree ≤ a ∧ (Chebyshev.S ℤ a).coeff a = 1
  | 0 => by simp
  | 1 => by simp
  | a + 2 => by
    obtain ⟨hd, hc⟩ := chebyshevS_monic_natDegree (a + 1)
    obtain ⟨hd', -⟩ := chebyshevS_monic_natDegree a
    have h : Chebyshev.S ℤ ((a + 2 : ℕ) : ℤ) =
        X * Chebyshev.S ℤ ((a + 1 : ℕ) : ℤ) - Chebyshev.S ℤ (a : ℤ) := by
      have := Chebyshev.S_add_two ℤ (a : ℤ)
      push_cast at this ⊢
      exact this
    rw [h]
    constructor
    · refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (by omega))
      rw [natDegree_X]; omega
    · rw [coeff_sub, coeff_X_mul, hc, coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]

namespace IntegerLamination

/-- If the bangles form a basis of the classical skein algebra, then so do the bands and so do the
bracelets. -/
lemma exists_basis_band_bracelet
    (b : Module.Basis (Quot (IsIsotopic (S := S))) ℤ (ClassicalSkeinAlgebra S))
    (hb : ∀ μ, b (Quot.mk _ μ) = μ.bangle) :
    (∃ c : Module.Basis (Quot (IsIsotopic (S := S))) ℤ (ClassicalSkeinAlgebra S),
      ∀ μ, c (Quot.mk _ μ) = μ.band) ∧
    ∃ c : Module.Basis (Quot (IsIsotopic (S := S))) ℤ (ClassicalSkeinAlgebra S),
      ∀ μ, c (Quot.mk _ μ) = μ.bracelet :=
  ⟨exists_basis_classicalProduct b hb _ (fun a _ => (chebyshevS_monic_natDegree a).1)
      fun a _ => (chebyshevS_monic_natDegree a).2,
    exists_basis_classicalProduct b hb _ (fun _ ha => (chebyshevC_monic_natDegree ha).1)
      fun _ ha => (chebyshevC_monic_natDegree ha).2⟩

end IntegerLamination

end Canon.MarkedSurface

end
