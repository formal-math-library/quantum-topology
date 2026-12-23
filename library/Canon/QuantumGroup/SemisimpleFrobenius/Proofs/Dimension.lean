/-
The dimension of Lusztig's small quantum group.
-/
import Canon.QuantumGroup.SemisimpleFrobenius.Statements
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.InvariantForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Roots
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SmallDimension
import Canon.Lemmas.QuantumGroup.SmallFrobenius.RootOrder
import Canon.Lemmas.QuantumGroup.SmallFrobenius.NormalSemisimple
import Canon.Lemmas.RootSystem.WordPositivity
import Mathlib.Algebra.DirectSum.Finsupp

/-!
# The dimension of the small quantum group

Serre's Lie algebra of finite type has one dimension for every index and one for every root and
its negative; the positive roots are as many as the letters of a longest word.

* `QuantumGroup.CartanDatum.finrank_toLieAlgebra`: `dim 𝔤 = |I| + 2 N`.
* `QuantumGroup.CartanDatum.finrank_reducedSmallQuantumGroup_proved`: the theorem.
-/

noncomputable section

open Canon.SerreAlgebra

namespace QuantumGroup.CartanDatum

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] [CharZero k]

section Other

variable {D : Canon.CartanDatum I}

omit [CharZero k] in
/-- The pieces of a degree and of its negative vanish together. -/
theorem piece_neg_ne_bot {γ : I →₀ ℤ} (h : piece D k γ ≠ ⊥) : piece D k (-γ) ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h
  exact (Submodule.ne_bot_iff _).2
    ⟨_, chevalley_mem hx, fun e => hx0 (by simpa [e] using (chevalley_chevalley x).symm)⟩

/-- The piece of the reflection of a degree with non-zero piece is non-zero. -/
theorem piece_simpleReflection_ne_bot (i : I) {γ : I →₀ ℤ} (h : piece D k γ ≠ ⊥) :
    piece D k (D.simpleReflection i γ) ≠ ⊥ := by
  have key : ∀ δ : I →₀ ℤ, 0 ≤ D.rootLattice.coroot i δ → piece D k δ ≠ ⊥ →
      piece D k (D.simpleReflection i δ) ≠ ⊥ := fun δ hδ hne => by
    obtain ⟨φ, hφ, hinj⟩ := exists_injective_reflection (k := k) i hδ
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
    exact (Submodule.ne_bot_iff _).2 ⟨φ x, hφ x hx, fun e => hx0 (hinj x hx e)⟩
  rcases le_total 0 (D.rootLattice.coroot i γ) with hγ | hγ
  · exact key γ hγ h
  · have h2 := piece_neg_ne_bot (key (-γ) (by rw [map_neg]; exact neg_nonneg.2 hγ)
      (piece_neg_ne_bot h))
    rwa [map_neg, neg_neg] at h2

/-- The piece of a positive root is non-zero. -/
theorem piece_ne_bot_of_mem_positiveRoots {γ : I →₀ ℤ} (h : γ ∈ D.positiveRoots) :
    piece D k γ ≠ ⊥ := by
  obtain ⟨⟨g, hg, i, rfl⟩, -⟩ := h
  have key : ∀ g ∈ D.weylGroup, ∀ γ : I →₀ ℤ, piece D k γ ≠ ⊥ → piece D k (g γ) ≠ ⊥ := by
    intro g hg
    induction hg using Subgroup.closure_induction_left with
    | one => exact fun γ h => h
    | mul_left x hx y _ ih =>
      obtain ⟨i, rfl⟩ := hx
      exact fun γ h => piece_simpleReflection_ne_bot i (ih γ h)
    | inv_mul_cancel x hx y _ ih =>
      obtain ⟨i, rfl⟩ := hx
      rw [inv_eq_of_mul_eq_one_right (D.simpleReflection_mul_self i)]
      exact fun γ h => piece_simpleReflection_ne_bot i (ih γ h)
  exact key g hg _ ((Submodule.ne_bot_iff _).2 ⟨_, genE_mem i, genE_ne_zero D k i⟩)

/-- Serre's Lie algebra of finite type has dimension `|I| + 2 |R⁺|`. -/
theorem finrank_lieAlgebra [Fintype I] (hD : D.IsFiniteType) :
    Module.finrank k (D.lieAlgebra k) = Fintype.card I + 2 * D.positiveRoots.ncard := by
  classical
  have := finiteDimensional (k := k) hD
  let P := hD.finite_positiveRoots.toFinset
  let S : Finset (I →₀ ℤ) := insert 0 (P ∪ P.image Neg.neg)
  have hpos : ∀ γ ∈ P, γ ≠ 0 ∧ 0 ≤ γ := fun γ hγ => by
    obtain ⟨⟨g, -, i, rfl⟩, h2⟩ := hD.finite_positiveRoots.mem_toFinset.1 hγ
    exact ⟨(LinearEquiv.map_ne_zero_iff _).2 (Finsupp.single_ne_zero.2 one_ne_zero), h2⟩
  have hout : ∀ γ, γ ∉ S → piece D k γ = ⊥ := fun γ hγ => by
    by_contra hne
    simp only [S, P, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Set.Finite.mem_toFinset, not_or, not_exists, not_and] at hγ
    rcases (root_of_piece_ne_bot hD hγ.1 hne).1 with h | h
    · exact hγ.2.1 h
    · exact hγ.2.2 (-γ) h (neg_neg γ)
  have htop : ⨆ γ : S, piece D k γ = ⊤ := by
    refine le_antisymm le_top (iSup_piece (D := D) (k := k) ▸ iSup_le fun γ => ?_)
    by_cases hγ : γ ∈ S
    · exact le_iSup (fun γ : S => piece D k γ) ⟨γ, hγ⟩
    · simp [hout γ hγ]
  have hint : DirectSum.IsInternal fun γ : S => piece D k γ :=
    DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _ |>.2
      ⟨(iSupIndep_piece (D := D) (k := k) hD).comp Subtype.val_injective, htop⟩
  have hone : ∀ γ ∈ P ∪ P.image Neg.neg, Module.finrank k (piece D k γ) = 1 := by
    intro γ hγ
    have hne : piece D k γ ≠ ⊥ ∧ γ ≠ 0 := by
      rcases Finset.mem_union.1 hγ with h | h
      · exact ⟨piece_ne_bot_of_mem_positiveRoots (hD.finite_positiveRoots.mem_toFinset.1 h),
          (hpos γ h).1⟩
      · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 h
        exact ⟨piece_neg_ne_bot (piece_ne_bot_of_mem_positiveRoots
          (hD.finite_positiveRoots.mem_toFinset.1 hδ)), neg_ne_zero.2 (hpos δ hδ).1⟩
    obtain ⟨x, hx⟩ := (root_of_piece_ne_bot hD hne.2 hne.1).2
    refine le_antisymm ?_ (Submodule.one_le_finrank_iff.2 hne.1)
    refine (Submodule.finrank_mono hx).trans ?_
    simpa using finrank_span_le_card (R := k) ({x} : Set (D.lieAlgebra k))
  have hzero : Module.finrank k (piece D k 0) = Fintype.card I := by
    rw [le_antisymm piece_zero_le (Submodule.span_le.2 (Set.range_subset_iff.2 genH_mem))]
    exact finrank_span_eq_card (linearIndependent_genH hD)
  have hnot : (0 : I →₀ ℤ) ∉ P ∪ P.image Neg.neg := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact (hpos 0 h).1 rfl
    · obtain ⟨δ, hδ, e⟩ := Finset.mem_image.1 h
      exact (hpos δ hδ).1 (neg_eq_zero.1 e)
  have hdisj : Disjoint P (P.image Neg.neg) := Finset.disjoint_left.2 fun γ h h' => by
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 h'
    exact (hpos δ hδ).1 (le_antisymm (neg_nonneg.1 (hpos _ h).2) (hpos δ hδ).2)
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hint).finrank_eq,
    Module.finrank_directSum,
    Finset.sum_coe_sort S fun γ => Module.finrank k (piece D k γ), Finset.sum_insert hnot, hzero,
    Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ neg_injective,
    Set.ncard_eq_toFinset_card _ hD.finite_positiveRoots, two_mul]

end Other

/-- Serre's Lie algebra of a Cartan datum of finite type has dimension `|I| + 2 N`, `N` the
length of a longest word. -/
theorem finrank_toLieAlgebra [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) :
    Module.finrank k (Matrix.ToLieAlgebra k C.cartan) = Fintype.card I + 2 * w.length := by
  rw [(C.isLongestWord_toOther hw).length_eq (C.isFiniteType_toOther hC)]
  have key : ∀ (A : Matrix I I ℤ) (n : ℕ), A = C.toOther.cartanMatrix →
      Module.finrank k (Matrix.ToLieAlgebra k C.toOther.cartanMatrix) = n →
      Module.finrank k (Matrix.ToLieAlgebra k A) = n := by
    rintro A n rfl h
    exact h
  exact key C.cartan _ (Matrix.ext fun i j => rfl) (finrank_lieAlgebra (C.isFiniteType_toOther hC))

omit [DecidableEq I] [CharZero k] in
/-- **The dimension of Lusztig's small quantum group.**

Route: the products in the PBW basis of Lusztig, whose Theorem 8.3 (iii) the source quotes, span by
`RestrictedUq.range_ofUq_eq_span` and are independent by `RestrictedUq.coordValue_monomial`. The
Lemma on the specialised PBW basis (a root vector generates its divided powers below `l`) is
`RestrictedUq.monomial_mem_range_ofUq`. The products are counted in
`finrank_reducedSmallQuantumGroup_eq_pow`, the root lines of `𝔤` in `finrank_toLieAlgebra`.
Departure: only the root lattice occurs, so the presentation of the integral form, which the source
needs for a larger lattice, is not used. -/
theorem finrank_reducedSmallQuantumGroup_proved {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSemisimple) (l : ℕ) (hl : Odd l) (hl1 : 1 < l)
    (hG2 : C.HasFactorG2 → ¬3 ∣ l) (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) l) :
    FiniteDimensional ℂ (C.reducedSmallQuantumGroup ℂ q l) ∧
      Module.finrank ℂ (C.reducedSmallQuantumGroup ℂ q l) =
        l ^ Module.finrank ℂ (Matrix.ToLieAlgebra ℂ C.cartan) := by
  obtain ⟨w, hw⟩ := C.exists_isLongestWord_iff.2 hC.1
  rw [finrank_toLieAlgebra hC.1 hw]
  exact finrank_reducedSmallQuantumGroup_eq_pow C q
    (fun i => hC.isPrimitiveRoot_units_pow_d hl hG2 hq i) hl hl1
    (fun i j hij => by have := hC.neg_cartan_lt hl hl1 hG2 hij; omega) hC.1 hw

end QuantumGroup.CartanDatum

end
