import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Homogeneous
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Reindex
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination

/-!
# The quantum Laurent phenomenon

The intersection of the torus of a seed with the tori of its mutations is the same for mutation
equivalent seeds. Hence the quantum cluster algebra lies in the quantum upper cluster algebra, which
is this intersection.

## See more

* [A. Berenstein, A. Zelevinsky, *Quantum cluster algebras*][berenstein-zelevinsky-quantum-cluster]
-/

namespace Canon.QuantumSeed

open Matrix Submodule

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {S T : QuantumSeed v F ex} {i j l : ex}

/-- The pairing with a fixed vector, as an additive map. -/
def pairingHom (S : QuantumSeed v F ex) (α : ι → ℤ) : (ι → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (S.pairing α) (S.pairing_add_right α)

/-- Of the two exponents of the exchange relation at `l`, one has vanishing `j`-th component. -/
lemma exists_exchange_apply_eq_zero (hjl : j ≠ l) :
    ∃ e e' : ι → ℤ, S.exchangeSum l = S.M e + S.M e' ∧ e j = 0 ∧ e' j = |S.B j l| ∧
      e l = -1 ∧ (∀ α : ι → ℤ, α l = 0 → S.pairing α e = S.pairing α (S.exchangeNeg l)) ∧
      (∀ m : ι, m ≠ l → e m = max (if 0 ≤ S.B j l then -S.B m l else S.B m l) 0) ∧
      ∃ f : (ι → ℤ) →+ ℤ, f (fun m => S.B m j) = 0 ∧ f e < f e' := by
  have h : (j : ι) ≠ l := fun h => hjl (Subtype.ext h)
  have hP : S.pairingHom (Pi.single (l : ι) 1) (S.exchangePos l) =
      S.pairingHom (Pi.single (l : ι) 1) (S.exchangeNeg l) + S.compatDiag l := by
    simp [pairingHom, pairing_exchangePos]
  have hc : S.pairingHom (Pi.single (l : ι) 1) (fun m => S.B m j) = 0 := by
    simp [pairingHom, pairing_col, h]
  have hd := S.compatDiag_pos l
  by_cases hs : 0 ≤ S.B j l
  · refine ⟨S.exchangeNeg l, S.exchangePos l, by rw [exchangeSum_eq, add_comm], ?_, ?_,
      exchangeNeg_apply_self .., fun α _ => rfl, fun m hm => ?_, S.pairingHom (Pi.single (l : ι) 1),
      hc, by omega⟩
    · simp [exchangeNeg, h, hs]
    · simp [exchangePos, h, hs, abs_of_nonneg]
    · simp [exchangeNeg, hm, hs]
  · refine ⟨S.exchangePos l, S.exchangeNeg l, exchangeSum_eq .., ?_, ?_,
      exchangePos_apply_self .., fun α hα => by simp [pairing_exchangePos, hα], fun m hm => ?_,
      -S.pairingHom (Pi.single (l : ι) 1), by simp [hc], by simp; omega⟩
    · simp [exchangePos, h, (not_le.1 hs).le]
    · simp [exchangeNeg, h, abs_of_neg (not_le.1 hs), (not_le.1 hs).le]
    · simp [exchangePos, hm, hs]

/-- The new variable of the mutation at `l` lies in the torus of the mutation at another index. -/
lemma exchangeSum_mem_laurentTorus_mutate (hjl : j ≠ l) :
    S.exchangeSum l ∈ (S.mutate j).laurentTorus := by
  obtain ⟨e, e', he, hej, he'j, -⟩ := exists_exchange_apply_eq_zero (S := S) hjl
  rw [he]
  exact add_mem (S.M_mem_laurentTorus_mutate hej.ge)
    (S.M_mem_laurentTorus_mutate (he'j ▸ abs_nonneg _))

/-- An exchange sum lies in the torus of its seed. -/
lemma exchangeSum_mem_laurentTorus (l : ex) : S.exchangeSum l ∈ S.laurentTorus := by
  rw [exchangeSum_eq]
  exact add_mem (S.M_mem_laurentTorus _) (S.M_mem_laurentTorus _)

/-- Coprimality of two exchange sums: if the product of the one at `l` with an element `x` of the
torus lies in the torus of the mutation at `j ≠ l`, so does `x`. -/
lemma mem_laurentTorus_mutate_of_exchangeSum_mul_mem (hjl : j ≠ l) {x : F}
    (hx : x ∈ S.laurentTorus) (h : S.exchangeSum l * x ∈ (S.mutate j).laurentTorus) :
    x ∈ (S.mutate j).laurentTorus := by
  classical
  obtain ⟨e, e', he, hej, -, -, -, -, f, hf, hlt⟩ :=
    exists_exchange_apply_eq_zero (S := S) hjl
  obtain ⟨u, hu⟩ := S.exists_finset_mem_span f hx
  clear hx
  induction u using Finset.induction_on_min generalizing x with
  | empty =>
    have : x = 0 := S.eq_zero_of_mem_span_of_mem_span (B := ∅)
      (Set.disjoint_empty _) hu (span_image_mono (by simp) hu)
    simp [this]
  | insert d u hd ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_span {α : ι → ℤ | f α = d} hu
    have hM : S.M e * a ∈ span k (S.M '' {α : ι → ℤ | f α = f e + d}) := by
      refine mul_mem_span_image (fun α hα β hβ => ?_) (M_mem_span_image (s := {e}) rfl) ha
      rw [Set.mem_singleton_iff.1 hα]
      simpa using hβ.2
    have hrest : S.M e * b + S.M e' * (a + b) ∈
        span k (S.M '' {α : ι → ℤ | f α ≠ f e + d}) := by
      refine add_mem (mul_mem_span_image (fun α hα β hβ => ?_)
          (M_mem_span_image (s := {e}) rfl) hb)
        (mul_mem_span_image (fun α hα β hβ => ?_) (M_mem_span_image (s := {e'}) rfl) hu)
      · rw [Set.mem_singleton_iff.1 hα]
        simpa using hβ.2
      · rw [Set.mem_singleton_iff.1 hα]
        simp only [Set.mem_ofPred_eq, Finset.mem_insert, map_add] at hβ ⊢
        rcases hβ with hβ | hβ
        · omega
        · have := hd _ hβ; omega
    have e₁ : S.exchangeSum l * (a + b) = S.M e * a + (S.M e * b + S.M e' * (a + b)) := by
      rw [he, add_mul, mul_add, add_assoc]
    have hMa := S.mem_laurentTorus_mutate_of_homogeneous j hf hM hrest (e₁ ▸ h)
    have haT : a ∈ (S.mutate j).laurentTorus := by
      have hinv : S.M (-e) * (S.M e * a) = a := by
        rw [← mul_assoc, M_mul_M, neg_add_cancel, M_zero, smul_mul_assoc, one_mul,
          pairing_comm, pairing_neg_right, pairing_self, neg_zero, neg_zero,
          units_zpow_zero_smul]
      rw [← hinv]
      exact mul_mem (S.M_mem_laurentTorus_mutate (by simp [hej])) hMa
    refine add_mem haT (ih ?_ (span_image_mono (fun α hα => ?_) hb))
    · have : S.exchangeSum l * b = S.exchangeSum l * (a + b) - S.exchangeSum l * a := by
        rw [mul_add, add_sub_cancel_left]
      rw [this]
      exact sub_mem h (mul_mem (exchangeSum_mem_laurentTorus_mutate hjl) haT)
    · rcases Finset.mem_insert.1 hα.1 with h' | h'
      · exact absurd h' hα.2
      · exact h'

/-- A monomial of the mutation at `l` with exponent `-1` at `j` agrees with one monomial of the
seed up to monomials with non-negative exponent at `j`. -/
lemma mutate_M_sub_M_mem (hjl : j ≠ l) {e e' : ι → ℤ} (he : S.exchangeSum l = S.M e + S.M e')
    (hej : e j = 0)
    (hpair : ∀ α : ι → ℤ, α l = 0 → S.pairing α e = S.pairing α (S.exchangeNeg l))
    (n : ℕ) (γ : ι → ℤ) (hl : γ l = n) (hj : γ j = -1) (hn : n = 0 ∨ 1 ≤ e' j) :
    (S.mutate l).M γ - S.M (γ + (n : ℤ) • (e - Pi.single (l : ι) 1)) ∈
      span k (S.M '' {β : ι → ℤ | 0 ≤ β j}) := by
  have h : (j : ι) ≠ l := fun h => hjl (Subtype.ext h)
  induction n generalizing γ with
  | zero => simp [S.mutate_M_of_eq_zero l (by simpa using hl)]
  | succ n ih =>
    have he'j : 1 ≤ e' j := hn.resolve_left (by omega)
    obtain ⟨δ, rfl⟩ : ∃ δ, γ = δ + Pi.single (l : ι) 1 := ⟨γ - Pi.single (l : ι) 1, by simp⟩
    have hδl : δ l = n := by simp only [Pi.add_apply, Pi.single_eq_same] at hl; omega
    have hδj : δ j = -1 := by simpa [h] using hj
    set L : ι → ℤ := δ + (n : ℤ) • (e - Pi.single (l : ι) 1) with hL
    have hLj : L j = -1 := by simp [hL, hδj, hej, h]
    have hp : (S.mutate l).pairing δ (Pi.single (l : ι) 1) = S.pairing L e := by
      have h0 : (δ - (n : ℤ) • Pi.single (l : ι) 1 : ι → ℤ) l = 0 := by simp [hδl]
      have hm : S.exchangeMap l δ =
          (δ - (n : ℤ) • Pi.single (l : ι) 1) + (n : ℤ) • S.exchangeNeg l := by
        rw [exchangeMap_def, hδl, smul_sub]; abel
      have hL' : L = (δ - (n : ℤ) • Pi.single (l : ι) 1) + (n : ℤ) • e := by
        rw [hL, smul_sub]; abel
      have hsmul : ∀ α : ι → ℤ, S.pairing ((n : ℤ) • α) α = 0 := fun α => by
        rw [pairing_comm, pairing_smul_right, pairing_self, mul_zero, neg_zero]
      change δ ⬝ᵥ (S.mutatedMatrix l *ᵥ Pi.single (l : ι) 1) = _
      rw [dotProduct_mutatedMatrix_mulVec, exchangeMap_single, hm, hL', pairing_add_left,
        pairing_add_left, hsmul, hsmul, hpair _ h0]
    have key : (S.mutate l).M (δ + Pi.single (l : ι) 1) -
        S.M (δ + Pi.single (l : ι) 1 + ((n + 1 : ℕ) : ℤ) • (e - Pi.single (l : ι) 1)) =
        ((v ^ (-(S.mutate l).pairing δ (Pi.single (l : ι) 1)) : kˣ) : k) •
          (((S.mutate l).M δ - S.M L) * S.exchangeSum l + S.M L * S.M e') := by
      have e₀ : δ + Pi.single (l : ι) 1 + ((n + 1 : ℕ) : ℤ) • (e - Pi.single (l : ι) 1) =
          L + e := by
        rw [hL, Nat.cast_succ, add_smul, one_smul]; abel
      rw [M_add, mutate_M_single, e₀, M_add S L e, hp, sub_mul, ← smul_sub, he, mul_add,
        mul_add]
      congr 1
      abel
    rw [key]
    refine Submodule.smul_mem _ _ (add_mem ?_ ?_)
    · refine mul_mem_span_image (t := {β : ι → ℤ | 0 ≤ β j}) (fun α hα β hβ => ?_)
        (ih δ hδl hδj (.inr he'j)) ?_
      · simp only [Set.mem_ofPred_eq, Pi.add_apply] at hα hβ ⊢; omega
      · rw [he]
        exact add_mem (M_mem_span_image hej.ge)
          (M_mem_span_image (le_trans zero_le_one he'j))
    · refine mul_mem_span_image (fun α hα β hβ => ?_)
        (M_mem_span_image (s := {L}) rfl) (M_mem_span_image (s := {e'}) rfl)
      rw [Set.mem_singleton_iff.1 hα, Set.mem_singleton_iff.1 hβ]
      simp only [Set.mem_ofPred_eq, Pi.add_apply]
      omega

/-- An element of the tori of a seed and of its mutation at `i` is an expression in the monomials
with non-negative `i`-th exponent and the new variable. -/
lemma mem_adjoin_of_mem_adjacent {x : F} (hx : x ∈ S.laurentTorus)
    (hx' : x ∈ (S.mutate i).laurentTorus) :
    x ∈ Algebra.adjoin k (S.M '' {α : ι → ℤ | 0 ≤ α i} ∪ {S.exchangeSum i}) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := S.exists_add_of_mem_adjacent hx hx'
  set A := Algebra.adjoin k (S.M '' {α : ι → ℤ | 0 ≤ α i} ∪ {S.exchangeSum i})
  have hy' : span k (S.M '' {α : ι → ℤ | 0 ≤ α i}) ≤ Subalgebra.toSubmodule A :=
    span_le.2 fun w hw => Algebra.subset_adjoin (.inl hw)
  have hz' : span k ((S.mutate i).M '' {α : ι → ℤ | 0 ≤ α i}) ≤ Subalgebra.toSubmodule A := by
    refine span_le.2 ?_
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ γ i from hγ)
    change S.mutatedFrame i γ ∈ A
    rw [mutatedFrame_def, hn, zpow_natCast]
    exact Subalgebra.smul_mem _
      (mul_mem (Algebra.subset_adjoin (.inl ⟨_, by simp [hn], rfl⟩))
        (pow_mem (Algebra.subset_adjoin (.inr rfl)) n)) _
  exact add_mem (hy' hy) (hz' hz)

/-- In rank two: the exchange sum at `j` of the mutation at `l` is a Laurent polynomial in the
mutation at `j`. -/
lemma exchangeSum_mutate_mem_laurentTorus_mutate (hjl : j ≠ l) :
    (S.mutate l).exchangeSum j ∈ (S.mutate j).laurentTorus := by
  have h : (j : ι) ≠ l := fun h => hjl (Subtype.ext h)
  obtain ⟨e, e', he, hej, he'j, hel, hpair, hem, -⟩ :=
    exists_exchange_apply_eq_zero (S := S) hjl
  have hB : (S.mutate l).B l j = -S.B l j := mutateExchangeMatrix_apply_row ..
  have hsk := S.B_skew l j
  set P := (S.mutate l).exchangePos j with hPdef
  set N := (S.mutate l).exchangeNeg j with hNdef
  have hPl : P l = max (S.B j l) 0 := by
    simp [hPdef, exchangePos, Pi.single_eq_of_ne h.symm, hB, hsk]
  have hNl : N l = max (-S.B j l) 0 := by
    simp [hNdef, exchangeNeg, Pi.single_eq_of_ne h.symm, hB, hsk]
  have hcond : ∀ γ : ι → ℤ, 0 ≤ γ l → γ l ≤ |S.B j l| → (γ l).toNat = 0 ∨ 1 ≤ e' j :=
    fun γ h₁ h₂ => by
      rcases eq_or_ne (γ l).toNat 0 with h₃ | h₃
      · exact .inl h₃
      · exact .inr (by omega)
  have hP0 : 0 ≤ P l := hPl ▸ le_max_right _ _
  have hN0 : 0 ≤ N l := hNl ▸ le_max_right _ _
  set a := P + P l • (e - Pi.single (l : ι) 1) with ha
  set c := N + N l • (e - Pi.single (l : ι) 1) with hc
  have hac : a - c = fun m => S.B m j := by
    have hd : ∀ m, P m - N m = (S.mutate l).B m j := fun m =>
      congrFun ((S.mutate l).exchangePos_sub_exchangeNeg j) m
    ext m
    have hm := hd m
    by_cases hml : m = (l : ι)
    · subst hml
      simp only [ha, hc, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, hel,
        smul_eq_mul, hPl, hNl]
      rcases le_total 0 (S.B j l) with hs | hs <;>
        simp [hs, hsk] <;> ring
    · change _ = (mutateExchangeMatrix S.B l) m j at hm
      rw [mutateExchangeMatrix_apply_of_ne _ hml hjl, hsk] at hm
      simp only [ha, hc, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hml,
        sub_zero, smul_eq_mul, hPl, hNl, hem m hml]
      rcases le_or_gt 0 (S.B j l) with hs | hs
      · rw [neg_neg, max_eq_left hs, max_eq_right (neg_nonpos.2 hs)] at hm
        rw [if_pos hs, max_eq_left hs, max_eq_right (neg_nonpos.2 hs)]
        linear_combination hm
      · rw [neg_neg, max_eq_right hs.le, max_eq_left (neg_nonneg.2 hs.le)] at hm
        rw [if_neg hs.not_ge, max_eq_right hs.le, max_eq_left (neg_nonneg.2 hs.le)]
        linear_combination hm
  have hcj : c j = -1 := by simp [hc, hej, h, hNdef, exchangeNeg_apply_self]
  set α := c - S.exchangeNeg j with hα
  have hαj : α j = 0 := by simp [hα, hcj]
  have ha' : a = α + S.exchangePos j := by
    rw [hα, ← sub_add_cancel (S.exchangePos j) (S.exchangeNeg j), exchangePos_sub_exchangeNeg,
      ← hac]
    abel
  have hc' : c = α + S.exchangeNeg j := by rw [hα, sub_add_cancel]
  have hmain : S.M a + S.M c ∈ (S.mutate j).laurentTorus := by
    rw [ha', hc', M_add, M_add, show S.pairing α (S.exchangePos j) =
      S.pairing α (S.exchangeNeg j) by simp [pairing_exchangePos, hαj], ← smul_add, ← mul_add,
      ← exchangeSum_eq, ← mutate_M_single]
    exact Subalgebra.smul_mem _
      (mul_mem (S.M_mem_laurentTorus_mutate hαj.ge) ((S.mutate j).M_mem_laurentTorus _)) _
  have key : ∀ γ : ι → ℤ, γ j = -1 → 0 ≤ γ l → γ l ≤ |S.B j l| →
      (S.mutate l).M γ - S.M (γ + γ l • (e - Pi.single (l : ι) 1)) ∈
        (S.mutate j).laurentTorus := fun γ hγj h₁ h₂ => by
    have := mutate_M_sub_M_mem hjl he hej hpair (γ l).toNat γ (Int.toNat_of_nonneg h₁).symm
      hγj (hcond γ h₁ h₂)
    rw [Int.toNat_of_nonneg h₁] at this
    exact S.span_nonneg_le_laurentTorus_mutate this
  have : (S.mutate l).exchangeSum j = ((S.mutate l).M P - S.M a) + ((S.mutate l).M N - S.M c) +
      (S.M a + S.M c) := by
    rw [exchangeSum_eq]; abel
  rw [this]
  refine add_mem (add_mem (key P ?_ hP0 ?_) (key N ?_ hN0 ?_)) hmain
  · exact exchangePos_apply_self ..
  · rw [hPl]; exact max_le (le_abs_self _) (abs_nonneg _)
  · exact exchangeNeg_apply_self ..
  · rw [hNl]; exact max_le (neg_le_abs _) (abs_nonneg _)

/-- The rank two case of the invariance of the upper bound: an element of the tori of a seed, of
its mutation at `l` and of that one's mutation at `j` lies in the torus of the mutation at `j`. -/
lemma mem_laurentTorus_mutate_of_mem_mutate_mutate (hjl : j ≠ l) {x : F}
    (hx : x ∈ S.laurentTorus) (hl : x ∈ (S.mutate l).laurentTorus)
    (hlj : x ∈ ((S.mutate l).mutate j).laurentTorus) : x ∈ (S.mutate j).laurentTorus := by
  have h : (j : ι) ≠ l := fun h => hjl (Subtype.ext h)
  set G := (S.mutate l).M '' {α : ι → ℤ | 0 ≤ α j} ∪ {(S.mutate l).exchangeSum j}
  set X := S.exchangeSum l with hX
  set V := (S.mutate j).laurentTorus with hV
  have hXV : X ∈ V := exchangeSum_mem_laurentTorus_mutate hjl
  have hpow : ∀ m : ℕ, X ^ m = (S.mutate l).M ((m : ℤ) • Pi.single (l : ι) 1) := fun m => by
    rw [M_zsmul, mutate_M_single, zpow_natCast]
  have hcomm : ∀ g ∈ G, ∀ m : ℕ, ∃ c : k, X ^ m * g = c • (g * X ^ m) := by
    rintro g (⟨α, -, rfl⟩ | rfl) m <;> rw [hpow]
    · exact ⟨_, M_mul_comm _ _ _⟩
    · exact ⟨_, M_mul_exchangeSum _ _ (by simp [h])⟩
  have hgen : ∀ g ∈ G, ∃ m : ℕ, X ^ m * g ∈ V := by
    rintro g (⟨α, hα, rfl⟩ | rfl)
    · refine ⟨(-α l).toNat, ?_⟩
      rw [hpow, M_mul_M]
      set γ : ι → ℤ := ((-α l).toNat : ℤ) • Pi.single (l : ι) 1 + α with hγ
      have hγl : 0 ≤ γ l := by
        simp only [hγ, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        omega
      have hγj : 0 ≤ γ j := by simpa [hγ, h] using hα
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hγl
      refine Subalgebra.smul_mem _ ?_ _
      change S.mutatedFrame l γ ∈ V
      rw [mutatedFrame_def, hm, zpow_natCast]
      exact Subalgebra.smul_mem _ (mul_mem (S.M_mem_laurentTorus_mutate (by simpa [h] using hγj))
        (pow_mem hXV m)) _
    · exact ⟨0, by simpa using exchangeSum_mutate_mem_laurentTorus_mutate hjl⟩
  have hmain : ∃ m : ℕ, X ^ m * x ∈ V := by
    have hA : x ∈ Algebra.adjoin k G := mem_adjoin_of_mem_adjacent hl hlj
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hA
    clear hx hl hlj
    induction hA using Submodule.span_induction with
    | mem w hw =>
      induction hw using Submonoid.closure_induction_left with
      | one => exact ⟨0, by simp⟩
      | mul_left g hg w _ ih =>
        obtain ⟨m, hm⟩ := ih
        obtain ⟨m', hm'⟩ := hgen g hg
        obtain ⟨c, hc⟩ := hcomm g hg m
        refine ⟨m' + m, ?_⟩
        have : X ^ (m' + m) * (g * w) = c • ((X ^ m' * g) * (X ^ m * w)) := by
          rw [pow_add, mul_assoc (X ^ m'), ← mul_assoc (X ^ m) g, hc, smul_mul_assoc,
            mul_smul_comm]
          simp only [mul_assoc]
        rw [this]
        exact Subalgebra.smul_mem _ (mul_mem hm' hm) _
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨m₁, h₁⟩ := ha
      obtain ⟨m₂, h₂⟩ := hb
      refine ⟨m₁ + m₂, ?_⟩
      rw [mul_add]
      refine add_mem ?_ ?_
      · rw [add_comm, pow_add, mul_assoc]; exact mul_mem (pow_mem hXV _) h₁
      · rw [pow_add, mul_assoc]; exact mul_mem (pow_mem hXV _) h₂
    | smul c a _ ha =>
      obtain ⟨m, hm⟩ := ha
      exact ⟨m, by rw [mul_smul_comm]; exact Subalgebra.smul_mem _ hm c⟩
  obtain ⟨m, hm⟩ := hmain
  induction m with
  | zero => simpa using hm
  | succ m ih =>
    refine ih (mem_laurentTorus_mutate_of_exchangeSum_mul_mem hjl
      (mul_mem (pow_mem (exchangeSum_mem_laurentTorus l) m) hx) ?_)
    rwa [← mul_assoc, ← pow_succ']

/-- The upper bound of a seed: the intersection of its torus with those of its mutations. -/
def upperBound (S : QuantumSeed v F ex) : Subalgebra k F :=
  S.laurentTorus ⊓ ⨅ i : ex, (S.mutate i).laurentTorus

/-- Membership in the upper bound. -/
lemma mem_upperBound {x : F} :
    x ∈ S.upperBound ↔ x ∈ S.laurentTorus ∧ ∀ i : ex, x ∈ (S.mutate i).laurentTorus := by
  simp [upperBound]

/-- Mutation does not shrink the upper bound. -/
lemma upperBound_le_mutate (l : ex) : S.upperBound ≤ (S.mutate l).upperBound := by
  intro x hx
  obtain ⟨hS, hm⟩ := mem_upperBound.1 hx
  refine mem_upperBound.2 ⟨hm l, fun j => ?_⟩
  by_cases hjl : j = l
  · rwa [hjl, mutate_mutate]
  · refine mem_laurentTorus_mutate_of_mem_mutate_mutate (l := l) hjl (hm l) ?_ ?_
    · rwa [mutate_mutate]
    · rw [mutate_mutate]; exact hm j

/-- Mutation equivalent seeds have the same upper bound. -/
lemma upperBound_eq_of_equivalent (h : MutationEquivalent S T) : S.upperBound = T.upperBound := by
  induction h with
  | rel P Q h =>
    rcases h with ⟨i, hi⟩ | ⟨σ, hσ⟩
    · obtain rfl := hi.eq_mutate
      refine le_antisymm (upperBound_le_mutate i) ?_
      simpa [mutate_mutate] using upperBound_le_mutate (S := P.mutate i) i
    · have hr : ∀ {A B : QuantumSeed v F ex}, IsReindexing σ A B →
          B.laurentTorus = A.laurentTorus := fun {A B} hAB => by
        have : Set.range B.M = Set.range A.M := by
          ext y
          constructor
          · rintro ⟨α, rfl⟩; exact ⟨α ∘ σ, (reindex_apply_frame hAB α).symm⟩
          · rintro ⟨α, rfl⟩; exact ⟨α ∘ σ.symm, hAB.frame_eq α⟩
        refine SetLike.ext fun y => ?_
        change y ∈ Submodule.span k (Set.range B.M) ↔ y ∈ Submodule.span k (Set.range A.M)
        rw [this]
      have hm : ∀ i : ex, (Q.mutate ⟨σ i, (hσ.mem_iff i).2 i.2⟩).laurentTorus =
          (P.mutate i).laurentTorus := fun i => by
        rw [← ((P.isMutationAt_mutate i).reindex hσ).eq_mutate]
        exact hr (isReindexing_reindex _ σ hσ.mem_iff)
      refine SetLike.ext fun y => ?_
      rw [mem_upperBound, mem_upperBound, hr hσ]
      refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i => ?_⟩
      · obtain ⟨i', hi', rfl⟩ : ∃ m, ∃ hm : m ∈ ex, (⟨σ m, (hσ.mem_iff m).2 hm⟩ : ex) = i :=
          ⟨σ.symm i, (mem_symm_iff hσ.mem_iff i).2 i.2, Subtype.ext (by simp)⟩
        rw [hm ⟨i', hi'⟩]; exact h _
      · rw [← hm i]; exact h _
  | refl P => rfl
  | symm P Q _ ih => exact ih.symm
  | trans P Q R _ _ h₁ h₂ => exact h₁.trans h₂

variable (S)

/-- The quantum upper cluster algebra is the upper bound of any of its seeds. -/
theorem quantumUpperClusterAlgebra_eq_upperBound : S.quantumUpperClusterAlgebra = S.upperBound := by
  refine le_antisymm (le_inf S.quantumUpperClusterAlgebra_le_laurentTorus (le_iInf fun i =>
    iInf₂_le (S.mutate i) (.rel _ _ (.inl ⟨i, S.isMutationAt_mutate i⟩)))) (le_iInf₂ fun T h => ?_)
  rw [upperBound_eq_of_equivalent h]
  exact inf_le_left

/-- The quantum Laurent phenomenon of Berenstein and Zelevinsky: the quantum cluster algebra lies in
the quantum upper cluster algebra. -/
theorem quantumClusterAlgebra_le_upper :
    S.quantumClusterAlgebra ≤ S.quantumUpperClusterAlgebra := by
  rw [quantumUpperClusterAlgebra_eq_upperBound]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨T, α, hT, hα, rfl⟩
  rw [SetLike.mem_coe, upperBound_eq_of_equivalent hT, mem_upperBound]
  exact ⟨T.M_mem_laurentTorus α, fun i => T.M_mem_laurentTorus_mutate (hα i i.2)⟩

end Canon.QuantumSeed
