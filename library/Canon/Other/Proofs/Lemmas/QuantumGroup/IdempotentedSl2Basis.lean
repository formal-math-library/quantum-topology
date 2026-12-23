import Canon.Other.Proofs.QuantumGroup.IdempotentedSl2
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedAction
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The canonical basis of `U̇(sl₂)` is a basis

Spanning follows from the commutation rule for powers of `E` and `F`. Linear independence follows
from the action on finite strings of weights, where the basis elements vanish in a triangular
pattern.
-/

noncomputable section

namespace Canon

namespace sl2RootDatum

open RootDatum SignedIndex

/-- `1_m U̇ 1_n` inside `U̇ 1_n`. -/
def homResidue (n m : ℤ) :
    sl2RootDatum.IdempotentedHom n m →ₗ[RatFunc ℚ]
      FreeWord (Fin 1) ⧸ sl2RootDatum.relationSpan n :=
  Submodule.mapQ _ _ (sl2RootDatum.wordSpan n m).subtype le_rfl

lemma homResidue_toHom {n m : ℤ} (x : sl2RootDatum.wordSpan n m) :
    homResidue n m (sl2RootDatum.toHom n m x) = sl2RootDatum.residue n x := rfl

lemma homResidue_injective (n m : ℤ) : Function.Injective (homResidue n m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := sl2RootDatum.toHom_surjective n m x
  rw [homResidue_toHom] at hx
  exact sl2RootDatum.toHom_eq_zero.2 ((Submodule.Quotient.mk_eq_zero _).1 hx)

/-- The span of the `F^b E^a 1_n` with `2 a - 2 b = k`. -/
def feSpan (n k : ℤ) : Submodule (RatFunc ℚ) (FreeWord (Fin 1) ⧸ sl2RootDatum.relationSpan n) :=
  Submodule.span (RatFunc ℚ) {x | ∃ a b : ℕ, 2 * (a : ℤ) - 2 * b = k ∧
    x = sl2RootDatum.residue n (word [neg 0] ^ b * word [pos 0] ^ a)}

lemma residue_word_mem_feSpan (n : ℤ) : ∀ w : SignedSequence (Fin 1),
    sl2RootDatum.residue n (word w) ∈ feSpan n (sl2RootDatum.seqWeight w)
  | [] => Submodule.subset_span ⟨0, 0, by simp, by simp⟩
  | s :: w => by
    have ih := residue_word_mem_feSpan n w
    have key : ∀ z ∈ feSpan n (sl2RootDatum.seqWeight w), ∀ x : FreeWord (Fin 1),
        sl2RootDatum.residue n x = z →
        sl2RootDatum.residue n (word [s] * x) ∈
          feSpan n (sl2RootDatum.seqWeight (s :: w)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨a, b, hab, rfl⟩ := ha
        intro x hx
        rw [sl2RootDatum.residue_mul_congr _ hx]
        rcases s with i | i <;> obtain rfl : i = 0 := Subsingleton.elim _ _
        · have h := sl2RootDatum.residue_pos_mul_neg_pow (lam := n) 0 b
            (List.replicate a (pos 0))
          rw [word_replicate, mul_assoc] at h
          rw [h]
          refine add_mem (Submodule.subset_span ⟨a + 1, b, ?_, ?_⟩) ?_
          · rw [seqWeight_cons, ← hab]; simp; ring
          · simp only [pow_succ', mul_assoc]
          · rcases Nat.eq_zero_or_pos b with rfl | hb
            · rw [show qInt (qVar ^ (CartanDatum.typeA 1).d 0) ((0 : ℕ) : ℤ) = 0 by
                simp [qInt, qNat], zero_mul, zero_smul]
              exact zero_mem _
            · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b - 1, ?_, rfl⟩)
              rw [seqWeight_cons, ← hab]
              simp
              omega
        · refine Submodule.subset_span ⟨a, b + 1, ?_, by simp only [pow_succ', mul_assoc]⟩
          rw [seqWeight_cons, ← hab]; simp; ring
      | zero =>
        intro x hx
        rw [sl2RootDatum.residue_mul_congr _ (hx.trans (map_zero _).symm), mul_zero, map_zero]
        exact zero_mem _
      | add u v _ _ hu hv =>
        intro x hx
        obtain ⟨u', rfl⟩ := Submodule.mkQ_surjective _ u
        obtain ⟨v', rfl⟩ := Submodule.mkQ_surjective _ v
        rw [sl2RootDatum.residue_mul_congr _ (y := u' + v') (hx.trans (map_add _ _ _).symm),
          mul_add, map_add]
        exact add_mem (hu u' rfl) (hv v' rfl)
      | smul t u _ hu =>
        intro x hx
        obtain ⟨u', rfl⟩ := Submodule.mkQ_surjective _ u
        rw [sl2RootDatum.residue_mul_congr _ (y := t • u') (hx.trans (map_smul _ _ _).symm),
          mul_smul_comm, map_smul]
        exact Submodule.smul_mem _ t (hu u' rfl)
    have := key _ ih (word w) rfl
    rwa [← word_append] at this

lemma homResidue_divFE {n m : ℤ} (a b : ℕ) (h : n + 2 * a - 2 * b = m) :
    homResidue n m (divFE a b h) =
      ((qFactorial qVar b : RatFunc ℚ)⁻¹ * (qFactorial qVar a : RatFunc ℚ)⁻¹) •
        sl2RootDatum.residue n (word [neg 0] ^ b * word [pos 0] ^ a) := by
  simp only [divFE, dividedMonomial, map_smul, ofSeq, homResidue_toHom]
  simp [feExponents, word_append, word_replicate, CartanDatum.typeA]

lemma homResidue_divEF {n m : ℤ} (a b : ℕ) (h : n + 2 * a - 2 * b = m) :
    homResidue n m (divEF a b h) =
      ((qFactorial qVar a : RatFunc ℚ)⁻¹ * (qFactorial qVar b : RatFunc ℚ)⁻¹) •
        sl2RootDatum.residue n (word [pos 0] ^ a * word [neg 0] ^ b) := by
  simp only [divEF, dividedMonomial, map_smul, ofSeq, homResidue_toHom]
  simp [efExponents, word_append, word_replicate, CartanDatum.typeA]

lemma qVar_zpow_ne_one (k : ℤ) (hk : k ≠ 0) : qVar ^ k ≠ 1 := fun h =>
  hk (qVar_zpow_injective (a₁ := k) (a₂ := 0) (by simpa using h))

lemma qFactorial_qVar_ne_zero : ∀ a : ℕ, qFactorial qVar a ≠ (0 : RatFunc ℚ)
  | 0 => by simp [qFactorial_zero]
  | a + 1 => by
    rw [qFactorial_succ]
    exact mul_ne_zero (qFactorial_qVar_ne_zero a)
      (qNat_ne_zero qVar qVar_zpow_ne_one a.succ_ne_zero)

lemma qInt_qVar_ne_zero {k : ℤ} (hk : k ≠ 0) : qInt qVar k ≠ (0 : RatFunc ℚ) := by
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using qNat_ne_zero qVar qVar_zpow_ne_one (by omega : j ≠ 0)
  · simpa using qNat_ne_zero qVar qVar_zpow_ne_one (by omega : j ≠ 0)

/-- The products `F^(b) E^(a) 1_n` span `1_m U̇ 1_n`. -/
lemma span_divFE (n m : ℤ) :
    Submodule.span (RatFunc ℚ) {x | ∃ (a b : ℕ) (h : n + 2 * a - 2 * b = m), x = divFE a b h} =
      ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨⟨y, hy⟩, rfl⟩ := sl2RootDatum.toHom_surjective n m x
  rw [← Submodule.comap_map_eq_of_injective (homResidue_injective n m) (Submodule.span _ _),
    Submodule.mem_comap, homResidue_toHom]
  refine (?_ : feSpan n (m - n) ≤ _) ?_
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, hab, rfl⟩
    have h : n + 2 * (a : ℤ) - 2 * b = m := by omega
    refine ⟨(qFactorial qVar b * qFactorial qVar a : RatFunc ℚ) • divFE a b h,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, h, rfl⟩), ?_⟩
    rw [map_smul, homResidue_divFE, smul_smul]
    convert one_smul (RatFunc ℚ) _
    field_simp [qFactorial_qVar_ne_zero]
  · induction hy using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨w, hw, rfl⟩ := ha
      rw [show m - n = sl2RootDatum.seqWeight w by omega]
      exact residue_word_mem_feSpan n w
    | zero => simp
    | add u v _ _ hu hv => simpa using add_mem hu hv
    | smul t u _ hu => simpa using Submodule.smul_mem _ t hu

/-- For `n ≤ b - a` the products `F^(b) E^(a) 1_n` lie in the span of the `E^(a') F^(b') 1_n`. -/
lemma divFE_mem_span_canonicalBasis {n m : ℤ} :
    ∀ (a b : ℕ) (h : n + 2 * a - 2 * b = m),
      divFE a b h ∈ Submodule.span (RatFunc ℚ) (canonicalBasis n m) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b h
    rcases le_or_gt ((b : ℤ) - a) n with hn | hn
    · exact Submodule.subset_span ⟨a, b, h, Or.inr ⟨hn, rfl⟩⟩
    rw [← Submodule.comap_map_eq_of_injective (homResidue_injective n m) (Submodule.span _ _),
      Submodule.mem_comap, homResidue_divFE]
    refine Submodule.smul_mem _ _ ?_
    have key := sl2RootDatum.residue_pos_pow_mul_neg_pow (lam := n) 0 a b []
    simp only [word_nil, mul_one, Finset.sum_range_succ', commutationCoeff, qBinom_zero_right,
      qFalling, Finset.range_zero, Finset.prod_empty, one_smul, Nat.sub_zero] at key
    rw [← sub_eq_iff_eq_add'] at key
    rw [← key]
    refine sub_mem ?_ (sum_mem fun j hj => ?_)
    · refine ⟨(qFactorial qVar a * qFactorial qVar b : RatFunc ℚ) • divEF a b h,
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, h, Or.inl ⟨hn.le, rfl⟩⟩), ?_⟩
      rw [map_smul, homResidue_divEF, smul_smul]
      convert one_smul (RatFunc ℚ) _
      field_simp [qFactorial_qVar_ne_zero]
    · rcases le_or_gt (j + 1) b with hjb | hjb
      · have hja := Finset.mem_range.1 hj
        refine Submodule.smul_mem _ _ ?_
        have h' : n + 2 * ((a - (j + 1) : ℕ) : ℤ) - 2 * ((b - (j + 1) : ℕ) : ℤ) = m := by omega
        refine ⟨(qFactorial qVar (b - (j + 1)) * qFactorial qVar (a - (j + 1)) : RatFunc ℚ) •
            divFE (a - (j + 1)) (b - (j + 1)) h',
          Submodule.smul_mem _ _ (ih _ (by omega) _ h'), ?_⟩
        rw [map_smul, homResidue_divFE, smul_smul]
        convert one_smul (RatFunc ℚ) _
        field_simp [qFactorial_qVar_ne_zero]
      · have h0 : ∏ s ∈ Finset.range (j + 1),
            (qInt (qVar ^ (CartanDatum.typeA 1).d 0) ((b : ℤ) - (s : ℕ)) : RatFunc ℚ) = 0 :=
          Finset.prod_eq_zero (i := b) (Finset.mem_range.2 hjb) (by simp [qInt, qNat])
        rw [h0]
        simp

lemma span_canonicalBasis (n m : ℤ) :
    Submodule.span (RatFunc ℚ) (canonicalBasis n m) = ⊤ := by
  rw [eq_top_iff, ← span_divFE n m, Submodule.span_le]
  rintro x ⟨a, b, h, rfl⟩
  exact divFE_mem_span_canonicalBasis a b h

/-! ### Linear independence -/

lemma raiseOp_pow_single (N a : ℕ) : ∀ {j : ℕ}, j ≤ N →
    ∃ c : RatFunc ℚ, (a ≤ j → c ≠ 0) ∧ (raiseOp N qVar ^ a) (Finsupp.single j 1) =
      if a ≤ j then c • Finsupp.single (j - a) 1 else 0 := by
  induction a with
  | zero => intro j _; exact ⟨1, fun _ => one_ne_zero, by simp⟩
  | succ a ih =>
    intro j hj
    obtain ⟨c, hc, he⟩ := ih hj
    rw [pow_succ', Module.End.mul_apply, he]
    by_cases h : a + 1 ≤ j
    · refine ⟨c * qInt qVar ((N : ℤ) - (j - a : ℕ) + 1),
        fun _ => mul_ne_zero (hc (by omega)) (qInt_qVar_ne_zero (by omega)), ?_⟩
      rw [if_pos (by omega : a ≤ j), if_pos h, map_smul, raiseOp_single,
        if_neg (by omega : j - a ≠ 0), smul_smul, Nat.sub_sub]
    · refine ⟨0, fun h' => absurd h' h, ?_⟩
      rw [if_neg h]
      split_ifs with h'
      · rw [map_smul, raiseOp_single, if_pos (by omega), smul_zero]
      · rw [map_zero]

lemma lowerOp_pow_single (N b : ℕ) : ∀ {j : ℕ}, j ≤ N →
    ∃ c : RatFunc ℚ, (j + b ≤ N → c ≠ 0) ∧ (lowerOp N qVar ^ b) (Finsupp.single j 1) =
      if j + b ≤ N then c • Finsupp.single (j + b) 1 else 0 := by
  induction b with
  | zero => intro j hj; exact ⟨1, fun _ => one_ne_zero, by simp [hj]⟩
  | succ b ih =>
    intro j hj
    obtain ⟨c, hc, he⟩ := ih hj
    rw [pow_succ', Module.End.mul_apply, he]
    by_cases h : j + (b + 1) ≤ N
    · refine ⟨c * qInt qVar (((j + b : ℕ) : ℤ) + 1),
        fun _ => mul_ne_zero (hc (by omega)) (qInt_qVar_ne_zero (by omega)), ?_⟩
      rw [if_pos (by omega : j + b ≤ N), if_pos h, map_smul, lowerOp_single,
        if_pos (by omega : j + b < N), smul_smul, add_assoc]
    · refine ⟨0, fun h' => absurd h' h, ?_⟩
      rw [if_neg h]
      split_ifs with h'
      · rw [map_smul, lowerOp_single, if_neg (by omega : ¬ j + b < N), smul_zero]
      · rw [map_zero]

/-- The `sl₂` string of length `N + 1`. -/
abbrev sl2String (N : ℕ) : sl2RootDatum.UdotAction (ℕ →₀ RatFunc ℚ) :=
  stringAction sl2RootDatum N rfl fun _ => rfl

/-- The index at which a basis element stops vanishing. -/
def threshold (n : ℤ) (p : ℕ × ℕ) : ℤ := if n ≤ (p.2 : ℤ) - p.1 then (p.2 : ℤ) - n else p.1

/-- The canonical element with exponents `p`. -/
def canonicalElement {n m : ℤ} (p : {p : ℕ × ℕ // n + 2 * p.1 - 2 * p.2 = m}) :
    sl2RootDatum.IdempotentedHom n m :=
  if n ≤ (p.1.2 : ℤ) - p.1.1 then divEF p.1.1 p.1.2 p.2 else divFE p.1.1 p.1.2 p.2

lemma act_canonicalElement {n m : ℤ} (p : {p : ℕ × ℕ // n + 2 * p.1 - 2 * p.2 = m})
    {j N : ℕ} (hjN : j ≤ N) (hw : (N : ℤ) - 2 * j = n) :
    ((j : ℤ) < threshold n p.1 →
      (sl2String N).act m (single_mem_stringAction _ N rfl (fun _ => rfl) hjN hw)
        (canonicalElement p) = 0) ∧
    ((j : ℤ) = threshold n p.1 →
      (sl2String N).act m (single_mem_stringAction _ N rfl (fun _ => rfl) hjN hw)
        (canonicalElement p) ≠ 0) := by
  obtain ⟨⟨a, b⟩, h⟩ := p
  simp only at h
  have hd : (qVar ^ (CartanDatum.typeA 1).d 0 : (RatFunc ℚ)ˣ) = qVar := by
    simp [CartanDatum.typeA]
  have hpos : (sl2String N).op (pos 0) = raiseOp N qVar := by
    change raiseOp N (qVar ^ (CartanDatum.typeA 1).d 0) = _
    rw [hd]
  have hneg : (sl2String N).op (neg 0) = lowerOp N qVar := by
    change lowerOp N (qVar ^ (CartanDatum.typeA 1).d 0) = _
    rw [hd]
  by_cases hn : n ≤ (b : ℤ) - a
  · simp only [threshold, canonicalElement, if_pos hn, divEF, UdotAction.act_dividedMonomial]
    simp only [efExponents, expandDivided_cons, expandDivided_nil, List.append_nil,
      List.map_append, List.map_replicate, List.prod_append, List.prod_replicate, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply,
      SignedIndex.index, hd, hpos, hneg]
    obtain ⟨c, hc, he⟩ := lowerOp_pow_single N b hjN
    rw [he]
    by_cases hb : j + b ≤ N
    · refine ⟨fun hj => absurd hj (by omega), fun hj => ?_⟩
      obtain ⟨c', hc', he'⟩ := raiseOp_pow_single N a hb
      rw [if_pos hb, map_smul, he', if_pos (by omega : a ≤ j + b), smul_smul, smul_smul]
      simp [Finsupp.single_eq_zero, qFactorial_qVar_ne_zero, hc hb, hc' (by omega)]
    · refine ⟨fun _ => by rw [if_neg hb, map_zero, smul_zero], fun hj => absurd hj (by omega)⟩
  · simp only [threshold, canonicalElement, if_neg hn, divFE, UdotAction.act_dividedMonomial]
    simp only [feExponents, expandDivided_cons, expandDivided_nil, List.append_nil,
      List.map_append, List.map_replicate, List.prod_append, List.prod_replicate, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply,
      SignedIndex.index, hd, hpos, hneg]
    obtain ⟨c, hc, he⟩ := raiseOp_pow_single N a hjN
    rw [he]
    by_cases ha : a ≤ j
    · refine ⟨fun hj => absurd hj (by omega), fun hj => ?_⟩
      obtain ⟨c', hc', he'⟩ := lowerOp_pow_single N b (j := j - a) (by omega)
      rw [if_pos ha, map_smul, he', if_pos (by omega : j - a + b ≤ N), smul_smul, smul_smul]
      simp [Finsupp.single_eq_zero, qFactorial_qVar_ne_zero, hc ha, hc' (by omega)]
    · refine ⟨fun _ => by rw [if_neg ha, map_zero, smul_zero], fun hj => absurd hj (by omega)⟩

lemma linearIndependent_canonicalElement (n m : ℤ) :
    LinearIndependent (RatFunc ℚ) (canonicalElement (n := n) (m := m)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  by_contra hne
  push Not at hne
  obtain ⟨p₀, hp₀, hg₀⟩ := hne
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (s.filter fun p => g p ≠ 0)
    (fun p => threshold n p.1) ⟨p₀, Finset.mem_filter.2 ⟨hp₀, hg₀⟩⟩
  obtain ⟨hps, hgp⟩ := Finset.mem_filter.1 hp
  have hp2 := p.2
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = threshold n p.1 :=
    ⟨(threshold n p.1).toNat, Int.toNat_of_nonneg (by unfold threshold; split_ifs <;> omega)⟩
  have hnj : (0 : ℤ) ≤ n + j := by
    rw [hj]; unfold threshold; split_ifs <;> omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = n + 2 * j := ⟨(n + 2 * j).toNat,
      Int.toNat_of_nonneg (by omega)⟩
  have hv := single_mem_stringAction sl2RootDatum N rfl (fun _ => rfl) (j := j) (ν := n)
    (by omega) (by omega)
  have h0 := congrArg ((sl2String N).act m hv) hg
  rw [map_zero, map_sum, Finset.sum_eq_single_of_mem p hps] at h0
  · rw [map_smul, smul_eq_zero] at h0
    exact (act_canonicalElement p (by omega) (by omega)).2 hj (h0.resolve_left hgp)
  · intro q hq hqp
    rw [map_smul]
    by_cases hgq : g q = 0
    · rw [hgq, zero_smul]
    have hle := hmin q (Finset.mem_filter.2 ⟨hq, hgq⟩)
    have hne : threshold n p.1 ≠ threshold n q.1 := by
      intro he
      apply hqp
      have hq2 := q.2
      refine Subtype.ext (Prod.ext ?_ ?_) <;>
        (unfold threshold at he; split_ifs at he <;> omega)
    rw [(act_canonicalElement q (by omega) (by omega)).1 (by rw [hj]; omega), smul_zero]

lemma range_canonicalElement (n m : ℤ) :
    Set.range (canonicalElement (n := n) (m := m)) = canonicalBasis n m := by
  ext x
  constructor
  · rintro ⟨⟨⟨a, b⟩, h⟩, rfl⟩
    refine ⟨a, b, h, ?_⟩
    unfold canonicalElement
    split_ifs with hn
    · exact Or.inl ⟨hn, rfl⟩
    · exact Or.inr ⟨(not_le.1 hn).le, rfl⟩
  · rintro ⟨a, b, h, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩
    · exact ⟨⟨(a, b), h⟩, by simp [canonicalElement, hn]⟩
    · refine ⟨⟨(a, b), h⟩, ?_⟩
      unfold canonicalElement
      split_ifs with hn'
      · exact divEF_eq_divFE h (le_antisymm hn' hn)
      · rfl

/-- The canonical basis is a basis over `ℚ(q)`. -/
lemma canonicalBasis_isBasis (n m : ℤ) :
    LinearIndependent (RatFunc ℚ) (Subtype.val : canonicalBasis n m → _) ∧
      Submodule.span (RatFunc ℚ) (canonicalBasis n m) = ⊤ := by
  refine ⟨?_, span_canonicalBasis n m⟩
  rw [← range_canonicalElement]
  exact (linearIndependent_canonicalElement n m).linearIndepOn_id

end sl2RootDatum

end Canon
