import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedSl2Basis

/-!
# The integral form of `U̇(sl₂)` is spanned by the canonical basis

The coefficients in the commutation rule of divided powers are Gaussian binomials of an integer,
hence lie in `ℤ[q, q⁻¹]`.
-/

noncomputable section

namespace Canon

namespace sl2RootDatum

open RootDatum SignedIndex

lemma qBinom_mem_integralLaurent :
    ∀ n k : ℕ, (qBinom qVar n k : RatFunc ℚ) ∈ integralLaurent
  | _, 0 => by simp
  | 0, k + 1 => by simp [qBinom_zero_succ]
  | n + 1, k + 1 => by
    rw [qBinom_succ_succ]
    exact add_mem (mul_mem (qVar_zpow_mem_integralLaurent _) (qBinom_mem_integralLaurent n _))
      (mul_mem (qVar_zpow_mem_integralLaurent _) (qBinom_mem_integralLaurent n k))

lemma qFalling_natCast (N : ℕ) : ∀ j : ℕ,
    (qFalling qVar (N : ℤ) j : RatFunc ℚ) = qFactorial qVar j * qBinom qVar N j := by
  induction N with
  | zero =>
    rintro (_ | j)
    · simp [qFalling, qFactorial_zero]
    · rw [qFalling_natCast_eq_zero qVar j.succ_pos, qBinom_zero_succ, mul_zero]
  | succ N ih =>
    rintro (_ | j)
    · simp [qFalling, qFactorial_zero]
    · rcases le_or_gt j N with hj | hj
      · have hT := qNat_add qVar (N - j) (j + 1)
        rw [show N - j + (j + 1) = N + 1 by omega, Nat.cast_sub hj, Nat.cast_add, Nat.cast_one,
          show -((N : ℤ) - j) = (j : ℤ) - N by ring] at hT
        have hA := qNat_mul_qBinom qVar N j
        rw [Nat.cast_succ, qFalling_add_one, ih j, qFactorial_succ, qBinom_succ_succ,
          show ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) by push_cast; ring, qInt_natCast, hT]
        linear_combination
          (-(qFactorial qVar j * ((qVar ^ ((j : ℤ) + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ))) * hA
      · rw [qFalling_natCast_eq_zero qVar (Nat.succ_lt_succ hj),
          qBinom_eq_zero_of_lt qVar (Nat.succ_lt_succ hj), mul_zero]

lemma qFalling_div_mem (x : ℤ) (j : ℕ) :
    (qFalling qVar x j : RatFunc ℚ) / qFactorial qVar j ∈ integralLaurent := by
  obtain ⟨N, rfl | rfl⟩ := Int.eq_nat_or_neg x
  · rw [qFalling_natCast, mul_div_cancel_left₀ _ (qFactorial_qVar_ne_zero j)]
    exact qBinom_mem_integralLaurent N j
  · rcases j with _ | j
    · simp [qFalling, qFactorial_zero]
    · have h : (qFalling qVar (-(N : ℤ)) (j + 1) : RatFunc ℚ) =
          (-1) ^ (j + 1) * qFalling qVar ((N + j : ℕ) : ℤ) (j + 1) := by
        conv_rhs => rw [qFalling, ← Finset.prod_range_reflect]
        rw [qFalling, ← Finset.card_range (j + 1), ← Finset.prod_const, Finset.card_range,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s hs => ?_
        have hsj := Finset.mem_range.1 hs
        rw [show -(N : ℤ) - s = -((N : ℤ) + s) by ring, qInt_neg,
          show ((N + j : ℕ) : ℤ) - ((j + 1 - 1 - s : ℕ) : ℤ) = (N : ℤ) + s by omega,
          neg_one_mul]
      rw [h, qFalling_natCast, mul_comm, mul_assoc,
        mul_div_cancel_left₀ _ (qFactorial_qVar_ne_zero _)]
      exact mul_mem (qBinom_mem_integralLaurent _ _) (pow_mem (neg_mem (one_mem _)) _)

/-- The divided power `x^a / [a]!` in the free algebra. -/
def dividedPower (s : SignedIndex (Fin 1)) (a : ℕ) : FreeWord (Fin 1) :=
  (qFactorial qVar a : RatFunc ℚ)⁻¹ • word [s] ^ a

lemma dividedPower_mul_dividedPower (s : SignedIndex (Fin 1)) (a b : ℕ) :
    dividedPower s a * dividedPower s b =
      (qBinom qVar (a + b) a : RatFunc ℚ) • dividedPower s (a + b) := by
  rw [dividedPower, dividedPower, dividedPower, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_smul, ← pow_add]
  congr 1
  have h := qBinom_mul_qFactorial qVar a b
  have ha := qFactorial_qVar_ne_zero a
  have hb := qFactorial_qVar_ne_zero b
  have hab := qFactorial_qVar_ne_zero (a + b)
  field_simp
  linear_combination -h

variable {n : ℤ}

/-- The commutation rule in divided powers, with coefficients `[N, j]`. -/
lemma residue_dividedPower_mul (a b : ℕ) (w : SignedSequence (Fin 1)) :
    sl2RootDatum.residue n (dividedPower (pos 0) a * dividedPower (neg 0) b * word w) =
      ∑ j ∈ Finset.range (a + 1),
        ((qFalling qVar ((a : ℤ) - b + (n + sl2RootDatum.seqWeight w)) j : RatFunc ℚ) /
            qFactorial qVar j) •
          (if j ≤ b then sl2RootDatum.residue n
            (dividedPower (neg 0) (b - j) * dividedPower (pos 0) (a - j) * word w) else 0) := by
  have h := sl2RootDatum.residue_pos_pow_mul_neg_pow (lam := n) 0 a b w
  simp only [show (CartanDatum.typeA 1).d 0 = 1 from rfl, pow_one, coroot_apply] at h
  rw [dividedPower, dividedPower, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    map_smul, map_smul, h, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hja := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases le_or_gt j b with hjb | hjb
  · rw [if_pos hjb, dividedPower, dividedPower, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, map_smul, map_smul]
    simp only [smul_smul, commutationCoeff]
    congr 1
    have ha := qBinom_mul_qFactorial qVar j (a - j)
    have hb := qBinom_mul_qFactorial qVar j (b - j)
    rw [show j + (a - j) = a by omega] at ha
    rw [show j + (b - j) = b by omega] at hb
    rw [qFalling_natCast]
    have h1 := qFactorial_qVar_ne_zero a
    have h2 := qFactorial_qVar_ne_zero b
    have h3 := qFactorial_qVar_ne_zero j
    have h4 := qFactorial_qVar_ne_zero (a - j)
    have h5 := qFactorial_qVar_ne_zero (b - j)
    field_simp
    linear_combination (qFactorial qVar b *
        qFalling qVar ((a : ℤ) - b + (n + sl2RootDatum.seqWeight w)) j) * ha +
      (qBinom qVar a j * qFactorial qVar (a - j) * qFactorial qVar j *
        qFalling qVar ((a : ℤ) - b + (n + sl2RootDatum.seqWeight w)) j) * hb
  · simp [if_neg (not_le.2 hjb), commutationCoeff, qFalling_natCast_eq_zero qVar hjb]

lemma word_pow_mul_word (s : SignedIndex (Fin 1)) (a : ℕ) (w : SignedSequence (Fin 1)) :
    dividedPower s a * word w =
      (qFactorial qVar a : RatFunc ℚ)⁻¹ • word (List.replicate a s ++ w) := by
  rw [dividedPower, smul_mul_assoc, word_append, word_replicate]

/-- The `ℤ[q, q⁻¹]`-span of the classes of `F^(b) E^(a)` with `2 a - 2 b = k`. -/
def integralFeSpan (n k : ℤ) :
    Submodule integralLaurent (FreeWord (Fin 1) ⧸ sl2RootDatum.relationSpan n) :=
  Submodule.span integralLaurent {x | ∃ a b : ℕ, 2 * (a : ℤ) - 2 * b = k ∧
    x = sl2RootDatum.residue n (dividedPower (neg 0) b * dividedPower (pos 0) a)}

lemma smul_mem_integral {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    {S : Submodule integralLaurent M} {c : RatFunc ℚ} (hc : c ∈ integralLaurent) {x : M}
    (hx : x ∈ S) : c • x ∈ S :=
  S.smul_mem (⟨c, hc⟩ : integralLaurent) hx

lemma dividedPower_mul_mem (s : SignedIndex (Fin 1)) (c : ℕ) (a b : ℕ) :
    sl2RootDatum.residue n
        (dividedPower s c * (dividedPower (neg 0) b * dividedPower (pos 0) a)) ∈
      integralFeSpan n (c * sl2RootDatum.signedRoot s + (2 * (a : ℤ) - 2 * b)) := by
  rcases s with i | i <;> obtain rfl : i = 0 := Subsingleton.elim _ _
  · have hE : dividedPower (pos 0) a =
        (qFactorial qVar a : RatFunc ℚ)⁻¹ • word (List.replicate a (pos (0 : Fin 1))) := by
      rw [dividedPower, word_replicate]
    have h := residue_dividedPower_mul (n := n) c b (List.replicate a (pos (0 : Fin 1)))
    rw [← mul_assoc, hE, mul_smul_comm, map_smul, h, Finset.smul_sum]
    refine sum_mem fun j hj => ?_
    rw [smul_comm]
    refine smul_mem_integral (qFalling_div_mem _ _) ?_
    have hjc := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    split_ifs with hjb
    · rw [← map_smul, ← mul_smul_comm, ← hE, mul_assoc, dividedPower_mul_dividedPower,
        mul_smul_comm, map_smul]
      refine smul_mem_integral (qBinom_mem_integralLaurent _ _)
        (Submodule.subset_span ⟨c - j + a, b - j, ?_, rfl⟩)
      simp only [signedRoot_pos, root_eq]
      omega
    · simp
  · rw [← mul_assoc, dividedPower_mul_dividedPower, smul_mul_assoc, map_smul]
    refine smul_mem_integral (qBinom_mem_integralLaurent _ _)
      (Submodule.subset_span ⟨a, c + b, ?_, rfl⟩)
    simp only [signedRoot_neg, root_eq]
    omega

/-- The divided monomial of a list of exponents, in the free algebra. -/
def freeMonomial : List (SignedIndex (Fin 1) × ℕ) → FreeWord (Fin 1)
  | [] => 1
  | p :: s => dividedPower p.1 p.2 * freeMonomial s

lemma freeMonomial_mem : ∀ s : List (SignedIndex (Fin 1) × ℕ),
    sl2RootDatum.residue n (freeMonomial s) ∈
      integralFeSpan n (sl2RootDatum.seqWeight (expandDivided s))
  | [] =>
    Submodule.subset_span ⟨0, 0, by simp, by simp [freeMonomial, dividedPower, qFactorial]⟩
  | p :: s => by
    have key : ∀ z ∈ integralFeSpan n (sl2RootDatum.seqWeight (expandDivided s)),
        ∀ x : FreeWord (Fin 1), sl2RootDatum.residue n x = z →
          sl2RootDatum.residue n (dividedPower p.1 p.2 * x) ∈
            integralFeSpan n (sl2RootDatum.seqWeight (expandDivided (p :: s))) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨a, b, hab, rfl⟩ := ha
        intro x hx
        rw [sl2RootDatum.residue_mul_congr _ hx]
        convert dividedPower_mul_mem (n := n) p.1 p.2 a b using 2
        rw [expandDivided_cons, seqWeight_append, seqWeight_replicate, hab, nsmul_eq_mul]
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
        rw [sl2RootDatum.residue_mul_congr _ (y := (t : RatFunc ℚ) • u')
            (hx.trans (by rw [map_smul]; rfl)), mul_smul_comm, map_smul]
        exact smul_mem_integral t.2 (hu u' rfl)
    exact key _ (freeMonomial_mem s) _ rfl

lemma freeMonomial_eq : ∀ s : List (SignedIndex (Fin 1) × ℕ), freeMonomial s =
    (s.map fun p =>
        (qFactorial (qVar ^ (CartanDatum.typeA 1).d p.1.index) p.2 : RatFunc ℚ)⁻¹).prod •
      word (expandDivided s)
  | [] => by simp [freeMonomial]
  | p :: s => by
    rw [freeMonomial, freeMonomial_eq s, mul_smul_comm, word_pow_mul_word, smul_smul,
      List.map_cons, List.prod_cons, expandDivided_cons, mul_comm]
    simp [CartanDatum.typeA]

lemma homResidue_dividedMonomial {m : ℤ} (s : List (SignedIndex (Fin 1) × ℕ))
    (h : n + sl2RootDatum.seqWeight (expandDivided s) = m) :
    homResidue n m (sl2RootDatum.dividedMonomial s h) =
      sl2RootDatum.residue n (freeMonomial s) := by
  rw [dividedMonomial, map_smul, freeMonomial_eq, map_smul, ofSeq, homResidue_toHom]

lemma homResidue_divFE' {m : ℤ} (a b : ℕ) (h : n + 2 * a - 2 * b = m) :
    homResidue n m (divFE a b h) =
      sl2RootDatum.residue n (dividedPower (neg 0) b * dividedPower (pos 0) a) := by
  rw [divFE, homResidue_dividedMonomial]
  simp [freeMonomial, feExponents]

lemma homResidue_divEF' {m : ℤ} (a b : ℕ) (h : n + 2 * a - 2 * b = m) :
    homResidue n m (divEF a b h) =
      sl2RootDatum.residue n (dividedPower (pos 0) a * dividedPower (neg 0) b) := by
  rw [divEF, homResidue_dividedMonomial]
  simp [freeMonomial, efExponents]

lemma divFE_mem_integralSpan {m : ℤ} : ∀ (a b : ℕ) (h : n + 2 * a - 2 * b = m),
    divFE a b h ∈ Submodule.span integralLaurent (canonicalBasis n m) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b h
    rcases le_or_gt ((b : ℤ) - a) n with hn | hn
    · exact Submodule.subset_span ⟨a, b, h, Or.inr ⟨hn, rfl⟩⟩
    have key := residue_dividedPower_mul (n := n) a b ([] : SignedSequence (Fin 1))
    simp only [word_nil, mul_one, seqWeight_nil, add_zero, Finset.sum_range_succ',
      qFalling, Finset.range_zero, Finset.prod_empty, qFactorial_zero, div_one, one_smul,
      Nat.sub_zero, Nat.zero_le, if_true] at key
    rw [← sub_eq_iff_eq_add'] at key
    have hx : divFE a b h = divEF a b h - ∑ j ∈ Finset.range a,
        ((qFalling qVar ((a : ℤ) - b + n) (j + 1) : RatFunc ℚ) / qFactorial qVar (j + 1)) •
          (if hj : j + 1 ≤ a ∧ j + 1 ≤ b then
            divFE (a - (j + 1)) (b - (j + 1)) (m := m) (n := n) (by omega) else 0) := by
      apply homResidue_injective n m
      rw [map_sub, map_sum, homResidue_divFE', homResidue_divEF', ← key]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hja := Finset.mem_range.1 hj
      rw [map_smul]
      rcases le_or_gt (j + 1) b with hjb | hjb
      · rw [if_pos hjb, dif_pos ⟨hja, hjb⟩, homResidue_divFE']
        rfl
      · rw [if_neg (by omega), dif_neg (by omega), map_zero]
        rfl
    rw [hx]
    refine sub_mem (Submodule.subset_span ⟨a, b, h, Or.inl ⟨hn.le, rfl⟩⟩)
      (sum_mem fun j hj => smul_mem_integral (qFalling_div_mem _ _) ?_)
    split_ifs with hj'
    · exact ih _ (by omega) _ _
    · exact zero_mem _

/-- The integral form of `U̇(sl₂)` is the `ℤ[q, q⁻¹]`-span of the canonical basis. -/
lemma integralForm_eq_span (n m : ℤ) :
    sl2RootDatum.integralForm n m = Submodule.span integralLaurent (canonicalBasis n m) := by
  refine le_antisymm ?_ (Submodule.span_le.2 (canonicalBasis_subset_integralForm n m))
  rw [RootDatum.integralForm, Submodule.span_le]
  rintro _ ⟨s, hs, rfl⟩
  have hmem := freeMonomial_mem (n := n) s
  rw [← homResidue_dividedMonomial s hs,
    show sl2RootDatum.seqWeight (expandDivided s) = m - n by omega] at hmem
  have hle : integralFeSpan n (m - n) ≤ Submodule.map ((homResidue n m).restrictScalars _)
      (Submodule.span integralLaurent (canonicalBasis n m)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, hab, rfl⟩
    exact ⟨divFE a b (by omega), divFE_mem_integralSpan a b _, homResidue_divFE' a b _⟩
  obtain ⟨y, hy, he⟩ := hle hmem
  rwa [← homResidue_injective n m he]

end sl2RootDatum

end Canon
