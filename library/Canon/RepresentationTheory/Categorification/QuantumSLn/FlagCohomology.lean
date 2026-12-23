import Canon.RepresentationTheory.Categorification.QuantumSLTwo.FlagCohomology
import Canon.RepresentationTheory.QuantumGroup.ModifiedSLn.SignedSequence

open MvPolynomial Grassmannian
open scoped TensorProduct

noncomputable section

namespace NStepFlag

variable {r : ℕ}

/-- A sequence `k = (k₀, …, k_n)`, `n = r + 1`; a dimension sequence when `IsValid`.
See more: Khovanov–Lauda III, §5.2.1, unnumbered (eq. 5.18).
Catalogue: qt-con-weight-of-a-partial-flag-variety-in-a-representation-of-sl-n. -/
abbrev DimSeq (r : ℕ) : Type := Fin (r + 2) → ℕ

/-- The weight `λ(k) ∈ ℤ^{n-1}`, `λ_α = -k_{α+1} + 2k_α - k_{α-1}`.
See more: Khovanov–Lauda III, §5.2.1, unnumbered (eq. 5.18).
Catalogue: qt-con-weight-of-a-partial-flag-variety-in-a-representation-of-sl-n. -/
def weight (k : DimSeq r) (i : Fin r) : ℤ :=
  -(k i.succ.succ : ℤ) + 2 * k i.succ.castSucc - k i.castSucc.castSucc

/-- One letter `s = εi` (`ε = 1` is `+`, `ε = -1` is `-`) applied to `k`, `∅` (`none`) staying
`∅`: `+i` raises `k_i` if `k_i < k_{i+1}`, `-i` lowers it if `k_{i-1} < k_i`, otherwise the
result is `∅`.
See more: Khovanov–Lauda III, §5.2.3, unnumbered.
Catalogue: qt-con-signed-sequences-i-and-the-modified-sequences-s-k-i-k. -/
def signedStep (s : ℤˣ × Fin r) (o : Option (DimSeq r)) : Option (DimSeq r) :=
  o.bind fun k => if s.1 = 1 then
      if k s.2.succ.castSucc < k s.2.succ.succ then
        some (Function.update k s.2.succ.castSucc (k s.2.succ.castSucc + 1)) else none
    else if k s.2.castSucc.castSucc < k s.2.succ.castSucc then
        some (Function.update k s.2.succ.castSucc (k s.2.succ.castSucc - 1)) else none

/-- `i k` for `i = s₁ ⋯ s_m` (the list `[s₁, …, s_m]`), applying the letters from the right.
See more: Khovanov–Lauda III, §5.2.3, unnumbered.
Catalogue: qt-con-signed-sequences-i-and-the-modified-sequences-s-k-i-k. -/
def signedAction (i : QuantumGroup.SignedSequence (Fin r)) (k : DimSeq r) : Option (DimSeq r) :=
  i.foldr signedStep (some k)

/-- `k` is a dimension sequence: `k₀ = 0` and `k_{α} ≤ k_{α+1}`.
See more: Khovanov–Lauda III, §5.2.1, unnumbered (eq. 5.19-5.21).
Catalogue: qt-not-graphical-bubble-calculus-for-the-ring-hk. -/
abbrev IsValid {m : ℕ} (k : Fin (m + 2) → ℕ) : Prop :=
  k 0 = 0 ∧ ∀ j : Fin (m + 1), k j.castSucc ≤ k j.succ

/-- The block size `k_{j+1} - k_j` (the source's `k_j - k_{j-1}` for block `j + 1`).
See more: Khovanov–Lauda III, §5.2.1, unnumbered (eq. 5.19-5.21).
Catalogue: qt-not-graphical-bubble-calculus-for-the-ring-hk. -/
def blockSize (k : DimSeq r) (j : Fin (r + 1)) : ℕ := k j.succ - k j.castSucc

/-- The Chern polynomial `1 + x_{j,1} t + ⋯ + x_{j,k_j - k_{j-1}} t^{k_j - k_{j-1}}` of block `j`.
See more: Khovanov–Lauda III, §5.2.1, unnumbered (eq. 5.19-5.21).
Catalogue: qt-not-graphical-bubble-calculus-for-the-ring-hk. -/
def blockChern (k : DimSeq r) (j : Fin (r + 1)) :
    Polynomial (MvPolynomial (Fin (r + 1) × ℕ) ℚ) :=
  1 + ∑ a ∈ Finset.range (blockSize k j), Polynomial.C (X (j, a)) * Polynomial.X ^ (a + 1)

/-- `I_{k,N}` (the homogeneous terms of `∏_j x_j(t) = 1`) plus the unused variables; `⊤` off
dimension sequences.
See more: Khovanov–Lauda III, §5.2.1, unnumbered (eq. 5.19-5.21).
Catalogue: qt-not-graphical-bubble-calculus-for-the-ring-hk. -/
def relations (k : DimSeq r) : Ideal (MvPolynomial (Fin (r + 1) × ℕ) ℚ) :=
  if IsValid k then whitneyIdeal (∏ j, blockChern k j) ⊔
    Ideal.span {p | ∃ j a, blockSize k j ≤ a ∧ p = X (j, a)} else ⊤

/-- The ring `H_k ≅ H*(Fl(k); ℚ)`, the zero ring unless `k` is a dimension sequence.
See more: Khovanov–Lauda III, §5.2.1, unnumbered (eq. 5.19-5.21).
Catalogue: qt-not-graphical-bubble-calculus-for-the-ring-hk. -/
abbrev Cohomology (k : DimSeq r) : Type := MvPolynomial (Fin (r + 1) × ℕ) ℚ ⧸ relations k

/-- The empty sequence `∅`, not a dimension sequence (`∅₀ = 1`), so `H_∅ = 0`.
See more: Khovanov–Lauda III, §5.2.3, unnumbered (eq. 5.37).
Catalogue: qt-def-the-h-i-k-hk-bimodule-h-k-i. -/
def emptySeq {m : ℕ} : Fin (m + 2) → ℕ := fun _ => 1

/-- `H_o` for `o` a sequence or `∅`.
See more: Khovanov–Lauda III, §5.2.3, unnumbered (eq. 5.37).
Catalogue: qt-def-the-h-i-k-hk-bimodule-h-k-i. -/
abbrev RingOf (o : Option (DimSeq r)) : Type := Cohomology (o.getD emptySeq)

/-- The generator `x(k)_{j,α}`; `x(k)_{j,0} = 1`, zero for `α > k_j - k_{j-1}`.
See more: Khovanov–Lauda III, §5.2.1, unnumbered (eq. 5.19-5.21).
Catalogue: qt-not-graphical-bubble-calculus-for-the-ring-hk. -/
def gen (k : DimSeq r) (j : Fin (r + 1)) (α : ℕ) : Cohomology k :=
  if α = 0 then 1 else Ideal.Quotient.mk _ (X (j, α - 1))

/-- The dual generator: the degree-`2α` term of `∏_{j' ≠ j} x_{j'}(t)` (5.5).
See more: Khovanov–Lauda III, §5.2.1, unnumbered (eq. 5.19-5.21).
Catalogue: qt-not-graphical-bubble-calculus-for-the-ring-hk. -/
def dualGen (k : DimSeq r) (j : Fin (r + 1)) (α : ℕ) : Cohomology k :=
  Ideal.Quotient.mk _ ((∏ j' ∈ Finset.univ.erase j, blockChern k j').coeff α)

/-- A bubble label `(j, α, dual)` in a region of weight `λ(k)`.
See more: Khovanov–Lauda III, §5.2.1, unnumbered (eq. 5.19-5.21).
Catalogue: qt-not-graphical-bubble-calculus-for-the-ring-hk. -/
abbrev BubbleLabel (r : ℕ) : Type := Fin (r + 1) × ℕ × Bool

/-- Bubble diagrams in a region of weight `λ(k)` up to planar isotopy (finite collections of
labelled bubbles), with linear combinations, are `MvPolynomial (BubbleLabel r) ℚ`; this is their
value in `H_k`.
See more: Khovanov–Lauda III, §5.2.1, unnumbered (eq. 5.19-5.21).
Catalogue: qt-not-graphical-bubble-calculus-for-the-ring-hk. -/
def bubbleEval (k : DimSeq r) : MvPolynomial (BubbleLabel r) ℚ →ₐ[ℚ] Cohomology k :=
  aeval fun b => if b.2.2 then dualGen k b.1 b.2.1 else gen k b.1 b.2.1

/-- The images of the variables under `H_k → H_K`, `k` = `K` with entry `c + 1` deleted: blocks
`c`, `c + 1` of `K` merge.
See more: Khovanov–Lauda III, §5.2.3, unnumbered (eq. 5.37).
Catalogue: qt-def-the-h-i-k-hk-bimodule-h-k-i. -/
def forgetVar (K : DimSeq (r + 1)) (c : Fin (r + 1)) (v : Fin (r + 1) × ℕ) :
    MvPolynomial (Fin (r + 2) × ℕ) ℚ :=
  if v.1 = c then (blockChern K c.castSucc * blockChern K c.succ).coeff (v.2 + 1)
  else X (c.castSucc.succAbove v.1, v.2)

/-- The pullback `H_k → H_K` along the map forgetting step `c + 1` of `Fl(K)`.
See more: Khovanov–Lauda III, §5.2.3, unnumbered (eq. 5.37).
Catalogue: qt-def-the-h-i-k-hk-bimodule-h-k-i. -/
def forget (K : DimSeq (r + 1)) (c : Fin (r + 1)) (k : DimSeq r)
    (hk : IsValid K → ∀ j, k j = K (c.succ.castSucc.succAbove j)) :
    Cohomology k →+* Cohomology K :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (aeval (forgetVar K c)).toRingHom)
    fun p hp => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    by_cases hK : IsValid K
    swap
    · rw [relations, if_neg hK]; exact Submodule.mem_top
    have hv : ∀ {n : ℕ} (q : Fin (n + 1)) (x : Fin n), ((q.succAbove x : Fin (n + 1)) : ℕ) =
        if (x : ℕ) < q then (x : ℕ) else (x : ℕ) + 1 := fun q x => by
      unfold Fin.succAbove
      split_ifs <;> simp_all only [Fin.castSucc_succ, and_imp, implies_true, forall_const,
        Fin.lt_def, Fin.val_castSucc, not_true_eq_false, not_false_eq_true, not_lt, Fin.val_succ]
    have hk' := hk hK
    have hz : c.succ.castSucc.succAbove 0 = 0 := Fin.ext (by
      simp only [Fin.castSucc_succ, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Fin.succAbove_ne_zero_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod])
    have hmono : Monotone K := Fin.monotone_iff_le_succ.2 hK.2
    have hkv : IsValid k := by
      refine ⟨by rw [hk' 0, hz]; exact hK.1, fun j => ?_⟩
      rw [hk', hk']
      exact hmono ((Fin.strictMono_succAbove _).monotone Fin.castSucc_lt_succ.le)
    rw [relations, if_pos hkv] at hp
    rw [relations, if_pos hK]
    have hs : ∀ j, j ≠ c → blockSize K (c.castSucc.succAbove j) = blockSize k j :=
      fun j hj => by
      have := Fin.val_ne_of_ne hj
      have a1 : c.succ.castSucc.succAbove j.succ = (c.castSucc.succAbove j).succ :=
        Fin.ext (by simp only [hv, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
      have a2 : c.succ.castSucc.succAbove j.castSucc = (c.castSucc.succAbove j).castSucc :=
        Fin.ext (by simp only [hv, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
      simp only [blockSize, hk', a1, a2]
    have hm : blockSize k c = blockSize K c.castSucc + blockSize K c.succ := by
      have h1 := hK.2 c.castSucc
      have h2 := hK.2 c.succ
      have e1 : c.succ.castSucc.succAbove c.succ = c.succ.succ :=
        Fin.ext (by simp only [hv, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
      have e2 : c.succ.castSucc.succAbove c.castSucc = c.castSucc.castSucc :=
        Fin.ext (by simp only [hv, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
      have e3 : c.castSucc.succ = c.succ.castSucc := Fin.ext (by
        simp only [Fin.val_succ, Fin.val_castSucc, Fin.castSucc_succ])
      simp only [blockSize, hk', e1, e2, e3] at h1 h2 ⊢
      omega
    have hdeg : ∀ b, (blockChern K b).natDegree ≤ blockSize K b := fun b =>
      Polynomial.natDegree_add_le_of_degree_le (by simp only [Polynomial.natDegree_one, zero_le])
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
            (Nat.succ_le_of_lt (Finset.mem_range.1 ha)))
    have h0 : ∀ b, (blockChern K b).coeff 0 = 1 := fun b => by
      simp only [blockChern, Polynomial.coeff_add, Polynomial.coeff_one_zero,
        Polynomial.finsetSum_coeff, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_pow, Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
    have hrec : ∀ (d : ℕ) (Q : Polynomial (MvPolynomial (Fin (r + 2) × ℕ) ℚ)),
        Q.coeff 0 = 1 → Q.natDegree ≤ d →
          1 + ∑ a ∈ Finset.range d, Polynomial.C (Q.coeff (a + 1)) *
            Polynomial.X ^ (a + 1) = Q := fun d Q hQ hd => by
      conv_rhs =>
        rw [Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd), Finset.sum_range_succ', hQ]
      rw [map_one, pow_zero, mul_one]
      exact add_comm _ _
    have hf : ∀ j, (blockChern k j).map (aeval (forgetVar K c)).toRingHom =
        blockChern K (c.castSucc.succAbove j) * if j = c then blockChern K c.castSucc else 1 := by
      intro j
      conv_lhs => rw [blockChern]
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X, forgetVar]
      by_cases hj : j = c
      · simp only [hj, ↓reduceIte, Fin.succAbove_castSucc_self]
        rw [mul_comm (blockChern K c.succ)]
        refine hrec _ _ (by rw [Polynomial.mul_coeff_zero, h0, h0, one_mul]) ?_
        exact Polynomial.natDegree_mul_le.trans
          (by have := hdeg c.castSucc; have := hdeg c.succ; omega)
      · simp only [hj, ↓reduceIte, mul_one, blockChern, hs j hj]
    refine Ideal.mem_comap.1 ((sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) :
      _ ≤ Ideal.comap (aeval (forgetVar K c)).toRingHom _) hp)
    · rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, ← Polynomial.coeff_map, Polynomial.map_prod,
        Finset.prod_congr rfl fun j _ => hf j, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        if_pos (Finset.mem_univ c), mul_comm (∏ j, blockChern K (c.castSucc.succAbove j)),
        ← Fin.prod_univ_succAbove (fun b => blockChern K b) c.castSucc]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨g, hg, rfl⟩)
    · rintro _ ⟨j, a, hja, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
        forgetVar]
      split_ifs with hj
      · have hjc : j = c := hj
        rw [hjc] at hja
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_mul_le.trans_lt
          (by have := hdeg c.castSucc; have := hdeg c.succ; omega))]
        exact zero_mem _
      · exact Ideal.mem_sup_right (Ideal.subset_span ⟨_, a, (hs j hj).trans_le hja, rfl⟩)

/-- `k^{+i} = (k₀, …, k_i, k_i + 1, k_{i+1}, …, k_n)`, a dimension sequence iff
`k_i < k_{i+1}`.
See more: Khovanov–Lauda III, §5.2.2, unnumbered (eq. 5.22-5.25).
Catalogue: qt-not-graphical-calculus-for-the-bimodule-h-k-i. -/
def plusSeq (k : DimSeq r) (i : Fin r) : DimSeq (r + 1) := fun u =>
  k ⟨if (u : ℕ) ≤ i + 1 then u else u - 1, by split_ifs <;> omega⟩ +
    if (u : ℕ) = i + 2 then 1 else 0

/-- `ξ_i = c₁(F_{k_i + 1}/F_{k_i}) ∈ H_{k^{+i}}`.
See more: Khovanov–Lauda III, §5.2.2, unnumbered (eq. 5.22-5.25).
Catalogue: qt-not-graphical-calculus-for-the-bimodule-h-k-i. -/
def xi (k : DimSeq r) (i : Fin r) : Cohomology (plusSeq k i) :=
  Ideal.Quotient.mk _ (X (i.succ.castSucc, 0))

/-- The two-step bimodule `H^s_o` of a letter `s = εi`: for `s = +i` it is `H_{k^{+i}}`, `k = o`,
as an `(H_{+ik}, H_k)`-bimodule via `(p₂*, p₁*)`; for `s = -i` it is `H_{(-ik)^{+i}}` as an
`(H_{-ik}, H_k)`-bimodule via `(p₁*, p₂*)`; zero when `s o = ∅`.
See more: Khovanov–Lauda III, §5.2.3, unnumbered (eq. 5.37).
Catalogue: qt-def-the-h-i-k-hk-bimodule-h-k-i. -/
def twoStep (s : ℤˣ × Fin r) (o : Option (DimSeq r)) :
    Σ R : CommRingCat.{0}, (RingOf (signedStep s o) →+* R) × (RingOf o →+* R) :=
  have hv : ∀ (q : Fin (r + 3)) (x : Fin (r + 2)), ((q.succAbove x : Fin (r + 3)) : ℕ) =
      if (x : ℕ) < q then (x : ℕ) else (x : ℕ) + 1 := fun q x => by
    unfold Fin.succAbove
    split_ifs <;> simp_all only [Fin.lt_def, Fin.val_castSucc, not_true_eq_false,
      not_false_eq_true, not_lt, Fin.val_succ]
  have hval : ∀ (k : DimSeq r) (i : Fin r) (u : Fin (r + 3)) (j : Fin (r + 2)),
      (j : ℕ) = (if (u : ℕ) ≤ i + 1 then (u : ℕ) else u - 1) →
        plusSeq k i u = k j + if (u : ℕ) = i + 2 then 1 else 0 := fun k i u j h => by
    simp only [plusSeq]; congr 2; exact Fin.ext h.symm
  have hA : ∀ (k : DimSeq r) (i : Fin r) j,
      k j = plusSeq k i (i.succ.succ.castSucc.succAbove j) := fun k i j => by
    have hu := hv i.succ.succ.castSucc j
    simp only [Fin.val_succ, Fin.val_castSucc] at hu
    rw [hval k i _ j (by rw [hu]; split_ifs <;> omega), hu, if_neg (by split_ifs <;> omega),
      add_zero]
  have hB : ∀ (k : DimSeq r) (i : Fin r) j, Function.update k i.succ.castSucc
      (k i.succ.castSucc + 1) j = plusSeq k i (i.castSucc.succ.castSucc.succAbove j) :=
    fun k i j => by
    have hu := hv i.castSucc.succ.castSucc j
    simp only [Fin.val_succ, Fin.val_castSucc] at hu
    by_cases hj : j = i.succ.castSucc
    · subst hj
      rw [hval k i _ i.succ.castSucc (by
          rw [hu]; simp only [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega),
        hu, Function.update_self]
      simp only [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
    · have hj' := Fin.val_ne_of_ne hj
      simp only [Fin.val_succ, Fin.val_castSucc] at hj'
      rw [hval k i _ j (by rw [hu]; split_ifs <;> omega), hu, Function.update_of_ne hj,
        if_neg (by split_ifs <;> omega), add_zero]
  have hN : ∀ (i : Fin r), ¬ IsValid (plusSeq emptySeq i) := fun i h => by
    simpa only [plusSeq, emptySeq, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.right_eq_add,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, add_zero,
      one_ne_zero] using h.1
  ⟨CommRingCat.of (Cohomology (plusSeq ((if s.1 = 1 then o else signedStep s o).getD emptySeq)
      s.2)),
    if h : s.1 = 1 then
      (forget _ s.2.castSucc _ fun hK j => by
        rw [if_pos h] at hK ⊢
        rcases o with _ | k
        · exact absurd hK (hN s.2)
        · have hc := hK.2 s.2.succ.succ
          simp only [Option.getD_some] at hc ⊢
          rw [hval k s.2 s.2.succ.succ.castSucc s.2.succ.castSucc (by
              simp only [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega),
            hval k s.2 s.2.succ.succ.succ s.2.succ.succ (by
              simp only [Fin.val_succ]; split_ifs <;> omega)] at hc
          simp only [signedStep, Option.bind_some, h, ↓reduceIte]
          rw [if_pos (by
              simp only [Fin.val_succ, Fin.val_castSucc] at hc; split_ifs at hc <;> omega),
            Option.getD_some]
          exact hB k s.2 j,
        forget _ s.2.succ _ fun _ j => by rw [if_pos h]; exact hA _ s.2 j)
    else
      (forget _ s.2.succ _ fun _ j => by rw [if_neg h]; exact hA _ s.2 j,
        forget _ s.2.castSucc _ fun hK j => by
          rw [if_neg h] at hK ⊢
          rcases o with _ | k
          · exact absurd hK (hN s.2)
          · by_cases hc : k s.2.castSucc.castSucc < k s.2.succ.castSucc
            · simp only [signedStep, Option.bind_some, h, ↓reduceIte, hc, Option.getD_some]
              rw [← hB]
              simp only [Function.update_self, Function.update_idem]
              rw [Nat.sub_add_cancel (by omega), Function.update_eq_self]
            · simp only [signedStep, Option.bind_some, h, ↓reduceIte, hc,
                Option.getD_none] at hK
              exact absurd hK (hN s.2))⟩

/-- The `(H_{i k}, H_k)`-bimodule
`H_k^i = H^{s₁}_{s₂⋯s_m k} ⊗_{H_{s₂⋯s_m k}} ⋯ ⊗_{H_{s_m k}} H^{s_m}_k`; `H_k` itself
for the empty word.
See more: Khovanov–Lauda III, §5.2.3, unnumbered (eq. 5.37).
Catalogue: qt-def-the-h-i-k-hk-bimodule-h-k-i. -/
def iterated (k : DimSeq r) : (i : QuantumGroup.SignedSequence (Fin r)) →
    Σ R : CommRingCat.{0}, (RingOf (signedAction i k) →+* R) × (Cohomology k →+* R)
  | [] => ⟨CommRingCat.of (Cohomology k), RingHom.id _, RingHom.id _⟩
  | [s] => twoStep s (some k)
  | s :: s' :: t =>
    letI := (twoStep s (signedAction (s' :: t) k)).2.2.toAlgebra
    letI := (iterated k (s' :: t)).2.1.toAlgebra
    ⟨CommRingCat.of ((twoStep s (signedAction (s' :: t) k)).1 ⊗[RingOf
        (signedAction (s' :: t) k)] (iterated k (s' :: t)).1),
      Algebra.TensorProduct.includeLeftRingHom.comp (twoStep s (signedAction (s' :: t) k)).2.1,
      (Algebra.TensorProduct.includeRight (R := RingOf (signedAction (s' :: t) k))
        (A := (twoStep s (signedAction (s' :: t) k)).1)).toRingHom.comp
          (iterated k (s' :: t)).2.2⟩

/-- The upward line labelled `i` (`H_{k^{+i}}` as an `(H_{+ik}, H_k)`-bimodule) with bubble
diagrams `left` (weight `λ + i_X`, via `H_{+ik}`), `right` (weight `λ`, via `H_k`) and `dots`
dots.
See more: Khovanov–Lauda III, §5.2.2, unnumbered (eq. 5.22-5.25).
Catalogue: qt-not-graphical-calculus-for-the-bimodule-h-k-i. -/
def upStrand (k : DimSeq r) (i : Fin r) (left right : MvPolynomial (BubbleLabel r) ℚ)
    (dots : ℕ) : (twoStep (1, i) (some k)).1 :=
  let ξ : (twoStep (1, i) (some k)).1 := xi k i
  (twoStep (1, i) (some k)).2.1 (bubbleEval _ left) * ξ ^ dots *
    (twoStep (1, i) (some k)).2.2 (bubbleEval k right)

/-- The downward line labelled `i` (`H_{k^{+i}}` as an `(H_k, H_{+ik})`-bimodule): `left` has
weight `λ`, `right` weight `λ + i_X`.
See more: Khovanov–Lauda III, §5.2.2, unnumbered (eq. 5.22-5.25).
Catalogue: qt-not-graphical-calculus-for-the-bimodule-h-k-i. -/
def downStrand (k : DimSeq r) (i : Fin r) (left right : MvPolynomial (BubbleLabel r) ℚ)
    (dots : ℕ) : (twoStep (1, i) (some k)).1 :=
  let ξ : (twoStep (1, i) (some k)).1 := xi k i
  (twoStep (1, i) (some k)).2.2 (bubbleEval k left) * ξ ^ dots *
    (twoStep (1, i) (some k)).2.1 (bubbleEval _ right)

/-- The dot `ξ` on the line of the letter `s` (upward for `+i`, downward for `-i`): `ξ` of
`H_{k^{+i}}`, `k = o` for `+i` and `k = -i o` for `-i`.
See more: Khovanov–Lauda III, §5.2.3, unnumbered.
Catalogue: qt-not-graphical-calculus-for-the-bimodule-h-k-i-coloured-oriented. -/
def letterXi (s : ℤˣ × Fin r) (o : Option (DimSeq r)) : (twoStep s o).1 :=
  xi ((if s.1 = 1 then o else signedStep s o).getD emptySeq) s.2

/-- The line of `s` carrying `d.1` dots, with the bubble diagram `d.2` in the region to its right.
See more: Khovanov–Lauda III, §5.2.3, unnumbered.
Catalogue: qt-not-graphical-calculus-for-the-bimodule-h-k-i-coloured-oriented. -/
def letterDiagram (s : ℤˣ × Fin r) (o : Option (DimSeq r))
    (d : ℕ × MvPolynomial (BubbleLabel r) ℚ) : (twoStep s o).1 :=
  letterXi s o ^ d.1 * (twoStep s o).2.2 (bubbleEval _ d.2)

/-- The diagram of parallel lines coloured `i₁, …, i_m` (oriented by the signs) in `H_k^i`: line
`α` carries `(d α).1` dots and region `α` to its right the bubbles `(d α).2` (missing entries:
none).
See more: Khovanov–Lauda III, §5.2.3, unnumbered.
Catalogue: qt-not-graphical-calculus-for-the-bimodule-h-k-i-coloured-oriented. -/
def strandDiagram (k : DimSeq r) : (i : QuantumGroup.SignedSequence (Fin r)) →
    List (ℕ × MvPolynomial (BubbleLabel r) ℚ) → (iterated k i).1
  | [], d => bubbleEval k (d.headD (0, 1)).2
  | [s], d => letterDiagram s (some k) (d.headD (0, 1))
  | s :: s' :: t, d =>
    letI := (twoStep s (signedAction (s' :: t) k)).2.2.toAlgebra
    letI := (iterated k (s' :: t)).2.1.toAlgebra
    (letterDiagram s (signedAction (s' :: t) k) (d.headD (0, 1)) ⊗ₜ
        strandDiagram k (s' :: t) d.tail :
      (twoStep s (signedAction (s' :: t) k)).1 ⊗[RingOf (signedAction (s' :: t) k)]
        (iterated k (s' :: t)).1)

end NStepFlag
