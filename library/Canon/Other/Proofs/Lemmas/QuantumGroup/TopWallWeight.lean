import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Bounds
import Canon.Other.Proofs.Lemmas.QuantumGroup.CoxeterIdentity
import Canon.Other.Proofs.Lemmas.QuantumGroup.DiagramMarks

/-!
# A weight on the top wall of the fundamental alcove

For a simple datum the coefficients of the coroot of the highest short root sum to `h - 1`, for
`h` the Coxeter number, and those of the highest root to `h^∨ - 1`. Either one of them is one, or
they include a two and a three and have an odd sum. So the top wall of the fundamental alcove
carries a strictly dominant weight at every level at which zero is in the alcove, with one
exception: `E₈` and `ℓ = h = 30`.

## Main results

* `Canon.CartanDatum.IsSimple.exists_topWallWeight_of_lt`
* `Canon.CartanDatum.IsSimple.exists_topWallWeight_of_odd`
* `Canon.CartanDatum.IsSimple.exists_alcoveWallWeight_or_E8`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I} {φ θ ψ : I →₀ ℤ} {c : ℕ}

/-- A coefficient of the coroot of a root of squared length `2 c`. -/
private def mark (D : CartanDatum I) (ψ : I →₀ ℤ) (c : ℕ) (k : I) : ℤ :=
  ψ k * D.d k / c

/-- A dominant positive root with half its squared length. -/
private structure IsWallRoot (D : CartanDatum I) (ψ : I →₀ ℤ) (c : ℕ) : Prop where
  mem : ψ ∈ D.positiveRoots
  dominant : ∀ i, 0 ≤ D.rootLattice.coroot i ψ
  form_self : D.form ψ ψ = 2 * c

private lemma IsSimple.isWallRoot_highestShortRoot (h : D.IsSimple)
    (hφ : D.IsHighestShortRoot φ) : IsWallRoot D φ D.symmetriserGcd :=
  ⟨hφ.mem_positiveRoots, hφ.coroot_nonneg h.1, h.form_highestShortRoot hφ⟩

private lemma IsSimple.isWallRoot_highestRoot (h : D.IsSimple) (hθ : D.IsHighestRoot θ) :
    IsWallRoot D θ (D.lacingNumber * D.symmetriserGcd) := by
  obtain ⟨φ, hφ⟩ := h.exists_isHighestShortRoot
  refine ⟨hθ.1, hθ.coroot_nonneg h.1, ?_⟩
  rw [h.form_highestRoot hθ hφ, h.form_highestShortRoot hφ]
  push_cast
  ring

namespace IsWallRoot

variable (hψ : IsWallRoot D ψ c)
include hψ

omit [Fintype I] in
private lemma pos (h : D.IsFiniteType) : (0 : ℤ) < c := by
  have := h.form_self_pos hψ.mem
  rw [hψ.form_self] at this
  linarith

omit [Fintype I] in
private lemma dvd (k : I) : (c : ℤ) ∣ ψ k * D.d k := by
  obtain ⟨⟨g, hg, j, hgj⟩, -⟩ := hψ.mem
  have e := hψ.form_self
  rw [← hgj, D.form_of_mem_weylGroup hg, form_single, dot_self, one_mul, one_mul] at e
  rw [← mul_left_cancel₀ two_ne_zero e, ← hgj]
  exact D.dvd_apply_mul_of_mem_weylGroup hg j k

omit [Fintype I] in
private lemma mul_mark (k : I) : (c : ℤ) * mark D ψ c k = ψ k * D.d k :=
  Int.mul_ediv_cancel' (hψ.dvd k)

omit [Fintype I] in
private lemma mark_pos (h : D.IsSimple) (k : I) : 0 < mark D ψ c k := by
  refine pos_of_mul_pos_right (a := (c : ℤ)) ?_ (Int.natCast_nonneg c)
  rw [hψ.mul_mark]
  exact mul_pos (h.apply_pos_of_dominant hψ.mem hψ.dominant k) (by exact_mod_cast D.d_pos k)

private lemma weightPairing_eq (p : I → ℤ) :
    D.weightPairing p ψ = c * ∑ k, mark D ψ c k * p k := by
  rw [weightPairing, linearCombination_apply, sum_fintype _ _ (fun _ => by simp),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, hψ.mul_mark, smul_eq_mul]; ring

/-- The marks satisfy the equations of the extended diagram. -/
private lemma sum_a_mul_mark (k : I) :
    (c : ℤ) * ∑ l, D.a l k * mark D ψ c l = D.d k * D.rootLattice.coroot k ψ := by
  rw [show D.rootLattice.coroot k ψ = linearCombination ℤ (D.a k) ψ from rfl,
    linearCombination_apply, sum_fintype _ _ (fun _ => by simp), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_left_comm, hψ.mul_mark, smul_eq_mul]
  linear_combination ψ l * D.symmetrizable l k

/-- If no mark is one, a single node pairs with the root, to one, and its mark is two. -/
private lemma exists_node (h : D.IsSimple) (h1 : ∀ k, mark D ψ c k ≠ 1) :
    ∃ i, mark D ψ c i = 2 ∧ D.rootLattice.coroot i ψ = 1 ∧
      ∀ k ≠ i, D.rootLattice.coroot k ψ = 0 := by
  classical
  have hc := hψ.pos h.1
  have hn : ∀ k, 2 ≤ mark D ψ c k := fun k => by
    have := hψ.mark_pos h k
    have := h1 k
    omega
  set n := mark D ψ c
  set f : I → ℤ := fun k => D.rootLattice.coroot k ψ
  have hf : ∀ k, 0 ≤ f k := hψ.dominant
  have hsum : ∑ k, n k * f k = 2 := by
    refine mul_left_cancel₀ hc.ne' ?_
    rw [mul_comm _ (2 : ℤ), ← hψ.form_self, form_eq_sum_coroot,
      sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, hψ.mul_mark]; ring
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, n i * f i ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by omega)
  have hle : n i * f i ≤ 2 := hsum ▸ Finset.single_le_sum
    (f := fun k => n k * f k) (fun k _ => mul_nonneg (by linarith [hn k]) (hf k))
    (Finset.mem_univ i)
  have hfi : f i = 1 := by
    have := hn i
    have : 1 ≤ f i := by
      have := hf i
      rcases eq_or_ne (f i) 0 with e | e
      · simp [e] at hi
      · omega
    nlinarith
  have hni : n i = 2 := by rw [hfi, mul_one] at hle; have := hn i; omega
  refine ⟨i, hni, hfi, fun k hk => ?_⟩
  have hz : ∑ l ∈ Finset.univ.erase i, n l * f l = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hni, hfi] at hsum
    linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
    mul_nonneg (by linarith [hn l] : (0 : ℤ) ≤ n l) (hf l)).1 hz k (by simp [hk])
  rcases mul_eq_zero.1 this with e | e
  · linarith [hn k]
  · exact e

/-- A weight `ρ + a ω_i + b ω_j` with a given pairing: the marks allow every value at least that
of `ρ`, except the next one when none of them is one. -/
private lemma exists_weightPairing_eq {t : ℕ} (ht : ∑ k, mark D ψ c k ≤ t)
    (hm : (∃ k, mark D ψ c k = 1) ∨ (t : ℤ) ≠ ∑ k, mark D ψ c k + 1 ∧
      ∃ i j, mark D ψ c i = 2 ∧ mark D ψ c j = 3) :
    ∃ p : I → ℤ, (∀ k, 0 < p k) ∧ D.weightPairing p ψ = c * t := by
  classical
  suffices key : ∃ (i j : I) (a b : ℤ), 0 ≤ a ∧ 0 ≤ b ∧
      a * mark D ψ c i + b * mark D ψ c j = t - ∑ k, mark D ψ c k by
    obtain ⟨i, j, a, b, ha, hb, e⟩ := key
    refine ⟨fun k => 1 + (if k = i then a else 0) + (if k = j then b else 0), fun k => ?_, ?_⟩
    · dsimp only
      split_ifs <;> omega
    · rw [hψ.weightPairing_eq]
      simp only [mul_add, mul_one, mul_ite, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linear_combination (c : ℤ) * e
  rcases hm with ⟨k, hk⟩ | ⟨hne, i, j, hi, hj⟩
  · exact ⟨k, k, (t : ℤ) - ∑ k, mark D ψ c k, 0, by omega, le_rfl, by rw [hk]; ring⟩
  · set r : ℤ := (t : ℤ) - ∑ k, mark D ψ c k with hr
    exact ⟨i, j, (r - 3 * (r % 2)) / 2, r % 2, by omega, by omega, by rw [hi, hj]; omega⟩

end IsWallRoot

private lemma IsSimple.sum_mark_highestShortRoot (h : D.IsSimple) (hφ : D.IsHighestShortRoot φ) :
    ∑ k, mark D φ D.symmetriserGcd k = (D.coxeterNumber : ℤ) - 1 := by
  have hψ := h.isWallRoot_highestShortRoot hφ
  have e := h.two_mul_weightPairing_weylVector_highestShortRoot hφ
  rw [hψ.weightPairing_eq, hψ.form_self] at e
  simp only [weylVector, mul_one] at e
  refine mul_left_cancel₀ (mul_pos two_pos (hψ.pos h.1)).ne' ?_
  linarith

private lemma IsSimple.sum_mark_highestRoot (h : D.IsSimple) (hθ : D.IsHighestRoot θ) :
    ∑ k, mark D θ (D.lacingNumber * D.symmetriserGcd) k = (D.dualCoxeterNumber : ℤ) - 1 := by
  have hψ := h.isWallRoot_highestRoot hθ
  have e := IsHighestRoot.two_mul_weightPairing_weylVector hθ
  rw [hψ.weightPairing_eq, hψ.form_self] at e
  simp only [weylVector, mul_one] at e
  refine mul_left_cancel₀ (mul_pos two_pos (hψ.pos h.1)).ne' ?_
  linarith

/-- If no coefficient of the coroot is one, it is two at a node where the highest short root
pairs to one and the equations are those of a simply marked diagram. -/
private lemma IsSimple.exists_marked_node (h : D.IsSimple) (hφ : D.IsHighestShortRoot φ)
    (h1 : ∀ k, mark D φ D.symmetriserGcd k ≠ 1) :
    ∃ i, D.d i = D.symmetriserGcd ∧ mark D φ D.symmetriserGcd i = 2 ∧
      ∀ k, ∑ l, D.a l k * mark D φ D.symmetriserGcd l = @ite ℤ (k = i) (Classical.dec _) 1 0 := by
  classical
  have := h.2.1
  have hψ := h.isWallRoot_highestShortRoot hφ
  have hn : ∀ k, 2 ≤ mark D φ D.symmetriserGcd k := fun k => by
    have := hψ.mark_pos h k; have := h1 k; omega
  set n := mark D φ D.symmetriserGcd with hndef
  set f : I → ℤ := fun k => D.rootLattice.coroot k φ
  set δ : I → ℕ := fun k => D.d k / D.symmetriserGcd
  have hf : ∀ k, 0 ≤ f k := hφ.coroot_nonneg h.1
  obtain ⟨i, hni, hfi, hothers⟩ := hψ.exists_node h h1
  have hg0 : (D.symmetriserGcd : ℤ) ≠ 0 := (hψ.pos h.1).ne'
  have hδ : ∀ k, δ k * D.symmetriserGcd = D.d k := fun k =>
    Nat.div_mul_cancel (D.symmetriserGcd_dvd k)
  have hδ' : ∀ k, (δ k : ℤ) * D.symmetriserGcd = D.d k := fun k => by exact_mod_cast hδ k
  have heq : ∀ k, ∑ l, D.a l k * n l = δ k * f k := fun k => by
    refine mul_left_cancel₀ hg0 ?_
    rw [hndef, hψ.sum_a_mul_mark, ← hδ' k]
    ring
  have hδpos : ∀ k, 1 ≤ δ k := fun k =>
    Nat.div_pos (Nat.le_of_dvd (D.d_pos k) (D.symmetriserGcd_dvd k)) D.symmetriserGcd_pos
  suffices hδi : δ i = 1 by
    refine ⟨i, by rw [← hδ i, hδi, one_mul], hni, fun k => ?_⟩
    rw [heq]
    rcases eq_or_ne k i with rfl | hk
    · simp [hδi, f, hfi]
    · simp [hk, f, hothers k hk]
  by_contra hne
  -- otherwise all symmetrisers would be those of the long roots
  have hδi : δ i = 2 := by
    have e : φ i * (δ i : ℤ) = 2 := by
      refine mul_left_cancel₀ hg0 ?_
      rw [← hni, hψ.mul_mark, ← hδ' i]
      ring
    have h2 : (δ i : ℤ) ∣ 2 := ⟨φ i, by rw [← e]; ring⟩
    have h3 : δ i ∣ 2 := by exact_mod_cast h2
    exact ((Nat.dvd_prime Nat.prime_two).1 h3).resolve_left hne
  have htwo : ∀ k, δ k = 1 ∨ δ k = 2 := by
    have key : ∀ k, δ k = 1 ∨ δ k = D.lacingNumber := fun k => by
      rcases h.d_eq_or_eq k with e | e
      · exact .inl (Nat.eq_of_mul_eq_mul_right D.symmetriserGcd_pos (by rw [hδ, e, one_mul]))
      · exact .inr (Nat.eq_of_mul_eq_mul_right D.symmetriserGcd_pos (by rw [hδ, e]))
    intro k
    have := key i
    have := key k
    omega
  set T : Set I := {k | δ k = 2 ∧ n k = 2 ∧
    (k = i ∨ ∃ l, l ≠ k ∧ D.a l k ≠ 0 ∧ δ l = 2 ∧ n l = 2)}
  have hT : T = Set.univ := by
    by_contra hT
    obtain ⟨k, ⟨hδk, hnk, hwit⟩, u, huT, hau⟩ := h.2.2 T ⟨i, hδi, hni, .inl rfl⟩ hT
    have huk : u ≠ k := fun e => huT (e ▸ ⟨hδk, hnk, hwit⟩)
    have hauk : D.a u k ≠ 0 := fun e => hau (D.a_eq_zero_symm e)
    have hnbr : ∀ l, l ≠ k → 0 ≤ -D.a l k * n l := fun l hl =>
      mul_nonneg (neg_nonneg.2 (D.a_nonpos hl)) (by linarith [hn l])
    have htot : ∑ l ∈ Finset.univ.erase k, -D.a l k * n l + (δ k : ℤ) * f k = 4 := by
      have e := heq k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), D.a_self, hnk] at e
      simp only [neg_mul, Finset.sum_neg_distrib]
      linarith
    have hle2 : -D.a u k * n u ≤ 2 ∨ (δ u = 2 ∧ n u = 2) := by
      rcases hwit with rfl | ⟨l, hlk, hal, hδl, hnl⟩
      · rw [hδi, show f k = 1 from hfi] at htot
        have := Finset.single_le_sum (f := fun l => -D.a l k * n l)
          (fun l hl => hnbr l (Finset.ne_of_mem_erase hl))
          (Finset.mem_erase.2 ⟨huk, Finset.mem_univ u⟩)
        exact .inl (by push_cast at htot; linarith)
      · rcases eq_or_ne u l with e | e
        · exact .inr ⟨e ▸ hδl, e ▸ hnl⟩
        have := Finset.add_le_sum (f := fun l => -D.a l k * n l)
          (fun l hl => hnbr l (Finset.ne_of_mem_erase hl))
          (Finset.mem_erase.2 ⟨huk, Finset.mem_univ u⟩)
          (Finset.mem_erase.2 ⟨hlk, Finset.mem_univ l⟩) e
        have h2 : 2 ≤ -D.a l k * n l := by
          have := D.a_nonpos hlk
          rw [hnl]; omega
        have : 0 ≤ (δ k : ℤ) * f k := mul_nonneg (Int.natCast_nonneg _) (hf k)
        exact .inl (by linarith)
    rcases htwo u with hδu | hδu
    · rcases hle2 with hle2 | ⟨e, -⟩
      · have e : D.a u k = 2 * D.a k u := by
          refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (D.d_pos u).ne' : (D.d u : ℤ) ≠ 0) ?_
          have hd : D.d k = 2 * D.d u := by rw [← hδ k, ← hδ u, hδk, hδu, one_mul]
          rw [D.symmetrizable u k, hd]
          push_cast
          ring
        have h4 : 2 ≤ -D.a u k := by have := D.a_nonpos huk.symm; omega
        nlinarith [hn u]
      · omega
    · refine huT ⟨hδu, ?_, .inr ⟨k, huk.symm, hau, hδk, hnk⟩⟩
      rcases hle2 with hle2 | ⟨-, e⟩
      · have : D.a u k ≤ -1 := by have := D.a_nonpos huk; omega
        nlinarith [hn u]
      · exact e
  obtain ⟨j, hj⟩ := exists_form_eq_two_mul_d hφ.mem_positiveRoots
  rw [h.form_highestShortRoot hφ] at hj
  have hj' : D.d j = D.symmetriserGcd := by omega
  have h2 : δ j = 2 := (Set.eq_univ_iff_forall.1 hT j).1
  have := hδ j
  rw [h2, hj'] at this
  have := D.symmetriserGcd_pos
  omega

/-- The coefficients of the coroot of the highest short root: one is one, or there are a two and a
three, the sum is odd, and one more is a multiple of the lacing number. -/
private lemma IsSimple.mark_cases (h : D.IsSimple) (hφ : D.IsHighestShortRoot φ) :
    (∃ k, mark D φ D.symmetriserGcd k = 1) ∨
      (∃ i j, mark D φ D.symmetriserGcd i = 2 ∧ mark D φ D.symmetriserGcd j = 3) ∧
        Odd (∑ k, mark D φ D.symmetriserGcd k) ∧
        (D.lacingNumber : ℤ) ∣ ∑ k, mark D φ D.symmetriserGcd k + 1 := by
  classical
  rcases exists_or_forall_not fun k => mark D φ D.symmetriserGcd k = 1 with h1 | h1
  · exact .inl h1
  have hψ := h.isWallRoot_highestShortRoot hφ
  obtain ⟨i, -, hi, heq⟩ := h.exists_marked_node hφ h1
  obtain ⟨⟨j, hj⟩, hsum⟩ := DiagramMarks.exists_eq_three_and_classification (a := D.a) (d := D.d)
    (i := i) D.a_self D.a_nonpos D.a_eq_zero_symm h.2.2 D.d_pos D.symmetrizable
    (fun k => by have := hψ.mark_pos h k; have := h1 k; omega) hi
    (fun k => (heq k).trans (by congr))
  have hd := h.lacingNumber_le_three
  have hd0 : 0 < D.lacingNumber := by
    obtain ⟨θ, hθ⟩ := h.exists_isHighestRoot
    have := (h.isWallRoot_highestRoot hθ).pos h.1
    exact Nat.pos_of_mul_pos_right (by exact_mod_cast this)
  have hs : ∑ k, mark D φ D.symmetriserGcd k = 5 ∨ ∑ k, mark D φ D.symmetriserGcd k = 11 ∨
      ∑ k, mark D φ D.symmetriserGcd k = 29 := by
    rcases hsum with ⟨-, e | e⟩ | ⟨e, -⟩ <;> simp [e]
  refine .inr ⟨⟨i, j, hi, hj⟩, ?_, ?_⟩
  · rcases hs with e | e | e <;> rw [e] <;> decide
  · rcases (show D.lacingNumber = 1 ∨ D.lacingNumber = 2 ∨ D.lacingNumber = 3 by
    omega) with q | q | q
      <;> rcases hs with e | e | e <;> rw [q, e] <;> norm_num

/-- The coefficients of the coroot of the highest root: one is one, or the datum is `E₈`. -/
private lemma IsSimple.mark_cases_highestRoot (h : D.IsSimple) (hθ : D.IsHighestRoot θ) :
    (∃ k, mark D θ (D.lacingNumber * D.symmetriserGcd) k = 1) ∨
      (∃ i j, mark D θ (D.lacingNumber * D.symmetriserGcd) i = 2 ∧
        mark D θ (D.lacingNumber * D.symmetriserGcd) j = 3) ∧
        ∑ k, mark D θ (D.lacingNumber * D.symmetriserGcd) k = 29 ∧ D.lacingNumber = 1 ∧
        ∃ e : I ≃ Fin 8, ∀ k l, D.a k l = CartanMatrix.E₈ (e k) (e l) := by
  classical
  set c := D.lacingNumber * D.symmetriserGcd with hc
  rcases exists_or_forall_not fun k => mark D θ c k = 1 with h1 | h1
  · exact .inl h1
  have := h.2.1
  have hψ := h.isWallRoot_highestRoot hθ
  rw [← hc] at hψ
  obtain ⟨i, hi, hfi, hothers⟩ := hψ.exists_node h h1
  have hc0 := hψ.pos h.1
  have hlac : 0 < D.lacingNumber := Nat.pos_of_mul_pos_right (by exact_mod_cast hc0 : 0 < c)
  have hle : ∀ k, D.d k ≤ c := fun k => by
    rcases h.d_eq_or_eq k with e | e <;> rw [e]
    exact Nat.le_mul_of_pos_left _ hlac
  have hdi : D.d i = c := by
    refine le_antisymm (hle i) (Nat.le_of_dvd (D.d_pos i) (Int.natCast_dvd_natCast.1 ?_))
    have := hψ.sum_a_mul_mark i
    rw [hfi, mul_one] at this
    exact Dvd.intro _ this
  have heq : ∀ k, ∑ l, D.a l k * mark D θ c l = if k = i then 1 else 0 := fun k => by
    refine mul_left_cancel₀ hc0.ne' ?_
    rw [hψ.sum_a_mul_mark]
    rcases eq_or_ne k i with rfl | hk
    · rw [hfi, hdi, if_pos rfl]
    · rw [hothers k hk, if_neg hk, mul_zero, mul_zero]
  obtain ⟨⟨j, hj⟩, hsum⟩ := DiagramMarks.exists_eq_three_and_classification (a := D.a) (d := D.d)
    (i := i) D.a_self D.a_nonpos D.a_eq_zero_symm h.2.2 D.d_pos D.symmetrizable
    (fun k => by have := hψ.mark_pos h k; have := h1 k; omega) hi heq
  rcases hsum with ⟨⟨k, hk⟩, -⟩ | ⟨e, f, hf⟩
  · exact absurd (hle k) (by omega)
  refine .inr ⟨⟨i, j, hi, hj⟩, e, ?_, f, hf⟩
  refine IsGreatest.csSup_eq ⟨Set.mem_insert _ _, ?_⟩
  rintro m (rfl | ⟨p, q, hne, rfl⟩)
  · exact le_rfl
  rw [hf]
  revert hne
  rw [← f.injective.ne_iff]
  generalize f p = x
  generalize f q = y
  revert x y
  decide

/-- Above the Coxeter number the top wall `⟨x, φ^∨⟩ = ℓ` of a simple datum carries a strictly
dominant weight. -/
theorem IsSimple.exists_topWallWeight_of_lt (h : D.IsSimple) {ℓ : ℕ} (hℓ : D.coxeterNumber < ℓ) :
    ∃ p : I → ℤ, (∀ k, 0 < p k) ∧
      ∀ φ, D.IsHighestShortRoot φ → 2 * D.weightPairing p φ = ℓ * D.form φ φ := by
  obtain ⟨φ, hφ⟩ := h.exists_isHighestShortRoot
  have hψ := h.isWallRoot_highestShortRoot hφ
  have hs := h.sum_mark_highestShortRoot hφ
  obtain ⟨p, hp, hpe⟩ := hψ.exists_weightPairing_eq (t := ℓ) (by omega)
    ((h.mark_cases hφ).imp_right fun hm => ⟨by omega, hm.1⟩)
  exact ⟨p, hp, fun φ' hφ' => by rw [hφ'.unique hφ, hpe, hψ.form_self]; ring⟩

/-- At an odd level at least the Coxeter number the top wall `⟨x, φ^∨⟩ = ℓ` of a simple datum
carries a strictly dominant weight. -/
theorem IsSimple.exists_topWallWeight_of_odd (h : D.IsSimple) {ℓ : ℕ} (hodd : Odd ℓ)
    (hℓ : D.coxeterNumber ≤ ℓ) :
    ∃ p : I → ℤ, (∀ k, 0 < p k) ∧
      ∀ φ, D.IsHighestShortRoot φ → 2 * D.weightPairing p φ = ℓ * D.form φ φ := by
  obtain ⟨φ, hφ⟩ := h.exists_isHighestShortRoot
  have hψ := h.isWallRoot_highestShortRoot hφ
  have hs := h.sum_mark_highestShortRoot hφ
  obtain ⟨p, hp, hpe⟩ := hψ.exists_weightPairing_eq (t := ℓ) (by omega)
    ((h.mark_cases hφ).imp_right fun hm => ⟨fun e => by
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, -⟩ := And.intro hodd hm.2
      omega, hm.1⟩)
  exact ⟨p, hp, fun φ' hφ' => by rw [hφ'.unique hφ, hpe, hψ.form_self]; ring⟩

/-- At a level with zero in the fundamental alcove the top wall of the fundamental alcove carries a
strictly dominant weight, unless the datum is `E₈` and the level is its Coxeter number `30`. -/
theorem IsSimple.exists_alcoveWallWeight_or_E8 (h : D.IsSimple) {ℓ : ℕ}
    (hcox : ¬ D.lacingNumber ∣ ℓ → D.coxeterNumber ≤ ℓ)
    (hdual : D.lacingNumber ∣ ℓ → D.lacingNumber * D.dualCoxeterNumber ≤ ℓ) :
    (∃ p : I → ℤ, (∀ k, 0 < p k) ∧ ∀ φ θ, D.IsHighestShortRoot φ → D.IsAlcoveWallRoot ℓ θ →
        2 * D.weightPairing p θ = ℓ * D.form φ φ) ∨
      ℓ = 30 ∧ ∃ e : I ≃ Fin 8, ∀ i j, D.a i j = CartanMatrix.E₈ (e i) (e j) := by
  obtain ⟨φ, hφ⟩ := h.exists_isHighestShortRoot
  by_cases hd : D.lacingNumber ∣ ℓ
  · obtain ⟨θ, hθ⟩ := h.exists_isHighestRoot
    have hψ := h.isWallRoot_highestRoot hθ
    have hs := h.sum_mark_highestRoot hθ
    have hcase := h.mark_cases_highestRoot hθ
    have hle := hdual hd
    obtain ⟨t, rfl⟩ := hd
    have hc := hψ.pos h.1
    have hlac : 0 < D.lacingNumber := Nat.pos_of_mul_pos_right (by exact_mod_cast hc)
    have ht : D.dualCoxeterNumber ≤ t := Nat.le_of_mul_le_mul_left hle hlac
    by_cases hbad : (t : ℤ) = ∑ k, mark D θ (D.lacingNumber * D.symmetriserGcd) k + 1 ∧
        ¬ ∃ k, mark D θ (D.lacingNumber * D.symmetriserGcd) k = 1
    · obtain ⟨-, h29, h1, he⟩ := hcase.resolve_left hbad.2
      exact .inr ⟨by rw [h1, one_mul]; omega, he⟩
    refine .inl ?_
    obtain ⟨p, hp, hpe⟩ := hψ.exists_weightPairing_eq (t := t) (by omega) (by
      by_cases h1 : ∃ k, mark D θ (D.lacingNumber * D.symmetriserGcd) k = 1
      · exact .inl h1
      · exact .inr ⟨fun e => hbad ⟨e, h1⟩, (hcase.resolve_left h1).1⟩)
    refine ⟨p, hp, fun φ' θ' hφ' hθ' => ?_⟩
    rw [IsAlcoveWallRoot, if_pos (dvd_mul_right _ _)] at hθ'
    rw [IsHighestRoot.unique (θ := θ') hθ' hθ, hpe, hφ'.unique hφ, h.form_highestShortRoot hφ]
    push_cast
    ring
  · refine .inl ?_
    have hψ := h.isWallRoot_highestShortRoot hφ
    have hs := h.sum_mark_highestShortRoot hφ
    have hle := hcox hd
    obtain ⟨p, hp, hpe⟩ := hψ.exists_weightPairing_eq (t := ℓ) (by omega)
      ((h.mark_cases hφ).imp_right fun hm => ⟨fun e => hd (by
        rw [← Int.natCast_dvd_natCast, e]
        exact hm.2.2), hm.1⟩)
    refine ⟨p, hp, fun φ' θ' hφ' hθ' => ?_⟩
    rw [IsAlcoveWallRoot, if_neg hd] at hθ'
    rw [hθ'.unique hφ, hpe, hφ'.unique hφ, hψ.form_self]
    ring

end Canon.CartanDatum

end
