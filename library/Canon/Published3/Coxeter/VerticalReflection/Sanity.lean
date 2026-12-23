import Canon.GarsideBaxter.CoxeterInterval.Sanity
import Canon.Lemmas.Links3.Coxeter.VerticalSequence
import Canon.Published3.Coxeter.VerticalReflection

/-!
# Tests for the inversion sequence of a periodic word

* The values for the letters of the word, and the shift by a conjugation.
* All terms are reflections; for a Coxeter element they lie below it in the absolute order.
* In the infinite dihedral group, the affine group of rank two, they are all the reflections, each
  once.
* For a Coxeter element of an irreducible affine Coxeter group they are distinct, and they are the
  vertical reflections: those whose hyperplanes no power of the Coxeter element preserves.
-/

namespace Published3.Coxeter.VerticalReflectionSanity

open DihedralGroup GarsideBaxter GarsideBaxter.CoxeterIntervalSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The term of the `i`-th letter is the conjugate of it by the letters before. -/
theorem periodicInvSeq_natCast {l : List B} {i : ℕ} (hi : i < l.length) :
    periodicInvSeq cs l i =
      cs.wordProd (l.take i) * cs.simple l[i] * (cs.wordProd (l.take i))⁻¹ := by
  have h0 : (i : ℤ) / l.length = 0 := Int.ediv_eq_zero_of_lt (by lia) (by lia)
  have h1 : (i : ℤ) % l.length = i := Int.emod_eq_of_lt (by lia) (by lia)
  rw [periodicInvSeq, h0, h1, Int.toNat_natCast, List.getD_eq_getElem _ _ (by simpa using hi),
    cs.getElem_leftInvSeq _ _ hi]
  simp

/-- Conjugation by the product of the word shifts the index by the number of letters. -/
theorem periodicInvSeq_add_length {l : List B} (hl : l ≠ []) (k : ℤ) :
    periodicInvSeq cs l (k + l.length) =
      cs.wordProd l * periodicInvSeq cs l k * (cs.wordProd l)⁻¹ := by
  have hn : (l.length : ℤ) ≠ 0 := by simpa using hl
  rw [periodicInvSeq, periodicInvSeq, Int.add_ediv_of_dvd_right (dvd_refl _),
    Int.ediv_self hn, Int.add_emod_right, add_comm, zpow_one_add]
  group

/-- Conjugation by a power of the product of the word. -/
theorem pow_mul_periodicInvSeq {l : List B} (hl : l ≠ []) (m : ℕ) (k : ℤ) :
    cs.wordProd l ^ m * periodicInvSeq cs l k =
      periodicInvSeq cs l (k + m * l.length) * cs.wordProd l ^ m := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc]
    have h := periodicInvSeq_add_length cs hl (k + m * l.length)
    rw [eq_mul_inv_iff_mul_eq] at h
    rw [← h, mul_assoc]
    congr 2
    push_cast
    ring

/-- All terms are conjugate to those of the letters. -/
theorem exists_eq_conj {l : List B} (hl : l ≠ []) (k : ℤ) : ∃ (i : ℕ) (g : W), i < l.length ∧
    Commute g (cs.wordProd l) ∧
      periodicInvSeq cs l k = g * (cs.leftInvSeq l).getD i 1 * g⁻¹ := by
  have hn : (0 : ℤ) < l.length := by simpa [List.length_pos_iff] using hl
  have h0 := Int.emod_nonneg k hn.ne'
  have h1 := Int.emod_lt_of_pos k hn
  exact ⟨_, _, by lia, (Commute.refl _).zpow_left _, rfl⟩

/-- The terms are reflections. -/
theorem isReflection {l : List B} (hl : l ≠ []) (k : ℤ) :
    cs.IsReflection (periodicInvSeq cs l k) := by
  obtain ⟨i, g, hi, -, h⟩ := exists_eq_conj cs hl k
  have hi' : i < (cs.leftInvSeq l).length := by simpa
  rw [h, List.getD_eq_getElem _ _ hi']
  exact (cs.isReflection_of_mem_leftInvSeq l (List.getElem_mem hi')).conj _

/-- For a word without repeated letters the terms lie below the product in the absolute order. -/
theorem mem_reflectionInterval [Finite B] {l : List B} (hl : l.Nodup) (hne : l ≠ []) (k : ℤ) :
    periodicInvSeq cs l k ∈ reflectionInterval cs (cs.wordProd l) := by
  have ht := isReflection cs hne k
  obtain ⟨i, g, hi, hg, h⟩ := exists_eq_conj cs hne k
  have h1 : (periodicInvSeq cs l k)⁻¹ * cs.wordProd l =
      g * cs.wordProd (l.eraseIdx i) * g⁻¹ := by
    rw [ht.inv, h, ← cs.getD_leftInvSeq_mul_wordProd]
    simp only [mul_assoc, hg.inv_left.eq]
  rw [GarsideBaxter.mem_reflectionInterval, h1, reflectionLength_conj,
    reflectionLength_of_isReflection cs ht, reflectionLength_wordProd cs hl,
    reflectionLength_wordProd cs (hl.eraseIdx i), List.length_eraseIdx_of_lt hi]
  lia

/-- In the infinite dihedral group the terms are all the reflections. -/
theorem infiniteDihedral_eq (k : ℤ) :
    periodicInvSeq infiniteDihedral [0, 1] k = sr (-k : ℤ) := by
  have h0 : infiniteDihedral.simple 0 = sr 0 := infiniteDihedral_simple 0
  have h1 : infiniteDihedral.simple 1 = sr 1 := infiniteDihedral_simple 1
  have hc : infiniteDihedral.wordProd [0, 1] = r 1 := by
    simp [CoxeterSystem.wordProd_cons, h0, h1]
  have hk := congrArg (Int.cast (R := ZMod 0)) (Int.emod_add_mul_ediv k 2)
  have h2 : periodicInvSeq infiniteDihedral [0, 1] k = r (k / 2 : ℤ) *
      (infiniteDihedral.leftInvSeq [0, 1]).getD (k % 2).toNat 1 * (r (k / 2 : ℤ))⁻¹ := by
    rw [periodicInvSeq, hc, r_one_zpow]
    rfl
  rw [h2]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · push_cast [h] at hk
    simp only [h, h0, CoxeterSystem.leftInvSeq, Int.toNat_zero, List.getD_cons_zero, r_mul_sr,
      inv_r, sr_mul_r]
    congr 1
    push_cast
    linear_combination -hk
  · push_cast [h] at hk
    simp only [h, h0, h1, CoxeterSystem.leftInvSeq, Int.toNat_one, List.getD_cons_succ,
      List.getD_cons_zero, List.map_cons, MulAut.conj_apply, r_mul_sr, inv_r, sr_mul_r, inv_sr,
      sr_mul_sr]
    congr 1
    push_cast
    linear_combination -hk

/-- For a Coxeter element of an irreducible affine Coxeter group the terms are distinct. -/
theorem injective [Fintype B] [DecidableEq B] (hM : M.IsIrreducibleAffine) {l : List B}
    (hl : l.Nodup) (hmem : ∀ b, b ∈ l) :
    Function.Injective (periodicInvSeq M.toCoxeterSystem l) := by
  obtain ⟨b⟩ := hM.1.nonempty
  exact Links.VerticalSequence.injective (fun _ hi => periodicInvSeq_natCast _ hi)
    (periodicInvSeq_add_length _ (List.ne_nil_of_mem (hmem b))) hM hl hmem

/-- **Vertical reflections.**  For a Coxeter element of an irreducible affine Coxeter group the
terms are the reflections that commute with no power of it. -/
theorem exists_eq_iff [Fintype B] [DecidableEq B] (hM : M.IsIrreducibleAffine) {l : List B}
    (hl : l.Nodup) (hmem : ∀ b, b ∈ l) {t : M.Group} (ht : M.toCoxeterSystem.IsReflection t) :
    (∃ k, periodicInvSeq M.toCoxeterSystem l k = t) ↔
      ∀ m : ℕ, 0 < m → ¬ Commute (M.toCoxeterSystem.wordProd l ^ m) t := by
  obtain ⟨b⟩ := hM.1.nonempty
  have hne := List.ne_nil_of_mem (hmem b)
  constructor
  · rintro ⟨k, rfl⟩ m hm h
    have h1 := pow_mul_periodicInvSeq M.toCoxeterSystem hne m k
    rw [h.eq, mul_left_inj] at h1
    have h2 := injective hM hl hmem h1
    simp [hne, hm.ne'] at h2
  · intro h
    by_contra! hk
    obtain ⟨m, hm, hc⟩ := Links.VerticalSequence.exists_commute
      (fun _ hi => periodicInvSeq_natCast _ hi) (periodicInvSeq_add_length _ hne)
      hM hl hmem ht hk
    exact h m hm hc

end Published3.Coxeter.VerticalReflectionSanity
