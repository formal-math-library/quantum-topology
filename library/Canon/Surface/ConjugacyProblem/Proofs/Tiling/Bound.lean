/-
A computable bound on conjugators in all surface groups.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Decider.Correct
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.CyclicCover
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Lengths

/-!
# A computable bound on conjugators

In genus 2 a conjugator of two conjugate elements is linearly short up to a power of the first,
with some constant.  The cyclic covering carries this to every genus with a bound computable in the
genus and the lengths.  An element which moves two generators of different exponent sums boundedly
is then short itself, as the two powers are.

## Main results

* `NormalSurfaces.Conjugacy.exists_conjugatorBound`: the bound of `ConjugatorBound`.

This file contains lemmas and auxiliary definitions only.
-/

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open scoped commutatorElement

namespace NormalSurfaces.Conjugacy

variable {G : ℕ}

/-- The exponent sum of one letter, as a homomorphism. -/
theorem exists_exponentSum (s : Fin G × Fin 2) :
    ∃ h : SurfaceGroup G →* Multiplicative ℤ,
      ∀ t, h (PresentedGroup.of t) = Multiplicative.ofAdd (if t = s then 1 else 0) := by
  have hrel : ∀ r ∈ ({Canon.SurfaceWord.orientableWord G} : Set (FreeGroup (Fin G × Fin 2))),
      FreeGroup.lift (fun t => Multiplicative.ofAdd (if t = s then (1 : ℤ) else 0)) r = 1 := by
    rintro r rfl
    simp only [Canon.SurfaceWord.orientableWord]
    rw [map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    simp [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  exact ⟨PresentedGroup.toGroup hrel, fun t => PresentedGroup.toGroup.of hrel⟩

/-- A power of one letter times a power of another is no shorter than the first exponent. -/
theorem natAbs_le_of_hasLengthLE {s s' : Fin G × Fin 2} (hs : s' ≠ s) {k l : ℤ} {N : ℕ}
    (h : HasLengthLE (PresentedGroup.of s ^ k * PresentedGroup.of s' ^ l : SurfaceGroup G) N) :
    k.natAbs ≤ N := by
  obtain ⟨f, hf⟩ := exists_exponentSum s
  have key : ∀ w : List ((Fin G × Fin 2) × Bool),
      (f (PresentedGroup.mk _ (FreeGroup.mk w))).toAdd.natAbs ≤ w.length := by
    intro w
    induction w with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons a w ih =>
      rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, toAdd_mul]
      refine (Int.natAbs_add_le _ _).trans ?_
      have ha : (f (PresentedGroup.mk _ (FreeGroup.mk [a]))).toAdd.natAbs ≤ 1 := by
        obtain ⟨t, _ | _⟩ := a
        · rw [show FreeGroup.mk [(t, false)] = (FreeGroup.of t)⁻¹ from rfl, map_inv, map_inv]
          show (f (PresentedGroup.of t))⁻¹.toAdd.natAbs ≤ 1
          rw [hf]
          split_ifs <;> simp
        · show (f (PresentedGroup.of t)).toAdd.natAbs ≤ 1
          rw [hf]
          split_ifs <;> simp
      rw [List.length_append, List.length_singleton]
      omega
  obtain ⟨w, hw, e⟩ := h
  have := key w
  rw [e, map_mul, map_zpow, map_zpow, hf, hf, if_pos rfl, if_neg hs] at this
  simp at this
  omega

/-- **The bound.**  Some computable function bounds conjugators. -/
theorem exists_conjugatorBound : ∃ β : ℕ → ℕ → ℕ, Computable₂ β ∧ ConjugatorBound β := by
  obtain ⟨K, hK⟩ := exists_genusTwo_conjugator
  refine ⟨fun G M => 3 * (4 * G * (K * (2 * G * (M + 1)) + K)), ?_, fun G hG M => ?_⟩
  · have hp : Primrec fun q : ℕ × ℕ => 3 * (4 * q.1 * (K * (2 * q.1 * (q.2 + 1)) + K)) :=
      Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const K) (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
          (Primrec.succ.comp Primrec.snd))) (Primrec.const K)))
    exact hp.to_comp.to₂
  obtain ⟨m, rfl⟩ : ∃ m, G = m + 1 := ⟨G - 1, by omega⟩
  have hm : 0 < m := by omega
  set B := 4 * (m + 1) * (K * (2 * (m + 1) * (M + 1)) + K) with hB
  -- conjugators up to powers, through genus 2
  have hclass : ∀ c z : SurfaceGroup (m + 1), c ≠ 1 → HasLengthLE c (M + 1) →
      HasLengthLE (z * c * z⁻¹) (M + 1) → ∃ k : ℤ, HasLengthLE (z * c ^ k) B := by
    intro c z hc hcM hdM
    have hbig : (2 * m + 1) * (M + 1) ≤ 2 * (m + 1) * (M + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    obtain ⟨k, hk⟩ := hK (toGenusTwo m c) (toGenusTwo m z) _
      (fun e => hc (toGenusTwo_injective hm (by rw [e, map_one])))
      ((hasLengthLE_toGenusTwo hcM).mono hbig)
      (by simpa only [map_mul, map_inv] using (hasLengthLE_toGenusTwo hdM).mono hbig)
    rw [← map_zpow, ← map_mul] at hk
    exact ⟨k, (hasLengthLE_of_toGenusTwo hm hk).mono (Nat.mul_le_mul_right _ (by omega))⟩
  refine ⟨fun z hz => ?_, fun c d hcM hdM hcd => ?_⟩
  · -- two letters, each known up to a power
    let s : Fin (m + 1) × Fin 2 := (0, 0)
    let s' : Fin (m + 1) × Fin 2 := (0, 1)
    have hne : ∀ t : Fin (m + 1) × Fin 2, (PresentedGroup.of t : SurfaceGroup (m + 1)) ≠ 1 :=
      fun t e => by
        obtain ⟨f, hf⟩ := exists_exponentSum t
        have := hf t
        rw [e, map_one, if_pos rfl] at this
        exact absurd (congrArg Multiplicative.toAdd this) (by simp)
    have hone : ∀ t, HasLengthLE (PresentedGroup.of t : SurfaceGroup (m + 1)) (M + 1) := fun t =>
      (hasLengthLE_of t).mono (by omega)
    obtain ⟨k, hk⟩ := hclass _ z (hne s) (hone s) ((hz s).mono (Nat.le_succ M))
    obtain ⟨l, hl⟩ := hclass _ z (hne s') (hone s') ((hz s').mono (Nat.le_succ M))
    have hkl : k.natAbs ≤ B + B := by
      have h2 := hk.inv.mul hl
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← zpow_neg] at h2
      simpa using natAbs_le_of_hasLengthLE (k := -k) (l := l) (s := s) (s' := s')
        (by simp [s, s']) h2
    have h3 := hk.mul (((hasLengthLE_of s).zpow (-k)))
    rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at h3
    exact h3.mono (by rw [Int.natAbs_neg]; show B + k.natAbs * 1 ≤ 3 * B; omega)
  · obtain ⟨z, hz⟩ := isConj_iff.1 hcd
    by_cases hc : c = 1
    · exact ⟨1, hasLengthLE_one _, by rw [← hz, hc]; group⟩
    obtain ⟨k, hk⟩ := hclass c z hc (hcM.mono (Nat.le_succ M))
      ((hz ▸ hdM).mono (Nat.le_succ M))
    refine ⟨z * c ^ k, hk.mono (by show B ≤ 3 * B; omega), ?_⟩
    rw [← hz]
    group

end NormalSurfaces.Conjugacy
