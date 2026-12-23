import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Roots

/-!
# Extending a reduced word to one of the longest element

In finite type every simple reflection begins some reduced word of the longest element.
-/

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- In finite type some reduced word of the longest element begins with a given letter. -/
theorem IsFiniteType.exists_isLongestWord_cons (hD : D.IsFiniteType) (i : I) :
    ∃ w : List I, D.IsLongestWord (i :: w) := by
  classical
  have hs : D.IsReducedWord [i] := fun v hv ↦ by
    by_contra hlt
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_singleton, not_le] at hlt; omega)
    have h := LinearEquiv.congr_fun hv (Finsupp.single i 1)
    rw [wordProd_nil, wordProd_cons, wordProd_nil, mul_one, simpleReflection_single_self] at h
    exact absurd (DFunLike.congr_fun h i) (by simp)
  let P : ℕ → Prop := fun n ↦ ∃ w : List I, D.IsReducedWord (i :: w) ∧ w.length = n
  have hb : ∀ n, P n → n ≤ D.positiveRoots.ncard := fun n ⟨w, hw, hn⟩ ↦ by
    have := hw.length_le_ncard_positiveRoots hD
    simp only [List.length_cons] at this
    omega
  obtain ⟨w, hw, hn⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le D.positiveRoots.ncard)
    ⟨[], hs, rfl⟩
  refine ⟨w, hD.isLongestWord_of_forall_not_isReducedWord hw fun j hj ↦ ?_⟩
  have hP : P (w.length + 1) := ⟨w ++ [j], hj, by simp⟩
  have := Nat.le_findGreatest (hb _ hP) hP
  omega

end Canon.CartanDatum
