import Canon.RepresentationTheory.Modular.Alcove.Sanity
import Canon.RepresentationTheory.Modular.Alcove.Widening.RecoversSource

namespace AlcoveSanity
open RootPairing

/-- Off the source's regime `p > h`: for every root pairing over
an ordered field with a positive root, at `p = 0` the tested point `(λ + ρ)/0` is `0`, which lies
in no alcove box, so `Alc_P` is empty for every admissible weight lattice `Λ` and every `L`.
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
theorem parabolicAlcovesTied_zero_level {ι M N K : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Module K M] [Module K N]
    {P : RootPairing ι K M N} (b : P.Base) (α : ι) (hα : b.IsPos α) (Λ : AddSubgroup M)
    (L : Set ι) : ∀ hΛ, b.parabolicAlcovesTied 0 Λ hΛ L = ∅ := by
  intro hΛ
  refine Set.eq_empty_of_forall_notMem fun A hA => ?_
  obtain ⟨n, rfl, l, -, -, hx⟩ := hA
  have h := hx α hα
  rw [Nat.cast_zero, inv_zero, zero_smul, map_zero] at h
  have h1 : n α < 0 := by exact_mod_cast h.1
  have h2 : ((-1 : ℤ) : K) < n α := by push_cast; linarith [h.2]
  have h3 : -1 < n α := by exact_mod_cast h2
  omega

/-- For `SL₂` at the weight lattice `ℤ`, `L = ∅`, `Alc_B` is empty at `p = 0`, and at `p = 3`
(the source's `p > h = 2`) it holds the fundamental
alcove `(0, 1)` (`λ = 0`, `ρ/3 = 1/3`).
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
theorem parabolicAlcovesTied_sl2_zero_level :
    ∀ hΛ, (sl2Base ℚ).parabolicAlcovesTied 0 latticeZ hΛ ∅ = ∅ ∧
      (sl2Base ℚ).fundamentalAlcove ∈ (sl2Base ℚ).parabolicAlcovesTied 3 latticeZ hΛ ∅ := by
  intro hΛ
  refine ⟨parabolicAlcovesTied_zero_level (sl2Base ℚ) 1 (sl2Base_isPos_one ℚ) latticeZ ∅ hΛ, ?_⟩
  refine ⟨0, alcove_zero_sl2.symm, 0, zero_mem _, fun _ h => h.elim, ?_⟩
  rw [mem_fundamentalAlcove_sl2, sl2_rho]
  norm_num

end AlcoveSanity
