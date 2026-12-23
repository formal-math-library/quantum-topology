import Canon.QuantumGroup.Sl2Dot.Pieces
import Canon.Lemmas.QuantumGroup.Sl2Dot.Basic
import Canon.Lemmas.QuantumGroup.Sl2Dot.Span

/-!
# The pieces of the canonical basis of `U̇(sl₂)`: tests

The weight space condition is the equation `1_m x 1_n = x`. The element `E^(a) F^(b) 1_n` with
`n ≤ b - a` and the element `F^(b) E^(a) 1_n` with `n ≥ b - a` lie in the piece with indices
`(n + 2a - 2b, n)`, and these are all the elements of that piece. The pieces are pairwise
disjoint and their union is the canonical basis. The idempotent `1_0` lies in the piece `(0, 0)`
and in no other; `E 1_0` lies in the piece `(2, 0)` and not in the piece `(0, 2)`; zero lies in
no piece.
-/

namespace QuantumGroup.IdempotentedSl2

namespace PiecesSanity

open QuantumGroup.Sl2Dot

/-- In `Uext` the element `divEF a b n` is the product `E^(a) F^(b) 1_n`. -/
theorem incl_divEF (a b : ℕ) (n : ℤ) :
    Udot.incl (divEF a b n : Udot) = dividedPowerB qUnit E a * dividedPowerB qUnit F b * idem n :=
  rfl

/-- In `Uext` the element `divFE a b n` is the product `F^(b) E^(a) 1_n`. -/
theorem incl_divFE (a b : ℕ) (n : ℤ) :
    Udot.incl (divFE a b n : Udot) = dividedPowerB qUnit F b * dividedPowerB qUnit E a * idem n :=
  rfl

/-- No element of the canonical basis is zero. -/
theorem incl_ne_zero {x : integralForm} (hx : x ∈ canonicalBasis) : Udot.incl (x : Udot) ≠ 0 := by
  intro h
  have h0 : (x : Udot) = 0 := Udot.incl_injective (by rw [h, map_zero])
  exact linearIndepOn_canonicalBasis.ne_zero hx h0

/-- The weight space condition as an equation: an element of the integral form lies in the piece
`ₘḂₙ` exactly when it lies in the canonical basis and `1_m x 1_n = x`. -/
theorem mem_canonicalBasisPiece_iff (m n : ℤ) (x : integralForm) :
    x ∈ canonicalBasisPiece m n ↔
      x ∈ canonicalBasis ∧ idem m * Udot.incl (x : Udot) * idem n = Udot.incl (x : Udot) := by
  constructor
  · rintro ⟨hx, y, hy⟩
    refine ⟨hx, ?_⟩
    rw [hy]
    calc idem m * (idem m * Udot.incl y * idem n) * idem n
        = idem m * idem m * Udot.incl y * (idem n * idem n) := by simp only [mul_assoc]
      _ = idem m * Udot.incl y * idem n := by rw [idem_mul_idem, idem_mul_idem]
  · rintro ⟨hx, h⟩
    exact ⟨hx, (x : Udot), h.symm⟩

/-- Each piece is a part of the canonical basis. -/
theorem canonicalBasisPiece_subset (m n : ℤ) : canonicalBasisPiece m n ⊆ canonicalBasis :=
  fun _ hx => hx.1

/-- `E^(a) F^(b) 1_n`, an element of the canonical basis for `n ≤ b - a`, lies in the piece with
left index `n + 2a - 2b` and right index `n`. -/
theorem divEF_mem_canonicalBasisPiece (a b : ℕ) (n : ℤ) (h : n ≤ (b : ℤ) - a) :
    divEF a b n ∈ canonicalBasisPiece (n + 2 * a - 2 * b) n := by
  rw [mem_canonicalBasisPiece_iff]
  refine ⟨Or.inl ⟨a, b, n, h, incl_divEF a b n⟩, ?_⟩
  rw [incl_divEF]
  have h1 : dividedPowerB qUnit E a * dividedPowerB qUnit F b * idem n =
      idem (n + 2 * a - 2 * b) * (dividedPowerB qUnit E a * dividedPowerB qUnit F b) := by
    rw [mul_assoc, divPow_F_mul_idem, ← mul_assoc, divPow_E_mul_idem, mul_assoc]
    congr 2
    ring
  calc idem (n + 2 * a - 2 * b) * (dividedPowerB qUnit E a * dividedPowerB qUnit F b * idem n) * idem n
      = idem (n + 2 * a - 2 * b) * (dividedPowerB qUnit E a * dividedPowerB qUnit F b * (idem n * idem n)) := by
        simp only [mul_assoc]
    _ = idem (n + 2 * a - 2 * b) * (idem (n + 2 * a - 2 * b) * (dividedPowerB qUnit E a * dividedPowerB qUnit F b)) := by
        rw [idem_mul_idem, h1]
    _ = dividedPowerB qUnit E a * dividedPowerB qUnit F b * idem n := by
        rw [← mul_assoc, idem_mul_idem, ← h1]

/-- `F^(b) E^(a) 1_n`, an element of the canonical basis for `n ≥ b - a`, lies in the piece with
left index `n + 2a - 2b` and right index `n`. -/
theorem divFE_mem_canonicalBasisPiece (a b : ℕ) (n : ℤ) (h : n ≥ (b : ℤ) - a) :
    divFE a b n ∈ canonicalBasisPiece (n + 2 * a - 2 * b) n := by
  rw [mem_canonicalBasisPiece_iff]
  refine ⟨Or.inr ⟨a, b, n, h, incl_divFE a b n⟩, ?_⟩
  rw [incl_divFE]
  have h1 : dividedPowerB qUnit F b * dividedPowerB qUnit E a * idem n =
      idem (n + 2 * a - 2 * b) * (dividedPowerB qUnit F b * dividedPowerB qUnit E a) := by
    rw [mul_assoc, divPow_E_mul_idem, ← mul_assoc, divPow_F_mul_idem, mul_assoc]
  calc idem (n + 2 * a - 2 * b) * (dividedPowerB qUnit F b * dividedPowerB qUnit E a * idem n) * idem n
      = idem (n + 2 * a - 2 * b) * (dividedPowerB qUnit F b * dividedPowerB qUnit E a * (idem n * idem n)) := by
        simp only [mul_assoc]
    _ = idem (n + 2 * a - 2 * b) * (idem (n + 2 * a - 2 * b) * (dividedPowerB qUnit F b * dividedPowerB qUnit E a)) := by
        rw [idem_mul_idem, h1]
    _ = dividedPowerB qUnit F b * dividedPowerB qUnit E a * idem n := by
        rw [← mul_assoc, idem_mul_idem, ← h1]

/-- The pieces are pairwise disjoint. -/
theorem disjoint_canonicalBasisPiece {m n m' n' : ℤ} (h : (m, n) ≠ (m', n')) :
    Disjoint (canonicalBasisPiece m n) (canonicalBasisPiece m' n') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨hB, h1⟩ := (mem_canonicalBasisPiece_iff m n x).1 hx
  obtain ⟨-, h2⟩ := (mem_canonicalBasisPiece_iff m' n' x).1 hx'
  have h3 : Udot.incl (x : Udot) =
      idem m' * idem m * Udot.incl (x : Udot) * (idem n * idem n') := by
    nth_rewrite 1 [← h2, ← h1]
    simp only [mul_assoc]
  refine incl_ne_zero hB ?_
  rw [h3, rels.p_mul_p, rels.p_mul_p]
  by_cases hm : m' = m
  · by_cases hn : n = n'
    · exact absurd (by rw [hm, hn]) h
    · rw [if_neg hn, mul_zero]
  · rw [if_neg hm, zero_mul, zero_mul]

/-- The canonical basis is the union of its pieces. -/
theorem iUnion_canonicalBasisPiece : ⋃ m : ℤ, ⋃ n : ℤ, canonicalBasisPiece m n = canonicalBasis := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨m, n, hx⟩
    exact hx.1
  · rintro (⟨a, b, n, h, hx⟩ | ⟨a, b, n, h, hx⟩)
    · have e : x = divEF a b n := Subtype.ext (Udot.incl_injective (by rw [hx, incl_divEF]))
      exact ⟨_, n, e ▸ divEF_mem_canonicalBasisPiece a b n h⟩
    · have e : x = divFE a b n := Subtype.ext (Udot.incl_injective (by rw [hx, incl_divFE]))
      exact ⟨_, n, e ▸ divFE_mem_canonicalBasisPiece a b n h⟩

/-- The elements of the piece `ₘḂₙ`: the `E^(a) F^(b) 1_n` with `n ≤ b - a` and the
`F^(b) E^(a) 1_n` with `n ≥ b - a`, where `m = n + 2a - 2b`. -/
theorem mem_canonicalBasisPiece_iff_exists (m n : ℤ) (x : integralForm) :
    x ∈ canonicalBasisPiece m n ↔
      (∃ a b : ℕ, n ≤ (b : ℤ) - a ∧ m = n + 2 * a - 2 * b ∧ x = divEF a b n) ∨
      (∃ a b : ℕ, n ≥ (b : ℤ) - a ∧ m = n + 2 * a - 2 * b ∧ x = divFE a b n) := by
  constructor
  · intro hx
    have key : ∀ (m' n' : ℤ), x ∈ canonicalBasisPiece m' n' → m = m' ∧ n = n' := by
      intro m' n' hx'
      by_contra hne
      have hne' : (m, n) ≠ (m', n') := fun e => hne ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩
      exact Set.disjoint_left.1 (disjoint_canonicalBasisPiece hne') hx hx'
    rcases hx.1 with ⟨a, b, k, h, hxk⟩ | ⟨a, b, k, h, hxk⟩
    · have e : x = divEF a b k := Subtype.ext (Udot.incl_injective (by rw [hxk, incl_divEF]))
      obtain ⟨hm, hn⟩ := key _ k (e ▸ divEF_mem_canonicalBasisPiece a b k h)
      subst hn
      exact Or.inl ⟨a, b, h, hm, e⟩
    · have e : x = divFE a b k := Subtype.ext (Udot.incl_injective (by rw [hxk, incl_divFE]))
      obtain ⟨hm, hn⟩ := key _ k (e ▸ divFE_mem_canonicalBasisPiece a b k h)
      subst hn
      exact Or.inr ⟨a, b, h, hm, e⟩
  · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
    · exact divEF_mem_canonicalBasisPiece a b n h
    · exact divFE_mem_canonicalBasisPiece a b n h

/-- Example: the idempotent `1_0` lies in the piece with both indices `0`. -/
theorem idem_zero_mem_canonicalBasisPiece : divEF 0 0 0 ∈ canonicalBasisPiece 0 0 := by
  have h := divEF_mem_canonicalBasisPiece 0 0 0 (by norm_num)
  norm_num at h
  exact h

/-- Non-example: the idempotent `1_0` does not lie in the piece with indices `(0, 1)`. -/
theorem idem_zero_notMem_canonicalBasisPiece : divEF 0 0 0 ∉ canonicalBasisPiece 0 1 :=
  fun h => Set.disjoint_left.1 (disjoint_canonicalBasisPiece (by decide))
    idem_zero_mem_canonicalBasisPiece h

/-- Example: `E 1_0` lies in the piece with left index `2` and right index `0`. -/
theorem E_idem_zero_mem_canonicalBasisPiece : divFE 1 0 0 ∈ canonicalBasisPiece 2 0 := by
  have h := divFE_mem_canonicalBasisPiece 1 0 0 (by norm_num)
  norm_num at h
  exact h

/-- Non-example: `E 1_0` does not lie in the piece with left index `0` and right index `2`. -/
theorem E_idem_zero_notMem_canonicalBasisPiece : divFE 1 0 0 ∉ canonicalBasisPiece 0 2 :=
  fun h => Set.disjoint_left.1 (disjoint_canonicalBasisPiece (by decide))
    E_idem_zero_mem_canonicalBasisPiece h

/-- Zero lies in no piece, although it lies in every weight space. -/
theorem zero_notMem_canonicalBasisPiece :
    ∀ m n : ℤ, (0 : integralForm) ∉ canonicalBasisPiece m n :=
  fun _ _ h => incl_ne_zero h.1 (map_zero Udot.incl)

end PiecesSanity

end QuantumGroup.IdempotentedSl2
