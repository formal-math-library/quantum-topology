import Canon.Other.Proofs.Lemmas.Subfactor.TraceUniqueness
import Mathlib.RingTheory.SimpleRing.Defs

/-!
# A II₁ factor is a simple ring

A non-zero two-sided ideal contains a non-zero projection, hence by comparison every projection of
no larger trace, hence every projection, hence `1`. The ideal is not assumed closed.

## Main results

* `Canon.FiniteVonNeumannAlgebra.isSimpleRing`.
-/

open scoped ComplexOrder

universe u

namespace Canon.FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- A projection of non-positive trace is zero. -/
theorem isStarProjection_eq_zero_of_tr_le {p : M} (hp : IsStarProjection p)
    (h : (tr p).re ≤ 0) : p = 0 :=
  eq_zero_of_trace_star_mul_self_re_le_zero (by
    rwa [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq])

variable [IIOneFactor M]

/-- An ideal with a non-zero projection contains every projection. -/
theorem mem_of_isStarProjection {I : TwoSidedIdeal M} {p : M} (hp : IsStarProjection p)
    (hpI : p ∈ I) (hp0 : p ≠ 0) {q : M} (hq : IsStarProjection q) : q ∈ I := by
  have hpos : 0 < (tr p).re :=
    lt_of_not_ge fun h => hp0 (isStarProjection_eq_zero_of_tr_le hp h)
  obtain ⟨n, hn⟩ := exists_nat_ge ((tr q).re / (tr p).re)
  rw [div_le_iff₀ hpos] at hn
  induction n generalizing q with
  | zero =>
    rw [isStarProjection_eq_zero_of_tr_le hq (by simpa using hn)]
    exact I.zero_mem
  | succ n ih =>
    rcases le_or_gt (tr q).re (tr p).re with h | h
    · obtain ⟨v, hv, -, hpv⟩ := exists_partialIsometry_of_tr_le hq hp h
      rw [← hv, ← hpv]
      exact I.mul_mem_left _ _ (I.mul_mem_right _ _ hpI)
    · obtain ⟨v, hv, hvp, hqv⟩ := exists_partialIsometry_of_tr_le hp hq h.le
      have heI : v * star v ∈ I := by
        rw [← hvp]
        exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hpI)
      have he : IsStarProjection (v * star v) := ⟨by
        show v * star v * (v * star v) = v * star v
        rw [← mul_assoc, mul_assoc v (star v) v, hv, hvp], IsSelfAdjoint.mul_star_self v⟩
      have heq : v * star v * q = v * star v := by
        have := congrArg star hqv
        rw [star_mul, hq.isSelfAdjoint.star_eq] at this
        rw [mul_assoc, this]
      have h1 : (tr (q - v * star v)).re ≤ n * (tr p).re := by
        rw [map_sub, Complex.sub_re, tr_mul_comm v, hv]
        push_cast at hn
        linarith
      simpa using I.add_mem (ih (he.sub_of_mul_eq_left hq heq) h1) heI

/-- A II₁ factor is a simple ring. -/
instance isSimpleRing : IsSimpleRing M := by
  have : Nontrivial M := ⟨1, 0, fun h => by simpa [h] using tr_one (M := M)⟩
  refine ⟨⟨fun I => or_iff_not_imp_left.2 fun hI => (I.one_mem_iff).1 ?_⟩⟩
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra h
    push Not at h
    exact hI (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot M).2 (h x hx))
  obtain ⟨p, z, hp, hpz, -, -, -, hcut, -⟩ :=
    exists_isStarProjection_cut x (half_pos (norm_pos_iff.2 hx0))
  refine mem_of_isStarProjection hp (hpz ▸ I.mul_mem_left _ _ (I.mul_mem_right _ _ hx)) ?_
    (IsStarProjection.one M)
  rintro rfl
  rw [sub_zero, mul_one] at hcut
  linarith [norm_pos_iff.2 hx0]

end Canon.FiniteVonNeumannAlgebra
