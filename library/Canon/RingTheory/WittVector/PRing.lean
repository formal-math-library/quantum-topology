import Mathlib.Algebra.Regular.SMul
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdicCompletion.Basic

universe u

/-- A p-ring: a commutative ring `B` with a decreasing filtration by ideals
`B = b_0 ⊇ b_1 ⊇ b_2 ⊇ ⋯` such that `b_m b_n ⊆ b_{m+n}`, `B` is separated and complete for the
topology defined by the `b_n`, and `B ⧸ b_1` is a perfect ring of characteristic `p` (so
`p ∈ b_1`). The filtration is part of the data.

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-p-ring. -/
structure PRing (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B] where
  /-- The ideal `b_n` of the filtration. -/
  filtration : ℕ → Ideal B
  /-- `b_0 = B`. -/
  filtration_zero : filtration 0 = ⊤
  /-- The filtration is decreasing. -/
  antitone : Antitone filtration
  /-- `b_m b_n ⊆ b_{m+n}`. -/
  mul_le : ∀ m n, filtration m * filtration n ≤ filtration (m + n)
  /-- Separated: `⋂ b_n = 0`. -/
  isHausdorff : ∀ x : B, (∀ n, x ∈ filtration n) → x = 0
  /-- Complete: every Cauchy sequence for the filtration converges. -/
  isPrecomplete : ∀ f : ℕ → B, (∀ {m n}, m ≤ n → f m ≡ f n [SMOD filtration m]) →
    ∃ L : B, ∀ n, f n ≡ L [SMOD filtration n]
  /-- `B ⧸ b_1` has characteristic `p`. -/
  charP : CharP (B ⧸ filtration 1) p
  /-- `B ⧸ b_1` is perfect. -/
  perfectRing : letI := charP; PerfectRing (B ⧸ filtration 1) p

namespace PRing

variable {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B]

/-- The residue ring `B ⧸ b_1` of a p-ring has characteristic `p`.

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-p-ring. -/
instance (P : PRing p B) : CharP (B ⧸ P.filtration 1) p := P.charP

/-- The residue ring `B ⧸ b_1` of a p-ring is perfect.

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-p-ring. -/
instance (P : PRing p B) : PerfectRing (B ⧸ P.filtration 1) p := P.perfectRing

end PRing

/-- A strict p-ring: a commutative ring `A` that is separated and complete for the `p`-adic
topology, in which `p` is not a zero divisor, and whose residue ring `A ⧸ pA` is a perfect ring
of characteristic `p`. Equivalently, a p-ring whose filtration is `b_n = pⁿA` and on which
multiplication by `p` is injective (see `IsStrictPRing.pRing`).

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-strict-p-ring. -/
class IsStrictPRing (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] : Prop where
  /-- `A` is `p`-adically separated and complete. -/
  isAdicComplete : IsAdicComplete (Ideal.span {(p : A)}) A
  /-- `A ⧸ pA` has characteristic `p`. -/
  charP : CharP (A ⧸ Ideal.span {(p : A)}) p
  /-- `A ⧸ pA` is perfect. -/
  perfectRing : letI := charP; PerfectRing (A ⧸ Ideal.span {(p : A)}) p
  /-- `p` is not a zero divisor in `A`. -/
  isSMulRegular : IsSMulRegular A (p : A)

namespace IsStrictPRing

variable (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [h : IsStrictPRing p A]

/-- A strict p-ring is `p`-adically separated and complete.

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-strict-p-ring. -/
instance : IsAdicComplete (Ideal.span {(p : A)}) A := h.isAdicComplete

/-- The residue ring `A ⧸ pA` of a strict p-ring has characteristic `p`.

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-strict-p-ring. -/
instance : CharP (A ⧸ Ideal.span {(p : A)}) p := h.charP

/-- The residue ring `A ⧸ pA` of a strict p-ring is perfect.

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-strict-p-ring. -/
instance : PerfectRing (A ⧸ Ideal.span {(p : A)}) p := h.perfectRing

/-- The p-ring structure of a strict p-ring `A`: the filtration `b_n = pⁿA`.

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-strict-p-ring. -/
def pRing : PRing p A where
  filtration n := Ideal.span {(p : A)} ^ n
  filtration_zero := by rw [pow_zero, Ideal.one_eq_top]
  antitone _ _ hmn := Ideal.pow_le_pow_right hmn
  mul_le m n := (pow_add _ m n).ge
  isHausdorff x hx := IsHausdorff.haus' (I := Ideal.span {(p : A)}) x fun n => by
    simpa only [smul_eq_mul, Ideal.mul_top, SModEq.zero] using hx n
  isPrecomplete f hf := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      IsPrecomplete.prec' (I := Ideal.span {(p : A)}) f fun hmn => by
        simpa only [smul_eq_mul, Ideal.mul_top] using hf hmn
  charP := by rw [pow_one]; infer_instance
  perfectRing := by
    have key : ∀ I : Ideal A, I = Ideal.span {(p : A)} → ∀ _ : CharP (A ⧸ I) p,
        PerfectRing (A ⧸ I) p := by
      rintro I rfl _
      infer_instance
    exact key _ (pow_one _) (by rw [pow_one]; infer_instance)

end IsStrictPRing
