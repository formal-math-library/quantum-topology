import Canon.RingTheory.WittVector.PRing
import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.DualNumber
import Mathlib.NumberTheory.Padics.RingHoms

universe u

namespace PRing

variable {p : ℕ} [hp : Fact p.Prime] {B : Type u} [CommRing B] (P : PRing p B)

/-- Characterisation: in a p-ring, `pⁿ ∈ b_n` for every `n` (for `n = 1` this is the fact
`p ∈ b_1` noted in the source).

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-p-ring. -/
theorem natCast_pow_mem_filtration (n : ℕ) : (p : B) ^ n ∈ P.filtration n := by
  have h1 : (p : B) ∈ P.filtration 1 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ p
  induction n with
  | zero => rw [pow_zero, P.filtration_zero]; exact Submodule.mem_top
  | succ n ih => rw [pow_succ]; exact P.mul_le n 1 (Ideal.mul_mem_mul ih h1)

/-- Characterisation: limits for the topology of a p-ring are unique (the topology is
separated).

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-p-ring. -/
theorem limit_unique (f : ℕ → B) (L L' : B) (hL : ∀ n, f n ≡ L [SMOD P.filtration n])
    (hL' : ∀ n, f n ≡ L' [SMOD P.filtration n]) : L = L' :=
  sub_eq_zero.mp <| P.isHausdorff _ fun n => SModEq.sub_mem.mp ((hL n).symm.trans (hL' n))

/-- Degenerate case: the perfect field `𝔽_p` with the discrete filtration `b_0 = 𝔽_p`,
`b_n = 0` for `n ≥ 1`, is a p-ring.

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-p-ring. -/
theorem exists_pRing_zmod_filtration_one_eq_bot :
    ∃ P : PRing p (ZMod p), P.filtration 1 = ⊥ := by
  have hc : CharP (ZMod p ⧸ (⊥ : Ideal (ZMod p))) p :=
    CharP.quotient' p ⊥ fun _ hx => Ideal.mem_bot.mp hx
  have : Finite (ZMod p ⧸ (⊥ : Ideal (ZMod p))) :=
    Finite.of_equiv _ (RingEquiv.quotientBot (ZMod p)).symm.toEquiv
  have hperf : PerfectRing (ZMod p ⧸ (⊥ : Ideal (ZMod p))) p := inferInstance
  refine ⟨{ filtration := fun | 0 => ⊤ | _ + 1 => ⊥
            filtration_zero := rfl
            antitone := ?_
            mul_le := ?_
            isHausdorff := fun x hx => Ideal.mem_bot.mp (hx 1)
            isPrecomplete := ?_
            charP := hc
            perfectRing := hperf }, rfl⟩
  · intro m n hmn
    rcases m with _ | m <;> rcases n with _ | n
    · exact le_rfl
    · show (⊥ : Ideal (ZMod p)) ≤ ⊤
      exact bot_le
    · exact absurd hmn (Nat.not_succ_le_zero m)
    · exact le_rfl
  · intro m n
    rcases m with _ | m
    · show (⊤ : Ideal (ZMod p)) * _ ≤ _
      rw [Ideal.top_mul, zero_add]
    · show (⊥ : Ideal (ZMod p)) * _ ≤ _
      rw [Ideal.bot_mul]
      exact bot_le
  · intro f hf
    refine ⟨f 1, fun n => ?_⟩
    rcases n with _ | n
    · exact SModEq.top
    · have h1 := hf (m := 1) (n := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
      change f 1 ≡ f (n + 1) [SMOD (⊥ : Ideal (ZMod p))] at h1
      change f (n + 1) ≡ f 1 [SMOD (⊥ : Ideal (ZMod p))]
      exact h1.symm

/-- Non-instance: the dual numbers `𝔽_p[ε]` with the discrete filtration (`b_1 = 0`) are not a
p-ring, since `𝔽_p[ε]` is not perfect (`ε ^ p = 0`).

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-p-ring. -/
theorem not_exists_pRing_dualNumber_filtration_one_eq_bot :
    ¬ ∃ P : PRing p (DualNumber (ZMod p)), P.filtration 1 = ⊥ := by
  rintro ⟨P, hP⟩
  have heps : (DualNumber.eps : DualNumber (ZMod p)) ^ p = 0 :=
    pow_eq_zero_of_le hp.out.two_le (by rw [sq, DualNumber.eps_mul_eps])
  have h : Ideal.Quotient.mk (P.filtration 1) DualNumber.eps = 0 :=
    (PerfectRing.bijective_frobenius (R := DualNumber (ZMod p) ⧸ P.filtration 1) (p := p)).1 (by
      simp only [← map_pow, heps, map_zero, zero_pow hp.out.ne_zero])
  rw [Ideal.Quotient.eq_zero_iff_mem, hP, Ideal.mem_bot] at h
  have h' := congrArg TrivSqZeroExt.snd h
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h'
  exact one_ne_zero h'

end PRing

namespace IsStrictPRing

variable (p : ℕ) [hp : Fact p.Prime]

/-- `ℤ_p = W(𝔽_p)` is a strict p-ring.

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-strict-p-ring. -/
theorem padicInt : IsStrictPRing p ℤ_[p] := by
  have hc : CharP (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) p :=
    CharP.quotient ℤ_[p] p PadicInt.prime_p.not_isUnit
  have : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) := by
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    exact Finite.of_equiv _
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod)).symm.toEquiv
  have : (Ideal.span {(p : ℤ_[p])}).IsPrime := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).isPrime
  have hperf : PerfectRing (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) p := inferInstance
  exact
    { isAdicComplete := by rw [← PadicInt.maximalIdeal_eq_span_p]; infer_instance
      charP := hc
      perfectRing := hperf
      isSMulRegular := fun x y hxy => mul_left_cancel₀ PadicInt.prime_p.ne_zero hxy }

/-- Example: `ℤ_p = W(𝔽_p)` with the `p`-adic filtration `b_n = pⁿℤ_p` is a p-ring (the p-ring
attached to the strict p-ring `ℤ_p`).

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-p-ring. -/
noncomputable def padicIntPRing : PRing p ℤ_[p] :=
  @IsStrictPRing.pRing p _ ℤ_[p] _ (padicInt p)

/-- Characterisation: the filtration of the p-ring `ℤ_p` is `b_n = pⁿℤ_p`.

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-p-ring. -/
theorem padicIntPRing_filtration (n : ℕ) :
    (padicIntPRing p).filtration n = Ideal.span {(p : ℤ_[p])} ^ n :=
  rfl

/-- Non-instance: `ℤ/p²ℤ` is not a strict p-ring (it is `p`-adically complete with perfect
residue ring `𝔽_p`, but `p` is a zero divisor).

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-strict-p-ring. -/
theorem not_zmod_sq : ¬ IsStrictPRing p (ZMod (p ^ 2)) := by
  intro h
  have hpp : (p : ZMod (p ^ 2)) • (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) • 0 := by
    rw [smul_eq_mul, smul_zero, ← sq, ← Nat.cast_pow, ZMod.natCast_self]
  have h0 : (p : ZMod (p ^ 2)) = 0 := h.isSMulRegular hpp
  rw [ZMod.natCast_eq_zero_iff] at h0
  have := Nat.le_of_dvd hp.out.pos h0
  nlinarith [hp.out.two_le]

/-- Degenerate case: the zero ring is not a strict p-ring, since its residue ring `0 ⧸ p0` does
not have characteristic `p` (the convention of the module docstring).

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-strict-p-ring. -/
theorem not_punit : ¬ IsStrictPRing p PUnit.{u + 1} := by
  intro h
  have h1 := (@CharP.cast_eq_zero_iff (PUnit.{u + 1} ⧸ Ideal.span {(p : PUnit.{u + 1})}) _ p
    h.charP 1).mp (Subsingleton.elim _ _)
  exact hp.out.not_dvd_one (by exact_mod_cast h1)

/-- Characterisation (the sources' form of the definition): `A` is a strict p-ring iff it
carries a p-ring structure with `b_n = pⁿA` for all `n` on which `p` is not a zero divisor.

See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.2.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.32.
Catalogue: nt-def-strict-p-ring. -/
theorem iff_exists_pRing (A : Type u) [CommRing A] :
    IsStrictPRing p A ↔ ∃ P : PRing p A,
      (∀ n, P.filtration n = Ideal.span {(p : A)} ^ n) ∧ IsSMulRegular A (p : A) := by
  constructor
  · intro h
    exact ⟨IsStrictPRing.pRing p A, fun _ => rfl, h.isSMulRegular⟩
  · rintro ⟨P, hP, hreg⟩
    have e : P.filtration 1 = Ideal.span {(p : A)} := by rw [hP, pow_one]
    have key : ∀ I J : Ideal A, I = J → ∀ _ : CharP (A ⧸ I) p, PerfectRing (A ⧸ I) p →
        ∃ _ : CharP (A ⧸ J) p, PerfectRing (A ⧸ J) p := by
      rintro I _ rfl c hI
      exact ⟨c, hI⟩
    obtain ⟨hc, hperf⟩ := key _ _ e P.charP P.perfectRing
    exact
      { isAdicComplete :=
          { haus' := fun x hx => P.isHausdorff x fun n => by
              rw [hP]
              simpa only [smul_eq_mul, Ideal.mul_top, SModEq.zero] using hx n
            prec' := fun f hf => by
              obtain ⟨L, hL⟩ := P.isPrecomplete f fun hmn => by
                rw [hP]
                simpa only [smul_eq_mul, Ideal.mul_top] using hf hmn
              exact ⟨L, fun n => by simpa only [smul_eq_mul, Ideal.mul_top, hP] using hL n⟩ }
        charP := hc
        perfectRing := hperf
        isSMulRegular := hreg }

end IsStrictPRing
