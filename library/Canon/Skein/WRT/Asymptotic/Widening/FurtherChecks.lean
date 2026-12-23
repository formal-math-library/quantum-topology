import Canon.Skein.WRT.Asymptotic

namespace WRT.AsymptoticFurtherChecks

open WRT

/-- The denominators `p_n` of an admissible sequence are positive (`p_n` is the lowest
denominator of `θ_n`).
See more: marche-sqrt-minus-one, §5, unnumbered (recalling the BHMV TQFT).
Catalogue: qt-con-reshetikhin-turaev-bhmv-tqft-from-the-kauffman-bracket. -/
theorem p_pos (θ : AdmissibleSequence) (n : ℕ) : 0 < θ.p n := by
  rw [← θ.den_eq n]
  exact Rat.den_pos _

/-- The numerator of `θ_n` is prime to `2p_n`: it is prime to its denominator `p_n`, which is
even, so it is odd.
See more: marche-sqrt-minus-one, §5, unnumbered (recalling the BHMV TQFT).
Catalogue: qt-con-reshetikhin-turaev-bhmv-tqft-from-the-kauffman-bracket. -/
theorem theta_num_coprime (θ : AdmissibleSequence) (n : ℕ) :
    Nat.Coprime (θ.theta n).num.natAbs (2 * θ.p n) := by
  have hden : (θ.theta n).den = θ.p n := θ.den_eq n
  have hred : Nat.Coprime (θ.theta n).num.natAbs (θ.p n) := hden ▸ (θ.theta n).reduced
  have hodd : Odd (θ.theta n).num.natAbs := by
    rcases Nat.even_or_odd (θ.theta n).num.natAbs with h | h
    · exfalso
      have h2 : Nat.Coprime 2 (θ.p n) := Nat.Coprime.coprime_dvd_left (even_iff_two_dvd.1 h) hred
      exact Nat.not_even_iff_odd.2 (Nat.coprime_two_left.1 h2) (θ.even n)
    · exact h
  exact Nat.Coprime.mul_right (Nat.coprime_two_right.2 hodd) hred

/-- The BHMV root `A = e^{iπθ_n}` is a primitive `2p_n`-th root of unity: it has order `2p_n`.
See more: marche-sqrt-minus-one, §5, unnumbered (recalling the BHMV TQFT).
Catalogue: qt-con-reshetikhin-turaev-bhmv-tqft-from-the-kauffman-bracket. -/
theorem root_isPrimitiveRoot (θ : AdmissibleSequence) (n : ℕ) :
    IsPrimitiveRoot (θ.root n : ℂ) (2 * θ.p n) := by
  have hp := p_pos θ n
  have hden : (θ.theta n).den = θ.p n := θ.den_eq n
  have hζ := Complex.isPrimitiveRoot_exp (2 * θ.p n) (by omega)
  have key : (θ.root n : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / ((2 * θ.p n : ℕ) : ℂ)) ^ (θ.theta n).num := by
    show Complex.exp (Real.pi * Complex.I * ((θ.theta n : ℝ) : ℂ)) = _
    rw [← Complex.exp_int_mul]
    congr 1
    have hp' : (θ.p n : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [Complex.ofReal_ratCast, Rat.cast_def, hden]
    push_cast
    field_simp
  rw [key]
  exact hζ.zpow_of_gcd_eq_one (θ.theta n).num (theta_num_coprime θ n)

end WRT.AsymptoticFurtherChecks
