/-
The Ohtsuki series of a rational homology sphere: uniqueness.
-/
import Canon.WRT.PerturbativeInvariant.Proofs
import Canon.WRT.PerturbativeInvariant.Statements

/-!
# Uniqueness of the Ohtsuki series

Ohtsuki's theorem: the congruences have at most one solution with rational coefficients.

## Main results

* `WRT.isRationalOhtsukiSeries_unique_proved`
-/

noncomputable section

open scoped Manifold ContDiff

namespace WRT

/-- Two rational homology spheres with the same order of first homology and, at all large primes,
the same value of the invariant have at most one series between them. -/
private theorem isRationalOhtsukiSeries_eq {M M' : BordismB.ClosedOrientedManifold 3}
    (hh : Manifold3.firstHomologyOrder M.carrier = Manifold3.firstHomologyOrder M'.carrier)
    (hv : ∀ p : ℕ, p.Prime → Odd p → ∀ s s' : ℂ, IsPSUValue 2 p M.carrier M.orientation s →
      IsPSUValue 2 p M'.carrier M'.orientation s' → s = s')
    {x y : PowerSeries ℚ} (hx : IsRationalOhtsukiSeries M.carrier M.orientation x)
    (hy : IsRationalOhtsukiSeries M'.carrier M'.orientation y) : x = y := by
  obtain ⟨-, P, hP⟩ := hx
  obtain ⟨-, P', hP'⟩ := hy
  refine PowerSeries.ext (congrFun (CyclotomicAdic.ratSeq_ext_of_half
    (a := fun i => PowerSeries.coeff i x) (b := fun i => PowerSeries.coeff i y)
    (P := max (max P P') 2) fun p hp hpr => ?_))
  have ho : Odd p := hpr.odd_of_ne_two (by omega)
  obtain ⟨t, ht, hc⟩ := hP p hpr ho (by omega)
  obtain ⟨t', ht', hc'⟩ := hP' p hpr ho (by omega)
  obtain rfl : t = t' := hv p hpr ho t t' ((ht t).2 rfl) ((ht' t').2 rfl)
  rw [← hh] at hc'
  exact ⟨_, _, Complex.isPrimitiveRoot_exp p hpr.ne_zero, hc, hc'⟩

/-- Uniqueness of the Ohtsuki series: for `p` prime to `h` the normalised invariant lies in
`ℤ[ζ_p]`, the congruences have at most one solution, and it depends only on the oriented
diffeomorphism class; proved.

Route: Ohtsuki's argument.  A rational number with `p`-integral value that is divisible by
`ζ_p - 1` in `ℤ_(p)[ζ_p]` for infinitely many primes `p` is zero, so the coefficients agree one
by one: `CyclotomicAdic.ratSeq_ext_of_half`.  The cited theorems of Kirby and Melvin (the `SO(3)`
invariant has exactly one value) and of Murakami (it lies in `ℤ[ζ_p]`) are the first part of
`WRT.exists_isRationalOhtsukiSeries_proved`, and the invariance of the value under orientation
preserving diffeomorphisms, Kirby's theorem, is `WRT.IsPSUValue.eq_of_diffeomorphic`. -/
theorem isRationalOhtsukiSeries_unique_proved (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∀ p : ℕ, p.Prime → Odd p → ¬ p ∣ Manifold3.firstHomologyOrder M.carrier →
      ∃ t ∈ Algebra.adjoin ℤ {Complex.exp (2 * Real.pi * Complex.I / p)},
        ∀ s : ℂ, IsPSUValue 2 p M.carrier M.orientation s ↔
          (jacobiSym (Manifold3.firstHomologyOrder M.carrier) p : ℂ) * s = t) ∧
      (∀ x y : PowerSeries ℚ, IsRationalOhtsukiSeries M.carrier M.orientation x →
        IsRationalOhtsukiSeries M.carrier M.orientation y →
          ∀ i : ℕ, PowerSeries.coeff i x = PowerSeries.coeff i y) ∧
      ∀ M' : BordismB.ClosedOrientedManifold 3, M.orientation.Diffeomorphic M'.orientation →
        ∀ x y : PowerSeries ℚ, IsRationalOhtsukiSeries M.carrier M.orientation x →
          IsRationalOhtsukiSeries M'.carrier M'.orientation y → x = y := by
  have hval := (exists_isRationalOhtsukiSeries_proved M hM).1
  refine ⟨fun p hp ho hdvd => ?_, fun x y hx hy i => ?_, fun M' hd x y hx hy => ?_⟩
  · obtain ⟨t, ht, hiff⟩ := hval p hp ho
    have : NeZero p := ⟨hp.ne_zero⟩
    have hJ : (jacobiSym (Manifold3.firstHomologyOrder M.carrier) p : ℂ) ≠ 0 :=
      Int.cast_ne_zero.2 fun h => jacobiSym.eq_zero_iff_not_coprime.1 h <| by
        rw [Int.gcd_natCast_natCast]
        exact ((hp.coprime_iff_not_dvd).2 hdvd).symm
    exact ⟨_, Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ht, fun s =>
      (hiff s).trans (mul_right_inj' hJ).symm⟩
  · rw [isRationalOhtsukiSeries_eq rfl (fun p hp ho s s' hs hs' => ?_) hx hy]
    obtain ⟨t, -, ht⟩ := hval p hp ho
    exact ((ht s).1 hs).trans ((ht s').1 hs').symm
  · obtain ⟨f, -⟩ := id hd
    exact isRationalOhtsukiSeries_eq (Manifold3.firstHomologyOrder_congr f.toHomeomorph)
      (fun p hp ho s s' hs hs' => hs.eq_of_diffeomorphic hs' ho
        (by obtain ⟨j, rfl⟩ := ho; have := hp.two_le; omega) hM hy.1 hd) hx hy

end WRT

end
