/-
The pairing of degrees and transparent objects for the unrolled quantum group of `sl(2)`.
-/
import Canon.Lemmas.CGP.QPow

/-!
# The pairing of degrees and transparent objects

The weight modules of the unrolled quantum group of `sl(2)` are graded by `ℂ / 2ℤ`. The
one-dimensional modules `σ ^ t` braid with them by a scalar that depends only on the degree.

## Main definitions

* `Published3.UnrolledSl2.degreePairing r g t`: this scalar for the degree `g` and the module
  `σ ^ t`.
-/

namespace Published3.UnrolledSl2

/-- The **bilinear pairing** `ℂ / 2ℤ × ℤ → ℂˣ` of the category of weight modules of the unrolled
quantum group of `sl(2)` at `q = exp (π i / r)`: a degree `g` and an integer `t` go to `q ^ (h μ)`,
where `μ` is any number of the class `g` and `h` is the weight of the one-dimensional module
`σ ^ t`. That is `h = 2 t r` for odd `r` and `h = t r` for even `r`. The double braiding of `σ ^ t`
with a module of degree `g` is the multiplication by this scalar.

See more: costantino-geer-patureau-surgery-non-semisimple p.23
See more: costantino-geer-patureau-surgery-non-semisimple p.41
See more: bcgp-non-semisimple-tqft p.7
Convention: `σ ^ t` is that of the second source; for odd `r` it is the module `ε ^ t` of the first one, for even `r` that module is `σ ^ (2 t)`. -/
noncomputable def degreePairing (r : ℕ) [NeZero r] (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (t : ℤ) : ℂˣ :=
  Quotient.liftOn' g
    (fun μ => Units.mk0 (CGP.qPow r ((if Even r then t else 2 * t : ℤ) * r * μ))
      (CGP.QPow.ne_zero _ _))
    fun μ ν h => by
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.leftRel_apply.1 h)
      obtain rfl : ν = μ + n * 2 := by
        rw [zsmul_eq_mul] at hn
        linear_combination -hn
      have h1 (k : ℤ) : CGP.qPow r (k * r * (n * 2)) = 1 := by
        rw [CGP.qPow, ← Complex.exp_int_mul_two_pi_mul_I (k * n)]
        congr 1
        have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
        push_cast
        field_simp
      refine Units.ext ?_
      change CGP.qPow r _ = CGP.qPow r _
      rw [mul_add, CGP.QPow.add, h1, mul_one]

end Published3.UnrolledSl2
