import Canon.NumberTheory.HabiroRing.Basic.Sanity
import Canon.Published3.HabiroRing.AdamsOperation
import Canon.Published3.HabiroRing.CyclotomicCompletion.Sanity
import Mathlib.FieldTheory.Finite.Basic

/-!
# Tests for the Adams operations of the Habiro ring

The operation of index `m` is the substitution of `q^m` for `q` on polynomials, and the value of the
result at a root of unity `ζ` is the value at `ζ^m`.  The operation of index `1` is the identity,
the operations are multiplicative in the index, and modulo a prime `p` the operation of index `p` is
the Frobenius endomorphism.
-/

namespace Published3.CyclotomicCompletion

open Polynomial

variable {R : Type*} [CommRing R]

/-- The class modulo `(q)_n` of the result is obtained by the substitution in a representative. -/
theorem proj_expand (m n : ℕ) {x : CyclotomicCompletion R} {f : R[X]}
    (h : proj R n x = Ideal.Quotient.mk _ f) :
    proj R n (expand R m x) = Ideal.Quotient.mk _ (Polynomial.expand R m f) :=
  congrArg (expandQuotient R m n) h

/-- On polynomials the operation is the substitution of `q^m` for `q`. -/
theorem expand_toCyclotomicCompletion (m : ℕ) (f : R[X]) :
    expand R m (toCyclotomicCompletion R f) =
      toCyclotomicCompletion R (Polynomial.expand R m f) :=
  eq_of_proj_eq fun n => proj_expand m n (proj_toCyclotomicCompletion n f)

/-- The element `q` is sent to its `m`-th power. -/
theorem expand_q (m : ℕ) : expand R m (q R) = q R ^ m := by
  rw [q, expand_toCyclotomicCompletion, expand_X, map_pow]

/-- The operation of index `1` is the identity. -/
theorem expand_one : expand R 1 = RingHom.id _ := by
  refine RingHom.ext fun x => eq_of_proj_eq fun n => ?_
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (proj R n x)
  rw [proj_expand 1 n hf.symm, Polynomial.expand_one, hf, RingHom.id_apply]

/-- The operation of index `k m` is the composition of those of index `k` and `m`. -/
theorem expand_mul (k m : ℕ) : expand R (k * m) = (expand R k).comp (expand R m) := by
  refine RingHom.ext fun x => eq_of_proj_eq fun n => ?_
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (proj R n x)
  rw [proj_expand _ n hf.symm, RingHom.comp_apply, proj_expand k n (proj_expand m n hf.symm),
    Polynomial.expand_expand]

/-- The operation of index `0` is the value at `q = 1`, computed in a representative modulo
`1 - q`. -/
theorem expand_zero {x : CyclotomicCompletion R} {f : R[X]} (h : proj R 1 x = Ideal.Quotient.mk _ f) :
    expand R 0 x = toCyclotomicCompletion R (C (f.eval 1)) := by
  refine eq_of_proj_eq fun n => ?_
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (proj R n x)
  rw [proj_expand 0 n hg.symm, Polynomial.expand_zero, proj_toCyclotomicCompletion]
  rcases n.eq_zero_or_pos with rfl | hn
  · exact Ideal.Quotient.eq.mpr (qPochhammerIdeal_zero (R := R) ▸ Submodule.mem_top)
  · have h1 : Ideal.Quotient.mk (qPochhammerIdeal R 1) g = Ideal.Quotient.mk _ f :=
      (congrArg (Ideal.Quotient.factor _) hg).trans ((x.2 1 n hn).trans h)
    have h2 := (mem_qPochhammerIdeal_one _).mp (Ideal.Quotient.eq.mp h1)
    rw [eval_sub, sub_eq_zero] at h2
    rw [h2]

/-- For coefficients in the field with `p` elements the operation of index `p` is the `p`-th
power. -/
theorem expand_prime (p : ℕ) [Fact p.Prime] (x : CyclotomicCompletion (ZMod p)) :
    expand (ZMod p) p x = x ^ p := by
  refine eq_of_proj_eq fun n => ?_
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (proj (ZMod p) n x)
  rw [proj_expand p n hf.symm, ZMod.expand_card, map_pow, map_pow, hf]

/-- The value at a root of unity `ζ` of the image of `x` is the value of `x` at `ζ^m`. -/
theorem evalRootOfUnity_expand (m : ℕ) (ζ : CommGroup.torsion ℂˣ) (x : HabiroRing) :
    (HabiroRing.evalRootOfUnity ζ (expand ℤ m x) : ℂ) = HabiroRing.evalRootOfUnity (ζ ^ m) x := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (proj ℤ (orderOf (ζ : ℂˣ)) x)
  obtain ⟨g, hg, hgx⟩ := HabiroRing.Sanity.evalRootOfUnity_eq_of_le ζ _ le_rfl
  obtain ⟨g', hg', hgx'⟩ := HabiroRing.Sanity.evalRootOfUnity_eq_of_le (ζ ^ m) _
    (Nat.le_of_dvd (ζ.2 : IsOfFinOrder (ζ : ℂˣ)).orderOf_pos (orderOf_pow_dvd m))
  rw [← hgx, ← hgx']
  refine (congrArg g (proj_expand m _ hf.symm)).trans ((hg _).trans ?_)
  refine Eq.trans ?_ (congrArg g' hf)
  rw [expand_aeval]
  exact (hg' f).symm

end Published3.CyclotomicCompletion
