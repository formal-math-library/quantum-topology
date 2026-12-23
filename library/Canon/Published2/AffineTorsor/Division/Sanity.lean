import Canon.CharacterStack.Torsor.Sanity
import Canon.Lemmas.Links2.AffineTorsor
import Canon.Published2.AffineTorsor.Division

/-!
# Tests for the division map of a torsor

* the quotient of `p` and `q` carries `p` to `q`, and is the only point of the group that does;
* the quotient of a point by itself is the unit, and quotients compose;
* the quotient of `p g` and `q h` is `g⁻¹ δ h`, for `δ` the quotient of `p` and `q`;
* the quotient commutes with changing the ring of values;
* for the complex numbers, as a torsor over the real numbers under the square roots of one, the
  quotient of the identity and the complex conjugation is `-1`.
-/

namespace Published2.AffineTorsor.Tests

universe u

open scoped TensorProduct
open AffineGroup

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R] {T : Type u} [CommRing T] [Algebra k T] {P : Torsor k H R}
  {p q r : P.carrier →ₐ[k] T}

/-- The point `g` carries `p` to `q` exactly when it is their quotient. -/
theorem act_eq_iff (h : p.comp P.str = q.comp P.str) (g : Points k H T) :
    P.act p g = q ↔ g = divide P h :=
  act_eq_iff_of_comp (AlgHom.liftOfSurjective_comp ..) g

/-- The quotient of `p` and `q` carries `p` to `q`. -/
theorem act_divide (h : p.comp P.str = q.comp P.str) : P.act p (divide P h) = q :=
  (act_eq_iff h _).2 rfl

/-- The quotient of a point by itself is the unit. -/
theorem divide_self (p : P.carrier →ₐ[k] T) : divide P (rfl : p.comp P.str = p.comp P.str) = 1 := by
  have e : p.comp P.str = p.comp P.str := rfl
  have h := act_mul p (divide P e) (divide P e)
  rw [act_divide, act_divide] at h
  exact mul_eq_left.1 ((act_eq_iff e _).1 h)

/-- Quotients compose. -/
theorem divide_mul_divide (h : p.comp P.str = q.comp P.str) (h' : q.comp P.str = r.comp P.str) :
    divide P h * divide P h' = divide P (h.trans h') :=
  (act_eq_iff _ _).1 (by rw [act_mul, act_divide, act_divide])

/-- If `p` is moved by `g` and `q` by `g'`, their quotient `δ` becomes `g⁻¹ δ g'`. -/
theorem divide_act (h : p.comp P.str = q.comp P.str) (g g' : Points k H T)
    (h' : (P.act p g).comp P.str = (P.act q g').comp P.str) :
    divide P h' = g⁻¹ * divide P h * g' :=
  ((act_eq_iff h' _).1 (by
    rw [← act_mul, mul_assoc, mul_inv_cancel_left, act_mul, act_divide])).symm

/-- The division map commutes with a change of the ring of values. -/
theorem divide_comp {T' : Type u} [CommRing T'] [Algebra k T'] (f : T →ₐ[k] T')
    (h : p.comp P.str = q.comp P.str) (h' : (f.comp p).comp P.str = (f.comp q).comp P.str) :
    divide P h' = Points.map f (divide P h) := by
  refine ((act_eq_iff h' _).1 (.trans ?_ (congrArg f.comp (act_divide h)))).symm
  have key : Algebra.TensorProduct.lift (f.comp p) (Points.map f (divide P h)).hom
      (fun _ _ => .all _ _) =
        f.comp (Algebra.TensorProduct.lift p (divide P h).hom fun _ _ => .all _ _) := by
    ext x <;> simp
  exact congrArg (AlgHom.comp · P.coact) key

/-- The identity and the complex conjugation agree on the real numbers. -/
theorem conj_comp_str : (AlgHom.id ℝ ℂ).comp Torsor.complexTorsor.str =
    (Complex.conjAe : ℂ →ₐ[ℝ] ℂ).comp Torsor.complexTorsor.str :=
  Subsingleton.elim _ _

/-- The complex numbers are a torsor over the real numbers under the group of the square roots of
one.  The identity and the complex conjugation are two complex points of it, and their quotient is
the square root `-1`. -/
theorem divide_conj : (divide Torsor.complexTorsor conj_comp_str).hom Torsor.signChar = -1 := by
  have e := DFunLike.congr_fun (act_divide (P := Torsor.complexTorsor) conj_comp_str) Complex.I
  have e' : Complex.I * (divide Torsor.complexTorsor conj_comp_str).hom Torsor.signChar =
      -Complex.I := by
    refine Eq.trans ?_ (e.trans Complex.conj_I)
    change _ = Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ)
      (divide Torsor.complexTorsor conj_comp_str).hom (fun _ _ => .all _ _)
      (Torsor.complexCoact Complex.I)
    rw [Torsor.complexCoact_I, Algebra.TensorProduct.lift_tmul]
    rfl
  exact mul_left_cancel₀ Complex.I_ne_zero (e'.trans (mul_neg_one _).symm)

end Published2.AffineTorsor.Tests
