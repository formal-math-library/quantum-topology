/-
The idempotented quantum group as a non-unital algebra.
-/
import Mathlib.Algebra.DirectSum.Module
import Canon.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.Idempotented

/-!
# The algebra `U̇`

The idempotented quantum group of a root datum is given in `Canon.QuantumGroup.Idempotented` by
its weight spaces `1_μ U̇ 1_λ = QuantumGroup.Udot.Hom C α h λ μ`, with the products
`1_ν U̇ 1_μ × 1_μ U̇ 1_λ → 1_ν U̇ 1_λ`.  Here the weight spaces are assembled: `U̇` is their direct
sum over all pairs of weights, with the product that extends the products of weight spaces and
vanishes on pairs of weight spaces whose middle weights differ.  It is a non-unital algebra
over `ℚ(q)` in which the idempotents `1_λ` are pairwise orthogonal.

## Main definitions

* `QuantumGroup.Udot.Total C α h`: the direct sum of the weight spaces of `U̇`.
* `QuantumGroup.Udot.Total.nonUnitalRing`: the idempotented quantum group `U̇` as a non-unital
  ring, the product on `QuantumGroup.Udot.Total C α h`.
-/

namespace QuantumGroup

namespace HomSum

variable {X : Type*} [DecidableEq X] (R : Type*) [CommRing R] (H : X → X → Type*)
  [∀ a b, AddCommGroup (H a b)] [∀ a b, Module R (H a b)]

/-- Transport of an element of `H a b'` to `H a b` along an equality `b' = b`. -/
def castHom {a b b' : X} (e : b' = b) : H a b' →ₗ[R] H a b :=
  e ▸ LinearMap.id

variable {H}
variable (comp : ∀ a b c, H b c →ₗ[R] H a b →ₗ[R] H a c)

/-- The product of `x` in `H b c` and `y` in `H a b'`, where `p = (b, c)` and `p' = (a, b')`, as
an element of the direct sum of all the `H a b`: the composite `comp x y` in `H a c`, with `y`
applied first, when the middle indices agree, `b' = b`, and zero otherwise. -/
noncomputable def pieceMul (p p' : X × X) :
    H p.1 p.2 →ₗ[R] H p'.1 p'.2 →ₗ[R] DirectSum (X × X) fun p => H p.1 p.2 :=
  if e : p'.2 = p.1 then
    ((comp p'.1 p.1 p.2).compr₂
      (DirectSum.lof R (X × X) (fun p => H p.1 p.2) (p'.1, p.2))).compl₂ (castHom R H e)
  else 0

/-- The bilinear product on the direct sum of the spaces `H a b` over all pairs `(a, b)` that
extends a composition `comp : H b c × H a b → H a c`: on homogeneous elements it is `pieceMul`,
so two homogeneous elements whose middle indices differ have product zero. -/
noncomputable def mul :
    (DirectSum (X × X) fun p => H p.1 p.2) →ₗ[R] (DirectSum (X × X) fun p => H p.1 p.2) →ₗ[R]
      DirectSum (X × X) fun p => H p.1 p.2 :=
  DirectSum.toModule R (X × X) _ fun p =>
    (DirectSum.toModule R (X × X) _ fun p' => (pieceMul R comp p p').flip).flip

theorem mul_of_of (p p' : X × X) (x : H p.1 p.2) (y : H p'.1 p'.2) :
    mul R comp (DirectSum.of (fun p : X × X => H p.1 p.2) p x)
      (DirectSum.of (fun p : X × X => H p.1 p.2) p' y) = pieceMul R comp p p' x y := by
  rw [mul, ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof,
    LinearMap.flip_apply, DirectSum.toModule_lof, LinearMap.flip_apply]

/-- The product of two homogeneous elements with matching middle index. -/
theorem mul_of_of_same (a b c : X) (x : H b c) (y : H a b) :
    mul R comp (DirectSum.of (fun p : X × X => H p.1 p.2) (b, c) x)
      (DirectSum.of (fun p : X × X => H p.1 p.2) (a, b) y) =
      DirectSum.of (fun p : X × X => H p.1 p.2) (a, c) (comp a b c x y) := by
  rw [mul_of_of, pieceMul, dif_pos rfl]
  rfl

/-- The product of two homogeneous elements whose middle indices differ is zero. -/
theorem mul_of_of_ne (a b b' c : X) (hb : b' ≠ b) (x : H b c) (y : H a b') :
    mul R comp (DirectSum.of (fun p : X × X => H p.1 p.2) (b, c) x)
      (DirectSum.of (fun p : X × X => H p.1 p.2) (a, b') y) = 0 := by
  rw [mul_of_of, pieceMul, dif_neg hb]
  rfl

/-- The product is associative when the composition is. -/
theorem mul_assoc (hcomp : ∀ (a b c d : X) (x : H c d) (y : H b c) (z : H a b),
      comp a b d (comp b c d x y) z = comp a c d x (comp a b c y z))
    (x y z : DirectSum (X × X) fun p => H p.1 p.2) :
    mul R comp (mul R comp x y) z = mul R comp x (mul R comp y z) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | of p x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | of p' y =>
      induction z using DirectSum.induction_on with
      | zero => simp
      | add z z' hz hz' => simp [hz, hz']
      | of p'' z =>
        obtain ⟨c, d⟩ := p
        obtain ⟨b, c'⟩ := p'
        obtain ⟨a, b'⟩ := p''
        by_cases hc : c' = c
        · subst hc
          by_cases hb : b' = b
          · subst hb
            rw [mul_of_of_same, mul_of_of_same, mul_of_of_same, mul_of_of_same, hcomp]
          · rw [mul_of_of_same, mul_of_of_ne R comp a b b' d hb, mul_of_of_ne R comp a b b' c' hb,
              map_zero]
        · rw [mul_of_of_ne R comp b c c' d hc, map_zero, LinearMap.zero_apply]
          by_cases hb : b' = b
          · subst hb
            rw [mul_of_of_same, mul_of_of_ne R comp a c c' d hc]
          · rw [mul_of_of_ne R comp a b b' c' hb, map_zero]

end HomSum

namespace Udot

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] [DecidableEq X]
  (α : I → X) (h : I → X →+ ℤ)

/-- The product of weight spaces of the idempotented quantum group `U̇`: the `ℚ(q)`-bilinear map
`1_nu U̇ 1_mu × 1_mu U̇ 1_lam → 1_nu U̇ 1_lam`, `(x, y) ↦ x y`, induced by the product of words
(`UdotOver.comp` over `ℚ(q)` at the indeterminate `q`).  The product of the integral form,
`AUdot.comp`, is its restriction. -/
noncomputable def comp (lam mu nu : X) :
    Hom C α h mu nu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam nu :=
  UdotOver.comp C α h (RatFunc ℚ) indeterminate lam mu nu

/-- The underlying vector space of the idempotented quantum group `U̇`: the direct sum, over all
pairs of weights `(lam, mu)`, of the weight spaces `1_mu U̇ 1_lam`; the first weight of the pair
is the right weight and the second the left weight of the summand. -/
abbrev Total : Type _ :=
  DirectSum (X × X) fun p => Hom C α h p.1 p.2

/-- The product of `U̇` as a `ℚ(q)`-bilinear map on the direct sum of the weight spaces. -/
noncomputable def mulHom : Total C α h →ₗ[RatFunc ℚ] Total C α h →ₗ[RatFunc ℚ] Total C α h :=
  HomSum.mul (RatFunc ℚ) (comp C α h)

/-- The idempotented quantum group `U̇` of a root datum of type `C`, with weights `X`, simple
roots `α i` and simple coroots `h i`, as a ring without unit: the direct sum
`U̇ = ⨁ 1_mu U̇ 1_lam` of its weight spaces over all pairs of weights `(lam, mu)`, with the
product that is bilinear over `ℚ(q)` and given on the summands as follows.  For `x` in
`1_nu U̇ 1_mu` and `y` in `1_mu' U̇ 1_lam` the product `x y` is the product of weight spaces, an
element of `1_nu U̇ 1_lam`, when `mu' = mu`, and it is `0` when `mu' ≠ mu`.  In particular the
idempotents `1_lam` are pairwise orthogonal, `1_lam 1_mu = 0` for `lam ≠ mu`, and
`E_i 1_lam = 1_(lam + α i) E_i 1_lam`.  An element of the summand `1_mu U̇ 1_lam` has right
weight `lam` and left weight `mu`.

See more: khovanov-lauda-iii p.8
See more: khovanov-lauda-iii p.7
See more: khovanov-lauda-iii p.2
See more: khovanov-lauda-iii p.8
Convention: `U̇` is assembled from its weight spaces `Udot.Hom`, which are generated by the `E_i 1_λ` and `F_i 1_λ`; it is not cut out of an algebra obtained from `U` by adjoining idempotents, and the `K_μ`, which act on `1_λ` by the scalars `q^⟨μ, λ⟩`, do not appear; the vector space structure over `ℚ(q)` is that of the direct sum; the root datum is `X`, `α`, `h` with `h i (α j) = a i j` and nothing more is asked of it; for other families `α`, `h` the weight spaces are zero and so is the algebra; equality of weights is assumed decidable. -/
noncomputable instance Total.nonUnitalRing : NonUnitalRing (Total C α h) :=
  { (inferInstance : AddCommGroup (Total C α h)) with
    mul := fun x y => mulHom C α h x y
    left_distrib := fun x y z => map_add (mulHom C α h x) y z
    right_distrib := fun x y z => LinearMap.map_add₂ (mulHom C α h) x y z
    zero_mul := fun x => LinearMap.map_zero₂ (mulHom C α h) x
    mul_zero := fun x => map_zero (mulHom C α h x)
    mul_assoc := fun x y z => HomSum.mul_assoc (RatFunc ℚ) (comp C α h)
      (fun a b c d x y z => UdotOver.comp_assoc C α h (RatFunc ℚ) indeterminate a b c d x y z)
      x y z }

end Udot

end QuantumGroup
