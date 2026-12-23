import Canon.Algebra.QuadraticForm.MetricGroup
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The hyperbolic plane and the semion

Two metric groups with values in the units of a domain `R`. The case of the source is a field that
is algebraically closed of characteristic zero, where the hyperbolic plane is taken for `n` prime.

## Main definitions

* `Published.MetricGroup.hyperbolicPlane n hζ`: the group `(ℤ/n)²` with the quadratic form
  `(x, y) ↦ ζ ^ (x * y)`, for a primitive `n`-th root of unity `ζ`. For `n = 2` the form is
  `(x, y) ↦ (-1) ^ (x * y)`.
* `Published.MetricGroup.semion hi`: the group `ℤ/2` with the quadratic form `a ↦ i ^ a²`, for a
  square root `i` of `-1`.
-/

namespace Published.MetricGroup

/-- For an additive character `ψ` of a commutative ring the map `(x, y) ↦ ψ (x * y)` has the
multiplicative polar form `ψ (x * y' + y * x')`. -/
theorem addChar_mul_add {A M : Type*} [CommRing A] [CommGroup M] (ψ : AddChar A M) (u v : A × A) :
    ψ ((u + v).1 * (u + v).2) / (ψ (u.1 * u.2) * ψ (v.1 * v.2)) = ψ (u.1 * v.2 + u.2 * v.1) := by
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_sub_eq_div, Prod.fst_add, Prod.snd_add]
  congr 1
  ring

/-- The polar form of `(x, y) ↦ ψ (x * y)` is multiplicative in the first variable. -/
theorem addChar_mul_polar {A M : Type*} [CommRing A] [CommGroup M] (ψ : AddChar A M)
    (u v w : A × A) :
    ψ ((u + v + w).1 * (u + v + w).2) / (ψ ((u + v).1 * (u + v).2) * ψ (w.1 * w.2)) =
      ψ ((u + w).1 * (u + w).2) / (ψ (u.1 * u.2) * ψ (w.1 * w.2)) *
        (ψ ((v + w).1 * (v + w).2) / (ψ (v.1 * v.2) * ψ (w.1 * w.2))) := by
  rw [addChar_mul_add, addChar_mul_add, addChar_mul_add, ← AddChar.map_add_eq_mul, Prod.fst_add,
    Prod.snd_add]
  congr 1
  ring

/-- For an element `i` with `i ^ 4 = 1` the polar form of `a ↦ i ^ a²` on `ℤ/2` is multiplicative in
the first variable. -/
theorem pow_val_sq_polar {M : Type*} [CommGroup M] {i : M} (hi : i ^ 4 = 1) (a b c : ZMod 2) :
    i ^ (a + b + c).val ^ 2 / (i ^ (a + b).val ^ 2 * i ^ c.val ^ 2) =
      i ^ (a + c).val ^ 2 / (i ^ a.val ^ 2 * i ^ c.val ^ 2) *
        (i ^ (b + c).val ^ 2 / (i ^ b.val ^ 2 * i ^ c.val ^ 2)) := by
  have h (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
  have h0 : (1 + 1 : ZMod 2) = 0 := rfl
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h2 : i⁻¹ * i⁻¹ * (i⁻¹ * i⁻¹) = 1 := by
    rw [← mul_inv, ← mul_inv, ← sq, ← sq, ← pow_mul, hi, inv_one]
  obtain rfl | rfl := h a <;> obtain rfl | rfl := h b <;> obtain rfl | rfl := h c <;>
    simp [h0, h1, h2]

variable {R : Type*} [CommRing R] [IsDomain R]

/-- For a primitive `n`-th root of unity `ζ` in a domain, a homomorphism to the units sends each
element killed by `n` to a power of `ζ`. -/
theorem exists_zmodChar_eq {n : ℕ} [NeZero n] {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ n)
    {A : Type*} [AddCommGroup A] (f : A →ₗ[ℤ] Additive Rˣ) {a : A} (ha : n • a = 0) :
    ∃ x : ZMod n, Additive.ofMul (AddChar.zmodChar n hζ.pow_eq_one x) = f a := by
  have h : (f a).toMul ∈ rootsOfUnity n R := by
    rw [mem_rootsOfUnity, ← toMul_nsmul, ← map_nsmul, ha, map_zero, toMul_zero]
  obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_mem_rootsOfUnity h
  exact ⟨k, by rw [AddChar.zmodChar_apply', hk, ofMul_toMul]⟩

/-- The polar form `ζ ^ (x * y' + y * x')` identifies `(ℤ/n)²` with its homomorphisms to the units
of a domain, for a primitive `n`-th root of unity `ζ`. -/
theorem bijective_polarBilin_hyperbolic {n : ℕ} [NeZero n] {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ n)
    (Q : QuadraticMap ℤ (ZMod n × ZMod n) (Additive Rˣ))
    (hQ : ∀ v, Q v = Additive.ofMul (AddChar.zmodChar n hζ.pow_eq_one (v.1 * v.2))) :
    Function.Bijective Q.polarBilin := by
  have hb (u v : ZMod n × ZMod n) : Q.polarBilin u v =
      Additive.ofMul (AddChar.zmodChar n hζ.pow_eq_one (u.1 * v.2 + u.2 * v.1)) := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hQ, hQ, hQ, sub_sub, ← ofMul_mul,
      ← ofMul_div, addChar_mul_add]
  have hψ (x : ZMod n) (hx : Additive.ofMul (AddChar.zmodChar n hζ.pow_eq_one x) = 0) :
      x = 0 := by
    rw [ofMul_eq_zero, AddChar.zmodChar_apply, hζ.pow_eq_one_iff_dvd] at hx
    exact (ZMod.val_eq_zero x).1 (Nat.eq_zero_of_dvd_of_lt hx x.val_lt)
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => Prod.ext (hψ _ ?_) (hψ _ ?_), fun f => ?_⟩
  · simpa [hb] using LinearMap.congr_fun hu (0, 1)
  · simpa [hb] using LinearMap.congr_fun hu (1, 0)
  · have h0 (v : ZMod n × ZMod n) : n • v = 0 := by ext <;> simp
    obtain ⟨x, hx⟩ := exists_zmodChar_eq hζ f (h0 (0, 1))
    obtain ⟨y, hy⟩ := exists_zmodChar_eq hζ f (h0 (1, 0))
    refine ⟨(x, y), LinearMap.ext fun v => ?_⟩
    have hv : v = v.1.val • (1, 0) + v.2.val • (0, 1) := by ext <;> simp
    rw [hv, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul, ← hx, ← hy, hb, hb]
    simp

/-- A quadratic form on `ℤ/2` with a value `i` at `1` such that `i ^ 2 = -1` identifies `ℤ/2` with
its homomorphisms to the units of a domain in which `2 ≠ 0`. -/
theorem bijective_polarBilin_semion [NeZero (2 : R)] {i : Rˣ} (hi : i ^ 2 = -1)
    (Q : QuadraticMap ℤ (ZMod 2) (Additive Rˣ)) (hQ : Q 1 = Additive.ofMul i) :
    Function.Bijective Q.polarBilin := by
  have hu : (-1 : Rˣ) ≠ 1 := fun h => by
    have := congrArg Units.val h
    rw [Units.val_neg, Units.val_one, neg_eq_iff_add_eq_zero, one_add_one_eq_two] at this
    exact NeZero.ne _ this
  have hζ : IsPrimitiveRoot (-1 : Rˣ) 2 :=
    IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime neg_one_sq hu)
  have hb : Q.polarBilin 1 1 = Additive.ofMul (-1) := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hQ,
      show (1 + 1 : ZMod 2) = 0 from rfl, QuadraticMap.map_zero, ← ofMul_one, ← ofMul_div,
      ← ofMul_div, div_div, ← sq, hi, one_div, inv_neg_one]
  have h1 (a : ZMod 2) : a.val • (1 : ZMod 2) = a := by rw [nsmul_one, ZMod.natCast_zmod_val]
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun f => ?_⟩
  · refine (show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) a fun h => hu ?_
    rw [← Additive.ofMul.injective.eq_iff, ← hb, ← h, ha, LinearMap.zero_apply, ofMul_one]
  · obtain ⟨x, hx⟩ := exists_zmodChar_eq hζ f (show 2 • (1 : ZMod 2) = 0 from rfl)
    refine ⟨x, LinearMap.ext fun a => ?_⟩
    rw [← h1 a, map_nsmul, map_nsmul, ← hx, ← h1 x, map_nsmul, LinearMap.smul_apply, hb, h1,
      AddChar.zmodChar_apply, ofMul_pow]

/-- The hyperbolic plane: the group `(ℤ/n)²` with the hyperbolic quadratic form
`(x, y) ↦ ζ ^ (x * y)`, where `ζ` is a primitive `n`-th root of unity in a domain.

See more: dgno-braided-fusion-i p.77 -/
def hyperbolicPlane (n : ℕ) [NeZero n] {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ n) : MetricGroup Rˣ where
  carrier := ZMod n × ZMod n
  form := QuadraticMap.ofMul (fun v => AddChar.zmodChar n hζ.pow_eq_one (v.1 * v.2))
    (fun v => by rw [Prod.fst_neg, Prod.snd_neg, neg_mul_neg]) (addChar_mul_polar _)
  polarNondegenerate := bijective_polarBilin_hyperbolic hζ _ fun _ => rfl

/-- The semion: the group `ℤ/2` with the quadratic form `a ↦ i ^ a²`, that is `0 ↦ 1` and `1 ↦ i`,
where `i` is a unit with `i ^ 2 = -1` in a domain in which `2 ≠ 0`.

See more: dgno-braided-fusion-i p.74 -/
def semion [NeZero (2 : R)] {i : Rˣ} (hi : i ^ 2 = -1) : MetricGroup Rˣ where
  carrier := ZMod 2
  form := QuadraticMap.ofMul (fun a => i ^ a.val ^ 2) (fun a => by rw [ZMod.neg_eq_self_mod_two])
    (pow_val_sq_polar (by rw [pow_mul i 2 2, hi, neg_one_sq]))
  polarNondegenerate := bijective_polarBilin_semion hi _ (congrArg Additive.ofMul (pow_one i))

end Published.MetricGroup
