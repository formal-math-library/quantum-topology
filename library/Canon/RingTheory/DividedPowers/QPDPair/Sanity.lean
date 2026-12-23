import Canon.RingTheory.DividedPowers.QPDPair
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DividedPowers.RatAlgebra

open CategoryTheory DeltaStructure

universe u

namespace QPDPairSanity

variable (p : ℕ) [hp : Fact p.Prime]

private theorem mul_binomialCorrection' {R : Type*} [CommRing R] (x y : R) :
    (p : R) * binomialCorrection p x y = x ^ p + y ^ p - (x + y) ^ p := by
  rw [add_pow_prime_eq' hp.out x y, binomialCorrection]; ring

omit hp in
private theorem exists_delta_of_lift' {R : Type*} [CommRing R] (ψ : R →+* R)
    (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r) : ∃ d : R → R, ∀ x, ψ x = x ^ p + p * d x :=
  ⟨fun x => (hψ x).choose, fun x => (hψ x).choose_spec⟩

/-- The δ-structure `δ(x) = (ψ(x) - x^p)/p` of a Frobenius lift on a `p`-torsionfree
ring. -/
noncomputable def ofLift {R : Type*} [CommRing R]
    (hR : ∀ r : R, (p : R) * r = 0 → r = 0) (ψ : R →+* R)
    (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r) : DeltaStructure p R :=
  have cancel : ∀ a b : R, (p : R) * a = p * b → a = b := fun a b h =>
    sub_eq_zero.1 (hR _ (by rw [mul_sub, h, sub_self]))
  have hs := (exists_delta_of_lift' p ψ hψ).choose_spec
  { delta := (exists_delta_of_lift' p ψ hψ).choose
    delta_zero := cancel _ _ (by
      have h := hs 0; rw [map_zero, zero_pow hp.out.ne_zero] at h; linear_combination -h)
    delta_one := cancel _ _ (by have h := hs 1; rw [map_one, one_pow] at h; linear_combination -h)
    delta_mul := fun x y => cancel _ _ (by
      have h := hs (x * y); rw [map_mul] at h
      linear_combination
        ψ y * hs x + (x ^ p + p * (exists_delta_of_lift' p ψ hψ).choose x) * hs y - h)
    delta_add := fun x y => cancel _ _ (by
      have h := hs (x + y); rw [map_add] at h
      linear_combination hs x + hs y - h - mul_binomialCorrection' p x y) }

theorem frobenius_ofLift {R : Type*} [CommRing R] (hR : ∀ r : R, (p : R) * r = 0 → r = 0)
    (ψ : R →+* R) (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r) (x : R) :
    (ofLift p hR ψ hψ).frobenius x = ψ x :=
  ((exists_delta_of_lift' p ψ hψ).choose_spec x).symm

theorem padic_torsionFree : ∀ r : ℤ_[p], (p : ℤ_[p]) * r = 0 → r = 0 :=
  fun _ h => (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.out.ne_zero)

theorem padic_lift (x : ℤ_[p]) : ∃ r, RingHom.id ℤ_[p] x = x ^ p + p * r := by
  have hmem : x - x ^ p ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  exact ⟨r, by rw [RingHom.id_apply]; linear_combination hr⟩

/-- The δ-structure on `ℤ_p` with Frobenius `id`, `δ(x) = (x - x^p)/p`. -/
noncomputable def padicDelta : DeltaStructure p ℤ_[p] :=
  ofLift p (padic_torsionFree p) (RingHom.id ℤ_[p]) (padic_lift p)

theorem rat_torsionFree : ∀ r : ℚ, (p : ℚ) * r = 0 → r = 0 :=
  fun _ h => (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.out.ne_zero)

theorem rat_lift (x : ℚ) : ∃ r, RingHom.id ℚ x = x ^ p + p * r := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  exact ⟨(x - x ^ p) * (p : ℚ)⁻¹, by
    rw [RingHom.id_apply, mul_left_comm, mul_inv_cancel₀ hp0, mul_one]; ring⟩

/-- The δ-structure on `ℚ` with Frobenius `id`. -/
noncomputable def ratDelta : DeltaStructure p ℚ :=
  ofLift p (rat_torsionFree p) (RingHom.id ℚ) (rat_lift p)

omit hp in
/-- The zero δ-ring. -/
def unitDelta : DeltaStructure p Unit where
  delta _ := 0
  delta_zero := rfl
  delta_one := rfl
  delta_mul _ _ := Subsingleton.elim _ _
  delta_add _ _ := Subsingleton.elim _ _

/-- Classical `J`-adic completeness gives derived `J`-completeness: for `f ∈ J`,
`(x_n) ↦ (x_n - f x_{n+1})` is bijective on `∏_ℕ A`. -/
theorem bijective_of_isAdicComplete {A : Type*} [CommRing A] (J : Ideal A) [IsAdicComplete J A]
    {f : A} (hf : f ∈ J) : Function.Bijective fun x : ℕ → A => fun n => x n - f * x (n + 1) := by
  have mem : ∀ (k : ℕ) (a : A), a ∈ (J ^ k • ⊤ : Submodule A A) ↔ a ∈ J ^ k := fun k a =>
    ⟨fun h => Submodule.smul_le.2 (fun r hr n _ => (J ^ k).mul_mem_right n hr) h,
      fun h => by simpa using Submodule.smul_mem_smul h (Submodule.mem_top (x := (1 : A)))⟩
  have haus : ∀ a : A, (∀ k, a ∈ J ^ k) → a = 0 := fun a h =>
    IsHausdorff.haus' (I := J) a fun k => SModEq.zero.2 ((mem k a).2 (h k))
  constructor
  · intro x y hxy
    have hz : ∀ n, x n - y n = f * (x (n + 1) - y (n + 1)) := fun n => by
      have h := congrFun hxy n; simp only at h; linear_combination h
    have key : ∀ k n, x n - y n ∈ J ^ k := by
      intro k; induction k with
      | zero => intro n; simp
      | succ k ih => intro n; rw [hz n, pow_succ']; exact Ideal.mul_mem_mul hf (ih (n + 1))
    funext n; exact sub_eq_zero.1 (haus _ (fun k => key k n))
  · intro y
    let t : ℕ → ℕ → A := fun m =>
      Nat.rec (motive := fun _ => ℕ → A) (fun _ => 0) (fun _ g n => y n + f * g (n + 1)) m
    have t_succ : ∀ m n, t (m + 1) n = y n + f * t m (n + 1) := fun _ _ => rfl
    have cauchy : ∀ m d n, t (m + d) n - t m n ∈ J ^ m := by
      intro m d; induction m with
      | zero => intro n; simp
      | succ m ih =>
        intro n
        rw [show m + 1 + d = (m + d) + 1 by omega, t_succ, t_succ,
          show y n + f * t (m + d) (n + 1) - (y n + f * t m (n + 1)) =
            f * (t (m + d) (n + 1) - t m (n + 1)) by ring, pow_succ']
        exact Ideal.mul_mem_mul hf (ih (n + 1))
    have lim : ∀ n, ∃ L : A, ∀ m, t m n ≡ L [SMOD (J ^ m • ⊤ : Submodule A A)] := fun n =>
      IsPrecomplete.prec' (I := J) (fun m => t m n) fun {m m'} h => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        refine SModEq.sub_mem.2 ((mem _ _).2 ?_)
        rw [← neg_sub]; exact neg_mem (cauchy m d n)
    choose z hz using lim
    refine ⟨z, funext fun n => sub_eq_zero.1 (haus _ fun k => ?_)⟩
    have ha : z n - t (k + 1) n ∈ J ^ k := by
      have h := (mem _ _).1 (SModEq.sub_mem.1 (hz n (k + 1)))
      rw [← neg_sub] at h
      exact Ideal.pow_le_pow_right (Nat.le_succ k) (by simpa using neg_mem h)
    have hb : z (n + 1) - t k (n + 1) ∈ J ^ k := by
      have h := (mem _ _).1 (SModEq.sub_mem.1 (hz (n + 1) k))
      rw [← neg_sub] at h
      simpa using neg_mem h
    have e : z n - f * z (n + 1) - y n = (z n - t (k + 1) n) - f * (z (n + 1) - t k (n + 1)) := by
      rw [t_succ]; ring
    rw [e]; exact sub_mem ha (Ideal.mul_mem_left _ f hb)

/-- A principal ideal `(a)` generated by a non-zero-divisor is an invertible module. -/
theorem invertible_span_singleton {A : Type u} [CommRing A] (a : A)
    (ha : ∀ r : A, a * r = 0 → r = 0) : Module.Invertible A (Ideal.span {a}) := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton A A a) := by
    intro x y h
    have h' : x * a = y * a := by simpa using h
    exact sub_eq_zero.1 (ha _ (by linear_combination h'))
  exact Module.Invertible.congr ((LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range A A a).symm))

omit hp in
theorem unit_mem (I : Ideal Unit) (x : Unit) : x ∈ I := by
  rw [Subsingleton.elim x 0]; exact I.zero_mem

omit hp in
theorem isZero_moduleCat_unit (X : ModuleCat.{0} Unit) : Limits.IsZero X := by
  have := Module.subsingleton Unit X
  exact ModuleCat.isZero_of_subsingleton X

omit hp in
/-- At `q = 1` the q-integer is the integer, `[n]_1 = n`.
Catalogue: nt-not-q-integer-and-q-factorial. -/
theorem qNat_one {R : Type*} [CommRing R] (n : ℕ) : qNat (1 : R) n = n := by
  simp [qNat]

omit hp in
/-- Characterisation: `[n]_q (q - 1) = q^n - 1`, i.e. `[n]_q = (q^n - 1)/(q - 1)`.
Catalogue: nt-not-q-integer-and-q-factorial. -/
theorem qNat_mul_sub_one {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qNat q n * (q - 1) = q ^ n - 1 :=
  geom_sum_mul q n

omit hp in
/-- Degenerate: `[0]_q = 0` and `[1]_q = 1`.
Catalogue: nt-not-q-integer-and-q-factorial. -/
theorem qNat_zero_one {R : Type*} [CommRing R] (q : R) : qNat q 0 = 0 ∧ qNat q 1 = 1 := by
  simp [qNat]

omit hp in
/-- At `q = 1` the q-factorial is the factorial, `[n]_1! = n!`.
Catalogue: nt-not-q-integer-and-q-factorial. -/
theorem qNatFactorial_one {R : Type*} [CommRing R] (n : ℕ) :
    qNatFactorial (1 : R) n = n.factorial := by
  induction n with
  | zero => simp [qNatFactorial]
  | succ n ih =>
    rw [qNatFactorial, Finset.prod_range_succ, ← qNatFactorial, ih, qNat_one, Nat.factorial_succ]
    push_cast; ring

omit hp in
/-- Example: `[3]_q! = 1 · (1 + q) · (1 + q + q²)`.
Catalogue: nt-not-q-integer-and-q-factorial. -/
theorem qNatFactorial_three {R : Type*} [CommRing R] (q : R) :
    qNatFactorial q 3 = (1 + q) * (1 + q + q ^ 2) := by
  simp [qNatFactorial, qNat, Finset.prod_range_succ, Finset.sum_range_succ]

omit hp in
/-- Characterisation: `[p]_q γ(x) = φ(x) - [p]_q δ(x)`.
Catalogue: nt-con-the-divided-p-q-th-power-x. -/
theorem qNat_mul_qDividedPow {R : Type*} [CommRing R] (D : DeltaStructure p R) (q : R)
    (hq : IsSMulRegular R (qNat q p)) (x : R) (hx : D.frobenius x ∈ Ideal.span {qNat q p}) :
    qNat q p * D.qDividedPow q hq x hx = D.frobenius x - qNat q p * D.delta x := by
  have h := (Ideal.mem_span_singleton'.1 hx).choose_spec
  rw [DeltaStructure.qDividedPow]
  linear_combination h

omit hp in
/-- Test (Notation 16.1): at `q = 1`, `p γ(x) = x^p`, so `γ(x) = (p - 1)! x^p/p!`.
Catalogue: nt-con-the-divided-p-q-th-power-x. -/
theorem natCast_mul_qDividedPow_one {R : Type*} [CommRing R] (D : DeltaStructure p R)
    (hq : IsSMulRegular R (qNat (1 : R) p)) (x : R)
    (hx : D.frobenius x ∈ Ideal.span {qNat (1 : R) p}) :
    (p : R) * D.qDividedPow 1 hq x hx = x ^ p := by
  have h := qNat_mul_qDividedPow p D 1 hq x hx
  rw [qNat_one] at h
  rw [h, DeltaStructure.frobenius]; ring

open scoped Classical in
/-- Agreement (Notation 16.1) with Mathlib's divided powers of a `ℚ`-algebra: on `ℚ` with
Frobenius `id` and `q = 1`, `γ(x) = (p - 1)! · x^[p]`, `x^[p] = x^p/p!`.
Catalogue: nt-con-the-divided-p-q-th-power-x. -/
theorem qDividedPow_rat_eq_dpow (hq : IsSMulRegular ℚ (qNat (1 : ℚ) p)) (x : ℚ)
    (hx : (ratDelta p).frobenius x ∈ Ideal.span {qNat (1 : ℚ) p}) :
    (ratDelta p).qDividedPow 1 hq x hx =
      ((p - 1).factorial : ℚ) *
        (DividedPowers.RatAlgebra.dividedPowers (⊤ : Ideal ℚ)).dpow p x := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h := natCast_mul_qDividedPow_one p (ratDelta p) hq x hx
  have key : (ratDelta p).qDividedPow 1 hq x hx = x ^ p / p :=
    (eq_div_iff hp0).2 (by linear_combination h)
  have hfac : (p.factorial : ℚ) = p * (p - 1).factorial := by
    rw [← Nat.mul_factorial_pred hp.out.ne_zero]; push_cast; ring
  have hf0 : ((p - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (p - 1).factorial_ne_zero
  rw [DividedPowers.RatAlgebra.dpow_apply, if_pos Submodule.mem_top, Ring.inverse_eq_inv', hfac,
    key, mul_inv]
  field_simp

/-- `(ℤ_p, I)`, Frobenius `id`, `q = 1`, is a q-PD pair for an ideal `I ⊆ (p)` closed under
`x ↦ x^p/p`. -/
noncomputable def padicQPDPairOf (I : Ideal ℤ_[p]) (hI : I ≤ Ideal.span {(p : ℤ_[p])})
    (hγ : ∀ x ∈ I, ∀ y : ℤ_[p], (p : ℤ_[p]) * y = x ^ p → y ∈ I) : QPDPair.{0} p :=
  have e : qNat (1 : ℤ_[p]) p = p := qNat_one p
  have hbot : Ideal.span {(1 : ℤ_[p]) - 1} = ⊥ := by
    rw [sub_self, Ideal.span_singleton_eq_bot]
  have hreg : IsSMulRegular ℤ_[p] (qNat (1 : ℤ_[p]) p) := by
    intro a b hab
    have hab' : (p : ℤ_[p]) * a = p * b := by simpa [e] using hab
    exact sub_eq_zero.1 (padic_torsionFree p _ (by rw [mul_sub, hab', sub_self]))
  { carrier := ℤ_[p]
    delta := padicDelta p
    ideal := I
    q := 1
    delta_q := (padicDelta p).delta_one
    sub_one_mem := by rw [sub_self]; exact zero_mem _
    isPrism := by
      have hcompl : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
        rw [← PadicInt.maximalIdeal_eq_span_p]; infer_instance
      rw [e]
      exact { invertible := invertible_span_singleton _ (padic_torsionFree p)
              derivedComplete := fun f hf => by
                have hf' : f ∈ Ideal.span {(p : ℤ_[p])} ⊔ Ideal.span {(p : ℤ_[p])} := hf
                rw [sup_idem] at hf'
                exact bijective_of_isAdicComplete _ hf'
              mem_sup_frobenius := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _) }
    isBounded := ⟨1, fun y _ => by
      have h0 : (p : ℤ_[p] ⧸ Ideal.span {qNat (1 : ℤ_[p]) p}) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {qNat (1 : ℤ_[p]) p})),
          Ideal.Quotient.eq_zero_iff_mem, e]
        exact Ideal.mem_span_singleton_self _
      rw [h0, pow_one, zero_mul]⟩
    isSMulRegular := hreg
    frobenius_mem := fun x hx => by
      rw [padicDelta, frobenius_ofLift, RingHom.id_apply, e]; exact hI hx
    qDividedPow_mem := fun x hx hxI =>
      hγ x hxI _ (natCast_mul_qDividedPow_one p (padicDelta p) hreg x hx)
    torsionFree := fun y hy => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(1 : ℤ_[p]) - 1})), ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem, hbot,
        Ideal.mem_bot] at hy
      rw [Ideal.Quotient.eq_zero_iff_mem, hbot, Ideal.mem_bot]
      exact padic_torsionFree p a hy
    torAmplitude := ⟨0, fun N _ k => by
      refine @isZero_Tor'_succ_of_projective (ModuleCat.{0} ℤ_[p]) _ _ _ _ _
        (ModuleCat.of ℤ_[p] (ℤ_[p] ⧸ Ideal.span {(1 : ℤ_[p]) - 1})) N ?_ (0 + k)
      exact ModuleCat.projective_of_free
        ((Module.Basis.singleton Unit ℤ_[p]).map (Submodule.quotEquivOfEqBot _ hbot).symm)⟩ }

/-- For `x = p^k c` with `k ≥ 1`, `x^p/p = p^(kp - 1) c^p` lies in `(p^k)`. -/
theorem padic_div_mem_span_pow (k : ℕ) (hk : 1 ≤ k) : ∀ x ∈ Ideal.span {(p : ℤ_[p]) ^ k},
    ∀ y : ℤ_[p], (p : ℤ_[p]) * y = x ^ p → y ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
  intro x hx y hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨m, hm⟩ : ∃ m, k * p = m + k + 1 := by
    have := hp.out.two_le
    have : k * 2 ≤ k * p := Nat.mul_le_mul_left k this
    exact ⟨k * p - k - 1, by omega⟩
  have hy' : y = c ^ p * (p : ℤ_[p]) ^ m * (p : ℤ_[p]) ^ k := by
    refine sub_eq_zero.1 (padic_torsionFree p _ ?_)
    rw [mul_sub, hy, mul_pow, ← pow_mul, hm]; ring
  rw [hy']
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- Model: the crystalline pair `(ℤ_p, (p))`, Frobenius `id`, `q = 1` (Remark 16.3): a q-PD pair,
and a δ-PD pair. See more: Bhatt–Scholze, Prisms and prismatic cohomology, Remark 16.3.
Catalogue: nt-def-q-pd-pair-q-divided-power-algebra. -/
noncomputable def padicQPDPair : QPDPair.{0} p :=
  padicQPDPairOf p (Ideal.span {(p : ℤ_[p])}) le_rfl (fun x hx y hy => by
    have h := padic_div_mem_span_pow p 1 le_rfl x (by rwa [pow_one]) y hy
    rwa [pow_one] at h)

/-- The q-PD pair `(ℤ_p, (p²))`, Frobenius `id`, `q = 1`. -/
noncomputable def padicSqQPDPair : QPDPair.{0} p :=
  padicQPDPairOf p (Ideal.span {(p : ℤ_[p]) ^ 2})
    (Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self _ two_ne_zero))
    (padic_div_mem_span_pow p 2 one_le_two)

/-- The map of q-PD pairs `(ℤ_p, (p²)) → (ℤ_p, (p))`, identity on `ℤ_p`. -/
noncomputable def padicQPDPairHom : QPDPair.Hom (padicSqQPDPair p) (padicQPDPair p) where
  toRingHom := RingHom.id ℤ_[p]
  map_delta' _ := rfl
  map_ideal := by
    change (Ideal.span {(p : ℤ_[p]) ^ 2}).map (RingHom.id ℤ_[p]) ≤ Ideal.span {(p : ℤ_[p])}
    rw [Ideal.map_id]
    exact Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self _ two_ne_zero)
  map_q := rfl

/-- Model: the crystalline q-PD pair `(ℤ_2, (2))`, Frobenius `id`, `q = 1` (Remark 16.3, `p = 2`).
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 16.2 and Remark 16.3.
Catalogue: nt-def-q-pd-pair-q-divided-power-algebra. -/
noncomputable def padicQPDPairTwo : QPDPair.{0} 2 :=
  padicQPDPair 2

/-- Model: the map of q-PD pairs `(ℤ_2, (4)) → (ℤ_2, (2))`, identity on `ℤ_2`, sending the q-PD
ideal `(4)` into `(2)` and `q = 1` to `q = 1`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 16.2.
Catalogue: nt-def-q-pd-pair-q-divided-power-algebra. -/
noncomputable def padicQPDPairHomTwo : QPDPair.Hom (padicSqQPDPair 2) (padicQPDPair 2) :=
  padicQPDPairHom 2

/-- Test (Remark 16.3, `q = 1`): the crystalline pair `(ℤ_p, (p))`, Frobenius `id`, with
`q = 1` is a q-PD pair, and a δ-PD pair.
Catalogue: nt-def-q-pd-pair-q-divided-power-algebra. -/
theorem exists_qPDPair_padic : ∃ P : QPDPair.{0} p, P.toDeltaPair =
    { carrier := ℤ_[p], delta := padicDelta p, ideal := Ideal.span {(p : ℤ_[p])} } ∧
    P.IsDeltaPD :=
  ⟨padicQPDPair p, rfl, sub_self _⟩

omit hp in
/-- Degenerate: the zero ring with its unit ideal (and `q = 1`) is a q-PD pair.
Catalogue: nt-def-q-pd-pair-q-divided-power-algebra. -/
theorem exists_qPDPair_zero : ∃ P : QPDPair.{0} p,
    P.toDeltaPair = { carrier := Unit, delta := unitDelta p, ideal := ⊤ } :=
  ⟨{ carrier := Unit
     delta := unitDelta p
     ideal := ⊤
     q := 1
     delta_q := rfl
     sub_one_mem := Submodule.mem_top
     isPrism :=
      { invertible := Module.Invertible.congr (M := Unit) (LinearEquiv.ofSubsingleton _ _)
        derivedComplete := fun _ _ =>
          ⟨Function.injective_of_subsingleton _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩
        mem_sup_frobenius := unit_mem _ _ }
     isBounded := ⟨0, fun y _ => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [pow_zero, one_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact unit_mem _ _⟩
     isSMulRegular := fun a b _ => Subsingleton.elim a b
     frobenius_mem := fun _ _ => unit_mem _ _
     qDividedPow_mem := fun _ _ _ => unit_mem _ _
     torsionFree := fun y _ => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq_zero_iff_mem.2 (unit_mem _ _)
     torAmplitude := ⟨0, fun _ _ _ => isZero_moduleCat_unit _⟩ }, rfl⟩

omit hp in
/-- Non-instance: a q-PD pair with `I = D` lives on the zero ring, since `φ(1) = 1 ∈ [p]_q D`
forces `(p, [p]_q) = D`, and `D` is derived complete for it.
Catalogue: nt-def-q-pd-pair-q-divided-power-algebra. -/
theorem subsingleton_of_ideal_eq_top (P : QPDPair.{u} p) (h : P.ideal = ⊤) :
    Subsingleton P.carrier := by
  have hf : P.delta.frobenius 1 = 1 := by
    rw [DeltaStructure.frobenius, P.delta.delta_one, one_pow, mul_zero, add_zero]
  have h1 : (1 : P.carrier) ∈ Ideal.span {qNat P.q p} := by
    rw [← hf]; exact P.frobenius_mem 1 (by rw [h]; exact Submodule.mem_top)
  have h2 : (1 : P.carrier) ∈ Ideal.span {(p : P.carrier)} ⊔ Ideal.span {qNat P.q p} :=
    Ideal.mem_sup_right h1
  have inj := (P.isPrism.derivedComplete 1 h2).1
    (a₁ := fun _ => (1 : P.carrier)) (a₂ := 0) (funext fun n => by simp)
  exact subsingleton_of_zero_eq_one (congrFun inj 0).symm

omit hp in
/-- Source (Remark 16.3): in a δ-PD pair `D` is `p`-torsionfree.
Catalogue: nt-def-pd-pair. -/
theorem torsionFree_of_isDeltaPD (P : QPDPair.{u} p) (h : P.IsDeltaPD) :
    ∀ a b : P.carrier, (p : P.carrier) * a = p * b → a = b := by
  have hq : P.q = 1 := sub_eq_zero.1 h
  have := P.isSMulRegular
  rw [hq, qNat_one] at this
  exact fun a b hab => this hab

omit hp in
/-- Source (Remark 16.3): in a δ-PD pair, `x^p ∈ p I` for `x ∈ I` (the classical `x^p/p ∈ I`).
Catalogue: nt-def-pd-pair. -/
theorem pow_mem_of_isDeltaPD (P : QPDPair.{u} p) (h : P.IsDeltaPD) (x : P.carrier)
    (hx : x ∈ P.ideal) : ∃ y ∈ P.ideal, x ^ p = p * y := by
  have hq : P.q = 1 := sub_eq_zero.1 h
  have hf := P.frobenius_mem x hx
  refine ⟨_, P.qDividedPow_mem x hf hx, ?_⟩
  have h2 := qNat_mul_qDividedPow p P.delta P.q P.isSMulRegular x hf
  have e : qNat P.q p = p := by rw [hq, qNat_one]
  rw [e] at h2
  rw [h2, DeltaStructure.frobenius]; ring

omit hp in
/-- Degenerate: the zero ring with its unit ideal (and `q = 1`) is a δ-PD pair.
Catalogue: nt-def-pd-pair. -/
theorem exists_deltaPDPair_zero : ∃ P : DeltaPDPair.{0} p,
    P.obj.toDeltaPair = { carrier := Unit, delta := unitDelta p, ideal := ⊤ } := by
  obtain ⟨P, hP⟩ := exists_qPDPair_zero p
  have hc : P.carrier = Unit := congrArg DeltaPair.carrier hP
  have : Subsingleton P.carrier := hc ▸ inferInstance
  exact ⟨⟨P, Subsingleton.elim _ _⟩, hP⟩

omit hp in
/-- Degenerate (`r = 0`): a derived `(p, [p]_q)`-complete δ-`D`-algebra `P` is its own
`P{}^∧`, with `ι = id`.
Catalogue: nt-con-freely-adjoining-divided-p-q-th-powers-of-a-regular-sequence. -/
theorem isAdjoinQDividedPow_zero (D : QPDPair.{u} p) {P : Type u} [CommRing P]
    {DP : DeltaStructure p P} (f : D.delta.Hom DP)
    (hP : ∀ a ∈ Ideal.span {(p : P), qNat (f.toRingHom D.q) p},
      Function.Bijective fun y : ℕ → P => fun n => y n - a * y (n + 1)) :
    D.IsAdjoinQDividedPow f Fin.elim0 (⟨RingHom.id P, fun _ => rfl⟩ : DP.Hom DP) Fin.elim0 := by
  refine ⟨hP, fun i => i.elim0, fun T _ DT g _ t _ =>
    ⟨g, ⟨RingHom.comp_id _, fun i => i.elim0⟩, ?_⟩⟩
  rintro ⟨h₁, _⟩ ⟨e, -⟩
  obtain ⟨g₁, _⟩ := g
  have e' : h₁ = g₁ := by simpa using e
  subst e'
  rfl

omit hp in
/-- Degenerate (`r = 1`): adjoining `φ(1)/[p]_q` gives the zero ring. A `t` with `[p]_q t = g(φ(1))
= 1` makes `[p]_q` a unit of `T`, and derived `(p, [p]_q)`-completeness then forces `T = 0`.
Catalogue: nt-con-freely-adjoining-divided-p-q-th-powers-of-a-regular-sequence. -/
theorem isAdjoinQDividedPow_one (D : QPDPair.{0} p) {P : Type} [CommRing P]
    {DP : DeltaStructure p P} (f : D.delta.Hom DP) (DU : DeltaStructure p Unit)
    (ι : DP.Hom DU) : D.IsAdjoinQDividedPow f ![1] ι ![()] := by
  refine ⟨fun _ _ => ⟨Function.injective_of_subsingleton _,
      fun y => ⟨y, Subsingleton.elim _ _⟩⟩, fun _ => Subsingleton.elim _ _,
    fun T _ DT g hT t ht => ?_⟩
  have hf : DP.frobenius 1 = 1 := by
    rw [DeltaStructure.frobenius, DP.delta_one, one_pow, mul_zero, add_zero]
  set a := qNat (g.toRingHom (f.toRingHom D.q)) p
  have hat : a * t 0 = 1 := by simpa [hf] using ht 0
  have hinj := (hT a (Ideal.subset_span (by simp))).1
    (a₁ := fun n => t 0 ^ n) (a₂ := 0) (funext fun n => by
      change t 0 ^ n - a * t 0 ^ (n + 1) = 0 - a * 0
      linear_combination (-t 0 ^ n) * hat)
  have : Subsingleton T := subsingleton_of_zero_eq_one (by simpa using (congrFun hinj 0).symm)
  refine ⟨{ toRingHom := ⟨⟨⟨fun _ => 1, rfl⟩, fun _ _ => Subsingleton.elim _ _⟩,
              Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
            map_delta' := fun _ => Subsingleton.elim _ _ },
    ⟨RingHom.ext fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩, ?_⟩
  rintro ⟨h, _⟩ -
  congr
  exact RingHom.ext fun _ => Subsingleton.elim _ _

omit hp in
/-- Source (Lemma 16.10(1)): in `E = P{φ(x_i)/[p]_q}^∧`, `φ(x_i) ∈ [p]_q E`, so the divided
`[p]_q`-th power `γ(x_i)` is defined in `E`.
Catalogue: nt-con-freely-adjoining-divided-p-q-th-powers-of-a-regular-sequence. -/
theorem frobenius_mem_of_isAdjoinQDividedPow (D : QPDPair.{u} p) {P E : Type u} [CommRing P]
    [CommRing E] {DP : DeltaStructure p P} {DE : DeltaStructure p E} (f : D.delta.Hom DP) {r : ℕ}
    (x : Fin r → P) (ι : DP.Hom DE) (z : Fin r → E) (h : D.IsAdjoinQDividedPow f x ι z)
    (i : Fin r) :
    DE.frobenius (ι.toRingHom (x i)) ∈ Ideal.span {qNat (ι.toRingHom (f.toRingHom D.q)) p} := by
  have hδ : ι.toRingHom (DP.delta (x i)) = DE.delta (ι.toRingHom (x i)) := ι.map_delta' (x i)
  have hφ : DE.frobenius (ι.toRingHom (x i)) = ι.toRingHom (DP.frobenius (x i)) := by
    rw [DeltaStructure.frobenius, DeltaStructure.frobenius, map_add, map_mul, map_pow,
      map_natCast, hδ]
  rw [hφ, ← h.2.1 i]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end QPDPairSanity
