/-
Tests for the quotients of the Birman–Murakami–Wenzl algebras by their Markov trace.
-/
import Canon.BMW.MinusTrace.Sanity
import Canon.Lemmas.BMW.MinusSpan
import Canon.Published2.BMW.MarkovQuotient
import Mathlib.RingTheory.Congruence.Hom

/-!
# Tests for the quotients of the Birman–Murakami–Wenzl algebras by their Markov trace

* The Markov trace is nondegenerate on the quotients, which form a tower.
* Two examples: for `r = 1` the quotients are the ground field, and for `r = -q³` the crossings are
  those of the Kauffman bracket.
-/

namespace Published2.BMW.MarkovQuotientSanity

open BWMAlgebra

variable {K : Type} [Field K] {r q : Kˣ}
  {tr : ∀ n, BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n →ₗ[K] K}

/-- Value. The elements that become zero in the quotient. -/
theorem coe_eq_zero_iff (h : IsMarkovTrace r q tr) {n : ℕ}
    (a : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) :
    (a : MarkovQuotient h n) = 0 ↔ ∀ b, tr n (a * b) = 0 := by
  refine (RingCon.eq _).trans ?_
  rw [TwoSidedIdeal.rel_iff, sub_zero, TraceFunctional.annihilator, TwoSidedIdeal.mem_mk']
  rfl

/-- Property. The quotients are not zero. -/
theorem nontrivial (h : IsMarkovTrace r q tr) (n : ℕ) : Nontrivial (MarkovQuotient h n) := by
  refine ⟨⟨1, 0, fun h1 => one_ne_zero (α := K) ?_⟩⟩
  rw [← h.map_one n, ← (coe_eq_zero_iff h 1).1 h1 1, mul_one]

/-- Two elements that become equal have the same trace. -/
theorem tr_eq_of_coe_eq (h : IsMarkovTrace r q tr) {n : ℕ}
    {a b : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n}
    (hab : (a : MarkovQuotient h n) = b) : tr n a = tr n b := by
  have h1 := (coe_eq_zero_iff h (a - b)).1 (by rw [RingCon.coe_sub, hab, sub_self]) 1
  rwa [mul_one, map_sub, sub_eq_zero] at h1

/-- Property. The Markov trace is a functional on the quotient, and its form there is
nondegenerate. -/
theorem exists_trace (h : IsMarkovTrace r q tr) (n : ℕ) : ∃ t : MarkovQuotient h n →ₗ[K] K,
    (∀ a : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n, t a = tr n a) ∧
      ∀ x, (∀ y, t (x * y) = 0) → x = 0 := by
  let t : MarkovQuotient h n →ₗ[K] K :=
    { toFun := fun x => Quotient.liftOn' x (tr n) fun a b hab =>
        tr_eq_of_coe_eq h ((RingCon.eq _).2 hab)
      map_add' := fun x y => by
        induction x, y using Quotient.inductionOn₂' with | h a b
        exact map_add (tr n) a b
      map_smul' := fun c x => by
        induction x using Quotient.inductionOn' with | h a
        exact map_smul (tr n) c a }
  refine ⟨t, fun a => rfl, fun x hx => ?_⟩
  induction x using Quotient.inductionOn' with | h a
  exact (coe_eq_zero_iff h a).2 fun b => hx b

/-- Property. The quotients form a tower: each of them is a subalgebra of the next one. -/
theorem exists_injective (h : IsMarkovTrace r q tr) (n : ℕ) :
    ∃ f : MarkovQuotient h (n + 1) →ₐ[K] MarkovQuotient h (n + 2), Function.Injective f ∧
      ∀ a : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 1),
        f a = (incl _ _ _ (Nat.le_succ (n + 1)) a : MarkovQuotient h (n + 2)) := by
  have key (a : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 1)) :
      (incl _ _ _ (Nat.le_succ (n + 1)) a : MarkovQuotient h (n + 2)) = 0 ↔
        (a : MarkovQuotient h (n + 1)) = 0 := by
    rw [coe_eq_zero_iff h, coe_eq_zero_iff h]
    refine ⟨fun ha b => ?_, fun ha b => ?_⟩
    · rw [← h.map_incl, map_mul]
      exact ha _
    · have h1 (u v : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 1)) {χ}
          (hχ : χ = (g (n := n + 2) r _ _ (Fin.last n)).val ∨
            χ = e (n := n + 2) r _ _ (Fin.last n) ∨ χ = 1) :
          tr (n + 2) (incl _ _ _ (Nat.le_succ (n + 1)) a *
            (incl _ _ _ (Nat.le_succ (n + 1)) u * χ * incl _ _ _ (Nat.le_succ (n + 1)) v)) = 0 := by
        rw [← mul_assoc, ← mul_assoc, ← map_mul, h.map_mul_mul n _ _ χ hχ, mul_assoc, ha, zero_mul]
      induction b using induction_last with
      | hone u v => simpa using h1 u v (.inr (.inr rfl))
      | hg u v => exact h1 u v (.inl rfl)
      | he u v => exact h1 u v (.inr (.inl rfl))
      | hadd x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
      | hsmul c x hx => rw [mul_smul_comm, map_smul, hx, smul_zero]
  let f : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 1) →ₐ[K]
      MarkovQuotient h (n + 2) := (RingCon.mkₐ K _).comp (incl _ _ _ (Nat.le_succ (n + 1)))
  refine ⟨RingCon.liftₐ _ f fun a b hab => ?_, (injective_iff_map_eq_zero _).2 fun x hx => ?_,
    fun a => rfl⟩
  · refine sub_eq_zero.1 ((map_sub f a b).symm.trans ((key _).2 ?_))
    rw [RingCon.coe_sub, (RingCon.eq _).2 hab, sub_self]
  · induction x using Quotient.inductionOn' with | h a
    exact (key a).1 hx

/-- For `r = 1` the algebras have a character with the value one at all generators. -/
noncomputable def trivialChar (q : Kˣ) (n : ℕ) :
    BWMAlgebra K 1 (loopValue ((1 : Kˣ) : K) q) ((q : K)⁻¹ - q) n →ₐ[K] K :=
  lift (G := fun _ => 1) (E := fun _ => 1) <| by constructor <;> simp [loopValue]

/-- For `r = 1` these characters are the Markov trace. -/
theorem isMarkovTrace_trivialChar (q : Kˣ) :
    IsMarkovTrace 1 q fun n => (trivialChar q n).toLinearMap where
  map_mul_comm n a b := by simp [mul_comm]
  map_one n := by simp
  map_g n i := (lift_g _ i).trans (by simp [loopValue])
  map_e n i := (lift_e _ i).trans (by simp [loopValue])
  map_mul_mul n A B χ _ := by
    have h1 : (trivialChar q (n + 2)).comp (incl _ _ _ (Nat.le_succ (n + 1))) =
        trivialChar q (n + 1) :=
      algHom_ext (fun i => by simp [trivialChar]) fun i => by simp [trivialChar]
    have h2 (A) : trivialChar q (n + 2) (incl _ _ _ (Nat.le_succ (n + 1)) A) =
      trivialChar q (n + 1) A := DFunLike.congr_fun h1 A
    simp only [AlgHom.toLinearMap_apply, map_mul, h2]
    ring

/-- Example. For `r = 1` the quotients are the ground field: every crossing and every `e i` becomes
one. -/
theorem coe_eq_one (hr : r = 1) (h : IsMarkovTrace r q tr) {n : ℕ} (i : Fin (n - 1)) :
    ((g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i).val : MarkovQuotient h n) = 1 ∧
      (e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i : MarkovQuotient h n) = 1 := by
  subst hr
  obtain rfl := h.eq (isMarkovTrace_trivialChar q)
  constructor
  · refine sub_eq_zero.1 ((coe_eq_zero_iff h (_ - 1)).2 fun b => ?_)
    simp [trivialChar]
  · refine sub_eq_zero.1 ((coe_eq_zero_iff h (_ - 1)).2 fun b => ?_)
    simp [trivialChar]

/-- Example. For `r = -q³` the crossings of the quotient are those of the Kauffman bracket,
`q + q⁻¹ e i`. -/
theorem coe_g_eq (hr : r = -q ^ 3) (hq : (q : K) - (q : K)⁻¹ ≠ 0) (hd : loopValue (r : K) q ≠ 0)
    (h : IsMarkovTrace r q tr) {n : ℕ} (i : Fin (n - 1)) :
    ((g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i).val : MarkovQuotient h n) = (q : K) • 1 +
      (q : K)⁻¹ • (e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i : MarkovQuotient h n) := by
  subst hr
  have hS : (q : K) ^ 2 + (q : K)⁻¹ ^ 2 + loopValue ((-q ^ 3 : Kˣ) : K) q = 0 :=
    sq_add_inv_sq_add_loop q hq
  have h' : IsMarkovTrace (-q ^ 3) q (bracketTrace q _ hS) :=
    MinusTraceSanity.isMarkovTrace_bracketTrace q hq hd
  obtain rfl := h.eq h'
  refine sub_eq_zero.1 ((coe_eq_zero_iff h (_ - ((q : K) • 1 + (q : K)⁻¹ • _))).2 fun b => ?_)
  rw [bracketTrace_apply, map_mul, map_sub, map_add, map_smul, map_smul, map_one, toTL_g, toTL_e,
    sub_self, zero_mul, map_zero, mul_zero]

end Published2.BMW.MarkovQuotientSanity
