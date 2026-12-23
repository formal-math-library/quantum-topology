/-
Tests for the growth filtration of a module over an algebra.
-/
import Canon.Published3.Algebra.GrowthFiltration
import Canon.Published3.QHolonomic.MonomialFiltration
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Tests for the growth filtration

* The step `0` is `F`, the step `m + 1` is `V` times the step `m`, and the step `m` is the span of
  the products with `m` factors from `V`.
* For finitely generated `V` and `F` the steps are finitely generated.  If `V` contains `1` and
  generates the algebra and `F` generates the module, they increase and exhaust the module.
* For the polynomials in one variable, with `V` the span of `1` and `X`, the step `m` consists of
  the polynomials of degree at most `m`.
* For the quantum Weyl algebra, with `V` the span of the monomials with exponents `-1`, `0` and `1`,
  and for the module of a discrete function `f`, the step `m` is the span of the functions
  `Q ^ α E ^ β f` with exponents between `-m` and `m`.
-/

namespace Published3.GrowthFiltrationTest

section General

variable {K A M : Type*} [CommRing K] [Ring A] [Algebra K A] [AddCommGroup M] [Module K M]
  [Module A M] [IsScalarTower K A M] (V : Submodule K A) (F : Submodule K M)

/-- The filtration starts with `F`. -/
theorem growthFiltration_zero : growthFiltration V F 0 = F := by
  rw [growthFiltration, pow_zero, Submodule.one_smul]

/-- Each step is `V` times the one before. -/
theorem growthFiltration_succ (m : ℕ) :
    growthFiltration V F (m + 1) = V • growthFiltration V F m := by
  rw [growthFiltration, growthFiltration, pow_succ', ← smul_eq_mul, Submodule.smul_assoc]

/-- The step `m` is the span of the products with `m` factors from `V` and a vector from `F`. -/
theorem growthFiltration_eq_span (m : ℕ) : growthFiltration V F m =
    Submodule.span K {y | ∃ l : List A, l.length = m ∧ (∀ v ∈ l, v ∈ V) ∧ ∃ x ∈ F,
      y = l.prod • x} := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction m with
    | zero =>
      rw [growthFiltration_zero]
      exact fun x hx => Submodule.subset_span ⟨[], rfl, by simp, x, hx, by simp⟩
    | succ m ih =>
      rw [growthFiltration_succ, Submodule.smul_le]
      intro v hv y hy
      refine Submodule.span_induction (p := fun y _ => v • y ∈ _) ?_ ?_ ?_ ?_ (ih hy)
      · rintro _ ⟨l, hl, hlV, x, hx, rfl⟩
        refine Submodule.subset_span ⟨v :: l, by simp [hl], ?_, x, hx, by simp [mul_smul]⟩
        simpa using ⟨hv, hlV⟩
      · simp
      · intro y z _ _ hy hz
        simpa only [smul_add] using add_mem hy hz
      · intro c y _ hy
        simpa only [smul_comm v c] using Submodule.smul_mem _ c hy
  · rintro _ ⟨l, rfl, hl, x, hx, rfl⟩
    induction l with
    | nil => simpa [growthFiltration_zero] using hx
    | cons v l ih =>
      rw [List.prod_cons, mul_smul, List.length_cons, SetLike.mem_coe, growthFiltration_succ]
      exact Submodule.smul_mem_smul (hl v (by simp)) (ih fun w hw => hl w (by simp [hw]))

/-- If `V` contains `1`, the steps increase. -/
theorem monotone_growthFiltration (hV : 1 ∈ V) : Monotone (growthFiltration V F) :=
  monotone_nat_of_le_succ fun m x hx => by
    rw [growthFiltration_succ, ← one_smul A x]
    exact Submodule.smul_mem_smul hV hx

/-- The product of two subspaces as the image of the action. -/
theorem smul_eq_map₂ : V • F = Submodule.map₂ (Algebra.lsmul K K M).toLinearMap V F :=
  le_antisymm (Submodule.smul_le.2 fun _ ha _ hx => Submodule.apply_mem_map₂ _ ha hx)
    (Submodule.map₂_le.2 fun _ ha _ hx => Submodule.smul_mem_smul ha hx)

/-- If `V` and `F` are finitely generated, so are the steps. -/
theorem fg_growthFiltration (hV : V.FG) (hF : F.FG) (m : ℕ) : (growthFiltration V F m).FG := by
  induction m with
  | zero => rwa [growthFiltration_zero]
  | succ m ih =>
    rw [growthFiltration_succ, smul_eq_map₂]
    exact hV.map₂ _ ih

/-- If `V` contains `1` and generates the algebra and `F` generates the module, the steps exhaust
the module. -/
theorem iSup_growthFiltration (h1 : 1 ∈ V) (hV : Algebra.adjoin K (V : Set A) = ⊤)
    (hF : Submodule.span A (F : Set M) = ⊤) : ⨆ m, growthFiltration V F m = ⊤ := by
  have hdir : Directed (· ≤ ·) (growthFiltration V F) :=
    (monotone_growthFiltration V F h1).directed_le
  have hA : ∀ a : A, ∀ x ∈ ⨆ m, growthFiltration V F m, a • x ∈ ⨆ m, growthFiltration V F m := by
    intro a
    have ha : a ∈ Algebra.adjoin K (V : Set A) := hV ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem v hv =>
      intro x hx
      obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hx
      refine Submodule.mem_iSup_of_mem (m + 1) ?_
      rw [growthFiltration_succ]
      exact Submodule.smul_mem_smul hv hm
    | algebraMap c =>
      intro x hx
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ c hx
    | add a b _ _ ha hb =>
      intro x hx
      rw [add_smul]
      exact add_mem (ha x hx) (hb x hx)
    | mul a b _ _ ha hb =>
      intro x hx
      rw [mul_smul]
      exact ha _ (hb x hx)
  refine (Submodule.eq_top_iff').2 fun x => ?_
  have hx : x ∈ Submodule.span A (F : Set M) := hF ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.mem_iSup_of_mem 0 (by rwa [growthFiltration_zero])
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact hA a x hx

end General

/-! ### Polynomials -/

section Polynomial

open Polynomial

variable (K : Type*) [CommRing K]

/-- For the polynomials as a module over themselves, `V` the span of `1` and `X` and `F` the
constants, the step `m` consists of the polynomials of degree at most `m`. -/
theorem growthFiltration_polynomial (m : ℕ) :
    growthFiltration (Submodule.span K {1, (X : K[X])}) (Submodule.span K {(1 : K[X])}) m =
      degreeLE K m := by
  have h1 : (1 : K[X]) ∈ Submodule.span K {1, (X : K[X])} := Submodule.subset_span (by simp)
  have hX : (X : K[X]) ∈ Submodule.span K {1, (X : K[X])} := Submodule.subset_span (by simp)
  induction m with
  | zero =>
    classical
    have h := degreeLE_eq_span_X_pow (R := K) (n := 0)
    rw [growthFiltration_zero, h]
    simp
  | succ m ih =>
    rw [growthFiltration_succ, ih]
    refine le_antisymm (Submodule.smul_le.2 fun v hv p hp => ?_) ?_
    · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv
      rw [mem_degreeLE] at hp ⊢
      refine (degree_mul_le _ _).trans ?_
      rw [Nat.cast_add, add_comm]
      refine add_le_add hp ((degree_add_le _ _).trans (max_le ?_ ?_))
      · exact (degree_smul_le _ _).trans (degree_one_le.trans zero_le_one)
      · exact (degree_smul_le _ _).trans degree_X_le
    · classical
      rw [degreeLE_eq_span_X_pow, Submodule.span_le]
      intro p hp
      obtain ⟨k, hk, rfl⟩ : ∃ k < m + 1 + 1, X ^ k = p := by simpa using hp
      rcases k with - | k
      · have h0 := Submodule.smul_mem_smul h1 (mem_degreeLE.2 (degree_one_le.trans
          (by exact_mod_cast m.zero_le)) : (1 : K[X]) ∈ degreeLE K m)
        exact (one_smul K[X] (1 : K[X])).trans (pow_zero X).symm ▸ h0
      · rw [pow_succ', ← smul_eq_mul]
        refine Submodule.smul_mem_smul hX (mem_degreeLE.2 ((degree_X_pow_le k).trans ?_))
        exact_mod_cast (by omega : k ≤ m)

end Polynomial

/-! ### Discrete functions -/

section Discrete

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] {W : Type*} [AddCommGroup W] [Module K W]

/-- The monomials `Q ^ α E ^ β` of the quantum Weyl algebra with exponents `-1`, `0` and `1`. -/
def smallMonomials (q : Kˣ) : Submodule K (Module.End K ((ι → ℤ) → W)) :=
  Submodule.span K {P | ∃ α β : ι → ℤ, (∀ i, |α i| ≤ 1) ∧ (∀ i, |β i| ≤ 1) ∧
    P = qWeylMonomial q α β}

/-- For the module of a discrete function `f` over the quantum Weyl algebra, and `V` the span of the
monomials with exponents `-1`, `0` and `1`, the step `m` is the span of the functions
`Q ^ α E ^ β f` with exponents between `-m` and `m`. -/
theorem growthFiltration_smallMonomials (q : Kˣ) (f : (ι → ℤ) → W) (m : ℕ) :
    growthFiltration (A := Module.End K ((ι → ℤ) → W)) (smallMonomials q) (Submodule.span K {f}) m =
      Submodule.span K {g | ∃ α β : ι → ℤ, (∀ i, |α i| ≤ m) ∧ (∀ i, |β i| ≤ m) ∧
        g = qWeylMonomial q α β f} := by
  have hmul : ∀ α β α' β' : ι → ℤ, qWeylMonomial q α β (qWeylMonomial q α' β' f) =
      q ^ (∑ i, α' i * β i) • qWeylMonomial q (α + α') (β + β') f := fun α β α' β' => by
    funext n
    have h : ∑ i, α i * n i + ∑ i, α' i * (n i + β i) =
        ∑ i, α' i * β i + ∑ i, (α i + α' i) * n i := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [qWeylMonomial_apply, qWeylMonomial_apply, Pi.smul_apply, qWeylMonomial_apply, smul_smul,
      smul_smul, ← zpow_add, ← zpow_add, add_assoc]
    simp only [Pi.add_apply, h]
  induction m with
  | zero =>
    rw [growthFiltration_zero]
    congr 1
    ext g
    have h0 : qWeylMonomial q 0 0 f = f := by
      funext n
      simp [qWeylMonomial_apply]
    constructor
    · rintro rfl
      exact ⟨0, 0, by simp, by simp, h0.symm⟩
    · rintro ⟨α, β, hα, hβ, rfl⟩
      obtain rfl : α = 0 := funext fun i => abs_nonpos_iff.1 (by exact_mod_cast hα i)
      obtain rfl : β = 0 := funext fun i => abs_nonpos_iff.1 (by exact_mod_cast hβ i)
      exact h0
  | succ m ih =>
    rw [growthFiltration_succ, ih, smul_eq_map₂, smallMonomials, Submodule.map₂_span_span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨α, β, hα, hβ, rfl⟩, _, ⟨α', β', hα', hβ', rfl⟩, rfl⟩
      change qWeylMonomial q α β (qWeylMonomial q α' β' f) ∈ _
      rw [hmul, Units.smul_def]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, fun i => ?_, fun i => ?_, rfl⟩)
      · refine (abs_add_le _ _).trans ?_
        have h1 := hα i
        have h2 := hα' i
        push_cast
        omega
      · refine (abs_add_le _ _).trans ?_
        have h1 := hβ i
        have h2 := hβ' i
        push_cast
        omega
    · rintro _ ⟨α, β, hα, hβ, rfl⟩
      have hs : ∀ n : ℤ, |n| ≤ (m + 1 : ℕ) → |n.sign| ≤ 1 ∧ |n - n.sign| ≤ m := fun n hn => by
        simp only [abs_le, Nat.cast_add, Nat.cast_one] at hn ⊢
        rcases lt_trichotomy n 0 with h | rfl | h
        · rw [Int.sign_eq_neg_one_of_neg h]
          omega
        · simp
        · rw [Int.sign_eq_one_of_pos h]
          omega
      have h := hmul (fun i => (α i).sign) (fun i => (β i).sign) (fun i => α i - (α i).sign)
        fun i => β i - (β i).sign
      have e : ∀ α : ι → ℤ, (fun i => (α i).sign) + (fun i => α i - (α i).sign) = α := fun α =>
        funext fun i => add_sub_cancel _ _
      rw [e, e, ← inv_smul_eq_iff, ← eq_comm] at h
      rw [h, Units.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, _, fun i => (hs _ (hα i)).1,
        fun i => (hs _ (hβ i)).1, rfl⟩, _, ⟨_, _, fun i => (hs _ (hα i)).2,
          fun i => (hs _ (hβ i)).2, rfl⟩, rfl⟩)

end Discrete

end Published3.GrowthFiltrationTest
