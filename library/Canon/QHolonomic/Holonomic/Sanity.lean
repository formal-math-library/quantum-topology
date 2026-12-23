import Canon.QHolonomic.Holonomic
import Canon.Lemmas.QHolonomic.Glue
import Canon.QHolonomic.OneVariable

/-!
# Tests for `q`-holonomic discrete functions

* The filtration `QHolonomic.QWeylAlgebra.degreeLE`: it contains `1` and, from degree one on,
  the generators; it is increasing; its step of degree zero is the span of `1`; the monomial
  `Q ^ a * E ^ b` has degree at most `a + b`, and over `ℤ` with `q = 2` the product `Q * E` does
  not have degree at most one.
* Examples of `q`-holonomic functions: the zero function, the constant functions of any number
  of variables, `q ^ n` and `q ^ (n ^ 2)`.
* In one variable the operators of degree at most `m` are the combinations of the normally
  ordered monomials `Q ^ a * E ^ b` with `a + b ≤ m`, and the definition can be read with them.
* Values: for the constant function `1` of one variable, over a domain in which the powers of
  `q` are pairwise distinct, the image of the operators of degree at most `m` in the quotient by
  the recursion ideal has rank `m + 1`, so the growth is linear and not bounded. For the
  function supported at `0` the rank is `1` for every `m`.
* The image of `F_m` in `A / I_f` is the quotient `F_m / (F_m ∩ I_f)`, and over a field the
  definition bounds the dimensions of these quotients, as in the source.
* The source's notion: over `ℤ[T;T⁻¹]` with `q = T` the definition bounds the dimensions over
  `ℚ(q)`. For `q = 1` or `q = -1` in `ℤ`, outside its domain, nothing is `q`-holonomic.
* A function that is not `q`-holonomic: the indicator function of the powers of two.
* In one variable a function is `q`-holonomic exactly when it satisfies a nontrivial recursion
  relation. So the quantum integers `{n}`, `[n]` and the
  factorials `{n}!`, `[n]!` of the source are `q`-holonomic. For values in
  `ℤ[q ^ (1 / 4), q ^ (-1 / 4)]` this is `IsQHolonomicFunction`. `q`-holonomicity passes to
  compositions with linear maps, to functions with a larger recursion ideal and, over a domain,
  to the extension by a dummy variable.
* Several variables: degrees add under products and every operator has a degree; the
  exponential functions `q ^ (k ⬝ n)` of any number of variables and the delta function
  `δ_{n₀, n₁}` of two variables are `q`-holonomic; sums of `q`-holonomic functions are
  `q`-holonomic over a domain; and one recursion is not enough in two variables: the indicator
  function of the powers of two in the first variable has a nonzero recursion ideal, since it
  does not depend on the second variable, but it is not `q`-holonomic.
-/

namespace QHolonomic.HolonomicTest

open QWeylAlgebra

section Filtration

variable {R : Type*} [CommRing R] (q : R) {ι : Type*}

/-- The unit has degree at most `m` for every `m`: it is the empty product. -/
theorem one_mem_degreeLE (m : ℕ) : (1 : QWeylAlgebra R q ι) ∈ degreeLE q ι m :=
  Submodule.subset_span ⟨[], Nat.zero_le m, by simp⟩

/-- The generators have degree at most one. -/
theorem Q_mem_degreeLE_one_and_E_mem_degreeLE_one (i : ι) :
    Q q i ∈ degreeLE q ι 1 ∧ E q i ∈ degreeLE q ι 1 :=
  ⟨Submodule.subset_span ⟨[Sum.inl i], le_rfl, by simp⟩,
    Submodule.subset_span ⟨[Sum.inr i], le_rfl, by simp⟩⟩

/-- The operators of degree at most zero are the scalars. -/
theorem degreeLE_zero : degreeLE q ι 0 = Submodule.span R {(1 : QWeylAlgebra R q ι)} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨l, hl, rfl⟩
    have h : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
    subst h
    exact Submodule.subset_span (by simp)
  · rintro _ rfl
    exact one_mem_degreeLE q 0

/-- The filtration is increasing. -/
theorem degreeLE_le_degreeLE {m m' : ℕ} (h : m ≤ m') : degreeLE q ι m ≤ degreeLE q ι m' :=
  degreeLE_mono h

/-- The monomial `Q ^ a * E ^ b` has degree at most `a + b`. -/
theorem monomial_mem_degreeLE (i : ι) (a b : ℕ) :
    Q q i ^ a * E q i ^ b ∈ degreeLE q ι (a + b) :=
  Q_pow_mul_E_pow_mem_degreeLE i a b

/-- Over `ℤ` with `q = 2` the product `Q * E` does not have degree at most one: it is not a
combination of `1`, `Q` and `E`. -/
theorem Q_mul_E_not_mem_degreeLE_one :
    Q (2 : ℤ) () * E (2 : ℤ) () ∉ degreeLE (2 : ℤ) Unit 1 := by
  intro h
  have key : ∀ x ∈ degreeLE (2 : ℤ) Unit 1, ∃ a b c : ℤ,
      x = algebraMap ℤ (QWeylAlgebra ℤ 2 Unit) a + algebraMap ℤ (QWeylAlgebra ℤ 2 Unit) b * Q 2 () +
        algebraMap ℤ (QWeylAlgebra ℤ 2 Unit) c * E 2 () := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      match l, hl with
      | [], _ => exact ⟨1, 0, 0, by simp⟩
      | [Sum.inl ()], _ => exact ⟨0, 1, 0, by simp⟩
      | [Sum.inr ()], _ => exact ⟨0, 0, 1, by simp⟩
      | _ :: _ :: _, hl => simp at hl
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, c, rfl⟩ := hx
      obtain ⟨a', b', c', rfl⟩ := hy
      exact ⟨a + a', b + b', c + c', by simp only [map_add, add_mul]; abel⟩
    | smul r x _ hx =>
      obtain ⟨a, b, c, rfl⟩ := hx
      exact ⟨r * a, r * b, r * c, by
        simp only [map_mul, Algebra.smul_def, mul_add, mul_assoc]⟩
  obtain ⟨a, b, c, habc⟩ := key _ h
  -- apply both sides to the indicator functions of `1` and of `2`
  have hval : ∀ (f : (Unit → ℕ) → ℤ) (n : Unit → ℕ),
      (2 : ℤ) ^ n () * f (n + Pi.single () 1) =
        a * f n + b * ((2 : ℤ) ^ n () * f n) + c * f (n + Pi.single () 1) := by
    intro f n
    have h1 := congrArg (fun P => toEnd ℤ (2 : ℤ) P f n) habc
    simpa only [map_mul, map_add, AlgHom.commutes, Module.End.mul_apply, LinearMap.add_apply,
      Pi.add_apply, toEnd_Q_apply, toEnd_E_apply, Module.algebraMap_end_apply, Pi.smul_apply,
      smul_eq_mul] using h1
  have h1 := hval (fun n => if n () = 1 then 1 else 0) (fun _ => 0)
  have h2 := hval (fun n => if n () = 2 then 1 else 0) (fun _ => 1)
  simp at h1 h2
  omega

end Filtration

section NormalForm

variable {R : Type*} [CommRing R] (q : R)

/-- In one variable the operators of degree at most `m` are the combinations of the normally
ordered monomials `Q ^ a * E ^ b` with `a + b ≤ m`: the polynomials of total degree at most
`m` in `Q` and `E`. -/
theorem degreeLE_eq_span_monomials (m : ℕ) :
    degreeLE q Unit m =
      Submodule.span R {x | ∃ a b : ℕ, a + b ≤ m ∧ x = Q q () ^ a * E q () ^ b} :=
  QWeylAlgebra.degreeLE_eq_span_monomials m

/-- In one variable the definition reads: the images in `A / I_f` of the spaces spanned by the
normally ordered monomials `Q ^ a * E ^ b` with `a + b ≤ m`, the polynomials of total degree at
most `m`, have rank at most `C * (m + 1)`. -/
theorem isQHolonomic_iff_span_monomials [IsDomain R] (hq : Function.Injective fun k : ℕ => q ^ k)
    {M : Type*} [AddCommMonoid M] [Module R M] (f : (Unit → ℕ) → M) :
    IsQHolonomic q f ↔ ∃ C : ℕ, ∀ m : ℕ,
      Module.rank R ↥(Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ
        (Submodule.span R {x | ∃ a b : ℕ, a + b ≤ m ∧ x = Q q () ^ a * E q () ^ b})) ≤
          ((C * (m + 1) : ℕ) : Cardinal) := by
  have key : ∀ S T : Submodule R (QWeylAlgebra R q Unit), S = T →
      Module.rank R ↥(Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ S) =
        Module.rank R ↥(Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ T) := by
    rintro S T rfl
    rfl
  unfold IsQHolonomic
  rw [and_iff_right (inferInstance : IsDomain R), and_iff_right hq]
  refine exists_congr fun C => forall_congr' fun m => ?_
  rw [key _ _ (degreeLE_eq_span_monomials q m), Fintype.card_unit, pow_one]

end NormalForm

section Examples

variable {R : Type*} [CommRing R] [IsDomain R] {q : R}
  (hq : Function.Injective fun k : ℕ => q ^ k) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module R M]

include hq

/-- The zero function is `q`-holonomic. -/
theorem isQHolonomic_zero : IsQHolonomic q (0 : (ι → ℕ) → M) := by
  refine isQHolonomic_of_forall_twist_mem hq 0 fun m => ⟨∅, by simp, fun a b _ _ => ?_⟩
  have h : twist q a b (0 : (ι → ℕ) → M) = 0 := by
    funext n
    simp [twist]
  rw [h]
  exact Submodule.zero_mem _

/-- A constant function of any number of variables is `q`-holonomic: the operators of degree at
most `m` send it into the span of the functions `n ↦ q ^ (a ⬝ n) • c` with `a i ≤ m`, and there
are `(m + 1) ^ r` of these. -/
theorem isQHolonomic_const (c : M) : IsQHolonomic q (fun _ : ι → ℕ => c) := by
  classical
  refine isQHolonomic_of_forall_twist_mem hq 1 fun m =>
    ⟨Finset.image (fun a : ι → Fin (m + 1) => twist q (fun i => (a i : ℕ)) 0 fun _ : ι → ℕ => c)
      Finset.univ, ?_, fun a b ha _ => ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp
  · have h : twist q a b (fun _ : ι → ℕ => c) = twist q a 0 fun _ : ι → ℕ => c := by
      funext n
      simp [twist]
    rw [h]
    refine Submodule.subset_span ?_
    rw [Finset.coe_image]
    exact ⟨fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩, by simp, rfl⟩

/-- The function `q ^ n` of one variable is `q`-holonomic. -/
theorem isQHolonomic_geometric : IsQHolonomic q (fun n : Unit → ℕ => q ^ n ()) := by
  classical
  refine isQHolonomic_of_forall_twist_mem hq 2 fun m =>
    ⟨Finset.image (fun k : Fin (m + 2) => fun n : Unit → ℕ => q ^ ((k : ℕ) * n ()))
      Finset.univ, ?_, fun a b ha _ => ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp
    omega
  · have h : twist q a b (fun n : Unit → ℕ => q ^ n ()) =
        q ^ b () • fun n : Unit → ℕ => q ^ ((a () + 1) * n ()) := by
      funext n
      simp only [twist, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Pi.add_apply, smul_eq_mul, Pi.smul_apply]
      ring
    rw [h]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.coe_image]
    exact ⟨⟨a () + 1, by have := ha (); omega⟩, by simp, rfl⟩

/-- The function `q ^ (n ^ 2)` of one variable is `q`-holonomic. -/
theorem isQHolonomic_gaussian : IsQHolonomic q (fun n : Unit → ℕ => q ^ (n () ^ 2)) := by
  classical
  refine isQHolonomic_of_forall_twist_mem hq 3 fun m =>
    ⟨Finset.image (fun k : Fin (3 * m + 1) => fun n : Unit → ℕ =>
      q ^ ((k : ℕ) * n ()) * q ^ (n () ^ 2)) Finset.univ, ?_, fun a b ha hb => ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp
  · have h : twist q a b (fun n : Unit → ℕ => q ^ (n () ^ 2)) =
        q ^ (b () ^ 2) • fun n : Unit → ℕ => q ^ ((a () + 2 * b ()) * n ()) * q ^ (n () ^ 2) := by
      funext n
      simp only [twist, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Pi.add_apply, smul_eq_mul, Pi.smul_apply]
      ring
    rw [h]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.coe_image]
    exact ⟨⟨a () + 2 * b (), by have := ha (); have := hb (); omega⟩, by simp, rfl⟩

end Examples

section Value

variable {R : Type*} [CommRing R] [IsDomain R] (q : R)

/-- A value: the constant function `1` of one variable is `q`-holonomic and its module has
dimension exactly one. Over a domain in which the powers of `q` are pairwise distinct, the image
of the operators of degree at most `m` in the quotient by the recursion ideal has rank exactly
`m + 1`: the classes of `1, Q, …, Q ^ m` are linearly independent and span it. So the growth is
linear and not bounded. -/
theorem isQHolonomic_const_one_and_rank_eq (hq : Function.Injective fun n : ℕ => q ^ n) :
    IsQHolonomic q (fun _ : Unit → ℕ => (1 : R)) ∧ ∀ m : ℕ, Module.rank R ↥(Submodule.map
      ((recursionIdeal q (fun _ : Unit → ℕ => (1 : R))).restrictScalars R).mkQ
      (degreeLE q Unit m)) = ((m + 1 : ℕ) : Cardinal) := by
  classical
  refine ⟨isQHolonomic_const hq 1, fun m => le_antisymm ?_ ?_⟩
  · -- the twisted shifts of the constant function are the `m + 1` functions `q ^ (a * n)`
    have h1 := rank_map_mkQ_degreeLE_le_card (q := q) (f := fun _ : Unit → ℕ => (1 : R)) (m := m)
      (Finset.image (fun a : Fin (m + 1) => twist q (fun _ => (a : ℕ)) 0
        fun _ : Unit → ℕ => (1 : R)) Finset.univ) ?_
    · refine h1.trans ?_
      exact_mod_cast Finset.card_image_le.trans (by simp)
    · intro a b ha _
      have h : twist q a b (fun _ : Unit → ℕ => (1 : R)) =
          twist q (fun _ => a ()) 0 fun _ => (1 : R) := by
        funext n
        simp [twist]
      rw [h]
      refine Submodule.subset_span ?_
      rw [Finset.coe_image]
      exact ⟨⟨a (), Nat.lt_succ_of_le (ha ())⟩, by simp, rfl⟩
  · -- the classes of the powers `Q ^ a` with `a ≤ m` are linearly independent
    set I := (recursionIdeal q (fun _ : Unit → ℕ => (1 : R))).restrictScalars R with hI
    have hw : LinearIndependent R (fun a : Fin (m + 1) => I.mkQ (Q q () ^ (a : ℕ))) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a₀
      have h1 : ∑ a, c a • Q q () ^ (a : ℕ) ∈ recursionIdeal q (fun _ : Unit → ℕ => (1 : R)) := by
        have h0 : I.mkQ (∑ a, c a • Q q () ^ (a : ℕ)) = 0 := by
          simpa only [map_sum, map_smul] using hc
        exact (Submodule.Quotient.mk_eq_zero I).1 h0
      rw [mem_recursionIdeal] at h1
      have h2 : ∀ N : ℕ, ∑ a : Fin (m + 1), c a * q ^ ((a : ℕ) * N) = 0 := by
        intro N
        have h := congrFun h1 (fun _ => N)
        simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
          Pi.smul_apply, toEnd_Q_pow_apply, smul_eq_mul, mul_one, Pi.zero_apply] using h
      set P : Polynomial R := ∑ a : Fin (m + 1), Polynomial.monomial (a : ℕ) (c a) with hP
      have hP0 : P = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot P
          ((Set.infinite_univ.image hq.injOn).mono ?_)
        rintro _ ⟨N, -, rfl⟩
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hP, Polynomial.eval_finsetSum]
        refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (h2 N)
        rw [Polynomial.eval_monomial, ← pow_mul, mul_comm N]
      have h3 := congrArg (fun A => Polynomial.coeff A (a₀ : ℕ)) hP0
      simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Polynomial.coeff_zero] at h3
      rw [Finset.sum_eq_single a₀] at h3
      · simpa using h3
      · intro a _ hne
        rw [if_neg]
        intro h
        exact hne (Fin.ext h)
      · intro h
        exact (h (Finset.mem_univ _)).elim
    have hmem : ∀ a : Fin (m + 1), I.mkQ (Q q () ^ (a : ℕ)) ∈
        Submodule.map I.mkQ (degreeLE q Unit m) := by
      intro a
      refine Submodule.mem_map_of_mem (degreeLE_mono (Nat.lt_succ_iff.1 a.isLt) ?_)
      simpa using Q_pow_mul_E_pow_mem_degreeLE (q := q) () (a : ℕ) 0
    have hw' : LinearIndependent R fun a : Fin (m + 1) =>
        (⟨_, hmem a⟩ : ↥(Submodule.map I.mkQ (degreeLE q Unit m))) :=
      LinearIndependent.of_comp (Submodule.subtype _) hw
    have h1 := hw'.cardinal_lift_le_rank
    rw [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_id'] at h1
    exact_mod_cast h1

end Value

section Delta

variable {R : Type*} [CommRing R] [IsDomain R] {q : R}
  (hq : Function.Injective fun k : ℕ => q ^ k)

include hq in
/-- A value: the function of one variable supported at `0`, with value `1` there, is
`q`-holonomic, and the image of the operators of degree at most `m` in the quotient by its
recursion ideal has rank `1` for every `m`. The module generated by this function is not zero
and has dimension `0`, less than the number of variables: on functions on `ℕ` the shift kills
the function supported at `0`. -/
theorem isQHolonomic_delta_zero_and_rank_eq :
    IsQHolonomic q (fun n : Unit → ℕ => if n () = 0 then (1 : R) else 0) ∧
      ∀ m : ℕ, Module.rank R ↥(Submodule.map
        ((recursionIdeal q (fun n : Unit → ℕ => if n () = 0 then (1 : R) else 0)).restrictScalars
          R).mkQ (degreeLE q Unit m)) = 1 := by
  classical
  set f : (Unit → ℕ) → R := fun n => if n () = 0 then (1 : R) else 0 with hf
  have hmem : ∀ a b : Unit → ℕ, twist q a b f ∈ Submodule.span R
      (((({f} : Finset ((Unit → ℕ) → R)) : Finset ((Unit → ℕ) → R)) :
        Set ((Unit → ℕ) → R))) := by
    intro a b
    rw [Finset.coe_singleton]
    by_cases hb : b () = 0
    · have h : twist q a b f = f := by
        funext n
        by_cases hn : n () = 0
        · simp [twist, hf, hn, hb]
        · simp [twist, hf, hn, hb]
      rw [h]
      exact Submodule.mem_span_singleton_self f
    · have h : twist q a b f = 0 := by
        funext n
        simp [twist, hf, hb]
      rw [h]
      exact Submodule.zero_mem _
  refine ⟨isQHolonomic_of_forall_twist_mem hq 1 fun m => ⟨{f}, by simp, fun a b _ _ => hmem a b⟩,
    fun m => le_antisymm ?_ ?_⟩
  · have h1 := rank_map_mkQ_degreeLE_le_card (q := q) (f := f) (m := m) {f}
      fun a b _ _ => hmem a b
    simpa using h1
  · set I := (recursionIdeal q f).restrictScalars R with hI
    have hw : LinearIndependent R (fun _ : Unit => I.mkQ (1 : QWeylAlgebra R q Unit)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc u
      have h1 : c () • (1 : QWeylAlgebra R q Unit) ∈ recursionIdeal q f := by
        have h0 : I.mkQ (c () • (1 : QWeylAlgebra R q Unit)) = 0 := by
          simpa only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
            map_smul] using hc
        exact (Submodule.Quotient.mk_eq_zero I).1 h0
      rw [mem_recursionIdeal] at h1
      have h2 := congrFun h1 fun _ => 0
      simpa [hf] using h2
    have hmem : ∀ _ : Unit, I.mkQ (1 : QWeylAlgebra R q Unit) ∈
        Submodule.map I.mkQ (degreeLE q Unit m) := fun _ =>
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨[], Nat.zero_le m, by simp⟩)
    have hw' : LinearIndependent R fun u : Unit =>
        (⟨_, hmem u⟩ : ↥(Submodule.map I.mkQ (degreeLE q Unit m))) :=
      LinearIndependent.of_comp (Submodule.subtype _) hw
    have h1 := hw'.cardinal_lift_le_rank
    simpa using h1

end Delta

section Properties

variable {R : Type*} [CommRing R] (q : R) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommMonoid M] [Module R M]

/-- In one variable a `q`-holonomic function satisfies a nontrivial recursion relation. -/
theorem recursionIdeal_ne_bot_of_isQHolonomic (f : (Unit → ℕ) → M)
    (hf : IsQHolonomic q f) : recursionIdeal q f ≠ ⊥ :=
  hf.recursionIdeal_ne_bot

/-- The composition of a `q`-holonomic function with a linear map of the module of values is
`q`-holonomic. -/
theorem isQHolonomic_comp_linearMap {M' : Type*} [AddCommMonoid M'] [Module R M']
    (f : (ι → ℕ) → M) (hf : IsQHolonomic q f) (ψ : M →ₗ[R] M') :
    IsQHolonomic q fun n => ψ (f n) :=
  hf.comp_linearMap ψ

/-- A function that satisfies all the recursions of a `q`-holonomic function is
`q`-holonomic. -/
theorem isQHolonomic_of_recursionIdeal_le {M' : Type*} [AddCommMonoid M'] [Module R M']
    (f : (ι → ℕ) → M) (g : (ι → ℕ) → M') (hf : IsQHolonomic q f)
    (h : recursionIdeal q f ≤ recursionIdeal q g) : IsQHolonomic q g :=
  hf.of_recursionIdeal_le h

/-- Extension by a dummy variable keeps `q`-holonomicity, over a domain: a `q`-holonomic
function of the variables `ι`, read as a function of one more variable on which it does not
depend, is `q`-holonomic. -/
theorem isQHolonomic_extend [IsDomain R] {N : Type*} [AddCommGroup N] [Module R N]
    (f : (ι → ℕ) → N) (hf : IsQHolonomic q f) :
    IsQHolonomic q fun n : ι ⊕ Unit → ℕ => f fun i => n (Sum.inl i) :=
  hf.extend

end Properties

section Quotient

/-- The image of `F_m` in the quotient `A / I_f` is the quotient `F_m / (F_m ∩ I_f)` of the
operators of degree at most `m` by those among them that annihilate `f`. -/
theorem nonempty_linearEquiv_quotient_inf {R : Type*} [CommRing R] (q : R) {ι : Type*}
    [DecidableEq ι] {M : Type*} [AddCommMonoid M] [Module R M] (f : (ι → ℕ) → M) (m : ℕ) :
    Nonempty ((↥(degreeLE q ι m) ⧸ Submodule.comap (degreeLE q ι m).subtype
        ((recursionIdeal q f).restrictScalars R)) ≃ₗ[R]
      ↥(Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ (degreeLE q ι m))) := by
  set I := (recursionIdeal q f).restrictScalars R
  set g := I.mkQ ∘ₗ (degreeLE q ι m).subtype with hg
  have hker : LinearMap.ker g = Submodule.comap (degreeLE q ι m).subtype I := by
    rw [hg, LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrange : LinearMap.range g = Submodule.map I.mkQ (degreeLE q ι m) := by
    rw [hg, LinearMap.range_comp, Submodule.range_subtype]
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))⟩

/-- Over a field the operators of degree at most `m` in finitely many variables form a
finite-dimensional space. -/
theorem finiteDimensional_degreeLE {K : Type*} [Field K] (q : K) {ι : Type*} [Finite ι]
    (m : ℕ) : FiniteDimensional K ↥(degreeLE q ι m) := by
  have h : {x : QWeylAlgebra K q ι | ∃ l : List (ι ⊕ ι), l.length ≤ m ∧
      x = (l.map (Sum.elim (Q q) (E q))).prod} =
      (fun l : List (ι ⊕ ι) => (l.map (Sum.elim (Q q) (E q))).prod) '' {l | l.length ≤ m} := by
    ext x
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l, hl, rfl⟩
  rw [degreeLE, h]
  exact FiniteDimensional.span_of_finite K ((List.finite_length_le (ι ⊕ ι) m).image _)

/-- Over a field `K` the definition is the one of the source: `f` is `q`-holonomic exactly when
the dimension over `K` of `F_m / (F_m ∩ I_f)` is at most `C * (m + 1) ^ r` for some constant
`C` and all `m`. -/
theorem isQHolonomic_iff_finrank {K : Type*} [Field K] {q : K}
    (hq : Function.Injective fun k : ℕ => q ^ k) {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M] [Module K M] (f : (ι → ℕ) → M) :
    IsQHolonomic q f ↔ ∃ C : ℕ, ∀ m : ℕ,
      Module.finrank K (↥(degreeLE q ι m) ⧸ Submodule.comap (degreeLE q ι m).subtype
        ((recursionIdeal q f).restrictScalars K)) ≤ C * (m + 1) ^ Fintype.card ι := by
  have key : ∀ m : ℕ, Module.rank K ↥(Submodule.map
      ((recursionIdeal q f).restrictScalars K).mkQ (degreeLE q ι m)) =
        (Module.finrank K (↥(degreeLE q ι m) ⧸ Submodule.comap (degreeLE q ι m).subtype
          ((recursionIdeal q f).restrictScalars K)) : ℕ) := by
    intro m
    have := finiteDimensional_degreeLE q (ι := ι) m
    obtain ⟨e⟩ := nonempty_linearEquiv_quotient_inf q f m
    rw [← e.rank_eq, Module.finrank_eq_rank]
  constructor
  · rintro ⟨-, -, C, hC⟩
    refine ⟨C, fun m => ?_⟩
    have h := hC m
    rw [key] at h
    exact_mod_cast h
  · rintro ⟨C, hC⟩
    refine ⟨inferInstance, hq, C, fun m => ?_⟩
    rw [key]
    exact_mod_cast hC m

open LaurentPolynomial in
/-- The notion of the source: for `ℤ[q, q⁻¹] = ℤ[T;T⁻¹]` with `q = T` and a function `f` on `ℕ ^ r`
with values in a module over it, `f` is `q`-holonomic exactly when for some `C` the dimension
over the fraction field `ℚ(q)` of `F_m / (F_m ∩ I_f)`, that is of its localisation at the
nonzero scalars, is at most `C * (m + 1) ^ r` for every `m`. -/
theorem isQHolonomic_laurent_iff_rank_fractionRing {r : ℕ} {M : Type} [AddCommGroup M]
    [Module ℤ[T;T⁻¹] M] (f : (Fin r → ℕ) → M) :
    IsQHolonomic (T 1 : ℤ[T;T⁻¹]) f ↔ ∃ C : ℕ, ∀ m : ℕ,
      Module.rank (FractionRing ℤ[T;T⁻¹]) (LocalizedModule (nonZeroDivisors ℤ[T;T⁻¹])
        (↥(degreeLE (T 1 : ℤ[T;T⁻¹]) (Fin r) m) ⧸
          Submodule.comap (degreeLE (T 1 : ℤ[T;T⁻¹]) (Fin r) m).subtype
            ((recursionIdeal (T 1 : ℤ[T;T⁻¹]) f).restrictScalars ℤ[T;T⁻¹]))) ≤
        ((C * (m + 1) ^ r : ℕ) : Cardinal) := by
  rw [IsQHolonomic, and_iff_right (inferInstance : IsDomain ℤ[T;T⁻¹]),
    and_iff_right pow_T_one_injective]
  refine exists_congr fun C => forall_congr' fun m => ?_
  obtain ⟨e⟩ := nonempty_linearEquiv_quotient_inf (T 1 : ℤ[T;T⁻¹]) f m
  rw [IsFractionRing.rank_right_eq ℤ[T;T⁻¹] (LocalizedModule _ _),
    IsLocalizedModule.rank_eq (nonZeroDivisors ℤ[T;T⁻¹]) le_rfl
      (LocalizedModule.mkLinearMap (nonZeroDivisors ℤ[T;T⁻¹]) _), e.rank_eq, Fintype.card_fin]

/-- At `q = 1` the operators `Q i` act as the identity, so every function would satisfy the
bound; such `q` is outside the definition: over `ℤ` no function is `1`-holonomic, not even `0`. -/
theorem not_isQHolonomic_one : ¬ IsQHolonomic (1 : ℤ) (0 : (Unit → ℕ) → ℤ) := fun h =>
  absurd (@h.2.1 0 1 (by simp)) (by decide)

/-- Outside the domains nothing is `q`-holonomic: over `ℤ × ℤ`, where the rank does not see the
torsion, not even the zero function, although the powers of `(2, 2)` are pairwise distinct. -/
theorem not_isQHolonomic_prod :
    ¬ IsQHolonomic ((2, 2) : ℤ × ℤ) (0 : (Unit → ℕ) → ℤ × ℤ) := fun h => by
  have := h.1
  simpa using mul_eq_zero.1 (by simp : ((1, 0) : ℤ × ℤ) * (0, 1) = 0)

/-- A root of unity is not generic: no function is `(-1)`-holonomic over `ℤ`. -/
theorem not_isQHolonomic_neg_one (f : (Unit → ℕ) → ℤ) : ¬ IsQHolonomic (-1 : ℤ) f := fun h =>
  absurd (@h.2.1 0 2 (by simp)) (by decide)

end Quotient

section Integers

/-- The indicator function of the powers of two is not `q`-holonomic over `ℤ` with `q = 2`: it
satisfies no recursion relation at all. -/
theorem not_isQHolonomic_indicator_pow_two :
    ¬ IsQHolonomic (2 : ℤ)
      (Set.indicator {n : Unit → ℕ | ∃ k : ℕ, n () = 2 ^ k} fun _ => (1 : ℤ)) := by
  intro h
  have hq : Function.Injective fun n : ℕ => (2 : ℤ) ^ n :=
    pow_right_injective₀ (by norm_num) (by norm_num)
  exact h.recursionIdeal_ne_bot (recursionIdeal_indicator_pow_two hq)

/-- Over `ℤ` with `q = 2` the constant function `1` of one variable is `q`-holonomic. -/
theorem isQHolonomic_const_one_int : IsQHolonomic (2 : ℤ) (fun _ : Unit → ℕ => (1 : ℤ)) :=
  isQHolonomic_const (pow_right_injective₀ (by norm_num) (by norm_num)) 1

end Integers

section SeveralVariables

variable {R : Type*} [CommRing R] {q : R}

/-- Degrees add under products: the product of an operator of degree at most `m` and one of
degree at most `m'` has degree at most `m + m'`. -/
theorem mul_mem_degreeLE_add {ι : Type*} {m m' : ℕ} {x y : QWeylAlgebra R q ι}
    (hx : x ∈ degreeLE q ι m) (hy : y ∈ degreeLE q ι m') : x * y ∈ degreeLE q ι (m + m') :=
  QWeylAlgebra.mul_mem_degreeLE hx hy

/-- Every operator has a degree: the filtration exhausts the `q`-Weyl algebra. -/
theorem exists_mem_degreeLE {ι : Type*} (P : QWeylAlgebra R q ι) :
    ∃ m : ℕ, P ∈ degreeLE q ι m := by
  induction P using QWeylAlgebra.induction with
  | h_alg r =>
    refine ⟨0, ?_⟩
    rw [degreeLE_zero, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | hQ i => exact ⟨1, (Q_mem_degreeLE_one_and_E_mem_degreeLE_one q i).1⟩
  | hE i => exact ⟨1, (Q_mem_degreeLE_one_and_E_mem_degreeLE_one q i).2⟩
  | h_add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    exact ⟨max m m', Submodule.add_mem _ (degreeLE_mono (le_max_left _ _) hm)
      (degreeLE_mono (le_max_right _ _) hm')⟩
  | h_mul x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    exact ⟨m + m', QWeylAlgebra.mul_mem_degreeLE hm hm'⟩

/-- The exponential functions `n ↦ q ^ (k ⬝ n) • c` of any number of variables are
`q`-holonomic: their twisted shifts with exponents at most `m` are multiples of the
`(m + 1) ^ r` functions `n ↦ q ^ ((a + k) ⬝ n) • c` with `a i ≤ m`. -/
theorem isQHolonomic_exp [IsDomain R] (hq : Function.Injective fun k : ℕ => q ^ k) {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*}
    [AddCommGroup M] [Module R M] (k : ι → ℕ) (c : M) :
    IsQHolonomic q fun n : ι → ℕ => q ^ (∑ i, k i * n i) • c := by
  classical
  refine isQHolonomic_of_forall_twist_mem hq 1 fun m => ?_
  refine ⟨(Fintype.piFinset fun _ : ι => Finset.range (m + 1)).image
    (fun a : ι → ℕ => fun n : ι → ℕ => q ^ (∑ i, (a i + k i) * n i) • c), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, one_mul]
  · intro a b ha hb
    have h1 : twist q a b (fun n : ι → ℕ => q ^ (∑ i, k i * n i) • c) =
        q ^ (∑ i, k i * b i) • fun n : ι → ℕ => q ^ (∑ i, (a i + k i) * n i) • c := by
      funext n
      rw [twist, Pi.smul_apply, smul_smul, smul_smul, ← pow_add, ← pow_add]
      congr 2
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [h1]
    refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
      (Finset.mem_image.2 ⟨a, ?_, rfl⟩)))
    rw [Fintype.mem_piFinset]
    exact fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (ha i))

/-- The delta function `δ_{n₀, n₁}` of two variables, with any value `c`, is `q`-holonomic: its
twisted shifts with exponents at most `m` are supported on one of the `2 * m + 1` lines
`n₁ - n₀ = d` with `|d| ≤ m`, where they are multiples of `q ^ (s * n₀)` or `q ^ (s * n₁)` with
`s ≤ 2 * m`. -/
theorem isQHolonomic_delta [IsDomain R] (hq : Function.Injective fun k : ℕ => q ^ k) {M : Type*}
    [AddCommGroup M] [Module R M] (c : M) :
    IsQHolonomic q (fun n : Fin 2 → ℕ => if n 0 = n 1 then c else 0) := by
  classical
  refine isQHolonomic_of_forall_twist_mem hq 4 fun m => ?_
  refine ⟨Finset.image (fun p : ℕ × ℕ => fun n : Fin 2 → ℕ =>
      if n 0 + p.2 = n 1 then q ^ (p.1 * n 0) • c else 0)
        (Finset.range (2 * m + 1) ×ˢ Finset.range (m + 1)) ∪
    Finset.image (fun p : ℕ × ℕ => fun n : Fin 2 → ℕ =>
      if n 1 + p.2 = n 0 then q ^ (p.1 * n 1) • c else 0)
        (Finset.range (2 * m + 1) ×ˢ Finset.range (m + 1)), ?_, fun a b ha hb => ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 : ∀ F : ℕ × ℕ → (Fin 2 → ℕ) → M,
        (Finset.image F (Finset.range (2 * m + 1) ×ˢ Finset.range (m + 1))).card ≤
          (2 * m + 1) * (m + 1) := by
      intro F
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range, Finset.card_range]
    have h2 := h1 (fun p : ℕ × ℕ => fun n : Fin 2 → ℕ =>
      if n 0 + p.2 = n 1 then q ^ (p.1 * n 0) • c else 0)
    have h3 := h1 (fun p : ℕ × ℕ => fun n : Fin 2 → ℕ =>
      if n 1 + p.2 = n 0 then q ^ (p.1 * n 1) • c else 0)
    rw [Fintype.card_fin]
    nlinarith
  · have ha0 := ha 0
    have ha1 := ha 1
    have hb0 := hb 0
    have hb1 := hb 1
    rcases le_total (b 1) (b 0) with hle | hle
    · have h : twist q a b (fun n : Fin 2 → ℕ => if n 0 = n 1 then c else 0) =
          q ^ (a 1 * (b 0 - b 1)) • fun n : Fin 2 → ℕ =>
            if n 0 + (b 0 - b 1) = n 1 then q ^ ((a 0 + a 1) * n 0) • c else 0 := by
        funext n
        simp only [twist, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply]
        by_cases hn : n 0 + b 0 = n 1 + b 1
        · have hn' : n 0 + (b 0 - b 1) = n 1 := by omega
          rw [if_pos hn, if_pos hn', smul_smul, ← pow_add, ← hn']
          congr 2
          ring
        · have hn' : ¬ n 0 + (b 0 - b 1) = n 1 := by omega
          rw [if_neg hn, if_neg hn', smul_zero, smul_zero]
      rw [h]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [Finset.coe_union]
      refine Or.inl (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(a 0 + a 1, b 0 - b 1), ?_, rfl⟩))
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      constructor <;> omega
    · have h : twist q a b (fun n : Fin 2 → ℕ => if n 0 = n 1 then c else 0) =
          q ^ (a 0 * (b 1 - b 0)) • fun n : Fin 2 → ℕ =>
            if n 1 + (b 1 - b 0) = n 0 then q ^ ((a 0 + a 1) * n 1) • c else 0 := by
        funext n
        simp only [twist, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply]
        by_cases hn : n 0 + b 0 = n 1 + b 1
        · have hn' : n 1 + (b 1 - b 0) = n 0 := by omega
          rw [if_pos hn, if_pos hn', smul_smul, ← pow_add, ← hn']
          congr 2
          ring
        · have hn' : ¬ n 1 + (b 1 - b 0) = n 0 := by omega
          rw [if_neg hn, if_neg hn', smul_zero, smul_zero]
      rw [h]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [Finset.coe_union]
      refine Or.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(a 0 + a 1, b 1 - b 0), ?_, rfl⟩))
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      constructor <;> omega

/-- One recursion relation is not enough in two variables: the function
`(n₀, n₁) ↦ g n₀`, with `g` the indicator function of the powers of two, does not depend on
`n₁`, so that the nonzero operator `E₁ - 1` kills it and its recursion ideal is not zero. -/
theorem recursionIdeal_indicator_pow_two_fst_ne_bot [Nontrivial R] :
    recursionIdeal q
      (Set.indicator {n : Fin 2 → ℕ | ∃ k : ℕ, n 0 = 2 ^ k} fun _ => (1 : R)) ≠ ⊥ := by
  intro hbot
  have hmem : E q (1 : Fin 2) - 1 ∈ recursionIdeal q
      (Set.indicator {n : Fin 2 → ℕ | ∃ k : ℕ, n 0 = 2 ^ k} fun _ => (1 : R)) := by
    classical
    rw [mem_recursionIdeal]
    funext n
    simp [toEnd_E_apply, Set.indicator_apply]
  rw [hbot, Ideal.mem_bot] at hmem
  have h1 := congrArg (fun P => toEnd R q P
    (fun n : Fin 2 → ℕ => if n 1 = 0 then (1 : R) else 0) 0) hmem
  simp [toEnd_E_apply] at h1

/-- One recursion relation is not enough in two variables: the function
`(n₀, n₁) ↦ g n₀`, with `g` the indicator function of the powers of two, is not
`q`-holonomic, although its recursion ideal is not zero. The operators
`Q₀ ^ a * E₀ ^ b * Q₁ ^ c` with `a, b, c ≤ k` have degree at most `3 * k` and send it to
`(k + 1) ^ 3` linearly independent functions, which is more than a constant times
`(3 * k + 1) ^ 2`. -/
theorem not_isQHolonomic_indicator_pow_two_fst [IsDomain R]
    (hq : Function.Injective fun n : ℕ => q ^ n) :
    ¬ IsQHolonomic q (Set.indicator {n : Fin 2 → ℕ | ∃ k : ℕ, n 0 = 2 ^ k} fun _ => (1 : R)) := by
  rintro ⟨-, -, C, hC⟩
  set h : (Fin 2 → ℕ) → R :=
    Set.indicator {n : Fin 2 → ℕ | ∃ k : ℕ, n 0 = 2 ^ k} fun _ => (1 : R) with hh
  set k := 9 * C with hk
  have hC' := hC (3 * k)
  rw [Fintype.card_fin] at hC'
  let w : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) → QWeylAlgebra R q (Fin 2) := fun p =>
    Q q 0 ^ (p.1 : ℕ) * E q 0 ^ (p.2.1 : ℕ) * (Q q 1 ^ (p.2.2 : ℕ) * E q 1 ^ 0)
  have hev : ∀ p, evalAt q h (w p) = fun n : Fin 2 → ℕ =>
      q ^ ((p.1 : ℕ) * n 0) * (q ^ ((p.2.2 : ℕ) * n 1) *
        Set.indicator {N : ℕ | ∃ k : ℕ, N = 2 ^ k} (fun _ => (1 : R)) (n 0 + (p.2.1 : ℕ))) := by
    classical
    intro p
    funext n
    simp only [evalAt_apply, w, map_mul, Module.End.mul_apply, toEnd_Q_pow_apply,
      toEnd_E_pow_apply, hh, smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq, Pi.add_apply,
      Pi.single_eq_same]
    simp
  have hw : LinearIndependent R (fun p => evalAt q h (w p)) := by
    have h1 := (linearIndependent_shifts_indicator hq).comp
      (fun p : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) =>
        ((p.1 : ℕ), (p.2.1 : ℕ), (p.2.2 : ℕ)))
      (fun p p' hpp => by
        simp only [Prod.mk.injEq] at hpp
        exact Prod.ext (Fin.ext hpp.1) (Prod.ext (Fin.ext hpp.2.1) (Fin.ext hpp.2.2)))
    have h2 : (fun p => evalAt q h (w p)) = (fun p : ℕ × ℕ × ℕ => fun n : Fin 2 → ℕ =>
        q ^ (p.1 * n 0) * (q ^ (p.2.2 * n 1) *
          Set.indicator {N : ℕ | ∃ k : ℕ, N = 2 ^ k} (fun _ => (1 : R)) (n 0 + p.2.1))) ∘
        (fun p : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) =>
          ((p.1 : ℕ), (p.2.1 : ℕ), (p.2.2 : ℕ))) := by
      funext p
      rw [hev]
      rfl
    rw [h2]
    exact h1
  have hker : (recursionIdeal q h).restrictScalars R = LinearMap.ker (evalAt q h) :=
    (ker_evalAt h).symm
  set I := (recursionIdeal q h).restrictScalars R with hI
  have hw' : LinearIndependent R (fun p => I.mkQ (w p)) := by
    refine LinearIndependent.of_comp (I.liftQ (evalAt q h) hker.le) ?_
    exact hw
  have hmem : ∀ p, I.mkQ (w p) ∈ Submodule.map I.mkQ (degreeLE q (Fin 2) (3 * k)) := by
    intro p
    refine Submodule.mem_map_of_mem (degreeLE_mono ?_
      (QWeylAlgebra.mul_mem_degreeLE (Q_pow_mul_E_pow_mem_degreeLE 0 _ _)
        (Q_pow_mul_E_pow_mem_degreeLE 1 _ _)))
    have h1 := p.1.isLt
    have h2 := p.2.1.isLt
    have h3 := p.2.2.isLt
    omega
  have hw'' : LinearIndependent R fun p => (⟨_, hmem p⟩ :
      ↥(Submodule.map I.mkQ (degreeLE q (Fin 2) (3 * k)))) :=
    LinearIndependent.of_comp (Submodule.subtype _) hw'
  have h1 := hw''.cardinal_lift_le_rank
  rw [Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Cardinal.lift_natCast, Cardinal.lift_id'] at h1
  have h2 := h1.trans hC'
  have h3 : (k + 1) * ((k + 1) * (k + 1)) ≤ C * (3 * k + 1) ^ 2 := by exact_mod_cast h2
  rw [hk] at h3
  nlinarith

/-- Over `ℤ` with `q = 2`: the indicator function of the powers of two in the first of two
variables has a nonzero recursion ideal and is not `q`-holonomic. -/
theorem recursionIdeal_ne_bot_and_not_isQHolonomic_int :
    recursionIdeal (2 : ℤ)
        (Set.indicator {n : Fin 2 → ℕ | ∃ k : ℕ, n 0 = 2 ^ k} fun _ => (1 : ℤ)) ≠ ⊥ ∧
      ¬ IsQHolonomic (2 : ℤ)
        (Set.indicator {n : Fin 2 → ℕ | ∃ k : ℕ, n 0 = 2 ^ k} fun _ => (1 : ℤ)) :=
  ⟨recursionIdeal_indicator_pow_two_fst_ne_bot, not_isQHolonomic_indicator_pow_two_fst
    (pow_right_injective₀ (by norm_num) (by norm_num))⟩

/-- Sums of `q`-holonomic functions are `q`-holonomic, over a domain: the operators of degree
at most `m` send `f + g` into the sum of the spaces into which they send `f` and `g`. -/
theorem isQHolonomic_add [IsDomain R] {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*}
    [AddCommGroup M] [Module R M] {f g : (ι → ℕ) → M} (hf : IsQHolonomic q f)
    (hg : IsQHolonomic q g) :
    IsQHolonomic q (f + g) := by
  obtain ⟨-, hq, C, hC⟩ := hf
  obtain ⟨-, -, C', hC'⟩ := hg
  refine ⟨inferInstance, hq, C + C', fun m => ?_⟩
  have h1 := lift_rank_map_mkQ_degreeLE_le (q := q) (f + g) m
  have h2 : Submodule.map (evalAt q (f + g)) (degreeLE q ι m) ≤
      Submodule.map (evalAt q f) (degreeLE q ι m) ⊔
        Submodule.map (evalAt q g) (degreeLE q ι m) := by
    rintro _ ⟨P, hP, rfl⟩
    rw [evalAt_apply, map_add]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hP) (Submodule.mem_map_of_mem hP)
  have h3 := (Submodule.rank_mono h2).trans (Submodule.rank_add_le_rank_add_rank _ _)
  have key : ∀ f' : (ι → ℕ) → M, Submodule.map (evalAt q f') (degreeLE q ι m) =
      Submodule.map (((recursionIdeal q f').restrictScalars R).liftQ (evalAt q f')
          (ker_evalAt f').symm.le)
        (Submodule.map ((recursionIdeal q f').restrictScalars R).mkQ (degreeLE q ι m)) := by
    intro f'
    rw [← Submodule.map_comp, Submodule.liftQ_mkQ]
  have hf' := lift_rank_map_le (((recursionIdeal q f).restrictScalars R).liftQ (evalAt q f)
    (ker_evalAt f).symm.le)
    (Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ (degreeLE q ι m))
  rw [← key f] at hf'
  have hg' := lift_rank_map_le (((recursionIdeal q g).restrictScalars R).liftQ (evalAt q g)
    (ker_evalAt g).symm.le)
    (Submodule.map ((recursionIdeal q g).restrictScalars R).mkQ (degreeLE q ι m))
  rw [← key g] at hg'
  have h4 := h1.trans (Cardinal.lift_le.2 h3)
  rw [Cardinal.lift_add] at h4
  have h5 := h4.trans (add_le_add hf' hg')
  have h6 := h5.trans (add_le_add (Cardinal.lift_le.2 (hC m)) (Cardinal.lift_le.2 (hC' m)))
  rw [Cardinal.lift_natCast, Cardinal.lift_natCast, ← Nat.cast_add, ← add_mul] at h6
  exact Cardinal.lift_le_nat_iff.1 h6

end SeveralVariables

section OneVariable

/-- In one variable, over a domain and for a generic `q`, a function is `q`-holonomic exactly when its
recursion ideal is not zero, that is, when it satisfies a nontrivial linear recursion relation
with coefficients that are polynomials in `q ^ n`. -/
theorem isQHolonomic_iff_recursionIdeal_ne_bot {R : Type*} [CommRing R] [IsDomain R] {q : R}
    (hq : Function.Injective fun k : ℕ => q ^ k) {M : Type*} [AddCommMonoid M] [Module R M]
    (f : (Unit → ℕ) → M) :
    IsQHolonomic q f ↔ recursionIdeal q f ≠ ⊥ :=
  ⟨fun h => h.recursionIdeal_ne_bot, isQHolonomic_of_recursionIdeal_ne_bot hq⟩

open LaurentPolynomial in
/-- For a function of one variable with values in `ℤ[q ^ (1 / 4), q ^ (-1 / 4)]`, such as a coloured
Jones function, the definition agrees with the one by nonzero operators. -/
theorem isQHolonomic_iff_isQHolonomicFunction (f : ℕ → ℤ[T;T⁻¹]) :
    IsQHolonomic fourthPower (fun n : Unit → ℕ => f (n ())) ↔ IsQHolonomicFunction f := by
  refine isQHolonomic_iff_recursionIdeal_ne_bot (fun a b h => ?_) _
  have h' : (T 4 : ℤ[T;T⁻¹]) ^ a = T 4 ^ b := congrArg Subtype.val h
  have e (n : ℕ) : (T 4 : ℤ[T;T⁻¹]) ^ n = T 1 ^ (n * 4) := by
    rw [T_pow, T_pow, mul_one]
    norm_num
  rw [e, e] at h'
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) (pow_T_one_injective h')

/-- The examples of one variable of the source: with `v` a square root of `q`, not zero and
no root of unity, the functions `{n} = v ^ n - v ^ (-n)`, `[n] = {n} / {1}`, `{n}! = {1} ⋯ {n}` and
`[n]! = [1] ⋯ [n]` are `q`-holonomic. Each of them is killed by an operator of order two in the
shift: `E ^ 2 - (v + v⁻¹) E + 1` for the first two, and `Q E ^ 2 - v ^ 3 Q ^ 2 + (v + v⁻¹) Q -
v ^ (-3)` for `{n}!`. -/
theorem isQHolonomic_brace_and_quantumInteger_and_factorials {K : Type*} [Field K] (v : K)
    (hv : v ≠ 0) (hgen : Function.Injective fun k : ℕ => (v ^ 2) ^ k) :
    IsQHolonomic (v ^ 2) (fun n : Unit → ℕ => v ^ n () - v⁻¹ ^ n ()) ∧
    IsQHolonomic (v ^ 2) (fun n : Unit → ℕ => (v ^ n () - v⁻¹ ^ n ()) / (v - v⁻¹)) ∧
    IsQHolonomic (v ^ 2)
      (fun n : Unit → ℕ => ∏ i ∈ Finset.range (n ()), (v ^ (i + 1) - v⁻¹ ^ (i + 1))) ∧
    IsQHolonomic (v ^ 2) (fun n : Unit → ℕ =>
      ∏ i ∈ Finset.range (n ()), ((v ^ (i + 1) - v⁻¹ ^ (i + 1)) / (v - v⁻¹))) := by
  have hv1 : v ^ 2 ≠ 1 := fun h => absurd (@hgen 0 1 (by simp [h])) (by decide)
  have hvw : v * v⁻¹ = 1 := mul_inv_cancel₀ hv
  have h1 : v - v⁻¹ ≠ 0 := by
    intro h
    apply hv1
    have : v = v⁻¹ := sub_eq_zero.1 h
    calc v ^ 2 = v * v := sq v
      _ = v * v⁻¹ := by rw [← this]
      _ = 1 := hvw
  -- a function killed by an operator that does not kill the indicator function of `2`
  have key : ∀ (f : (Unit → ℕ) → K) (P : QWeylAlgebra K (v ^ 2) Unit),
      P ∈ recursionIdeal (v ^ 2) f →
      toEnd K (v ^ 2) P (fun n : Unit → ℕ => if n () = 2 then 1 else 0) (fun _ => 0) ≠ 0 →
      IsQHolonomic (v ^ 2) f := by
    intro f P hP hne
    refine isQHolonomic_of_recursionIdeal_ne_bot hgen fun hbot => hne ?_
    rw [hbot, Submodule.mem_bot] at hP
    rw [hP, map_zero]
    rfl
  generalize hw : v⁻¹ = w at hvw h1 ⊢
  have hpoly : ∀ n : ℕ, (v ^ 2) ^ n * ((v ^ (n + 1) - w ^ (n + 1)) *
      (v ^ (n + 1 + 1) - w ^ (n + 1 + 1))) - v ^ 3 * (v ^ 2) ^ (2 * n) +
      (v + w) * (v ^ 2) ^ n - w ^ 3 = 0 := by
    intro n
    have h2 : v ^ n * w ^ n = 1 := by rw [← mul_pow, hvw, one_pow]
    linear_combination (-(v + w) * (v ^ n) ^ 2 * v ^ n * w ^ n) * hvw +
      (-(v + w) * (v ^ n) ^ 2 + w ^ 3 * (v ^ n * w ^ n + 1)) * h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine key _ (E (v ^ 2) () ^ 2 - (v + w) • E (v ^ 2) () + 1) ?_ ?_
    · rw [mem_recursionIdeal]
      funext n
      simp only [map_sub, map_add, map_one, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        toEnd_E_apply, toEnd_E_pow_apply, Pi.single_eq_same, smul_eq_mul, Pi.zero_apply]
      linear_combination (w ^ n () - v ^ n ()) * hvw
    · simp only [map_sub, map_add, map_one, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        toEnd_E_apply, toEnd_E_pow_apply, Pi.single_eq_same, smul_eq_mul]
      norm_num
  · refine key _ (E (v ^ 2) () ^ 2 - (v + w) • E (v ^ 2) () + 1) ?_ ?_
    · rw [mem_recursionIdeal]
      funext n
      simp only [map_sub, map_add, map_one, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        toEnd_E_apply, toEnd_E_pow_apply, Pi.single_eq_same, smul_eq_mul, Pi.zero_apply]
      field_simp
      linear_combination (w ^ n () - v ^ n ()) * hvw
    · simp only [map_sub, map_add, map_one, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        toEnd_E_apply, toEnd_E_pow_apply, Pi.single_eq_same, smul_eq_mul]
      norm_num
  · refine key _ (Q (v ^ 2) () * E (v ^ 2) () ^ 2 - v ^ 3 • Q (v ^ 2) () ^ 2 +
      (v + w) • Q (v ^ 2) () - w ^ 3 • 1) ?_ ?_
    · rw [mem_recursionIdeal]
      funext n
      simp only [map_sub, map_add, map_mul, map_one, map_smul, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, toEnd_Q_apply, toEnd_Q_pow_apply,
        toEnd_E_pow_apply, Pi.single_eq_same, smul_eq_mul, Pi.zero_apply,
        Finset.prod_range_succ]
      linear_combination (∏ i ∈ Finset.range (n ()), (v ^ (i + 1) - w ^ (i + 1))) * hpoly (n ())
    · simp only [map_sub, map_add, map_mul, map_one, map_smul, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, toEnd_Q_apply, toEnd_Q_pow_apply,
        toEnd_E_pow_apply, Pi.single_eq_same, smul_eq_mul]
      norm_num
  · refine key _ ((v - w) ^ 2 • (Q (v ^ 2) () * E (v ^ 2) () ^ 2) - v ^ 3 • Q (v ^ 2) () ^ 2 +
      (v + w) • Q (v ^ 2) () - w ^ 3 • 1) ?_ ?_
    · rw [mem_recursionIdeal]
      funext n
      simp only [map_sub, map_add, map_mul, map_one, map_smul, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, toEnd_Q_apply, toEnd_Q_pow_apply,
        toEnd_E_pow_apply, Pi.single_eq_same, smul_eq_mul, Pi.zero_apply,
        Finset.prod_range_succ]
      have e : (v - w) ^ 2 * ((v ^ (n () + 1) - w ^ (n () + 1)) / (v - w) *
          ((v ^ (n () + 1 + 1) - w ^ (n () + 1 + 1)) / (v - w))) =
          (v ^ (n () + 1) - w ^ (n () + 1)) * (v ^ (n () + 1 + 1) - w ^ (n () + 1 + 1)) := by
        field_simp
      linear_combination ((v ^ 2) ^ n () *
          ∏ i ∈ Finset.range (n ()), ((v ^ (i + 1) - w ^ (i + 1)) / (v - w))) * e +
        (∏ i ∈ Finset.range (n ()), ((v ^ (i + 1) - w ^ (i + 1)) / (v - w))) * hpoly (n ())
    · simp only [map_sub, map_add, map_mul, map_one, map_smul, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, toEnd_Q_apply, toEnd_Q_pow_apply,
        toEnd_E_pow_apply, Pi.single_eq_same, smul_eq_mul]
      norm_num
      exact h1

end OneVariable

end QHolonomic.HolonomicTest
