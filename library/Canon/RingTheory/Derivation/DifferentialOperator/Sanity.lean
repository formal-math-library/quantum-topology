import Canon.RingTheory.Derivation.DifferentialOperator
import Canon.AlgebraicGeometry.DModule.Transfer
import Canon.Skein.PoissonOrder.Completion
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section

open Polynomial

namespace Algebra

section General

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

variable (k A) in
/-- The order filtration of `End_k(A)` as a family of additive subgroups.
Catalogue: rt-def-symbol-algebra-ring-differential-operators. -/
abbrev diffOpOfOrderLEFilt : ℕ → AddSubgroup (Module.End k A) :=
  fun n => (diffOpOfOrderLE k A n).toAddSubgroup

/-- An operator of order `≤ 0` is exactly multiplication by an element of `A`.
Catalogue: rt-def-differential-operator. -/
theorem mem_diffOpOfOrderLE_zero_iff (T : Module.End k A) :
    T ∈ diffOpOfOrderLE k A 0 ↔ ∃ a : A, T = LinearMap.mulLeft k a := by
  constructor
  · intro h
    refine ⟨T 1, LinearMap.ext fun x => ?_⟩
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 h x)) 1
    simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, Module.End.mul_apply, mul_one, LinearMap.zero_apply,
      sub_eq_zero] at this
    rw [this, LinearMap.mulLeft_apply, mul_comm]
  · rintro ⟨a, rfl⟩
    refine (Submodule.mem_iInf _).2 fun b => LinearMap.mem_ker.2 (LinearMap.ext fun x => ?_)
    simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, Module.End.mul_apply, LinearMap.zero_apply]
    ring

/-- Agreement with Bernstein's form: `T` has order `≤ n` iff all iterated commutators with
`f₀, …, f_n` vanish.
Catalogue: rt-def-differential-operator. -/
theorem mem_diffOpOfOrderLE_iff_iteratedBracket (n : ℕ) (T : Module.End k A) :
    T ∈ diffOpOfOrderLE k A n ↔ ∀ a : Fin (n + 1) → A, iteratedBracket k A a T = 0 := by
  induction n generalizing T with
  | zero =>
    refine ⟨fun h a => ?_, fun h => (Submodule.mem_iInf _).2 fun b => h fun _ => b⟩
    exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 h (a 0))
  | succ n ih =>
    refine ⟨fun h a => ?_, fun h => (Submodule.mem_iInf _).2 fun b => (ih _).2 fun a => ?_⟩
    · exact (ih _).1 ((Submodule.mem_iInf _).1 h (a 0)) (Fin.tail a)
    · have := h (Fin.cons b a)
      exact this

/-- Characterisation (`A = F_0`): for `T` of order `≤ n`, the `n`-fold iterated bracket
`[⋯[[T, a₀], a₁], ⋯, a_{n-1}]` is multiplication by `σ_n(T)(a)`.
Catalogue: rt-con-iterated-bracket-map-n-differential-operator. -/
theorem iteratedBracket_eq_mulLeft {n : ℕ} (T : diffOpOfOrderLE k A n) (a : Fin n → A) :
    iteratedBracket k A a (T : Module.End k A) =
      LinearMap.mulLeft k (iteratedBracketMap k A T a) := by
  have h0 : ∀ (m : ℕ) (a : Fin m → A) (S : Module.End k A), S ∈ diffOpOfOrderLE k A m →
      iteratedBracket k A a S ∈ diffOpOfOrderLE k A 0 := by
    intro m
    induction m with
    | zero => intro a S hS; exact hS
    | succ m ih => intro a S hS; exact ih (Fin.tail a) _ ((Submodule.mem_iInf _).1 hS (a 0))
  refine LinearMap.ext fun x => ?_
  have := LinearMap.congr_fun
    (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 (h0 n a T.1 T.2) x)) 1
  simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, Module.End.mul_apply, mul_one, LinearMap.zero_apply,
    sub_eq_zero] at this
  rw [this, LinearMap.mulLeft_apply, mul_comm]
  rfl

/-- Degenerate case `n = 0` (`A = F_0`): an operator of order `≤ 0` is multiplication by
`σ_0(T)() = T 1`.
Catalogue: rt-con-iterated-bracket-map-n-differential-operator. -/
theorem coe_eq_mulLeft_iteratedBracketMap_zero (T : diffOpOfOrderLE k A 0) :
    (T : Module.End k A) = LinearMap.mulLeft k (iteratedBracketMap k A T ![]) := by
  refine LinearMap.ext fun x => ?_
  have := LinearMap.congr_fun (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 T.2 x)) 1
  simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, Module.End.mul_apply, mul_one, LinearMap.zero_apply,
    sub_eq_zero] at this
  rw [this, LinearMap.mulLeft_apply, mul_comm]
  rfl

/-- Agreement with Canon's `Algebra.diffOpOrderLT` (`DModule.Transfer`) along the identity:
order `≤ n` here is order `< n + 1` there (same recursion, same sign `P ∘ b − b ∘ P`).
Catalogue: rt-def-differential-operator. -/
theorem mem_diffOpOfOrderLE_iff_mem_diffOpOrderLT (n : ℕ) (T : Module.End k A) :
    T ∈ diffOpOfOrderLE k A n ↔ T ∈ Algebra.diffOpOrderLT (AlgHom.id k A) (n + 1) := by
  induction n generalizing T with
  | zero =>
    simp only [diffOpOfOrderLE, Submodule.mem_iInf, LinearMap.mem_ker,
      Algebra.mem_diffOpOrderLT_succ, Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
    refine forall_congr' fun b => Iff.of_eq ?_
    congr 1
  | succ n ih =>
    simp only [diffOpOfOrderLE, Submodule.mem_iInf, Submodule.mem_comap,
      Algebra.mem_diffOpOrderLT_succ]
    refine forall_congr' fun b => ?_
    rw [ih]
    rfl

/-- Agreement with Canon's `Algebra.diffOps` (`Skein.PoissonOrder.Completion`): the same
submodule of `End_k(A)` for every `n` (same recursion, same sign `P ∘ b − b ∘ P`, same
order-`≤ n` indexing).
Catalogue: rt-def-differential-operator. -/
theorem diffOpOfOrderLE_eq_diffOps (n : ℕ) :
    diffOpOfOrderLE k A n = Algebra.diffOps k A n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Algebra.diffOpOfOrderLE, Algebra.diffOps, ih]; rfl

/-- Two operators of order `≤ 0` commute (both are multiplications). -/
theorem mul_comm_of_mem_diffOpOfOrderLE_zero {P Q : Module.End k A}
    (hP : P ∈ diffOpOfOrderLE k A 0) (hQ : Q ∈ diffOpOfOrderLE k A 0) : P * Q = Q * P := by
  have lin : ∀ T ∈ diffOpOfOrderLE k A 0, ∀ y : A, T y = y * T 1 := fun T hT y => by
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hT y)) 1
    simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, Module.End.mul_apply, mul_one, LinearMap.zero_apply,
      sub_eq_zero] at this
    exact this
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, lin P hP (Q x), lin Q hQ (P x), lin Q hQ x,
    lin P hP x]
  ring

/-- `[P, Q]` lowers the order by one: `[D^p, D^q] ⊆ D^{p+q-1}` (`p + q ≥ 1`). -/
theorem commutator_mem_diffOpOfOrderLE (N : ℕ) : ∀ (p q : ℕ) (P Q : Module.End k A),
    p + q = N + 1 → P ∈ diffOpOfOrderLE k A p → Q ∈ diffOpOfOrderLE k A q →
      P * Q - Q * P ∈ diffOpOfOrderLE k A N := by
  have hc (P Q : Module.End k A) (b : A) : mulCommutator k A b (P * Q - Q * P) =
      (P * mulCommutator k A b Q - mulCommutator k A b Q * P) +
        (mulCommutator k A b P * Q - Q * mulCommutator k A b P) := by
    simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, mul_sub, sub_mul, mul_assoc]
    abel
  have z0 : ∀ {T : Module.End k A}, T ∈ diffOpOfOrderLE k A 0 → ∀ b,
      mulCommutator k A b T = 0 := fun hT b => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hT b)
  have zs : ∀ {m : ℕ} {T : Module.End k A}, T ∈ diffOpOfOrderLE k A (m + 1) → ∀ b,
      mulCommutator k A b T ∈ diffOpOfOrderLE k A m := fun hT b => (Submodule.mem_iInf _).1 hT b
  induction N with
  | zero =>
    intro p q P Q h hP hQ
    refine (Submodule.mem_iInf _).2 fun b => LinearMap.mem_ker.2 ?_
    rw [hc]
    rcases p with _ | _ | p <;> rcases q with _ | _ | q <;> try omega
    · rw [z0 hP b, zero_mul, mul_zero, sub_zero, add_zero,
        mul_comm_of_mem_diffOpOfOrderLE_zero hP (zs hQ b), sub_self]
    · rw [z0 hQ b, zero_mul, mul_zero, sub_zero, zero_add,
        mul_comm_of_mem_diffOpOfOrderLE_zero (zs hP b) hQ, sub_self]
  | succ N ih =>
    intro p q P Q h hP hQ
    refine (Submodule.mem_iInf _).2 fun b => ?_
    show mulCommutator k A b (P * Q - Q * P) ∈ diffOpOfOrderLE k A N
    rw [hc]
    refine add_mem ?_ ?_
    · rcases q with _ | q
      · rw [z0 hQ b, mul_zero, zero_mul, sub_zero]; exact zero_mem _
      · exact ih p q P _ (by omega) hP (zs hQ b)
    · rcases p with _ | p
      · rw [z0 hP b, mul_zero, zero_mul, sub_zero]; exact zero_mem _
      · exact ih p q _ Q (by omega) (zs hP b) hQ

/-- Claim: the symbol algebra `Σ` is commutative.
Catalogue: rt-def-symbol-algebra-ring-differential-operators. -/
theorem symbolAlgebra_mul_comm (x y : symbolAlgebra k A) : x * y = y * x := by
  have hv : ∀ {p q : ℕ} {a b : Module.End k A}, a ∈ (diffOpOfOrderLE k A p).toAddSubgroup →
      b ∈ (diffOpOfOrderLE k A q).toAddSubgroup →
        a * b - b * a ∈ ⨆ i < p + q, (diffOpOfOrderLE k A i).toAddSubgroup := by
    intro p q a b ha hb
    rcases Nat.eq_zero_or_pos (p + q) with h | h
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      rw [mul_comm_of_mem_diffOpOfOrderLE_zero ha hb, sub_self]
      exact zero_mem _
    · obtain ⟨N, hN⟩ : ∃ N, p + q = N + 1 := ⟨p + q - 1, by omega⟩
      rw [hN]
      exact le_iSup₂_of_le (f := fun i (_ : i < N + 1) => (diffOpOfOrderLE k A i).toAddSubgroup)
        N (Nat.lt_succ_self N) le_rfl (commutator_mem_diffOpOfOrderLE N p q a b hN ha hb)
  exact (FilteredRing.commRing (fun n => (diffOpOfOrderLE k A n).toAddSubgroup) hv).mul_comm x y

/-- Non-degeneracy: `n ≠ 0` in `Σ` when `A` has characteristic zero (so `Σ ≠ 0` and `1 ≠ -1`),
read off through the constant coefficient `Rees(D) → End_k(A)`, which kills `z`.
Catalogue: rt-def-symbol-algebra-ring-differential-operators. -/
theorem symbolAlgebra_natCast_ne_zero [CharZero A] {n : ℕ} (hn : n ≠ 0) :
    (n : symbolAlgebra k A) ≠ 0 := by
  intro h
  let f : FilteredRing.rees (diffOpOfOrderLEFilt k A) →+* Module.End k A :=
    Polynomial.constantCoeff.comp (FilteredRing.rees (diffOpOfOrderLEFilt k A)).subtype
  have hle : TwoSidedIdeal.span {FilteredRing.reesX (diffOpOfOrderLEFilt k A)} ≤
      TwoSidedIdeal.ker f :=
    TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 ((TwoSidedIdeal.mem_ker f).2
      Polynomial.coeff_X_zero))
  have h' : RingCon.mk' (TwoSidedIdeal.span {FilteredRing.reesX (diffOpOfOrderLEFilt k A)}).ringCon
      (n : FilteredRing.rees (diffOpOfOrderLEFilt k A)) = RingCon.mk' _ 0 := by
    rw [map_natCast, map_zero]; exact h
  have h2 := hle ((TwoSidedIdeal.rel_iff _ _ _).1 ((RingCon.eq _).1 h'))
  rw [sub_zero, TwoSidedIdeal.mem_ker, map_natCast] at h2
  have := LinearMap.congr_fun h2 (1 : A)
  simp only [Module.End.natCast_apply, nsmul_eq_mul, mul_one, LinearMap.zero_apply,
    Nat.cast_eq_zero, hn] at this

/-- The principal symbol is unital: the symbol of `1 ∈ D^0` is `1 ∈ Σ`.
Catalogue: rt-def-principal-symbol-differential-operator. -/
theorem principalSymbol_zero_one :
    principalSymbol k A 0 ⟨1, (Submodule.mem_iInf _).2 fun b => LinearMap.mem_ker.2 (by
      simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, one_mul, mul_one, sub_self])⟩ = 1 := by
  unfold principalSymbol FilteredRing.symbol
  exact (congrArg (RingCon.mk' _) (Subtype.ext Polynomial.monomial_zero_one)).trans (map_one _)

/-- The principal symbol in degree `1` of an operator of order `≤ 0` vanishes (the easy
direction).
Catalogue: rt-def-principal-symbol-differential-operator. -/
theorem principalSymbol_one_eq_zero_of_mem_zero (T : diffOpOfOrderLE k A 1)
    (hT : (T : Module.End k A) ∈ diffOpOfOrderLE k A 0) : principalSymbol k A 1 T = 0 := by
  have hC : Polynomial.C (T : Module.End k A) ∈ FilteredRing.rees (diffOpOfOrderLEFilt k A) :=
      fun n => by
    rw [Polynomial.coeff_C]
    split_ifs with h
    · subst h; exact hT
    · exact zero_mem _
  have hX : RingCon.mk' (TwoSidedIdeal.span {FilteredRing.reesX (diffOpOfOrderLEFilt k A)}).ringCon
      (FilteredRing.reesX (diffOpOfOrderLEFilt k A)) = RingCon.mk' _ 0 :=
    (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2
      (by rw [sub_zero]; exact TwoSidedIdeal.subset_span rfl))
  rw [map_zero] at hX
  have key : ∀ y : FilteredRing.rees (diffOpOfOrderLEFilt k A), (y : (Module.End k A)[X]) =
      Polynomial.monomial 1 (T : Module.End k A) →
        RingCon.mk' (TwoSidedIdeal.span {FilteredRing.reesX (diffOpOfOrderLEFilt k A)}).ringCon y
          = 0 := by
    intro y hy
    have : y = FilteredRing.reesX (diffOpOfOrderLEFilt k A) * ⟨_, hC⟩ := Subtype.ext <| by
      rw [hy, MulMemClass.coe_mul]
      show _ = Polynomial.X * Polynomial.C _
      rw [Polynomial.X_mul_C, Polynomial.C_mul_X_eq_monomial]
    rw [this, map_mul, hX, zero_mul]
  unfold principalSymbol FilteredRing.symbol
  exact key _ rfl

/-- The principal symbol in degree `m + 1` of an operator of order `≤ m` vanishes:
`T zᵐ⁺¹ = z · (T zᵐ)` in the Rees ring.
Catalogue: rt-def-principal-symbol-differential-operator. -/
theorem principalSymbol_succ_eq_zero_of_mem (m : ℕ) (T : diffOpOfOrderLE k A (m + 1))
    (hT : (T : Module.End k A) ∈ diffOpOfOrderLE k A m) : principalSymbol k A (m + 1) T = 0 := by
  have hM : Polynomial.monomial m (T : Module.End k A) ∈
      FilteredRing.rees (diffOpOfOrderLEFilt k A) := fun n => by
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; exact hT
    · exact zero_mem _
  have hX : RingCon.mk' (TwoSidedIdeal.span {FilteredRing.reesX (diffOpOfOrderLEFilt k A)}).ringCon
      (FilteredRing.reesX (diffOpOfOrderLEFilt k A)) = RingCon.mk' _ 0 :=
    (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2
      (by rw [sub_zero]; exact TwoSidedIdeal.subset_span rfl))
  rw [map_zero] at hX
  have key : ∀ y : FilteredRing.rees (diffOpOfOrderLEFilt k A), (y : (Module.End k A)[X]) =
      Polynomial.monomial (m + 1) (T : Module.End k A) →
        RingCon.mk' (TwoSidedIdeal.span {FilteredRing.reesX (diffOpOfOrderLEFilt k A)}).ringCon y
          = 0 := by
    intro y hy
    have : y = FilteredRing.reesX (diffOpOfOrderLEFilt k A) * ⟨_, hM⟩ := Subtype.ext <| by
      rw [hy, MulMemClass.coe_mul]
      show _ = Polynomial.X * Polynomial.monomial m _
      rw [Polynomial.X_mul_monomial]
    rw [this, map_mul, hX, zero_mul]
  unfold principalSymbol FilteredRing.symbol
  exact key _ rfl

end General

/-- Test (`X` a point, `Σ = k` in degree `0`): over `A = k` every operator is `k`-linear, hence
of order `≤ 0`, so `Σ` has nothing in degree `1`.
Catalogue: rt-def-symbol-algebra-ring-differential-operators. -/
theorem principalSymbol_one_point {k : Type*} [CommRing k] (T : diffOpOfOrderLE k k 1) :
    principalSymbol k k 1 T = 0 :=
  principalSymbol_one_eq_zero_of_mem_zero T <| (Submodule.mem_iInf _).2 fun b =>
    LinearMap.mem_ker.2 <| LinearMap.ext fun x => by
      have := map_smul (T : Module.End k k) b x
      simp only [smul_eq_mul] at this
      simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, Module.End.mul_apply, LinearMap.zero_apply, this, sub_self]

/-- Over `A = k` every `k`-linear endomorphism has order `≤ m` for every `m`: `D^0 = End_k(k)`.
Catalogue: rt-def-symbol-algebra-ring-differential-operators. -/
theorem mem_diffOpOfOrderLE_point {k : Type*} [CommRing k] (m : ℕ) (T : Module.End k k) :
    T ∈ diffOpOfOrderLE k k m := by
  induction m generalizing T with
  | zero =>
    refine (Submodule.mem_iInf _).2 fun b => LinearMap.mem_ker.2 <| LinearMap.ext fun x => ?_
    have := map_smul T b x
    simp only [smul_eq_mul] at this
    simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, Module.End.mul_apply, LinearMap.zero_apply, this, sub_self]
  | succ m ih => exact (Submodule.mem_iInf _).2 fun b => Submodule.mem_comap.2 (ih _)

/-- Degenerate case `A = k` (`X` a point): `σ_n(T) = 0` for `n ≥ 1`, since every `k`-linear
endomorphism of `k` has order `≤ 0` and so all its `n`-fold brackets vanish.
Catalogue: rt-con-iterated-bracket-map-n-differential-operator. -/
theorem iteratedBracketMap_point_eq_zero {k : Type*} [CommRing k] {n : ℕ} (hn : 1 ≤ n)
    (T : diffOpOfOrderLE k k n) (a : Fin n → k) : iteratedBracketMap k k T a = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show iteratedBracket k k a (T : Module.End k k) 1 = 0
  rw [(mem_diffOpOfOrderLE_iff_iteratedBracket m _).1 (mem_diffOpOfOrderLE_point m _) a,
    LinearMap.zero_apply]

/-- Test (`X` a point, `Σ = k` in degree `0`): over `A = k`, `Σ` vanishes in every degree
`n ≥ 1` (every operator has order `≤ n - 1`, so `T zⁿ = z · (T zⁿ⁻¹)`).
Catalogue: rt-def-symbol-algebra-ring-differential-operators. -/
theorem principalSymbol_point_eq_zero {k : Type*} [CommRing k] {n : ℕ} (hn : 1 ≤ n)
    (T : diffOpOfOrderLE k k n) : principalSymbol k k n T = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact principalSymbol_succ_eq_zero_of_mem m T (mem_diffOpOfOrderLE_point m T.1)

/-- Test (`X` a point, `Σ = k` in degree `0`): over `A = k`, the degree-`0` symbol
`D^0 = End_k(k) → Σ` is bijective, so `Σ` is `End_k(k) = k` concentrated in degree `0`.
Catalogue: rt-def-symbol-algebra-ring-differential-operators. -/
theorem principalSymbol_point_zero_bijective {k : Type*} [CommRing k] :
    Function.Bijective (principalSymbol k k 0) := by
  let f : FilteredRing.rees (diffOpOfOrderLEFilt k k) →+* Module.End k k :=
    Polynomial.constantCoeff.comp (FilteredRing.rees (diffOpOfOrderLEFilt k k)).subtype
  have hle : TwoSidedIdeal.span {FilteredRing.reesX (diffOpOfOrderLEFilt k k)} ≤
      TwoSidedIdeal.ker f :=
    TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 ((TwoSidedIdeal.mem_ker f).2
      Polynomial.coeff_X_zero))
  constructor
  · intro S T h
    unfold principalSymbol FilteredRing.symbol at h
    have h2 := hle ((TwoSidedIdeal.rel_iff _ _ _).1 ((RingCon.eq _).1 h))
    have hf : ∀ (P : Module.End k k) hP, f ⟨Polynomial.monomial 0 P, hP⟩ = P := fun P _ =>
      Polynomial.coeff_monomial_same 0 P
    rw [TwoSidedIdeal.mem_ker, map_sub, sub_eq_zero] at h2
    exact Subtype.ext ((hf _ _).symm.trans (h2.trans (hf _ _)))
  · intro x
    obtain ⟨y, rfl⟩ := RingCon.mk'_surjective
      (c := (TwoSidedIdeal.span {FilteredRing.reesX (diffOpOfOrderLEFilt k k)}).ringCon) x
    refine ⟨⟨(y : (Module.End k k)[X]).coeff 0, mem_diffOpOfOrderLE_point 0 _⟩, ?_⟩
    have hq : (y : (Module.End k k)[X]).divX ∈ FilteredRing.rees (diffOpOfOrderLEFilt k k) :=
      fun n => mem_diffOpOfOrderLE_point n _
    have e : (⟨Polynomial.monomial 0 ((y : (Module.End k k)[X]).coeff 0), fun n => by
        rw [Polynomial.coeff_monomial]; split_ifs with h
        · subst h; exact mem_diffOpOfOrderLE_point 0 _
        · exact zero_mem _⟩ : FilteredRing.rees (diffOpOfOrderLEFilt k k)) - y =
        -(FilteredRing.reesX (diffOpOfOrderLEFilt k k) * ⟨_, hq⟩) := Subtype.ext <| by
      rw [AddSubgroupClass.coe_sub, NegMemClass.coe_neg, MulMemClass.coe_mul]
      show Polynomial.monomial 0 _ - _ = -(Polynomial.X * (y : (Module.End k k)[X]).divX)
      rw [Polynomial.monomial_zero_left]
      conv_lhs => arg 2; rw [← Polynomial.X_mul_divX_add (y : (Module.End k k)[X])]
      abel
    unfold principalSymbol FilteredRing.symbol
    refine (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 ?_)
    rw [e]
    exact neg_mem (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl))

/-- `1 + ∂` has order `≤ 1`. -/
theorem one_add_derivative_mem_diffOpOfOrderLE_one :
    (1 + derivative : Module.End ℚ ℚ[X]) ∈ diffOpOfOrderLE ℚ ℚ[X] 1 :=
  (Submodule.mem_iInf _).2 fun b => (Submodule.mem_iInf _).2 fun c =>
    LinearMap.mem_ker.2 <| LinearMap.ext fun x => by
      simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
        derivative_mul, LinearMap.zero_apply]
      ring

/-- Non-instance: `∂ = d/dX` is not of order `≤ 0` (`[∂, X] = 1 ≠ 0`).
Catalogue: rt-def-differential-operator. -/
theorem derivative_not_mem_diffOpOfOrderLE_zero :
    (derivative : Module.End ℚ ℚ[X]) ∉ diffOpOfOrderLE ℚ ℚ[X] 0 := fun h => by
  have := LinearMap.congr_fun (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 h X)) 1
  simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, Module.End.mul_apply, mul_one, derivative_X, derivative_one,
    mul_zero, sub_zero, LinearMap.zero_apply, one_ne_zero] at this

/-- `∂ = d/dX` has order `≤ 1`: `[[∂, b], c] = 0`.
Catalogue: rt-def-differential-operator. -/
theorem derivative_mem_diffOpOfOrderLE_one :
    (derivative : Module.End ℚ ℚ[X]) ∈ diffOpOfOrderLE ℚ ℚ[X] 1 :=
  (Submodule.mem_iInf _).2 fun b => (Submodule.mem_iInf _).2 fun c =>
    LinearMap.mem_ker.2 <| LinearMap.ext fun x => by
      simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, Module.End.mul_apply, derivative_mul, LinearMap.zero_apply]
      ring

/-- `∂²` has order `≤ 2` (product of two operators of order `≤ 1`). -/
theorem derivative_sq_mem_diffOpOfOrderLE_two :
    (derivative * derivative : Module.End ℚ ℚ[X]) ∈ diffOpOfOrderLE ℚ ℚ[X] 2 :=
  SetLike.mul_mem_graded (A := diffOpOfOrderLEFilt ℚ ℚ[X]) (i := 1) (j := 1)
    derivative_mem_diffOpOfOrderLE_one derivative_mem_diffOpOfOrderLE_one

/-- `σ₁(1 + ∂)(X) = 1`: the bracket `[1 + ∂, X] = 1` (Miličić's sign), not `(1 + ∂)(X) = X + 1`.
Catalogue: rt-con-iterated-bracket-map-n-differential-operator. -/
theorem iteratedBracketMap_one_add_derivative :
    iteratedBracketMap ℚ ℚ[X] ⟨_, one_add_derivative_mem_diffOpOfOrderLE_one⟩ (fun _ => X) = 1 := by
  show mulCommutator ℚ ℚ[X] X (1 + derivative) 1 = 1
  simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
    mul_one, derivative_X, derivative_one]
  ring

/-- `σ₂(∂²)(f, g) = 2 f' g'`: two brackets, one with each argument.
Catalogue: rt-con-iterated-bracket-map-n-differential-operator. -/
theorem iteratedBracketMap_derivative_sq (f g : ℚ[X]) :
    iteratedBracketMap ℚ ℚ[X] ⟨_, derivative_sq_mem_diffOpOfOrderLE_two⟩ ![f, g] =
      2 * derivative f * derivative g := by
  show mulCommutator ℚ ℚ[X] g (mulCommutator ℚ ℚ[X] f (derivative * derivative)) 1 = _
  simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, Module.End.mul_apply, derivative_mul, derivative_add, mul_one,
    derivative_one, derivative_zero, mul_zero, sub_zero]
  ring

/-- A lift `f ∈ 𝔪₀` of `dX ∈ 𝔪₀/𝔪₀²` has `f'(0) = 1`. -/
theorem eval_derivative_of_toCotangent_eq
    (f : RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ))
    (hX : (X : ℚ[X]) ∈ RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ))
    (hf : (RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ)).toCotangent f =
      (RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ)).toCotangent ⟨X, hX⟩) :
    (derivative (f : ℚ[X])).eval 0 = 1 := by
  have h := (Ideal.toCotangent_eq _).1 hf
  have ev : ∀ a ∈ RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ), a.eval 0 = 0 :=
    fun a ha => by rw [← Polynomial.coe_aeval_eq_eval]; exact RingHom.mem_ker.1 ha
  have key : ((derivative ((f : ℚ[X]) - X)).eval 0) = 0 := by
    rw [pow_two] at h
    refine Submodule.mul_induction_on (C := fun g => (derivative g).eval 0 = 0) h ?_ ?_
    · intro a ha b hb
      rw [derivative_mul, eval_add, eval_mul, eval_mul, ev a ha, ev b hb, mul_zero, zero_mul,
        add_zero]
    · intro a b ha hb
      rw [derivative_add, eval_add, ha, hb, add_zero]
  rw [derivative_sub, eval_sub, derivative_X, eval_one, sub_eq_zero] at key
  exact key

/-- `X ∈ 𝔪₀`. -/
theorem X_mem_ker_aeval_zero :
    (X : ℚ[X]) ∈ RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ) :=
  RingHom.mem_ker.2 (by simp)

/-- `Symb₁(∂)(0, dX) = 1`: the `1`-symbol of `d/dX` at the origin on the covector `dX`.
Catalogue: rt-def-principal-symbol-differential-operator. -/
theorem pSymbol_one_derivative :
    pSymbol 1 ⟨_, derivative_mem_diffOpOfOrderLE_one⟩ (Polynomial.aeval (0 : ℚ))
      ((RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ)).toCotangent
        ⟨X, X_mem_ker_aeval_zero⟩) = 1 := by
  have main : ∀ f : RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ),
      (RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ)).toCotangent f =
        (RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ)).toCotangent
          ⟨X, X_mem_ker_aeval_zero⟩ →
      ((Nat.factorial 1 : ℕ) : ℚ)⁻¹ * Polynomial.aeval (0 : ℚ)
        (mulCommutator ℚ ℚ[X] (f : ℚ[X]) derivative 1) = 1 := by
    intro f hf
    simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, Module.End.mul_apply, mul_one, derivative_one, mul_zero,
      sub_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      Polynomial.coe_aeval_eq_eval]
    exact eval_derivative_of_toCotangent_eq f _ hf
  unfold pSymbol
  exact main _ (Ideal.toCotangent_surjective (RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ))
    ((RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ)).toCotangent
      ⟨X, X_mem_ker_aeval_zero⟩)).choose_spec

/-- `Symb₂(∂²)(0, dX) = 1`: the `1/p!` normalisation (`σ₂(∂²)(f, f) = 2 f'²`).
Catalogue: rt-def-principal-symbol-differential-operator. -/
theorem pSymbol_two_derivative_sq :
    pSymbol 2 ⟨_, derivative_sq_mem_diffOpOfOrderLE_two⟩ (Polynomial.aeval (0 : ℚ))
      ((RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ)).toCotangent
        ⟨X, X_mem_ker_aeval_zero⟩) = 1 := by
  have main : ∀ f : RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ),
      (RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ)).toCotangent f =
        (RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ)).toCotangent
          ⟨X, X_mem_ker_aeval_zero⟩ →
      ((Nat.factorial 2 : ℕ) : ℚ)⁻¹ * Polynomial.aeval (0 : ℚ)
        (iteratedBracketMap ℚ ℚ[X] ⟨_, derivative_sq_mem_diffOpOfOrderLE_two⟩
          fun _ => (f : ℚ[X])) = 1 := by
    intro f hf
    have e : (fun _ : Fin 2 => (f : ℚ[X])) = ![(f : ℚ[X]), (f : ℚ[X])] := by
      ext i; fin_cases i <;> rfl
    rw [e, iteratedBracketMap_derivative_sq, Polynomial.coe_aeval_eq_eval, eval_mul, eval_mul,
      eval_ofNat, eval_derivative_of_toCotangent_eq f _ hf]
    norm_num [Nat.factorial]
  unfold pSymbol
  exact main _ (Ideal.toCotangent_surjective (RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ))
    ((RingHom.ker (Polynomial.aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ)).toCotangent
      ⟨X, X_mem_ker_aeval_zero⟩)).choose_spec

end Algebra

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- `[E, yᵢ] = yᵢ` (Lemma III.5.6), as operators: the commutator of `E` with
multiplication by `yᵢ` is multiplication by `yᵢ`.
Catalogue: rt-con-euler-operator. -/
theorem mulCommutator_X_eulerOperator (i : σ) :
    Algebra.mulCommutator R (MvPolynomial σ R) (X i)
        (eulerOperator σ R : Module.End R (MvPolynomial σ R)) =
      LinearMap.mulLeft R (X i) := by
  refine LinearMap.ext fun p => ?_
  simp only [Algebra.mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, Module.End.mul_apply, Derivation.coeFn_coe, Derivation.leibniz,
    eulerOperator, mkDerivation_X, smul_eq_mul]
  ring

/-- `[E, ∂/∂yᵢ] = -∂/∂yᵢ` (Lemma III.5.6), in the Lie algebra of vector fields.
Catalogue: rt-con-euler-operator. -/
theorem lie_eulerOperator_pderiv (i : σ) :
    ⁅eulerOperator σ R, (pderiv i : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))⁆ =
      -pderiv i := by
  refine MvPolynomial.derivation_ext fun j => ?_
  rw [Derivation.commutator_apply, Derivation.neg_apply]
  by_cases h : j = i
  · subst h
    simp only [eulerOperator, pderiv_X_self, Derivation.map_one_eq_zero, mkDerivation_X,
      zero_sub]
  · simp only [eulerOperator, pderiv_X_of_ne h, map_zero, mkDerivation_X, sub_self, neg_zero]

end MvPolynomial
