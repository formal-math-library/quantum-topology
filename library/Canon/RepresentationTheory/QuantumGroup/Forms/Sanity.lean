/-
Tests for `QuantumGroup.IsTypeI`, modules of type I over the quantum group, for
`QuantumGroup.ratParam`, the variable of the generic quantum group, and for the integral forms
`QuantumGroup.deConciniKacForm` and `QuantumGroup.lusztigForm`.
-/
import Canon.RepresentationTheory.QuantumGroup.Forms
import Canon.RepresentationTheory.QuantumGroup.Forms.StandardRep
import Canon.Models.QuantumSl2.Bridge
import Canon.Models.QuantumSl2.SimpleModules
import Canon.QuantumGroup.IntegralForm
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.Tactic.LinearCombination
import Canon.Models.QuantumSl2.SmallBridge
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Bridge

namespace QuantumGroup.TypeISanity

open QuantumGroup

universe u

section Helpers

variable {k : Type u} [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ)

/-- The space `V` of a representation `ρ` of `U_q(𝔤)`, with `u • v = ρ u v`, is of type I. -/
def TypeIRep {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : UqAt A d q →ₐ[k] Module.End k V) : Prop :=
  @IsTypeI k _ I A d q V _ (Module.compHom V ρ.toRingHom)

/-- The ground ring, with `U_q(𝔤)` acting through a character `χ` by `u • c = χ u * c`, is of
type I. -/
def TypeIChar (χ : UqAt A d q →ₐ[k] k) : Prop :=
  @IsTypeI k _ I A d q k _ (Module.compHom k χ.toRingHom)

/-- The one-dimensional representation with signs `ε`: every `E_i` and `F_i` goes to `0` and
`K_i`, `K_i⁻¹` go to the sign `ε i`. -/
noncomputable def signChar (ε : I → ℤˣ) : UqAt A d q →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .E _ => 0 | .F _ => 0 | .K i => ((ε i : ℤ) : k) | .Kinv i => ((ε i : ℤ) : k), by
      have hε : ∀ i, (((ε i : ℤ) : k)) * ((ε i : ℤ) : k) = 1 := fun i => by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
      rintro _ _ h
      cases h <;> simp only [map_mul, map_one, map_sub, map_smul, map_sum, map_pow,
        map_zero, FreeAlgebra.lift_ι_apply, hε, mul_zero, zero_mul, smul_eq_mul, sub_self,
        serreSum, Finset.sum_const_zero]
      exact mul_comm _ _⟩

end Helpers

section Characters

variable {k : Type u} [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ)

theorem signChar_K (ε : I → ℤˣ) (i : I) :
    signChar A d q ε (UqAt.gen A d q (.K i)) = ((ε i : ℤ) : k) := by
  rw [UqAt.gen, signChar, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem signChar_Kinv (ε : I → ℤˣ) (i : I) :
    signChar A d q ε (UqAt.gen A d q (.Kinv i)) = ((ε i : ℤ) : k) := by
  rw [UqAt.gen, signChar, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem signChar_E (ε : I → ℤˣ) (i : I) : signChar A d q ε (UqAt.gen A d q (.E i)) = 0 := by
  rw [UqAt.gen, signChar, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem signChar_F (ε : I → ℤˣ) (i : I) : signChar A d q ε (UqAt.gen A d q (.F i)) = 0 := by
  rw [UqAt.gen, signChar, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- A one-dimensional representation is of type I exactly when every `K_i` acts by an integral
power of `q_i = q ^ d i`. -/
theorem typeIChar_iff (χ : UqAt A d q →ₐ[k] k) :
    TypeIChar A d q χ ↔
      ∃ n : I → ℤ, ∀ i, χ (UqAt.gen A d q (.K i)) = (((q ^ d i) ^ n i : kˣ) : k) := by
  have key : ∀ (c x : k), χ (algebraMap k (UqAt A d q) c) * x = c * x := fun c x => by
    rw [AlgHom.commutes]; rfl
  constructor
  · intro h
    by_contra hn
    have hle : AddSubmonoid.closure {x : k | ∃ n : I → ℤ, ∀ i,
        χ (UqAt.gen A d q (.K i)) * x = χ (algebraMap k (UqAt A d q)
          (((q ^ d i) ^ n i : kˣ) : k)) * x} ≤ ⊥ := by
      rw [AddSubmonoid.closure_le]
      rintro x ⟨n, hx⟩
      by_contra hx0
      exact hn ⟨n, fun i => mul_right_cancel₀ hx0 ((hx i).trans (key _ _))⟩
    exact one_ne_zero (hle (h (1 : k)))
  · rintro ⟨n, hn⟩ m
    refine AddSubmonoid.subset_closure ⟨n, fun i => ?_⟩
    change χ (UqAt.gen A d q (.K i)) * m = χ (algebraMap k (UqAt A d q) _) * m
    rw [key, hn i]

/-- Degenerate case: the trivial one-dimensional representation is of type I, for every Cartan
matrix, every `d` and every `q`. -/
theorem typeIChar_signChar_one : TypeIChar A d q (signChar A d q 1) := by
  refine (typeIChar_iff A d q _).2 ⟨0, fun i => ?_⟩
  simp [signChar_K]

/-- When `q` is not a root of unity, the only integral power of `q ^ e`, `e > 0`, that is `1`
is the zeroth. -/
theorem zpow_ne_one (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {e : ℕ} (he : 0 < e) {n : ℤ}
    (hn : n ≠ 0) : (q ^ e) ^ n ≠ 1 := by
  intro h
  have hz : q ^ ((e : ℤ) * n) = 1 := by
    rw [zpow_mul, zpow_natCast]
    exact h
  have hne : (e : ℤ) * n ≠ 0 := mul_ne_zero (by exact_mod_cast he.ne') hn
  apply hq _ (Int.natAbs_pos.2 hne)
  rcases Int.natAbs_eq ((e : ℤ) * n) with h' | h'
  · rw [← zpow_natCast, ← h']
    exact hz
  · rw [h', zpow_neg, inv_eq_one, zpow_natCast] at hz
    exact hz

/-- When `q` is not a root of unity and `2 ≠ 0`, no integral power of `q ^ e`, `e > 0`, is
`-1`. -/
theorem zpow_ne_neg_one (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (h2 : (2 : k) ≠ 0) {e : ℕ}
    (he : 0 < e) (n : ℤ) : (((q ^ e) ^ n : kˣ) : k) ≠ -1 := by
  intro h
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zpow_zero, Units.val_one] at h
    exact h2 (by linear_combination h)
  · refine zpow_ne_one q hq he (n := n * 2) (mul_ne_zero hn two_ne_zero) ?_
    ext
    rw [zpow_mul, zpow_ofNat, Units.val_pow_eq_pow_val, h, Units.val_one]
    ring

/-- The `2 ^ r` one-dimensional representations with signs: for `q` not a root of unity, only
the one with all signs `1` is of type I. -/
theorem typeIChar_signChar_iff (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (hd : ∀ i, 0 < d i)
    (h2 : (2 : k) ≠ 0) (ε : I → ℤˣ) : TypeIChar A d q (signChar A d q ε) ↔ ε = 1 := by
  constructor
  · rintro h
    obtain ⟨n, hn⟩ := (typeIChar_iff A d q _).1 h
    funext i
    rcases Int.units_eq_one_or (ε i) with h1 | h1
    · exact h1
    · have := hn i
      rw [signChar_K, h1] at this
      exact absurd this.symm (by simpa using zpow_ne_neg_one q hq h2 (hd i) (n i))
  · rintro rfl
    exact typeIChar_signChar_one A d q

/-- Non-example: the one-dimensional representation of `U_q(sl₂)` with `E, F ↦ 0`, `K ↦ -1` is
not of type I when `q` is not a root of unity. -/
theorem not_typeIChar_sl2_sign (q : kˣ) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (h2 : (2 : k) ≠ 0) :
    ¬ TypeIChar _ 1 q (signChar (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q (-1)) := by
  rw [typeIChar_signChar_iff _ 1 q hq (fun _ => Nat.one_pos) h2]
  intro h
  have := congrFun h ()
  simp [Units.ext_iff] at this

/-- The same non-example over `ℚ` at `q = 2`, with nothing assumed. -/
theorem not_typeIChar_sl2_sign_two :
    ¬ TypeIChar _ 1 (Units.mk0 (2 : ℚ) two_ne_zero)
      (signChar (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 (Units.mk0 (2 : ℚ) two_ne_zero)
        (-1)) := by
  refine not_typeIChar_sl2_sign _ (fun m hm h => ?_) two_ne_zero
  have h' : (2 : ℚ) ^ m = 1 := by simpa [Units.ext_iff] using h
  have : (1 : ℚ) < 2 ^ m := one_lt_pow₀ (by norm_num) hm.ne'
  linarith

/-- The two sign characters of `U_q(sl₂)` differ when `2 ≠ 0`. -/
theorem signChar_one_ne_signChar_neg_one (h2 : (2 : k) ≠ 0) (i : I) :
    signChar A d q 1 ≠ signChar A d q (-1) := by
  intro h
  have := congrArg (fun χ : UqAt A d q →ₐ[k] k => χ (UqAt.gen A d q (.K i))) h
  simp only [signChar_K, Pi.one_apply, Pi.neg_apply, Units.val_one, Units.val_neg,
    Int.cast_one, Int.cast_neg] at this
  exact h2 (by linear_combination this)

/-- Value: `U_q(sl₂)` with `q² ≠ 1` has exactly the two one-dimensional representations
`E, F ↦ 0`, `K ↦ ±1`. -/
theorem sl2_char_eq_signChar (q : kˣ) (hq : (q : k) ^ 2 ≠ 1) (χ : Uqsl2 q →ₐ[k] k) :
    χ = signChar _ 1 q 1 ∨ χ = signChar _ 1 q (-1) := by
  have hK : χ (UqAt.gen _ 1 q (.K ())) * χ (UqAt.gen _ 1 q (.Kinv ())) = 1 := by
    rw [← map_mul]
    exact (congrArg χ UqSl2.LibraryPresentation.l_K_Kinv).trans (map_one χ)
  have hK0 : χ (UqAt.gen _ 1 q (.K ())) ≠ 0 := left_ne_zero_of_mul_eq_one hK
  have hq2 : ((q ^ 2 : kˣ) : k) ≠ 1 := by simpa using hq
  have hqm2 : ((q ^ (-2 : ℤ) : kˣ) : k) ≠ 1 := by
    intro h
    apply hq2
    have h' : q ^ (-2 : ℤ) = 1 := Units.ext h
    have h'' : q ^ 2 = 1 := by
      rw [zpow_neg, inv_eq_one] at h'
      exact_mod_cast h'
    rw [h'', Units.val_one]
  have hE : χ (UqAt.gen _ 1 q (.E ())) = 0 := by
    have h := congrArg χ (UqSl2.LibraryPresentation.l_K_E (q := q))
    rw [map_mul, map_smul, map_mul, smul_eq_mul] at h
    have h3 : χ (UqAt.gen _ 1 q (.E ())) * (χ (UqAt.gen _ 1 q (.K ())) *
        (1 - ((q ^ 2 : kˣ) : k))) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 (mul_ne_zero hK0 (sub_ne_zero.2 (Ne.symm hq2)))
  have hF : χ (UqAt.gen _ 1 q (.F ())) = 0 := by
    have h := congrArg χ (UqSl2.LibraryPresentation.l_K_F (q := q))
    rw [map_mul, map_smul, map_mul, smul_eq_mul] at h
    have h3 : χ (UqAt.gen _ 1 q (.F ())) * (χ (UqAt.gen _ 1 q (.K ())) *
        (1 - ((q ^ (-2 : ℤ) : kˣ) : k))) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 (mul_ne_zero hK0 (sub_ne_zero.2 (Ne.symm hqm2)))
  have hKK : χ (UqAt.gen _ 1 q (.Kinv ())) = χ (UqAt.gen _ 1 q (.K ())) := by
    have h := congrArg χ (UqSl2.LibraryPresentation.l_E_F (q := q))
    rw [map_smul, map_sub, map_sub, map_mul, map_mul, hE, hF] at h
    simp only [mul_zero, sub_self, smul_zero] at h
    exact (sub_eq_zero.1 h.symm).symm
  rw [hKK] at hK
  rcases mul_self_eq_one_iff.1 hK with h1 | h1
  · left
    refine UqSl2.LibraryPresentation.lalgHom_ext fun g => ?_
    cases g <;> simp [signChar_E, signChar_F, signChar_K, signChar_Kinv, hE, hF, h1, hKK]
  · right
    refine UqSl2.LibraryPresentation.lalgHom_ext fun g => ?_
    cases g <;> simp [signChar_E, signChar_F, signChar_K, signChar_Kinv, hE, hF, h1, hKK]

/-- Value: of the two one-dimensional representations of `U_q(sl₂)`, `q` not a root of unity,
exactly the trivial one is of type I. -/
theorem typeIChar_sl2_iff (q : kˣ) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (h2 : (2 : k) ≠ 0)
    (χ : Uqsl2 q →ₐ[k] k) : TypeIChar _ 1 q χ ↔ χ = signChar _ 1 q 1 := by
  constructor
  · intro h
    have hq2 : (q : k) ^ 2 ≠ 1 := fun h' => hq 2 two_pos (Units.ext (by simpa using h'))
    rcases sl2_char_eq_signChar q hq2 χ with h1 | h1
    · exact h1
    · rw [h1] at h
      exact absurd h (not_typeIChar_sl2_sign q hq h2)
  · rintro rfl
    exact typeIChar_signChar_one _ _ q

end Characters

section Representations

variable {k : Type u} [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ)
  {V : Type*} [AddCommGroup V] [Module k V]

/-- The source's form: a representation is of type I exactly when its space is spanned by the
vectors of integral weight, `K_i v = q_i ^ n_i • v` for every `i`, that is, when it is the sum of
its weight spaces at the integral weights. -/
theorem typeIRep_iff_span (ρ : UqAt A d q →ₐ[k] Module.End k V) :
    TypeIRep A d q ρ ↔ Submodule.span k {v : V | ∃ n : I → ℤ, ∀ i,
      ρ (UqAt.gen A d q (.K i)) v = (((q ^ d i) ^ n i : kˣ) : k) • v} = ⊤ := by
  have key : ∀ (c : k) (x : V), ρ (algebraMap k (UqAt A d q) c) x = c • x := fun c x => by
    rw [AlgHom.commutes]; rfl
  have hset : {x : V | ∃ n : I → ℤ, ∀ i, ρ (UqAt.gen A d q (.K i)) x =
      ρ (algebraMap k (UqAt A d q) (((q ^ d i) ^ n i : kˣ) : k)) x} =
      {v : V | ∃ n : I → ℤ, ∀ i,
        ρ (UqAt.gen A d q (.K i)) v = (((q ^ d i) ^ n i : kˣ) : k) • v} := by
    ext x
    simp only [Set.mem_ofPred_eq, key]
  change (∀ m : V, m ∈ AddSubmonoid.closure {x : V | ∃ n : I → ℤ, ∀ i,
    ρ (UqAt.gen A d q (.K i)) x =
      ρ (algebraMap k (UqAt A d q) (((q ^ d i) ^ n i : kˣ) : k)) x}) ↔ _
  rw [hset, Submodule.eq_top_iff']
  refine forall_congr' fun m => ⟨fun h => ?_, fun h => ?_⟩
  · have hle : AddSubmonoid.closure {v : V | ∃ n : I → ℤ, ∀ i,
        ρ (UqAt.gen A d q (.K i)) v = (((q ^ d i) ^ n i : kˣ) : k) • v} ≤
        (Submodule.span k {v : V | ∃ n : I → ℤ, ∀ i,
          ρ (UqAt.gen A d q (.K i)) v = (((q ^ d i) ^ n i : kˣ) : k) • v}).toAddSubmonoid :=
      AddSubmonoid.closure_le.2 Submodule.subset_span
    exact hle h
  · refine Submodule.span_induction (fun x hx => AddSubmonoid.subset_closure hx) (zero_mem _)
      (fun x y _ _ hx hy => add_mem hx hy) (fun c x _ hx => ?_) h
    refine AddSubmonoid.closure_induction (fun y hy => AddSubmonoid.subset_closure ?_) ?_
      (fun y z _ _ hy hz => ?_) hx
    · obtain ⟨n, hn⟩ := hy
      exact ⟨n, fun i => by rw [map_smul, hn i, smul_comm]⟩
    · rw [smul_zero]
      exact zero_mem _
    · rw [smul_add]
      exact add_mem hy hz

/-- A representation on `k ^ ι` in which every `K_i` is diagonal with entries integral powers of
`q_i` is of type I. -/
theorem typeIRep_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : UqAt A d q →ₐ[k] Module.End k (ι → k)) (w : ι → I → ℤ)
    (h : ∀ (i : I) (v : ι → k) (j : ι),
      ρ (UqAt.gen A d q (.K i)) v j = (((q ^ d i) ^ w j i : kˣ) : k) * v j) :
    TypeIRep A d q ρ := by
  rw [typeIRep_iff_span, Submodule.eq_top_iff']
  intro v
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨w j, fun i => ?_⟩
  funext l
  rw [h, Pi.smul_apply, smul_eq_mul]
  by_cases hl : l = j
  · rw [hl]
  · rw [Pi.single_eq_of_ne hl, mul_zero, mul_zero]

/-- Example: the two-dimensional representation `V_1` of `U_q(sl₂)` is of type I; its weights
are `1` and `-1`. -/
theorem typeIRep_standardRep (q : kˣ) : TypeIRep _ 1 q (Uqsl2.standardRep q) := by
  refine typeIRep_of_diagonal _ 1 q _ (fun j _ => if j = 0 then 1 else -1) fun i v j => ?_
  have hK : Uqsl2.standardRep q (UqAt.gen _ 1 q (.K i)) v =
      (Uqsl2.standardMatrix q (.K i)).mulVec v := by
    simp [Uqsl2.standardRep, UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  rw [hK]
  fin_cases j <;> simp [Uqsl2.standardMatrix, Matrix.mulVec, dotProduct]

/-- Example: the representation `V_n` of `U_q(sl₂)` of dimension `n + 1`, with basis
`v_0, …, v_n`, `K v_j = q ^ (n - 2 j) v_j`, is of type I, for every `n`. -/
theorem typeIRep_simple (q : kˣ) (n : ℕ) :
    TypeIRep _ 1 q ((UqSl2.simpleRep q n).comp (UqSl2.ofUqsl2 q)) := by
  refine typeIRep_of_diagonal _ 1 q _ (fun j _ => (n : ℤ) - 2 * (j : ℕ)) fun i v j => ?_
  have hK : ((UqSl2.simpleRep q n).comp (UqSl2.ofUqsl2 q)) (UqAt.gen _ 1 q (.K i)) =
      UqSl2.Simple.opK q n := by
    rw [AlgHom.comp_apply]
    change UqSl2.simpleRep q n (UqSl2.ofUqsl2 q (UqSl2.LibraryPresentation.lgen q (.K i))) = _
    rw [UqSl2.ofUqsl2_lgen, UqSl2.simpleRep_gen]
    rfl
  rw [hK, UqSl2.Simple.opK_apply, UqSl2.Simple.wt]
  simp

/-- `V_n` has dimension `n + 1`. -/
theorem finrank_simple (n : ℕ) : Module.finrank k (UqSl2.Simple k n) = n + 1 := by
  simp

/-- `v_0` is a highest weight vector of `V_n` of weight `n`: `K v_0 = q ^ n v_0` and
`E v_0 = 0`. -/
theorem simple_highest (q : kˣ) (n : ℕ) :
    ((UqSl2.simpleRep q n).comp (UqSl2.ofUqsl2 q)) (UqAt.gen _ 1 q (.K ()))
        (Pi.single 0 1) = ((q ^ n : kˣ) : k) • (Pi.single 0 1 : UqSl2.Simple k n) ∧
      ((UqSl2.simpleRep q n).comp (UqSl2.ofUqsl2 q)) (UqAt.gen _ 1 q (.E ()))
        (Pi.single 0 1) = 0 := by
  have hgen : ∀ g, ((UqSl2.simpleRep q n).comp (UqSl2.ofUqsl2 q)) (UqAt.gen _ 1 q g) =
      UqSl2.Simple.gen q n (UqSl2.LibraryPresentation.ofGen g) := fun g => by
    rw [AlgHom.comp_apply]
    change UqSl2.simpleRep q n (UqSl2.ofUqsl2 q (UqSl2.LibraryPresentation.lgen q g)) = _
    rw [UqSl2.ofUqsl2_lgen, UqSl2.simpleRep_gen]
  constructor
  · rw [hgen]
    funext j
    change UqSl2.Simple.opK q n _ j = _
    rw [UqSl2.Simple.opK_apply, UqSl2.Simple.wt, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = 0
    · subst hj
      simp
    · rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]
  · rw [hgen]
    funext j
    change UqSl2.Simple.opE q n _ j = _
    rw [UqSl2.Simple.opE_apply, UqSl2.Simple.up]
    split_ifs with hj
    · have hne : (⟨(j : ℕ) + 1, hj⟩ : Fin (n + 1)) ≠ 0 := fun h =>
        Nat.succ_ne_zero _ (congrArg Fin.val h)
      rw [Pi.single_eq_of_ne hne, mul_zero]
      rfl
    · rw [mul_zero]
      rfl

/-- For `q` not a root of unity, the weight spaces at distinct integral weights are
independent. -/
theorem iSupIndep_weightSpace (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (hd : ∀ i, 0 < d i)
    (ρ : UqAt A d q →ₐ[k] Module.End k V) :
    iSupIndep fun n : I → ℤ => ⨅ i, Module.End.eigenspace (ρ (UqAt.gen A d q (.K i)))
      (((q ^ d i) ^ n i : kˣ) : k) := by
  have hcomm : ∀ i j, Commute (ρ (UqAt.gen A d q (.K i))) (ρ (UqAt.gen A d q (.K j))) := by
    intro i j
    have h : UqAt.gen A d q (.K i) * UqAt.gen A d q (.K j) =
        UqAt.gen A d q (.K j) * UqAt.gen A d q (.K i) := by
      simpa only [UqAt.gen, map_mul] using
        RingQuot.mkAlgHom_rel k (UqAt.Rel.K_K (A := A) (d := d) (q := q) i j)
    change _ * _ = _ * _
    rw [← map_mul, h, map_mul]
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun i => ρ (UqAt.gen A d q (.K i)))
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
  have hinj : Function.Injective fun (n : I → ℤ) (i : I) => (((q ^ d i) ^ n i : kˣ) : k) := by
    intro n n' h
    funext i
    by_contra hne
    refine zpow_ne_one q hq (hd i) (sub_ne_zero.2 hne) ?_
    rw [zpow_sub, mul_inv_eq_one]
    exact Units.ext (congrFun h i)
  exact (hind.comp hinj).mono fun n => iInf_mono fun i =>
    Module.End.eigenspace_le_maxGenEigenspace

/-- The source's wording: for `q` not a root of unity, a representation is of type I exactly
when its space is the direct sum of its weight spaces at the integral weights. -/
theorem typeIRep_iff_isInternal [DecidableEq (I → ℤ)] (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (hd : ∀ i, 0 < d i) (ρ : UqAt A d q →ₐ[k] Module.End k V) :
    TypeIRep A d q ρ ↔ DirectSum.IsInternal fun n : I → ℤ =>
      ⨅ i, Module.End.eigenspace (ρ (UqAt.gen A d q (.K i))) (((q ^ d i) ^ n i : kˣ) : k) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, typeIRep_iff_span,
    Submodule.iSup_eq_span]
  have hset : {v : V | ∃ n : I → ℤ, ∀ i,
      ρ (UqAt.gen A d q (.K i)) v = (((q ^ d i) ^ n i : kˣ) : k) • v} =
      ⋃ n : I → ℤ, ((⨅ i, Module.End.eigenspace (ρ (UqAt.gen A d q (.K i)))
        (((q ^ d i) ^ n i : kˣ) : k) : Submodule k V) : Set V) := by
    ext v
    simp
  rw [hset]
  exact ⟨fun h => ⟨iSupIndep_weightSpace A d q hq hd ρ, h⟩, fun h => h.2⟩

end Representations

section Modules

variable {k : Type u} [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ)
  {M N : Type*} [AddCommGroup M] [Module (UqAt A d q) M] [AddCommGroup N]
  [Module (UqAt A d q) N]

/-- A module on which every `K_i` acts as the identity is of type I: all its vectors have
weight `0`. -/
theorem isTypeI_of_K_smul_eq (h : ∀ (i : I) (x : M), UqAt.gen A d q (.K i) • x = x) :
    IsTypeI A d q M := fun m =>
  AddSubmonoid.subset_closure ⟨0, fun i => by simp [h]⟩

/-- The image of a module of type I under a surjective module map is of type I: quotients of
modules of type I are of type I. -/
theorem isTypeI_of_surjective (f : M →ₗ[UqAt A d q] N) (hf : Function.Surjective f)
    (hM : IsTypeI A d q M) : IsTypeI A d q N := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  refine AddSubmonoid.closure_induction (fun z hz => AddSubmonoid.subset_closure ?_) ?_
    (fun a b _ _ ha hb => ?_) (hM x)
  · obtain ⟨n, hn⟩ := hz
    exact ⟨n, fun i => by rw [← map_smul, hn i, map_smul]⟩
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem ha hb

/-- The direct sum of two modules of type I is of type I. -/
theorem isTypeI_prod (hM : IsTypeI A d q M) (hN : IsTypeI A d q N) :
    IsTypeI A d q (M × N) := by
  rintro ⟨x, y⟩
  have hx : (x, (0 : N)) ∈ AddSubmonoid.closure {z : M × N | ∃ n : I → ℤ, ∀ i,
      UqAt.gen A d q (.K i) • z =
        algebraMap k (UqAt A d q) (((q ^ d i) ^ n i : kˣ) : k) • z} := by
    refine AddSubmonoid.closure_induction (fun z hz => AddSubmonoid.subset_closure ?_)
      (zero_mem _) (fun a b _ _ ha hb => ?_) (hM x)
    · obtain ⟨n, hn⟩ := hz
      exact ⟨n, fun i => by rw [Prod.smul_mk, Prod.smul_mk, hn i, smul_zero, smul_zero]⟩
    · have : ((a + b, (0 : N)) : M × N) = (a, 0) + (b, 0) := by simp
      rw [this]
      exact add_mem ha hb
  have hy : ((0 : M), y) ∈ AddSubmonoid.closure {z : M × N | ∃ n : I → ℤ, ∀ i,
      UqAt.gen A d q (.K i) • z =
        algebraMap k (UqAt A d q) (((q ^ d i) ^ n i : kˣ) : k) • z} := by
    refine AddSubmonoid.closure_induction (fun z hz => AddSubmonoid.subset_closure ?_)
      (zero_mem _) (fun a b _ _ ha hb => ?_) (hN y)
    · obtain ⟨n, hn⟩ := hz
      exact ⟨n, fun i => by rw [Prod.smul_mk, Prod.smul_mk, hn i, smul_zero, smul_zero]⟩
    · have : (((0 : M), a + b) : M × N) = (0, a) + (0, b) := by simp
      rw [this]
      exact add_mem ha hb
  have hxy : ((x, y) : M × N) = (x, 0) + (0, y) := by simp
  rw [hxy]
  exact add_mem hx hy

/-- For `q` not a root of unity, a non-zero vector has at most one integral weight. -/
theorem weight_unique (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (hd : ∀ i, 0 < d i) {x : M}
    (hx : x ≠ 0) {n n' : I → ℤ}
    (h : ∀ i, UqAt.gen A d q (.K i) • x =
      algebraMap k (UqAt A d q) (((q ^ d i) ^ n i : kˣ) : k) • x)
    (h' : ∀ i, UqAt.gen A d q (.K i) • x =
      algebraMap k (UqAt A d q) (((q ^ d i) ^ n' i : kˣ) : k) • x) : n = n' := by
  funext i
  by_contra hne
  have hc : (((q ^ d i) ^ n i : kˣ) : k) - (((q ^ d i) ^ n' i : kˣ) : k) ≠ 0 := by
    intro h0
    refine zpow_ne_one q hq (hd i) (sub_ne_zero.2 hne) ?_
    rw [zpow_sub, mul_inv_eq_one]
    exact Units.ext (sub_eq_zero.1 h0)
  have e : algebraMap k (UqAt A d q)
      ((((q ^ d i) ^ n i : kˣ) : k) - (((q ^ d i) ^ n' i : kˣ) : k)) • x = 0 := by
    rw [map_sub, sub_smul, ← h i, ← h' i, sub_self]
  apply hx
  have := congrArg (fun z => algebraMap k (UqAt A d q)
    ((((q ^ d i) ^ n i : kˣ) : k) - (((q ^ d i) ^ n' i : kˣ) : k))⁻¹ • z) e
  simpa only [← mul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul, smul_zero] using this

end Modules

end QuantumGroup.TypeISanity

namespace QuantumGroup.RatParamSanity

open QuantumGroup

universe u

section Variable

variable (k : Type u) [Field k]

/-- The parameter is the variable `v` of the field `k(v)` of rational functions. -/
theorem coe_ratParam : ((ratParam k : (RatFunc k)ˣ) : RatFunc k) = RatFunc.X := rfl

/-- The parameter is an indeterminate over `k`: no nonzero polynomial with coefficients in `k`
vanishes at it. -/
theorem transcendental_ratParam :
    Transcendental k ((ratParam k : (RatFunc k)ˣ) : RatFunc k) :=
  RatFunc.transcendental_X

/-- The parameter generates the field `k(v)` over `k`. -/
theorem adjoin_ratParam :
    IntermediateField.adjoin k {((ratParam k : (RatFunc k)ˣ) : RatFunc k)} = ⊤ :=
  RatFunc.adjoin_X

/-- Putting a number `q` of `k` for the variable in the parameter gives `q`: the parameter is
the variable for which the numbers `q` are put. -/
theorem eval_ratParam (q : k) :
    RatFunc.eval (RingHom.id k) q ((ratParam k : (RatFunc k)ˣ) : RatFunc k) = q :=
  RatFunc.eval_X _ _

/-- The parameter has degree one as a rational function. -/
theorem intDegree_ratParam :
    RatFunc.intDegree ((ratParam k : (RatFunc k)ˣ) : RatFunc k) = 1 :=
  RatFunc.intDegree_X

/-- The integral power `v ^ n` of the parameter has degree `n`. -/
theorem intDegree_ratParam_zpow (n : ℤ) :
    RatFunc.intDegree ((ratParam k ^ n : (RatFunc k)ˣ) : RatFunc k) = n := by
  have key : ∀ m : ℕ, RatFunc.intDegree ((ratParam k ^ m : (RatFunc k)ˣ) : RatFunc k) = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Units.val_mul, RatFunc.intDegree_mul (Units.ne_zero _) (Units.ne_zero _), ih,
        intDegree_ratParam]
      push_cast; ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact key m
  · rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, RatFunc.intDegree_inv, key m]

/-- The integral powers of the parameter are pairwise distinct. -/
theorem ratParam_zpow_injective : Function.Injective fun n : ℤ => ratParam k ^ n := by
  intro m n h
  have h' := congrArg (fun x : (RatFunc k)ˣ => RatFunc.intDegree (x : RatFunc k)) h
  simpa only [intDegree_ratParam_zpow] using h'

/-- The parameter is not a root of unity. -/
theorem ratParam_pow_ne_one {n : ℕ} (hn : n ≠ 0) : ratParam k ^ n ≠ 1 := by
  intro h
  have h' : ratParam k ^ (n : ℤ) = ratParam k ^ (0 : ℤ) := by rw [zpow_natCast, h, zpow_zero]
  exact hn (by exact_mod_cast ratParam_zpow_injective k h')

/-- The parameter has infinite order in the group of units of `k(v)`. -/
theorem orderOf_ratParam : orderOf (ratParam k) = 0 :=
  orderOf_eq_zero_iff'.2 fun _ hn => ratParam_pow_ne_one k hn.ne'

/-- The parameter is not `1`: the generic quantum group is not the classical limit. -/
theorem ratParam_ne_one : ratParam k ≠ 1 := by
  simpa using ratParam_pow_ne_one k one_ne_zero

/-- The square of the parameter is not `1`, so the parameter is neither `1` nor `-1`, the
values at which the relation between `E` and `F` has no meaning. -/
theorem ratParam_sq_ne_one : ratParam k ^ 2 ≠ 1 :=
  ratParam_pow_ne_one k two_ne_zero

/-- The denominator `v - v⁻¹` of the relation between `E` and `F` is not zero. -/
theorem ratParam_sub_inv_ne_zero :
    ((ratParam k : (RatFunc k)ˣ) : RatFunc k) - ((ratParam k)⁻¹ : (RatFunc k)ˣ) ≠ 0 := by
  intro h
  have h1 : ratParam k ^ (1 : ℤ) = ratParam k ^ (-1 : ℤ) := by
    rw [zpow_one, zpow_neg_one]
    exact Units.ext (sub_eq_zero.1 h)
  have := ratParam_zpow_injective k h1
  omega

/-- The quantum integer `[n]_v = (v ^ n - v ^ (-n)) / (v - v⁻¹)` at the parameter is not zero for
`n ≠ 0`: the balanced numbers `v ^ n - v ^ (-n)` do not vanish. -/
theorem balancedNum_ratParam_ne_zero {n : ℤ} (hn : n ≠ 0) : balancedNum (ratParam k) n ≠ 0 := by
  intro h
  have := ratParam_zpow_injective k (Units.ext (sub_eq_zero.1 h))
  omega

/-- The parameter of the generic quantum groups of the library `Canon.QuantumGroup` is the same
unit of `k(v)`. -/
theorem genericParameter_eq_ratParam : genericParameter k = ratParam k := rfl

end Variable

section GenericSlTwo

variable (k : Type u) [Field k]

/-- In the generic quantum group `U_v^rat(sl₂)`, the algebra `Uvratsl2 k` over `k(v)`, the
relation `K E = v² E K` holds, that is `K E K⁻¹ = v² E`. -/
theorem K_mul_E :
    (UqAt.gen _ 1 (ratParam k) (.K ()) : Uvratsl2 k) * UqAt.gen _ 1 (ratParam k) (.E ()) =
      ((ratParam k : (RatFunc k)ˣ) : RatFunc k) ^ 2 •
        (UqAt.gen _ 1 (ratParam k) (.E ()) * UqAt.gen _ 1 (ratParam k) (.K ())) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (UqAt.Rel.K_E (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := ratParam k) () ())
  simpa [UqAt.gen, map_mul, map_smul, zpow_ofNat] using h

/-- In `U_v^rat(sl₂)` the relation `K F = v⁻² F K` holds, that is `K F K⁻¹ = v⁻² F`. -/
theorem K_mul_F :
    (UqAt.gen _ 1 (ratParam k) (.K ()) : Uvratsl2 k) * UqAt.gen _ 1 (ratParam k) (.F ()) =
      (((ratParam k : (RatFunc k)ˣ) : RatFunc k) ^ 2)⁻¹ •
        (UqAt.gen _ 1 (ratParam k) (.F ()) * UqAt.gen _ 1 (ratParam k) (.K ())) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (UqAt.Rel.K_F (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := ratParam k) () ())
  simpa [UqAt.gen, map_mul, map_smul, zpow_ofNat] using h

/-- In `U_v^rat(sl₂)` the relation `E F - F E = (K - K⁻¹) / (v - v⁻¹)` holds. -/
theorem E_mul_F_sub :
    (UqAt.gen _ 1 (ratParam k) (.E ()) : Uvratsl2 k) * UqAt.gen _ 1 (ratParam k) (.F ()) -
        UqAt.gen _ 1 (ratParam k) (.F ()) * UqAt.gen _ 1 (ratParam k) (.E ()) =
      (((ratParam k : (RatFunc k)ˣ) : RatFunc k) - ((ratParam k)⁻¹ : (RatFunc k)ˣ))⁻¹ •
        (UqAt.gen _ 1 (ratParam k) (.K ()) - UqAt.gen _ 1 (ratParam k) (.Kinv ())) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (UqAt.Rel.E_F (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := ratParam k) ())
  have h' : (((ratParam k : (RatFunc k)ˣ) : RatFunc k) - ((ratParam k)⁻¹ : (RatFunc k)ˣ)) •
      ((UqAt.gen _ 1 (ratParam k) (.E ()) : Uvratsl2 k) * UqAt.gen _ 1 (ratParam k) (.F ()) -
        UqAt.gen _ 1 (ratParam k) (.F ()) * UqAt.gen _ 1 (ratParam k) (.E ())) =
      UqAt.gen _ 1 (ratParam k) (.K ()) - UqAt.gen _ 1 (ratParam k) (.Kinv ()) := by
    simpa [UqAt.gen, map_mul, map_smul, map_sub] using h
  rw [← h', smul_smul, inv_mul_cancel₀ (ratParam_sub_inv_ne_zero k), one_smul]

/-- On the standard representation of `U_v^rat(sl₂)` on `k(v)²` the element `K` is diagonal
with the entries `v` and `v⁻¹`. -/
theorem standardRep_K (x : Fin 2 → RatFunc k) :
    Uqsl2.standardRep (ratParam k) (UqAt.gen _ 1 (ratParam k) (.K ())) x =
      ![((ratParam k : (RatFunc k)ˣ) : RatFunc k) * x 0,
        (((ratParam k)⁻¹ : (RatFunc k)ˣ) : RatFunc k) * x 1] := by
  have hK : Uqsl2.standardRep (ratParam k) (UqAt.gen _ 1 (ratParam k) (.K ())) x =
      (Uqsl2.standardMatrix (ratParam k) (.K ())).mulVec x := by
    simp [Uqsl2.standardRep, UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  rw [hK]
  funext j
  fin_cases j <;> simp [Uqsl2.standardMatrix, Matrix.mulVec, dotProduct]

/-- On the standard representation the element `K⁻¹` is diagonal with the entries `v⁻¹`, `v`. -/
theorem standardRep_Kinv (x : Fin 2 → RatFunc k) :
    Uqsl2.standardRep (ratParam k) (UqAt.gen _ 1 (ratParam k) (.Kinv ())) x =
      ![(((ratParam k)⁻¹ : (RatFunc k)ˣ) : RatFunc k) * x 0,
        ((ratParam k : (RatFunc k)ˣ) : RatFunc k) * x 1] := by
  have hK : Uqsl2.standardRep (ratParam k) (UqAt.gen _ 1 (ratParam k) (.Kinv ())) x =
      (Uqsl2.standardMatrix (ratParam k) (.Kinv ())).mulVec x := by
    simp [Uqsl2.standardRep, UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  rw [hK]
  funext j
  fin_cases j <;> simp [Uqsl2.standardMatrix, Matrix.mulVec, dotProduct]

/-- In `U_v^rat(sl₂)` the element `K` is not its own inverse, as it would be for the parameters
`1` and `-1`. -/
theorem K_ne_Kinv :
    (UqAt.gen _ 1 (ratParam k) (.K ()) : Uvratsl2 k) ≠ UqAt.gen _ 1 (ratParam k) (.Kinv ()) := by
  intro h
  have h1 := congrFun (congrArg (fun u => Uqsl2.standardRep (ratParam k) u ![1, 0]) h) 0
  simp only [standardRep_K, standardRep_Kinv] at h1
  simp only [Matrix.cons_val_zero, mul_one] at h1
  exact ratParam_sub_inv_ne_zero k (sub_eq_zero.2 h1)

/-- The generic quantum group `U_v^rat(sl₂)` is not commutative: `E F ≠ F E`. -/
theorem E_mul_F_ne :
    (UqAt.gen _ 1 (ratParam k) (.E ()) : Uvratsl2 k) * UqAt.gen _ 1 (ratParam k) (.F ()) ≠
      UqAt.gen _ 1 (ratParam k) (.F ()) * UqAt.gen _ 1 (ratParam k) (.E ()) := by
  intro h
  have h' := E_mul_F_sub k
  rw [h, sub_self] at h'
  have h2 := (smul_eq_zero.1 h'.symm).resolve_left (inv_ne_zero (ratParam_sub_inv_ne_zero k))
  exact K_ne_Kinv k (sub_eq_zero.1 h2)

/-- On the standard representation the element `E` sends `(x₀, x₁)` to `(x₁, 0)`. -/
theorem standardRep_E (x : Fin 2 → RatFunc k) :
    Uqsl2.standardRep (ratParam k) (UqAt.gen _ 1 (ratParam k) (.E ())) x = ![x 1, 0] := by
  have hE : Uqsl2.standardRep (ratParam k) (UqAt.gen _ 1 (ratParam k) (.E ())) x =
      (Uqsl2.standardMatrix (ratParam k) (.E ())).mulVec x := by
    simp [Uqsl2.standardRep, UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  rw [hE]
  funext j
  fin_cases j <;> simp [Uqsl2.standardMatrix, Matrix.mulVec, dotProduct]

/-- The relations of `U_v^rat(sl₂)` determine the parameter, the variable `v = RatFunc.X` of
`k(v)`: a scalar `c` of `k(v)` with `K E = c E K` is `v²`, and a scalar `c` with
`c (E F - F E) = K - K⁻¹` is `v - v⁻¹`.  So the algebras at `v²`, at `v⁻¹` and at `-v` in the
place of `v` do not have the relations of the source. -/
theorem scalar_eq_of_relations (c : RatFunc k) :
    ((UqAt.gen _ 1 (ratParam k) (.K ()) : Uvratsl2 k) * UqAt.gen _ 1 (ratParam k) (.E ()) =
        c • (UqAt.gen _ 1 (ratParam k) (.E ()) * UqAt.gen _ 1 (ratParam k) (.K ())) →
      c = RatFunc.X ^ 2) ∧
    (c • ((UqAt.gen _ 1 (ratParam k) (.E ()) : Uvratsl2 k) * UqAt.gen _ 1 (ratParam k) (.F ()) -
          UqAt.gen _ 1 (ratParam k) (.F ()) * UqAt.gen _ 1 (ratParam k) (.E ())) =
        UqAt.gen _ 1 (ratParam k) (.K ()) - UqAt.gen _ 1 (ratParam k) (.Kinv ()) →
      c = RatFunc.X - (RatFunc.X)⁻¹) := by
  have hinv : (((ratParam k)⁻¹ : (RatFunc k)ˣ) : RatFunc k) = (RatFunc.X)⁻¹ :=
    Units.val_inv_eq_inv_val _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- `E K` is not zero: on the standard representation it sends `(0, 1)` to `(v⁻¹, 0)`
    have hEK : (UqAt.gen _ 1 (ratParam k) (.E ()) : Uvratsl2 k) *
        UqAt.gen _ 1 (ratParam k) (.K ()) ≠ 0 := by
      intro h0
      have h1 := congrFun (congrArg (fun u => Uqsl2.standardRep (ratParam k) u ![0, 1]) h0) 0
      simp only [map_mul, Module.End.mul_apply, standardRep_K, standardRep_E, map_zero,
        LinearMap.zero_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one] at h1
      exact (ratParam k)⁻¹.ne_zero h1
    exact smul_left_injective (RatFunc k) hEK (h.symm.trans (K_mul_E k))
  · have h2 : (c * (((ratParam k : (RatFunc k)ˣ) : RatFunc k) -
        ((ratParam k)⁻¹ : (RatFunc k)ˣ))⁻¹) •
        ((UqAt.gen _ 1 (ratParam k) (.K ()) : Uvratsl2 k) -
          UqAt.gen _ 1 (ratParam k) (.Kinv ())) =
        (1 : RatFunc k) • ((UqAt.gen _ 1 (ratParam k) (.K ()) : Uvratsl2 k) -
          UqAt.gen _ 1 (ratParam k) (.Kinv ())) := by
      rw [mul_smul, ← E_mul_F_sub k, h, one_smul]
    have h3 := smul_left_injective (RatFunc k) (sub_ne_zero.2 (K_ne_Kinv k)) h2
    rw [mul_inv_eq_one₀ (ratParam_sub_inv_ne_zero k), hinv] at h3
    exact h3

end GenericSlTwo

section GenericHopf

open scoped TensorProduct

open UqSl2

variable (k : Type u) [Field k]

/-- The coproduct of the Hopf algebra `U_v^rat(sl₂)` over `k(v)`, the algebra `Uvratsl2 k` at
the parameter `v` with the Hopf algebra structure `UqSl2.hopfAlgebraUqsl2`, on `K` and `E`:
`Δ K = K ⊗ K` and `Δ E = E ⊗ K + 1 ⊗ E`. -/
theorem comul_values :
    Coalgebra.comul (R := RatFunc k) (UqAt.gen _ 1 (ratParam k) (.K ()) : Uvratsl2 k) =
        (UqAt.gen _ 1 (ratParam k) (.K ()) : Uvratsl2 k) ⊗ₜ[RatFunc k]
          (UqAt.gen _ 1 (ratParam k) (.K ()) : Uvratsl2 k) ∧
      Coalgebra.comul (R := RatFunc k) (UqAt.gen _ 1 (ratParam k) (.E ()) : Uvratsl2 k) =
        (UqAt.gen _ 1 (ratParam k) (.E ()) : Uvratsl2 k) ⊗ₜ[RatFunc k]
            (UqAt.gen _ 1 (ratParam k) (.K ()) : Uvratsl2 k) +
          (1 : Uvratsl2 k) ⊗ₜ[RatFunc k] (UqAt.gen _ 1 (ratParam k) (.E ()) : Uvratsl2 k) :=
  ⟨comul_lgen_K, comul_lgen_E⟩

/-- The coproduct of the Hopf algebra `U_v^rat(sl₂)` on `F`: `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`. -/
theorem comul_value_F :
    Coalgebra.comul (R := RatFunc k) (UqAt.gen _ 1 (ratParam k) (.F ()) : Uvratsl2 k) =
      (UqAt.gen _ 1 (ratParam k) (.F ()) : Uvratsl2 k) ⊗ₜ[RatFunc k] (1 : Uvratsl2 k) +
        (UqAt.gen _ 1 (ratParam k) (.Kinv ()) : Uvratsl2 k) ⊗ₜ[RatFunc k]
          (UqAt.gen _ 1 (ratParam k) (.F ()) : Uvratsl2 k) :=
  comul_lgen_F

/-- The counit of the Hopf algebra `U_v^rat(sl₂)`: `ε K = 1` and `ε E = ε F = 0`. -/
theorem counit_values :
    Coalgebra.counit (R := RatFunc k) (UqAt.gen _ 1 (ratParam k) (.K ()) : Uvratsl2 k) = 1 ∧
      Coalgebra.counit (R := RatFunc k) (UqAt.gen _ 1 (ratParam k) (.E ()) : Uvratsl2 k) = 0 ∧
      Coalgebra.counit (R := RatFunc k) (UqAt.gen _ 1 (ratParam k) (.F ()) : Uvratsl2 k) = 0 :=
  ⟨counit_lgen (.K ()), counit_lgen (.E ()), counit_lgen (.F ())⟩

/-- The antipode of the Hopf algebra `U_v^rat(sl₂)`: `S K = K⁻¹`, `S E = -E K⁻¹` and
`S F = -K F`. -/
theorem antipode_values :
    HopfAlgebra.antipode (RatFunc k) (UqAt.gen _ 1 (ratParam k) (.K ()) : Uvratsl2 k) =
        UqAt.gen _ 1 (ratParam k) (.Kinv ()) ∧
      HopfAlgebra.antipode (RatFunc k) (UqAt.gen _ 1 (ratParam k) (.E ()) : Uvratsl2 k) =
        -(UqAt.gen _ 1 (ratParam k) (.E ()) * UqAt.gen _ 1 (ratParam k) (.Kinv ())) ∧
      HopfAlgebra.antipode (RatFunc k) (UqAt.gen _ 1 (ratParam k) (.F ()) : Uvratsl2 k) =
        -(UqAt.gen _ 1 (ratParam k) (.K ()) * UqAt.gen _ 1 (ratParam k) (.F ())) :=
  ⟨antipode_lgen_K, antipode_lgen_E, antipode_lgen_F⟩

end GenericHopf

section Rational

/-- Over `ℚ`, putting `2` for the variable in the parameter gives `2`. -/
theorem eval_two_ratParam_rat :
    RatFunc.eval (RingHom.id ℚ) 2 ((ratParam ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = 2 :=
  eval_ratParam ℚ 2

/-- Over `ℚ` the parameter has degree one. -/
theorem intDegree_ratParam_rat :
    RatFunc.intDegree ((ratParam ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = 1 :=
  intDegree_ratParam ℚ

/-- Over `ℚ` the parameter is not `1`. -/
theorem ratParam_rat_ne_one : ratParam ℚ ≠ 1 :=
  ratParam_ne_one ℚ

end Rational

end QuantumGroup.RatParamSanity

namespace QuantumGroup.TypeISanity

open QuantumGroup

universe w

section IntegralForms

/-- The rational functions whose reduced denominator does not vanish at `a`. -/
def regularAtPoint {k : Type w} [Field k] (a : k) : Subalgebra k (RatFunc k) where
  carrier := {f | (RatFunc.denom f).eval a ≠ 0}
  mul_mem' {x y} hx hy h :=
    mul_ne_zero hx hy (Polynomial.eval_mul.symm.trans
      (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd x y) h))
  add_mem' {x y} hx hy h :=
    mul_ne_zero hx hy (Polynomial.eval_mul.symm.trans
      (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd x y) h))
  algebraMap_mem' c := by simp [RatFunc.algebraMap_eq_C]

/-- `v` is regular at every point and `v⁻¹` at every point other than `0`. -/
theorem X_mem_regularAtPoint {k : Type w} [Field k] {a : k} (ha : a ≠ 0) :
    RatFunc.X ∈ regularAtPoint a ∧ (RatFunc.X : RatFunc k)⁻¹ ∈ regularAtPoint a := by
  refine ⟨show (RatFunc.denom RatFunc.X).eval a ≠ 0 by simp, fun h => ?_⟩
  have := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_inv_dvd RatFunc.X_ne_zero) h
  simp [ha] at this

variable (k : Type w) [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)

/-- The De Concini–Kac form contains every generator `E_i`, `F_i`, `K_i`, `K_i⁻¹`. -/
theorem gen_mem_deConciniKacForm (g : Gen I) :
    UqAt.gen A d (ratParam k) g ∈ deConciniKacForm k A d :=
  Algebra.subset_adjoin (Or.inr ⟨g, rfl⟩)

/-- The De Concini–Kac form contains `v` and `v⁻¹`: it is an algebra over `k[v, v⁻¹]`. -/
theorem param_mem_deConciniKacForm :
    algebraMap (RatFunc k) (Uvrat k A d) RatFunc.X ∈ deConciniKacForm k A d ∧
      algebraMap (RatFunc k) (Uvrat k A d) RatFunc.X⁻¹ ∈ deConciniKacForm k A d :=
  ⟨Algebra.subset_adjoin (Or.inl (Or.inl rfl)), Algebra.subset_adjoin (Or.inl (Or.inr rfl))⟩

/-- The Lusztig form contains every divided power. -/
theorem dividedPower_mem_lusztigForm (g : Gen I) (n : ℕ) :
    Uvrat.dividedPower k A d g n ∈ lusztigForm k A d :=
  Algebra.subset_adjoin (Or.inr ⟨(g, n), rfl⟩)

theorem balancedFactorial_one {R : Type*} [CommRing R] (v : Rˣ) : balancedFactorial v 1 = 1 := by
  simp [balancedFactorial, balancedInt]

theorem balancedFactorial_two {R : Type*} [CommRing R] (v : Rˣ) :
    balancedFactorial v 2 = (v : R) + (v⁻¹ : Rˣ) := by
  simp [balancedFactorial, balancedInt, Finset.sum_range_succ, Finset.prod_range_succ]

/-- The first divided power of a generator is the generator. -/
theorem dividedPower_one (g : Gen I) :
    Uvrat.dividedPower k A d g 1 = UqAt.gen A d (ratParam k) g := by
  cases g <;>
    simp [Uvrat.dividedPower, balancedFactorial_one]

/-- The De Concini–Kac form lies in the Lusztig form. -/
theorem deConciniKacForm_le_lusztigForm : deConciniKacForm k A d ≤ lusztigForm k A d := by
  refine Algebra.adjoin_le ?_
  rintro x (h | ⟨g, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl h)
  · exact dividedPower_one k A d g ▸ dividedPower_mem_lusztigForm k A d g 1

/-- Neither form contains the scalar `1 / (v - 1)`: they are forms over `k[v, v⁻¹]` and not
the whole algebra over `k(v)`. -/
theorem inv_sub_one_not_mem :
    algebraMap (RatFunc k) (Uvrat k A d) (RatFunc.X - 1)⁻¹ ∉ lusztigForm k A d ∧
      algebraMap (RatFunc k) (Uvrat k A d) (RatFunc.X - 1)⁻¹ ∉ deConciniKacForm k A d := by
  have h : algebraMap (RatFunc k) (Uvrat k A d) (RatFunc.X - 1)⁻¹ ∉ lusztigForm k A d := by
    intro hx
    have hle : lusztigForm k A d ≤ (regularAtPoint (1 : k)).comap
        ((signChar A d (ratParam k) 1).restrictScalars k) := by
      refine Algebra.adjoin_le ?_
      rintro y ((rfl | rfl) | ⟨⟨g, n⟩, rfl⟩)
      · change signChar A d (ratParam k) 1 (algebraMap (RatFunc k) _ RatFunc.X) ∈
          regularAtPoint (1 : k)
        rw [AlgHom.commutes]
        exact (X_mem_regularAtPoint one_ne_zero).1
      · change signChar A d (ratParam k) 1 (algebraMap (RatFunc k) _ RatFunc.X⁻¹) ∈
          regularAtPoint (1 : k)
        rw [AlgHom.commutes]
        exact (X_mem_regularAtPoint one_ne_zero).2
      · change signChar A d (ratParam k) 1 (Uvrat.dividedPower k A d g n) ∈ regularAtPoint (1 : k)
        rcases g with i | i | i | i <;> rcases n with _ | n <;>
          simp [Uvrat.dividedPower, balancedFactorial, map_smul, signChar_E, signChar_F,
            signChar_K, signChar_Kinv, zero_mem, one_mem]
    have h1 : signChar A d (ratParam k) 1 (algebraMap (RatFunc k) (Uvrat k A d)
        (RatFunc.X - 1)⁻¹) ∈ regularAtPoint (1 : k) := hle hx
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
    change Polynomial.eval 1 (RatFunc.denom _) ≠ 0 at h1
    have h2 : (RatFunc.X - 1 : RatFunc k)⁻¹ =
        algebraMap (Polynomial k) (RatFunc k) 1 /
          algebraMap (Polynomial k) (RatFunc k) (Polynomial.X - Polynomial.C 1) := by
      simp [RatFunc.algebraMap_X]
    rw [h2, RatFunc.denom_div _ (Polynomial.X_sub_C_ne_zero 1)] at h1
    simp at h1
  exact ⟨h, fun hx => h (deConciniKacForm_le_lusztigForm k A d hx)⟩

end IntegralForms

section SimpleThree

/-- A three-dimensional module of `U_v^rat(sl₂)` with `E` integral and `F` divisible by
`[2] = v + v⁻¹`. -/
noncomputable def threeMatrix : Gen Unit → Matrix (Fin 3) (Fin 3) (RatFunc ℂ)
  | .E _ => !![0, 1, 0; 0, 0, 1; 0, 0, 0]
  | .F _ => !![0, 0, 0; RatFunc.X + RatFunc.X⁻¹, 0, 0; 0, RatFunc.X + RatFunc.X⁻¹, 0]
  | .K _ => !![RatFunc.X ^ 2, 0, 0; 0, 1, 0; 0, 0, (RatFunc.X ^ 2)⁻¹]
  | .Kinv _ => !![(RatFunc.X ^ 2)⁻¹, 0, 0; 0, 1, 0; 0, 0, RatFunc.X ^ 2]

theorem exists_threeRep : ∃ f : Uvratsl2 ℂ →ₐ[RatFunc ℂ] Matrix (Fin 3) (Fin 3) (RatFunc ℂ),
    ∀ g, f (UqAt.gen _ _ _ g) = threeMatrix g := by
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨RingQuot.liftAlgHom (RatFunc ℂ) ⟨FreeAlgebra.lift (RatFunc ℂ) threeMatrix, ?_⟩,
    fun g => by rw [UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]⟩
  intro x y h
  cases h with
  | E_F_ne i j hne => exact absurd (Subsingleton.elim i j) hne
  | serre_E i j hne => exact absurd (Subsingleton.elim i j) hne
  | serre_F i j hne => exact absurd (Subsingleton.elim i j) hne
  | _ =>
    simp only [map_mul, map_one, map_sub, map_smul, FreeAlgebra.lift_ι_apply, threeMatrix]
    all_goals ext a b
    all_goals fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, ratParam, zpow_ofNat] <;> field_simp <;>
      try ring

/-- For `sl₂` over `ℂ` the divided square `E² / [2]` lies in the Lusztig form and not in the
De Concini–Kac form, so the two forms differ. -/
theorem dividedPower_two_mem_lusztigForm_not_mem_deConciniKacForm :
    Uvrat.dividedPower ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 (.E ()) 2 ∈
        lusztigForm ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 ∧
      Uvrat.dividedPower ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 (.E ()) 2 ∉
        deConciniKacForm ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 := by
  refine ⟨dividedPower_mem_lusztigForm _ _ _ _ _, fun hx => ?_⟩
  obtain ⟨f, hf⟩ := exists_threeRep
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hXinv : (RatFunc.X : RatFunc ℂ)⁻¹ ∈ regularAtPoint Complex.I := (X_mem_regularAtPoint hI).2
  have hX : (RatFunc.X : RatFunc ℂ) ∈ regularAtPoint Complex.I := (X_mem_regularAtPoint hI).1
  let S := (regularAtPoint Complex.I).val.mapMatrix (m := Fin 3) |>.range
  have hS : ∀ x ∈ deConciniKacForm ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1,
      f x ∈ S := by
    intro x hx
    suffices deConciniKacForm ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 ≤
        S.comap (f.restrictScalars ℂ) from this hx
    refine Algebra.adjoin_le ?_
    have mk : ∀ M : Matrix (Fin 3) (Fin 3) (RatFunc ℂ),
        (∀ a b, M a b ∈ regularAtPoint Complex.I) → M ∈ S := fun M h =>
      ⟨Matrix.of fun a b => ⟨M a b, h a b⟩, by ext; rfl⟩
    rintro y ((rfl | rfl) | ⟨g, rfl⟩)
    · change f (algebraMap (RatFunc ℂ) _ RatFunc.X) ∈ S
      rw [AlgHom.commutes]
      refine mk _ fun a b => ?_
      rw [Matrix.algebraMap_eq_diagonal]
      fin_cases a <;> fin_cases b <;> simp [hX, zero_mem]
    · change f (algebraMap (RatFunc ℂ) _ RatFunc.X⁻¹) ∈ S
      rw [AlgHom.commutes]
      refine mk _ fun a b => ?_
      rw [Matrix.algebraMap_eq_diagonal]
      fin_cases a <;> fin_cases b <;> simp [hXinv, zero_mem]
    · change f (UqAt.gen _ _ _ g) ∈ S
      rw [hf]
      refine mk _ fun a b => ?_
      cases g <;> fin_cases a <;> fin_cases b <;>
        simp [threeMatrix, ← inv_pow, hX, hXinv, zero_mem, one_mem, add_mem, pow_mem]
  obtain ⟨M, hM⟩ := hS _ hx
  have h1 := congrArg (fun N : Matrix (Fin 3) (Fin 3) (RatFunc ℂ) => N 0 2) hM
  have h2 : f (Uvrat.dividedPower ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 (.E ()) 2) 0 2 =
      (RatFunc.X + RatFunc.X⁻¹)⁻¹ := by
    simp only [Uvrat.dividedPower, balancedFactorial_two]
    erw [map_smul, map_pow, hf]
    simp [threeMatrix, ratParam, sq]
  have h3 : ((RatFunc.X : RatFunc ℂ) + RatFunc.X⁻¹)⁻¹ ∈ regularAtPoint Complex.I := by
    have h4 : ((M 0 2 : regularAtPoint Complex.I) : RatFunc ℂ) =
        f (Uvrat.dividedPower ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 (.E ()) 2) 0 2 := h1
    rw [← h2, ← h4]
    exact (M 0 2).2
  have hsum : (RatFunc.X : RatFunc ℂ) + RatFunc.X⁻¹ ∈ regularAtPoint Complex.I :=
    add_mem hX hXinv
  have hne : (RatFunc.X : RatFunc ℂ) + RatFunc.X⁻¹ ≠ 0 := by
    intro h
    have h4 : (RatFunc.X : RatFunc ℂ) ^ 2 + 1 = 0 := by
      have := congrArg (RatFunc.X * ·) h
      simpa [mul_add, sq, mul_inv_cancel₀ (RatFunc.X_ne_zero (K := ℂ))] using this
    have h5 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ 2 + 1) = 0 := by
      simpa [RatFunc.algebraMap_X] using h4
    rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)] at h5
    simpa using congrArg (Polynomial.eval 0) h5
  have hev : ∀ y : RatFunc ℂ, y ∈ regularAtPoint Complex.I →
      Polynomial.eval₂ (RingHom.id ℂ) Complex.I (RatFunc.denom y) ≠ 0 := fun y hy => by
    rw [Polynomial.eval₂_id]
    exact hy
  have h6 := RatFunc.eval_mul (RingHom.id ℂ) Complex.I (hev _ h3) (hev _ hsum)
  rw [inv_mul_cancel₀ hne, RatFunc.eval_one, RatFunc.eval_add (RingHom.id ℂ) Complex.I (hev _ hX) (hev _ hXinv),
    RatFunc.eval_X] at h6
  have h7 := RatFunc.eval_mul (RingHom.id ℂ) Complex.I (hev _ hX) (hev _ hXinv)
  rw [mul_inv_cancel₀ RatFunc.X_ne_zero, RatFunc.eval_one, RatFunc.eval_X] at h7
  have h8 := congrArg (-Complex.I * ·) h7
  simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, mul_one] at h8
  rw [← h8, add_neg_cancel, mul_zero] at h6
  exact one_ne_zero h6

end SimpleThree

section ScaledRankOne

/-- `1 / (v + v⁻¹)` has a pole at `i`. -/
theorem inv_X_add_inv_not_mem_regularAtPoint :
    ((RatFunc.X : RatFunc ℂ) + RatFunc.X⁻¹)⁻¹ ∉ regularAtPoint Complex.I := by
  intro h3
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hX : (RatFunc.X : RatFunc ℂ) ∈ regularAtPoint Complex.I := (X_mem_regularAtPoint hI).1
  have hXinv : (RatFunc.X : RatFunc ℂ)⁻¹ ∈ regularAtPoint Complex.I := (X_mem_regularAtPoint hI).2
  have hsum : (RatFunc.X : RatFunc ℂ) + RatFunc.X⁻¹ ∈ regularAtPoint Complex.I :=
    add_mem hX hXinv
  have hne : (RatFunc.X : RatFunc ℂ) + RatFunc.X⁻¹ ≠ 0 := by
    intro h
    have h4 : (RatFunc.X : RatFunc ℂ) ^ 2 + 1 = 0 := by
      have := congrArg (RatFunc.X * ·) h
      simpa [mul_add, sq, mul_inv_cancel₀ (RatFunc.X_ne_zero (K := ℂ))] using this
    have h5 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ 2 + 1) = 0 := by
      simpa [RatFunc.algebraMap_X] using h4
    rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)] at h5
    simpa using congrArg (Polynomial.eval 0) h5
  have hev : ∀ y : RatFunc ℂ, y ∈ regularAtPoint Complex.I →
      Polynomial.eval₂ (RingHom.id ℂ) Complex.I (RatFunc.denom y) ≠ 0 := fun y hy => by
    rw [Polynomial.eval₂_id]
    exact hy
  have h6 := RatFunc.eval_mul (RingHom.id ℂ) Complex.I (hev _ h3) (hev _ hsum)
  rw [inv_mul_cancel₀ hne, RatFunc.eval_one, RatFunc.eval_add (RingHom.id ℂ) Complex.I (hev _ hX) (hev _ hXinv),
    RatFunc.eval_X] at h6
  have h7 := RatFunc.eval_mul (RingHom.id ℂ) Complex.I (hev _ hX) (hev _ hXinv)
  rw [mul_inv_cancel₀ RatFunc.X_ne_zero, RatFunc.eval_one, RatFunc.eval_X] at h7
  have h8 := congrArg (-Complex.I * ·) h7
  simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, mul_one] at h8
  rw [← h8, add_neg_cancel, mul_zero] at h6
  exact one_ne_zero h6

/-- `1 / (v² + v⁻²)` is regular at `i`. -/
theorem inv_sq_add_inv_sq_mem_regularAtPoint :
    ((RatFunc.X : RatFunc ℂ) ^ 2 + (RatFunc.X ^ 2)⁻¹)⁻¹ ∈ regularAtPoint Complex.I := by
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have h : ((RatFunc.X : RatFunc ℂ) ^ 2 + (RatFunc.X ^ 2)⁻¹)⁻¹ =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ 2) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ 4 + 1) := by
    simp only [map_pow, map_add, map_one, RatFunc.algebraMap_X]
    field_simp
  change Polynomial.eval Complex.I (RatFunc.denom _) ≠ 0
  intro h0
  rw [h] at h0
  have := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd _ _) h0
  norm_num [Complex.I_pow_four] at this

/-- The three-dimensional module of `U_v^rat(sl₂)` with `d = 2`: `v²` takes the place of `v`. -/
noncomputable def threeScaledMatrix : Gen Unit → Matrix (Fin 3) (Fin 3) (RatFunc ℂ)
  | .E _ => !![0, 1, 0; 0, 0, 1; 0, 0, 0]
  | .F _ => !![0, 0, 0; RatFunc.X ^ 2 + (RatFunc.X ^ 2)⁻¹, 0, 0;
      0, RatFunc.X ^ 2 + (RatFunc.X ^ 2)⁻¹, 0]
  | .K _ => !![RatFunc.X ^ 4, 0, 0; 0, 1, 0; 0, 0, (RatFunc.X ^ 4)⁻¹]
  | .Kinv _ => !![(RatFunc.X ^ 4)⁻¹, 0, 0; 0, 1, 0; 0, 0, RatFunc.X ^ 4]

theorem exists_threeScaledRep :
    ∃ f : Uvrat ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 2 →ₐ[RatFunc ℂ]
        Matrix (Fin 3) (Fin 3) (RatFunc ℂ),
      ∀ g, f (UqAt.gen _ _ _ g) = threeScaledMatrix g := by
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨RingQuot.liftAlgHom (RatFunc ℂ) ⟨FreeAlgebra.lift (RatFunc ℂ) threeScaledMatrix, ?_⟩,
    fun g => by rw [UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]⟩
  intro x y h
  cases h with
  | E_F_ne i j hne => exact absurd (Subsingleton.elim i j) hne
  | serre_E i j hne => exact absurd (Subsingleton.elim i j) hne
  | serre_F i j hne => exact absurd (Subsingleton.elim i j) hne
  | _ =>
    simp only [map_mul, map_one, map_sub, map_smul, FreeAlgebra.lift_ι_apply, threeScaledMatrix]
    all_goals ext a b
    all_goals fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, ratParam, zpow_ofNat, ← pow_mul] <;>
      field_simp <;> ring

/-- In rank one with `d = 2` the divided square has `[2] = v² + v⁻²` in the denominator:
`E² / (v + v⁻¹)` is not in the Lusztig form. -/
theorem unscaled_square_not_mem_lusztigForm :
    (balancedFactorial (ratParam ℂ) 2)⁻¹ •
        UqAt.gen (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 2 (ratParam ℂ) (.E ()) ^ 2 ∉
      lusztigForm ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 2 := by
  intro hx
  obtain ⟨f, hf⟩ := exists_threeScaledRep
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hX : (RatFunc.X : RatFunc ℂ) ∈ regularAtPoint Complex.I := (X_mem_regularAtPoint hI).1
  have hXinv : (RatFunc.X : RatFunc ℂ)⁻¹ ∈ regularAtPoint Complex.I := (X_mem_regularAtPoint hI).2
  have hc := inv_sq_add_inv_sq_mem_regularAtPoint
  let S := ((regularAtPoint Complex.I).val.mapMatrix (m := Fin 3)).range
  have mk : ∀ M : Matrix (Fin 3) (Fin 3) (RatFunc ℂ),
      (∀ a b, M a b ∈ regularAtPoint Complex.I) → M ∈ S := fun M h =>
    ⟨Matrix.of fun a b => ⟨M a b, h a b⟩, by ext; rfl⟩
  have hle : lusztigForm ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 2 ≤
      S.comap (f.restrictScalars ℂ) := by
    refine Algebra.adjoin_le ?_
    rintro y ((rfl | rfl) | ⟨⟨g, n⟩, rfl⟩)
    · change f (algebraMap (RatFunc ℂ) _ RatFunc.X) ∈ S
      rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      refine mk _ fun a b => ?_
      fin_cases a <;> fin_cases b <;> simp [hX, zero_mem]
    · change f (algebraMap (RatFunc ℂ) _ RatFunc.X⁻¹) ∈ S
      rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      refine mk _ fun a b => ?_
      fin_cases a <;> fin_cases b <;> simp [hXinv, zero_mem]
    · change f (Uvrat.dividedPower ℂ _ 2 g n) ∈ S
      have hgen : ∀ g, threeScaledMatrix g ∈ S := fun g => mk _ fun a b => by
        cases g <;> fin_cases a <;> fin_cases b <;>
          simp [threeScaledMatrix, ← inv_pow, hX, hXinv, zero_mem, one_mem, add_mem, pow_mem]
      have hsq : ∀ g : Gen Unit, g = .E () ∨ g = .F () →
          ((RatFunc.X : RatFunc ℂ) ^ 2 + (RatFunc.X ^ 2)⁻¹)⁻¹ • threeScaledMatrix g ^ 2 ∈ S := by
        intro g hg
        refine mk _ fun a b => ?_
        rw [Matrix.smul_apply, smul_eq_mul]
        obtain ⟨M, hM⟩ := pow_mem (hgen g) 2
        exact mul_mem hc (hM ▸ (M a b).2)
      have hcube : ∀ g : Gen Unit, g = .E () ∨ g = .F () → threeScaledMatrix g ^ 3 = 0 := by
        rintro g (rfl | rfl) <;> ext a b <;> fin_cases a <;> fin_cases b <;>
          simp [threeScaledMatrix, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
      have hdiv : ∀ g : Gen Unit, g = .E () ∨ g = .F () → ∀ n,
          (balancedFactorial (ratParam ℂ ^ 2) n)⁻¹ • threeScaledMatrix g ^ n ∈ S := by
        intro g hg n
        rcases n with _ | _ | _ | n
        · simp [balancedFactorial, one_mem]
        · simpa [balancedFactorial_one] using hgen g
        · simpa [balancedFactorial_two, ratParam] using hsq g hg
        · rw [show n + 1 + 1 + 1 = 3 + n by omega, pow_add, hcube g hg, zero_mul, smul_zero]
          exact zero_mem S
      rcases g with i | i | i | i <;> simp only [Uvrat.dividedPower, map_smul, map_pow, hf]
      · exact hdiv _ (Or.inl rfl) n
      · exact hdiv _ (Or.inr rfl) n
      · exact pow_mem (hgen _) n
      · exact pow_mem (hgen _) n
  obtain ⟨M, hM⟩ := hle hx
  have h1 := congrArg (fun N : Matrix (Fin 3) (Fin 3) (RatFunc ℂ) => N 0 2) hM
  refine inv_X_add_inv_not_mem_regularAtPoint ?_
  have h2 : f ((balancedFactorial (ratParam ℂ) 2)⁻¹ •
      UqAt.gen (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 2 (ratParam ℂ) (.E ()) ^ 2) 0 2 =
        (RatFunc.X + RatFunc.X⁻¹)⁻¹ := by
    rw [map_smul, map_pow, hf, balancedFactorial_two]
    simp [threeScaledMatrix, ratParam, sq]
  rw [← h2]
  exact h1 ▸ (M 0 2).2

open TensorProduct UqSl2 in
/-- In `U_v^rat(sl₂)` the coproduct of the divided square is
`E^(2) ⊗ K² + v E ⊗ E K + 1 ⊗ E^(2)`, so it lies in the tensor square of the Lusztig form. -/
theorem comul_dividedPower_two_mem :
    Coalgebra.comul (R := RatFunc ℂ) (A := Uvratsl2 ℂ)
        (Uvrat.dividedPower ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 (.E ()) 2) ∈
      Submodule.span ℂ {t | ∃ a ∈ lusztigForm ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1,
        ∃ b ∈ lusztigForm ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1, t = a ⊗ₜ[RatFunc ℂ] b} := by
  let A : Matrix Unit Unit ℤ := .of fun _ _ => 2
  let g : Gen Unit → Uvratsl2 ℂ := fun x => UqAt.gen A 1 (ratParam ℂ) x
  let c : RatFunc ℂ := RatFunc.X + RatFunc.X⁻¹
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hmem : ∀ x n, Uvrat.dividedPower ℂ A 1 x n ∈ lusztigForm ℂ A 1 :=
    dividedPower_mem_lusztigForm ℂ A 1
  have hgen : ∀ x, g x ∈ lusztigForm ℂ A 1 := fun x => by
    simpa [g, dividedPower_one] using hmem x 1
  have hv : algebraMap (RatFunc ℂ) (Uvrat ℂ A 1) RatFunc.X ∈ lusztigForm ℂ A 1 :=
    Algebra.subset_adjoin (Or.inl (Or.inl rfl))
  have hD : (Uvrat.dividedPower ℂ A 1 (.E ()) 2 : Uvratsl2 ℂ) = c⁻¹ • (g (.E ()) * g (.E ())) := by
    simp only [Uvrat.dividedPower, balancedFactorial_two, Pi.one_apply, pow_one, sq, g, c]
    simp [ratParam]
    rfl
  have hc : c ≠ 0 := fun h => inv_X_add_inv_not_mem_regularAtPoint (by
    change c⁻¹ ∈ _
    rw [h, inv_zero]
    exact zero_mem _)
  have hcoef : c⁻¹ * (1 + RatFunc.X ^ 2) = RatFunc.X := by
    rw [inv_mul_eq_iff_eq_mul₀ hc]
    simp only [c]
    field_simp
    ring
  have hKE := QuantumGroup.RatParamSanity.K_mul_E ℂ
  have hXv : ((ratParam ℂ : (RatFunc ℂ)ˣ) : RatFunc ℂ) = RatFunc.X := rfl
  rw [hXv] at hKE
  have hval : Coalgebra.comul (R := RatFunc ℂ) (A := Uvratsl2 ℂ)
      (Uvrat.dividedPower ℂ A 1 (.E ()) 2) =
      (Uvrat.dividedPower ℂ A 1 (.E ()) 2 : Uvratsl2 ℂ) ⊗ₜ (g (.K ()) * g (.K ())) +
        (algebraMap (RatFunc ℂ) (Uvratsl2 ℂ) RatFunc.X * g (.E ())) ⊗ₜ (g (.E ()) * g (.K ())) +
        (1 : Uvratsl2 ℂ) ⊗ₜ (Uvrat.dividedPower ℂ A 1 (.E ()) 2 : Uvratsl2 ℂ) := by
    rw [hD, map_smul, Bialgebra.comul_mul,
      (QuantumGroup.RatParamSanity.comul_values ℂ).2, ← Algebra.smul_def]
    conv_rhs => rw [← hcoef]
    simp only [g, A, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hKE,
      ← smul_tmul', tmul_smul, smul_add, smul_smul, add_smul, add_tmul]
    abel
  rw [hval]
  refine add_mem (add_mem ?_ ?_) ?_ <;> refine Submodule.subset_span ?_
  · exact ⟨_, hmem _ _, _, mul_mem (hgen _) (hgen _), rfl⟩
  · exact ⟨_, mul_mem hv (hgen _), _, mul_mem (hgen _) (hgen _), rfl⟩
  · exact ⟨_, one_mem _, _, hmem _ _, rfl⟩

end ScaledRankOne

end QuantumGroup.TypeISanity

namespace QuantumGroup.SpecializeSanity

open QuantumGroup QuantumGroup.TypeISanity

universe w

variable (k : Type w) [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)

/-- In the specialisation at `q` of a form containing `v`, the class of `v` is the scalar `q`. -/
theorem specialize_param (B : Subalgebra k (Uvrat k A d)) (q : kˣ)
    (h : algebraMap (RatFunc k) (Uvrat k A d) RatFunc.X ∈ B) :
    (RingQuot.mkAlgHom k _ ⟨_, h⟩ : specialize k A d B q) = algebraMap k _ (q : k) :=
  (RingQuot.mkAlgHom_rel k (x := ⟨_, h⟩) (y := algebraMap k B (q : k))
    ⟨rfl, rfl⟩).trans (AlgHom.commutes _ _)

/-- The universal property of the base change along `v ↦ q`: a homomorphism out of a form that
takes `v` to `q` factors in exactly one way through `specialize`. -/
theorem specialize_existsUnique_lift (B : Subalgebra k (Uvrat k A d)) (q : kˣ) {R : Type*}
    [Semiring R] [Algebra k R] (f : B →ₐ[k] R)
    (hf : ∀ x : B, (x : Uvrat k A d) = algebraMap (RatFunc k) _ RatFunc.X →
      f x = algebraMap k R (q : k)) :
    ∃! g : specialize k A d B q →ₐ[k] R, g.comp (RingQuot.mkAlgHom k _) = f := by
  have hrel : ∀ ⦃a b : B⦄, (a : Uvrat k A d) = algebraMap (RatFunc k) _ RatFunc.X ∧
      (b : Uvrat k A d) = algebraMap k _ (q : k) → f a = f b := by
    rintro a b ⟨ha, hb⟩
    rw [hf a ha, show b = algebraMap k B (q : k) from Subtype.ext hb, AlgHom.commutes]
  refine ⟨RingQuot.liftAlgHom k ⟨f, hrel⟩,
    AlgHom.ext fun x => RingQuot.liftAlgHom_mkAlgHom_apply k f hrel x, fun g hg => ?_⟩
  refine RingQuot.ringQuot_ext' k _ _ ?_
  exact hg.trans (AlgHom.ext fun x => (RingQuot.liftAlgHom_mkAlgHom_apply k f hrel x).symm)

/-- At a pole the specialisation vanishes: if `(v - q)⁻¹` lies in the form, as it does for no
integral form, then putting `q` for `v` leaves the zero algebra. -/
theorem subsingleton_specialize_of_pole (B : Subalgebra k (Uvrat k A d)) (q : kˣ)
    (hv : algebraMap (RatFunc k) (Uvrat k A d) RatFunc.X ∈ B)
    (hp : algebraMap (RatFunc k) (Uvrat k A d) (RatFunc.X - RatFunc.C (q : k))⁻¹ ∈ B) :
    Subsingleton (specialize k A d B q) := by
  have hne : (RatFunc.X - RatFunc.C (q : k) : RatFunc k) ≠ 0 := by
    intro h
    have h1 := congrArg RatFunc.intDegree (sub_eq_zero.1 h)
    rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at h1
    omega
  have he : (⟨_, hv⟩ : B) * ⟨_, hp⟩ = algebraMap k B (q : k) * ⟨_, hp⟩ + 1 := by
    apply Subtype.ext
    change algebraMap (RatFunc k) (Uvrat k A d) RatFunc.X * _ =
      algebraMap k (Uvrat k A d) (q : k) * _ + 1
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (Uvrat k A d), ← map_mul, ← map_mul,
      RatFunc.algebraMap_eq_C]
    have e : RatFunc.X * (RatFunc.X - RatFunc.C (q : k))⁻¹ =
        RatFunc.C (q : k) * (RatFunc.X - RatFunc.C (q : k))⁻¹ + 1 := by
      linear_combination mul_inv_cancel₀ hne
    rw [e, map_add, map_one]
  have h1 := congrArg (RingQuot.mkAlgHom k _ : B →ₐ[k] specialize k A d B q) he
  rw [map_mul, map_add, map_mul, map_one, AlgHom.commutes, specialize_param k A d B q hv] at h1
  have h0 : ∀ z : specialize k A d B q, (-1 : k) • z + z = 0 := fun z => by
    conv_lhs => arg 2; rw [← one_smul k z]
    rw [← add_smul, neg_add_cancel, zero_smul]
  generalize algebraMap k (specialize k A d B q) (q : k) *
    (RingQuot.mkAlgHom k _ ⟨_, hp⟩ : specialize k A d B q) = c at h1
  refine subsingleton_of_zero_eq_one ?_
  calc (0 : specialize k A d B q) = (-1 : k) • c + c := (h0 c).symm
    _ = (-1 : k) • c + (c + 1) := congrArg ((-1 : k) • c + ·) h1
    _ = 1 := by rw [← add_assoc, h0, zero_add]

/-- The value at `a` of a rational function regular at `a`. -/
noncomputable def evalAtPoint (a : k) : regularAtPoint a →ₐ[k] k where
  toFun f := RatFunc.eval (RingHom.id k) a (f : RatFunc k)
  map_one' := RatFunc.eval_one _ _
  map_mul' x y := RatFunc.eval_mul (RingHom.id k) a
    (by rw [Polynomial.eval₂_id]; exact x.2) (by rw [Polynomial.eval₂_id]; exact y.2)
  map_zero' := RatFunc.eval_zero _ _
  map_add' x y := RatFunc.eval_add (RingHom.id k) a
    (by rw [Polynomial.eval₂_id]; exact x.2) (by rw [Polynomial.eval₂_id]; exact y.2)
  commutes' c := by
    change RatFunc.eval (RingHom.id k) a (algebraMap k (RatFunc k) c) = c
    rw [RatFunc.algebraMap_eq_C, RatFunc.eval_C, RingHom.id_apply]

/-- The trivial character of the rational form takes the Lusztig form to functions regular at
every nonzero point. -/
theorem lusztigForm_le_comap_regularAtPoint {a : k} (ha : a ≠ 0) :
    lusztigForm k A d ≤ (regularAtPoint a).comap
      ((signChar A d (ratParam k) 1).restrictScalars k) := by
  refine Algebra.adjoin_le ?_
  rintro y ((rfl | rfl) | ⟨⟨g, n⟩, rfl⟩)
  · change signChar A d (ratParam k) 1 (algebraMap (RatFunc k) _ RatFunc.X) ∈ regularAtPoint a
    rw [AlgHom.commutes]
    exact (X_mem_regularAtPoint ha).1
  · change signChar A d (ratParam k) 1 (algebraMap (RatFunc k) _ RatFunc.X⁻¹) ∈ regularAtPoint a
    rw [AlgHom.commutes]
    exact (X_mem_regularAtPoint ha).2
  · change signChar A d (ratParam k) 1 (Uvrat.dividedPower k A d g n) ∈ regularAtPoint a
    rcases g with i | i | i | i <;> rcases n with _ | n <;>
      simp [Uvrat.dividedPower, balancedFactorial, map_smul, signChar_E, signChar_F,
        signChar_K, signChar_Kinv, zero_mem, one_mem]

/-- Both specialised forms are nonzero algebras: they have a character, which takes the class of
`v` to `q`, at every `q ∈ kˣ`, roots of unity included. -/
theorem nontrivial_specialize (q : kˣ) :
    Nontrivial (specialize k A d (lusztigForm k A d) q) ∧
      Nontrivial (specialize k A d (deConciniKacForm k A d) q) := by
  have hB : ∀ B ≤ lusztigForm k A d, Nontrivial (specialize k A d B q) := by
    intro B hB
    let χ : B →ₐ[k] regularAtPoint (q : k) :=
      (((signChar A d (ratParam k) 1).restrictScalars k).comp B.val).codRestrict _
        fun x => lusztigForm_le_comap_regularAtPoint k A d q.ne_zero (hB x.2)
    obtain ⟨g, -, -⟩ := specialize_existsUnique_lift k A d B q ((evalAtPoint k (q : k)).comp χ)
      fun x hx => by
        change RatFunc.eval (RingHom.id k) (q : k)
          (signChar A d (ratParam k) 1 (x : Uvrat k A d)) = _
        rw [hx, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, RatFunc.eval_X]
        rfl
    exact g.toRingHom.domain_nontrivial
  exact ⟨hB _ le_rfl, hB _ (deConciniKacForm_le_lusztigForm k A d)⟩

/-- Outside the source's domain, a subalgebra without `v`, nothing is imposed: the value is the
subalgebra itself. -/
theorem specialize_bijective_of_not_mem (B : Subalgebra k (Uvrat k A d)) (q : kˣ)
    (h : algebraMap (RatFunc k) (Uvrat k A d) RatFunc.X ∉ B) :
    Function.Bijective fun x : B => (RingQuot.mkAlgHom k _ x : specialize k A d B q) := by
  obtain ⟨g, hg, -⟩ := specialize_existsUnique_lift k A d B q (AlgHom.id k B)
    fun x hx => absurd (hx ▸ x.2) h
  exact ⟨Function.LeftInverse.injective (g := g) fun x => DFunLike.congr_fun hg x,
    RingQuot.mkAlgHom_surjective k _⟩

end QuantumGroup.SpecializeSanity

namespace Supplements.FormsSanity

open QuantumGroup

/-- **Outside the source's domain**: where `d i = 0` in characteristic `p`, the quantum factorial of
`p` is the ordinary one, which is zero, and so is the `p`-th divided power. -/
theorem dividedPower_eq_zero (k : Type*) [Field k] (p : ℕ) [CharP k p] [Fact p.Prime] {I : Type}
    (A : Matrix I I ℤ) {d : I → ℕ} {i : I} (hi : d i = 0) :
    Uvrat.dividedPower k A d (.E i) p = 0 := by
  have h : (balancedFactorial (ratParam k ^ d i) p : RatFunc k) = 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    refine Finset.prod_eq_zero (Finset.self_mem_range_succ n) ?_
    have hn : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    rw [hi, balancedInt, hn]
    simp
  rw [Uvrat.dividedPower, h, inv_zero, zero_smul]

end Supplements.FormsSanity

section

namespace RefinedNotions.FormsSanity

open QuantumGroup

/-- The dimension of the small quantum group at `q` is the cube of the order of `q ^ 2`: eight at
`q = i`, and one at `q = 1` and `q = -1`. -/
theorem finrank_atOrder {k : Type*} [Field k] (q : kˣ) (hq : IsOfFinOrder q) :
    Module.finrank k (SmallUqsl2.atOrder q hq) = orderOf (q ^ 2) ^ 3 := by
  have : UqSl2.IsSmallRoot q (orderOf (q ^ 2)) :=
    ⟨hq.pow.orderOf_pos, IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf (q ^ 2))⟩
  exact (UqSl2.equivSmallUqsl2 q _).toLinearEquiv.finrank_eq.symm.trans UqSl2.finrank_smallU

/-- Over a finite field with `n` elements the small quantum group at `q` has `n ^ ℓ ^ 3` elements,
where `ℓ` is the order of `q ^ 2`. -/
theorem card_atOrder {k : Type*} [Field k] [Finite k] (q : kˣ) (hq : IsOfFinOrder q) :
    Nat.card (SmallUqsl2.atOrder q hq) = Nat.card k ^ orderOf (q ^ 2) ^ 3 := by
  have : UqSl2.IsSmallRoot q (orderOf (q ^ 2)) :=
    ⟨hq.pow.orderOf_pos, IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf (q ^ 2))⟩
  have : NeZero (orderOf (q ^ 2)) := ⟨hq.pow.orderOf_pos.ne'⟩
  rw [Nat.card_congr ((UqSl2.equivSmallUqsl2 q _).symm.toEquiv.trans
    (UqSl2.smallPbwBasis q _).equivFun.toEquiv), Nat.card_fun, Nat.card_prod, Nat.card_prod,
    Nat.card_zmod, Nat.card_fin]
  ring

end RefinedNotions.FormsSanity

end
