import Canon.Lemmas.KashiwaraVergne.AssociatorTder
import Canon.Lemmas.KashiwaraVergne.LieEval
import Canon.Lemmas.KashiwaraVergne.TupleDegree
import Canon.Published2.KashiwaraVergne.TangentialDerivations

/-!
# Tests for the degrees of tangential derivations and for Lie series of tangential derivations

The degree filtration is the one that the Lie algebra of derivations inherits from the degree of
series: a tangential derivation has degree at least `k` exactly when it raises degrees by at least
`k`. It is decreasing and separated, begins with all tangential derivations in degree one, and is
compatible with the bracket; `t = (y, x)` has degree one and `([x, y], 0)` has degree two.

The value of a Lie series is linear in the series, sends letters to the given derivations and
brackets to brackets, and does not lower degrees. As an operator on series it is the value of the
series at the operators. The value of `[A, B]` at `t¹³` and `t²³` is `([y, z], [z, x], [x, y])`.
-/

namespace Published2.KashiwaraVergne.TangentialDerivationsTests

open KV KV.Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-! ### The degree filtration -/

/-- A tangential derivation has degree at least `k` when the coefficients of its tuple at the words
with less than `k` letters vanish. -/
theorem mem_tderDegreeGE_iff {n k : ℕ} {a : tder K n} :
    a ∈ tderDegreeGE K n k ↔
      ∀ i, ∀ w : List (Fin n), w.length < k → coeff w ((a : Fin n → Ass K (Fin n)) i) = 0 := by
  rw [tderDegreeGE, Submodule.mem_comap, Submodule.subtype_apply, mem_tupleDegGE_iff]
  simp only [mem_degreeGE_iff_coeff]

/-- The filtration is decreasing. -/
theorem tderDegreeGE_antitone (n : ℕ) : Antitone (tderDegreeGE K n) := fun _ _ h =>
  Submodule.comap_mono (tupleDegGE_antitone n h)

/-- Every tangential derivation has degree at least one. -/
theorem tderDegreeGE_one (n : ℕ) : tderDegreeGE K n 1 = ⊤ :=
  eq_top_iff.2 fun a _ => tder_le_tupleDegGE_one n a.2

/-- Only zero has arbitrarily high degree. -/
theorem iInf_tderDegreeGE (n : ℕ) : ⨅ k, tderDegreeGE K n k = ⊥ := by
  refine eq_bot_iff.2 fun a ha => ?_
  rw [Submodule.mem_iInf] at ha
  exact Subtype.ext (eq_zero_of_forall_mem_tupleDegGE ha)

/-- The bracket adds degrees. -/
theorem tbr_mem_tderDegreeGE {n k l : ℕ} {a b : tder K n} (ha : a ∈ tderDegreeGE K n k)
    (hb : b ∈ tderDegreeGE K n l) :
    (⟨tbr (a : Fin n → Ass K (Fin n)) b, tbr_mem_tder a.2 b.2⟩ : tder K n) ∈
      tderDegreeGE K n (k + l) :=
  tbr_mem_tupleDegGE ha hb

/-- A tangential derivation has degree at least `k` exactly when it raises the degree of every
series by at least `k`. -/
theorem mem_tderDegreeGE_iff_raises {n k : ℕ} {a : tder K n} :
    a ∈ tderDegreeGE K n k ↔
      ∀ m, ∀ f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) m,
        tupleDer (a : Fin n → Ass K (Fin n)) f ∈
          GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) (m + k) := by
  refine ⟨fun ha m f hf => tupleDer_mem_degreeGE_add _ (mem_tupleDegGE_iff.1 ha) hf, fun h => ?_⟩
  rw [mem_tderDegreeGE_iff]
  intro i v hv
  -- the part `b` of degree `v.length` of the tuple gives the zero derivation
  set b : Fin n → Ass K (Fin n) := homTuple v.length (a : Fin n → Ass K (Fin n)) with hb
  have h0 : (fun j => gen j * b j - b j * gen j) = (0 : K) • b := by
    funext j
    refine Ass.ext fun w => ?_
    have h1 : coeff w (gen j * b j - b j * gen j) = if w.length = v.length + 1 then
        coeff w (tupleDer (a : Fin n → Ass K (Fin n)) (gen j)) else 0 := by
      rw [tupleDer_gen, map_sub, map_sub, coeff_gen_mul, coeff_mul_gen, coeff_gen_mul,
        coeff_mul_gen, hb, homTuple_apply, coeff_homComp, coeff_homComp, List.length_tail,
        List.length_dropLast]
      rcases w with _ | ⟨x, w⟩
      · simp
      · simp only [List.length_cons, Nat.add_sub_cancel, Nat.add_right_cancel_iff]
        split_ifs <;> simp
    have h2 := h 1 (gen j) (gen_mem_degreeGE_one j)
    rw [h1, zero_smul, Pi.zero_apply, map_zero]
    split_ifs with hw
    · exact mem_degreeGE_iff_coeff.1 h2 w (by omega)
    · rfl
  have h3 : tupleDer b = 0 := by
    rw [tupleDer, h0, der_smul, zero_smul]
  have h4 := congrArg (coeff v) (congrFun (eq_zero_of_tupleDer_eq_zero
    (homTuple_mem_tder a.2 v.length) h3) i)
  rw [homTuple_apply, coeff_homComp, if_pos rfl] at h4
  simpa using h4

/-- The tangential derivation `t = (y, x)` has degree one: it is not of degree at least two. -/
theorem t_notMem (h : ![gen 1, gen 0] ∈ tder ℚ 2) :
    (⟨![gen 1, gen 0], h⟩ : tder ℚ 2) ∈ tderDegreeGE ℚ 2 1 ∧
      (⟨![gen 1, gen 0], h⟩ : tder ℚ 2) ∉ tderDegreeGE ℚ 2 2 := by
  refine ⟨by rw [tderDegreeGE_one]; trivial, fun h2 => ?_⟩
  have h3 := mem_tderDegreeGE_iff.1 h2 0 [1] (by simp)
  simp [coeff_gen] at h3

/-! ### Lie series of tangential derivations -/

section EvalLie

private theorem mem_one {Y : Type*} {n : ℕ} (u : Y → tder K n) (y : Y) :
    (u y : Fin n → Ass K (Fin n)) ∈ tupleDegGE K n 1 :=
  tder_le_tupleDegGE_one n (u y).2

variable [CharZero K] {Y : Type*} [Fintype Y] {n : ℕ}

/-- As an operator on series, the value of a Lie series at tangential derivations is the value of
the series at the operators. -/
theorem tupleDer_evalLie (f : lie K Y) (u : Y → tder K n) :
    tupleDer (evalLie f u : Fin n → Ass K (Fin n)) =
      opEval (f : Ass K Y) fun y => tupleDer (u y : Fin n → Ass K (Fin n)) :=
  tupleDer_lieEval f.2 (mem_one u)

/-- The value of a letter is the derivation put for the letter. -/
theorem evalLie_gen (y : Y) (u : Y → tder K n) :
    evalLie ⟨gen y, gen_mem_lie y⟩ u = u y := by
  classical exact Subtype.ext (lieEval_gen y (mem_one u))

/-- The value is additive in the series. -/
theorem evalLie_add (f g : lie K Y) (u : Y → tder K n) :
    evalLie (f + g) u = evalLie f u + evalLie g u :=
  Subtype.ext (lieEval_add _ _ _)

/-- The value is homogeneous in the series. -/
theorem evalLie_smul (c : K) (f : lie K Y) (u : Y → tder K n) :
    evalLie (c • f) u = c • evalLie f u :=
  Subtype.ext (lieEval_smul _ _ _)

/-- The value of a commutator is the bracket of the values. -/
theorem evalLie_lie (f g : lie K Y) (u : Y → tder K n) :
    (evalLie ⁅f, g⁆ u : Fin n → Ass K (Fin n)) =
      tbr (evalLie f u : Fin n → Ass K (Fin n)) (evalLie g u) := by
  refine tupleDer_injOn_tder (evalLie ⁅f, g⁆ u).2
    (tbr_mem_tder (evalLie f u).2 (evalLie g u).2) ?_
  have hN : ∀ y, RaisesDegree (tupleDer (u y : Fin n → Ass K (Fin n))) :=
    fun y => raisesDegree_tupleDer _
  rw [tupleDer_tbr, tupleDer_evalLie, tupleDer_evalLie, tupleDer_evalLie, ← opEval_mul hN,
    ← opEval_mul hN, ← opEval_sub hN]
  rfl

/-- The value of a Lie series without terms of degree less than `d` has degree at least `d`. -/
theorem evalLie_mem {d : ℕ} {f : lie K Y}
    (hf : (f : Ass K Y) ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) d)
    (u : Y → tder K n) : evalLie f u ∈ tderDegreeGE K n d :=
  lieEval_mem_tupleDegGE _ hf (mem_one u)

/-- The value of the letter `A` at the infinitesimal braids `t¹³` and `t²³` is `t¹³`. -/
theorem evalLie_gen_infBraid (h1 : infBraid ℚ 3 0 2 ∈ tder ℚ 3) (h2 : infBraid ℚ 3 1 2 ∈ tder ℚ 3) :
    (evalLie ⟨gen 0, gen_mem_lie 0⟩ ![⟨infBraid ℚ 3 0 2, h1⟩, ⟨infBraid ℚ 3 1 2, h2⟩] :
      Fin 3 → Ass ℚ (Fin 3)) = infBraid ℚ 3 0 2 :=
  congrArg Subtype.val (evalLie_gen (0 : Fin 2) _)

/-- The value of the Lie series `[A, B]` at the infinitesimal braids `t¹³` and `t²³` is the
tangential derivation with tuple `([y, z], [z, x], [x, y])`. -/
theorem evalLie_lie_infBraid (h1 : infBraid ℚ 3 0 2 ∈ tder ℚ 3) (h2 : infBraid ℚ 3 1 2 ∈ tder ℚ 3) :
    (evalLie ⟨gen 0 * gen 1 - gen 1 * gen 0, mul_sub_mul_mem_lie (gen_mem_lie 0) (gen_mem_lie 1)⟩
      ![⟨infBraid ℚ 3 0 2, h1⟩, ⟨infBraid ℚ 3 1 2, h2⟩] : Fin 3 → Ass ℚ (Fin 3)) =
      ![gen 1 * gen 2 - gen 2 * gen 1, gen 2 * gen 0 - gen 0 * gen 2,
        gen 0 * gen 1 - gen 1 * gen 0] := by
  refine (lieEval_gen_mul_sub (0 : Fin 2) 1 (mem_one _)).trans ?_
  funext k
  fin_cases k <;> simp [tbr, infBraid, tupleDer_gen]

/-- For a group-like series `exp f`, the automorphism `(exp f)(t¹², t²³)` is the exponential of
the tangential derivation `f(t¹², t²³)`. -/
theorem tanExp_evalLie_infBraid (f : lie K (Fin 2)) :
    tanExp (evalLie f ![⟨infBraid K 3 0 1, infBraid_mem_tder (by decide)⟩,
      ⟨infBraid K 3 1 2, infBraid_mem_tder (by decide)⟩] : Fin 3 → Ass K (Fin 3)) =
      assocAut (GradedCompletion.exp (f : Ass K (Fin 2))) 0 1 2 := by
  refine (tanExp_lieEval f.2 (mem_one _)).trans (congrArg (opEval _) (funext fun y => ?_))
  fin_cases y <;> rfl

end EvalLie

end Published2.KashiwaraVergne.TangentialDerivationsTests
