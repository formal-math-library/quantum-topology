/-
Tests for the graphical basis of the invariants of quantum `sl₂`.
-/
import Canon.QuantumSl2.GraphicalBasis
import Canon.Lemmas.QuantumSl2.GraphicalSpan
import Canon.Lemmas.QuantumSl2.TensorFour
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Free

namespace QuantumSl2

namespace GraphicalBasisSanity

open WordModel WeightModuleB

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The matching of two points. -/
def cupMatching : Spider.CrossinglessMatching (2 * 1) where
  partner := ![1, 0]
  involutive := by unfold Function.Involutive; decide
  ne_self := by decide
  noncrossing := by decide

/-- The matching of four points that joins `0` to `1` and `2` to `3`. -/
def sideMatching : Spider.CrossinglessMatching (2 * 2) where
  partner := ![1, 0, 3, 2]
  involutive := by unfold Function.Involutive; decide
  ne_self := by decide
  noncrossing := by decide

/-- The matching of four points that joins `0` to `3` and `1` to `2`. -/
def nestedMatching : Spider.CrossinglessMatching (2 * 2) where
  partner := ![3, 2, 1, 0]
  involutive := by unfold Function.Involutive; decide
  ne_self := by decide
  noncrossing := by decide

/-- The matching of six points that joins `0` to `1`, `2` to `5` and `3` to `4`. -/
def threeMatching : Spider.CrossinglessMatching (2 * 3) where
  partner := ![1, 0, 5, 4, 3, 2]
  involutive := by unfold Function.Involutive; decide
  ne_self := by decide
  noncrossing := by decide

/-- The factors of a basis vector of `V ⊗ V` are numbered from the left. -/
theorem tensorLetter_two (x y : Fin 2) : tensorLetter q (2 * 1) (x, y, ()) = ![x, y] := rfl

/-- The factors of a basis vector of `V^{⊗4}` are numbered from the left. -/
theorem tensorLetter_four (a b c d : Fin 2) :
    tensorLetter q (2 * 2) (a, b, c, d, ()) = ![a, b, c, d] := rfl

/-- The factors of a basis vector of `V^{⊗6}` are numbered from the left. -/
theorem tensorLetter_six (a b c d e f : Fin 2) :
    tensorLetter q (2 * 3) (a, b, c, d, e, f, ()) = ![a, b, c, d, e, f] := rfl

/-- For `n = 0` the graphical basis is the vector `1` of the unit module. -/
theorem graphicalBasis_zero (a : Spider.CrossinglessMatching (2 * 0)) :
    graphicalBasis q 0 a = fun _ => 1 :=
  funext fun s => show matchingVector q a s = 1 from Finset.prod_eq_one fun i _ => i.elim0

/-- Two points have one matching. -/
theorem eq_cupMatching (a : Spider.CrossinglessMatching (2 * 1)) : a = cupMatching := by
  have h0 : a.partner 0 = 1 := by
    have := a.ne_self 0
    revert this
    generalize a.partner 0 = x
    revert x
    decide
  have h1 : a.partner 1 = 0 := by
    have := a.ne_self 1
    revert this
    generalize a.partner 1 = x
    revert x
    decide
  ext i
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨by rw [h0]; rfl, by rw [h1]; rfl⟩

/-- For `n = 1` the graphical basis is the vector `v₁ ⊗ v₀ - q v₀ ⊗ v₁` of `V ⊗ V`. -/
theorem graphicalBasis_one (a : Spider.CrossinglessMatching (2 * 1)) :
    graphicalBasis q 1 a =
      fun p => ![![0, -(q : k)], ![1, 0]] p.1 p.2.1 := by
  have key : ∀ x y : Fin 2,
      matchingVector q cupMatching (x, y, ()) = ![![0, -(q : k)], ![1, 0]] x y := by
    intro x y
    simp only [matchingVector, tensorLetter_two]
    fin_cases x <;> fin_cases y <;> simp [cupMatching, cupEntry, Fin.prod_univ_two]
  rw [eq_cupMatching a]
  exact funext fun p => key p.1 p.2.1

/-- For `n = 2` and the matching `{0, 1}`, `{2, 3}` the graphical basis is the tensor square of
`v₁ ⊗ v₀ - q v₀ ⊗ v₁`. -/
theorem graphicalBasis_sideMatching :
    graphicalBasis q 2 sideMatching =
      fourCup q := by
  have key : ∀ a b c d : Fin 2,
      matchingVector q sideMatching (a, b, c, d, ()) = fourCup q (a, b, c, d, ()) := by
    intro a b c d
    simp only [matchingVector, tensorLetter_four]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [sideMatching, cupEntry, fourCup, Fin.prod_univ_four, sq]
  exact funext fun p => key p.1 p.2.1 p.2.2.1 p.2.2.2.1

/-- For `n = 2` and the matching `{0, 3}`, `{1, 2}` the graphical basis is the vector of
`V^{⊗4}` that carries `v₁ ⊗ v₀ - q v₀ ⊗ v₁` in the outer and in the inner two factors: the
invariant vector `fourNest` minus `q` times the tensor square of `v₁ ⊗ v₀ - q v₀ ⊗ v₁`. -/
theorem graphicalBasis_nestedMatching :
    graphicalBasis q 2 nestedMatching =
      fourNest q - (q : k) • fourCup q := by
  have key : ∀ a b c d : Fin 2, matchingVector q nestedMatching (a, b, c, d, ()) =
      fourNest q (a, b, c, d, ()) - (q : k) * fourCup q (a, b, c, d, ()) := by
    intro a b c d
    simp only [matchingVector, tensorLetter_four]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      (simp [nestedMatching, cupEntry, fourCup, fourNest, Fin.prod_univ_four, sq]; try ring)
  exact funext fun p => key p.1 p.2.1 p.2.2.1 p.2.2.2.1

/-- A crossingless matching of four points that joins the first two points is the matching
`{0, 1}`, `{2, 3}`. -/
theorem eq_sideMatching (a : Spider.CrossinglessMatching (2 * 2)) (h : a.partner 0 = 1) :
    a = sideMatching := by
  have h1 : a.partner 1 = 0 := by rw [← h, a.involutive]
  have h2 : a.partner 2 = 3 := by
    have e0 : a.partner 2 ≠ 0 := fun e => by
      have e' := a.involutive 2
      rw [e, h] at e'
      exact absurd e' (by decide)
    have e1 : a.partner 2 ≠ 1 := fun e => by
      have e' := a.involutive 2
      rw [e, h1] at e'
      exact absurd e' (by decide)
    have e2 := a.ne_self 2
    revert e0 e1 e2
    generalize a.partner 2 = x
    revert x
    decide
  have h3 : a.partner 3 = 2 := by rw [← h2, a.involutive]
  have key : ∀ i, a.partner i = sideMatching.partner i := by
    intro i
    fin_cases i
    · exact h
    · exact h1
    · exact h2
    · exact h3
  exact Spider.CrossinglessMatching.ext (funext key)

/-- For `n = 2`, a matching that joins the first two of the four factors has the tensor square of
`v₁ ⊗ v₀ - q v₀ ⊗ v₁` as its vector. -/
theorem graphicalBasis_two_of_partner_zero (a : Spider.CrossinglessMatching (2 * 2))
    (h : a.partner 0 = 1) : graphicalBasis q 2 a = fourCup q := by
  rw [eq_sideMatching a h]
  exact graphicalBasis_sideMatching

/-- A value for `n = 3` that tells the matching from its mirror image: for the matching `{0, 1}`,
`{2, 5}`, `{3, 4}` the coordinate at `v₁ ⊗ v₀ ⊗ v₁ ⊗ v₁ ⊗ v₀ ⊗ v₀`, which has `v₁` at the left
end and `v₀` at the right end of each arc, is `1`. -/
theorem graphicalBasis_threeMatching_apply :
    graphicalBasis q 3 threeMatching
      ((1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), ()) = 1 := by
  show matchingVector q threeMatching _ = 1
  simp only [matchingVector, tensorLetter_six]
  simp [threeMatching, cupEntry, Fin.prod_univ_succ]

/-- The coordinate of the same vector at `v₀ ⊗ v₁ ⊗ v₀ ⊗ v₀ ⊗ v₁ ⊗ v₁`, with `v₀` at the left
end and `v₁` at the right end of each of the three arcs, is `(-q)³`. -/
theorem graphicalBasis_threeMatching_apply' :
    graphicalBasis q 3 threeMatching
      ((0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), ()) =
        (-(q : k)) ^ 3 := by
  show matchingVector q threeMatching _ = _
  simp only [matchingVector, tensorLetter_six]
  simp [threeMatching, cupEntry, Fin.prod_univ_succ]
  ring

/-- Each vector of the graphical basis lies in `Inv(n)`. -/
theorem graphicalBasis_mem_invSpace (q : kˣ) (n : ℕ) (a : Spider.CrossinglessMatching (2 * n)) :
    graphicalBasis q n a ∈ invSpace q n :=
  matchingVector_mem_invariants q a

/-- Each vector of the graphical basis is invariant: `E` kills it. -/
theorem E_mulVec_graphicalBasis (n : ℕ) (a : Spider.CrossinglessMatching (2 * n)) :
    (BraidRep.tensorPow (stdModule q) (2 * n)).E.mulVec (graphicalBasis q n a) = 0 :=
  ((mem_ker_inf_iff _ _).1 (graphicalBasis_mem_invSpace q n a)).1

/-- Each vector of the graphical basis is invariant: `F` kills it. -/
theorem F_mulVec_graphicalBasis (n : ℕ) (a : Spider.CrossinglessMatching (2 * n)) :
    (BraidRep.tensorPow (stdModule q) (2 * n)).F.mulVec (graphicalBasis q n a) = 0 :=
  ((mem_ker_inf_iff _ _).1 (graphicalBasis_mem_invSpace q n a)).2.1

/-- Each vector of the graphical basis is invariant: `K` fixes it. -/
theorem K_mulVec_graphicalBasis (n : ℕ) (a : Spider.CrossinglessMatching (2 * n)) :
    (BraidRep.tensorPow (stdModule q) (2 * n)).K.mulVec (graphicalBasis q n a) =
      graphicalBasis q n a :=
  ((mem_ker_inf_iff _ _).1 (graphicalBasis_mem_invSpace q n a)).2.2

/-- The vectors of the graphical basis are linearly independent, for every unit `q`. -/
theorem linearIndependent_graphicalBasis (q : kˣ) (n : ℕ) :
    LinearIndependent k (graphicalBasis q n) :=
  linearIndependent_matchingVector q

/-- Distinct crossingless matchings have distinct vectors: `a ↦ ψ_a` is a bijection from the
matchings onto the graphical basis. -/
theorem graphicalBasis_injective (q : kˣ) (n : ℕ) : Function.Injective (graphicalBasis q n) :=
  (linearIndependent_graphicalBasis q n).injective

/-- When `q` is not a root of unity the graphical basis spans `Inv(n)`, for every `n`. -/
theorem span_graphicalBasis (hq : ∀ j : ℤ, q ^ j = 1 → j = 0) (n : ℕ) :
    Submodule.span k (Set.range (graphicalBasis q n)) = invSpace q n :=
  span_matchingVector q hq n

/-- The source's claim: when `q` is not a root of unity, the vectors `ψ_a` of the crossingless
matchings `a` of `2n` points form a basis of `Inv(n)`, indexed by the matchings. -/
theorem exists_basis_eq_graphicalBasis (hq : ∀ j : ℤ, q ^ j = 1 → j = 0) (n : ℕ) :
    ∃ b : Module.Basis (Spider.CrossinglessMatching (2 * n)) k (invSpace q n),
      ∀ a, (b a : (BraidRep.tensorPow (stdModule q) (2 * n)).ι → k) = graphicalBasis q n a := by
  have hli : LinearIndependent k (fun a : Spider.CrossinglessMatching (2 * n) =>
      (⟨graphicalBasis q n a, graphicalBasis_mem_invSpace q n a⟩ : invSpace q n)) :=
    LinearIndependent.of_comp (invSpace q n).subtype (linearIndependent_graphicalBasis q n)
  have hsp : ⊤ ≤ Submodule.span k (Set.range fun a : Spider.CrossinglessMatching (2 * n) =>
      (⟨graphicalBasis q n a, graphicalBasis_mem_invSpace q n a⟩ : invSpace q n)) := by
    rw [← Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype _),
      Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp]
    exact (span_graphicalBasis hq n).ge
  exact ⟨Module.Basis.mk hli hsp, fun a => congrArg Subtype.val (Module.Basis.mk_apply hli hsp a)⟩

/-- When `q` is not a root of unity, the dimension of `Inv(n)` is the number of crossingless
matchings of `2n` points. -/
theorem finrank_invSpace_eq_card (hq : ∀ j : ℤ, q ^ j = 1 → j = 0) (n : ℕ) :
    Module.finrank k (invSpace q n) = Nat.card (Spider.CrossinglessMatching (2 * n)) := by
  obtain ⟨b, -⟩ := exists_basis_eq_graphicalBasis hq n
  exact Module.finrank_eq_nat_card_basis b

/-- For every unit `q`, roots of unity included, `Inv(1)` is the line spanned by the vector of
the matching of two points. -/
theorem span_graphicalBasis_one (a : Spider.CrossinglessMatching (2 * 1)) :
    Submodule.span k {graphicalBasis q 1 a} = invSpace q 1 := by
  refine le_antisymm (Submodule.span_le.2 (Set.singleton_subset_iff.2
    (graphicalBasis_mem_invSpace q 1 a))) fun v hv => Submodule.mem_span_singleton.2
    ⟨v ((1 : Fin 2), (0 : Fin 2), ()), ?_⟩
  obtain ⟨hE, hF, -⟩ := (mem_ker_inf_iff _ _).1 hv
  obtain ⟨h1, h2⟩ := (tensorSq_E_mulVec_eq_zero_iff v).1 hE
  obtain ⟨h3, -⟩ := (tensorSq_F_mulVec_eq_zero_iff v).1 hF
  rw [graphicalBasis_one]
  have key : ∀ x y : Fin 2, v ((1 : Fin 2), (0 : Fin 2), ()) *
      ![![0, -(q : k)], ![1, 0]] x y = v (x, y, ()) := by
    rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact (mul_zero _).trans h3.symm
    · exact (mul_neg _ _).trans (neg_eq_iff_eq_neg.2
        ((mul_comm _ _).trans (eq_neg_of_add_eq_zero_left h1)))
    · exact mul_one _
    · exact (mul_zero _).trans h2.symm
  exact funext fun p => key p.1 p.2.1

/-- Over `ℚ` with `q = 2`, which is not a root of unity, the graphical basis is a basis of
`Inv(n)` for every `n`. -/
theorem exists_basis_eq_graphicalBasis_two (n : ℕ) :
    ∃ b : Module.Basis (Spider.CrossinglessMatching (2 * n)) ℚ
        (invSpace (Units.mk0 (2 : ℚ) two_ne_zero) n),
      ∀ a, (b a : (BraidRep.tensorPow (stdModule (Units.mk0 (2 : ℚ) two_ne_zero)) (2 * n)).ι → ℚ) =
        graphicalBasis (Units.mk0 (2 : ℚ) two_ne_zero) n a := by
  refine exists_basis_eq_graphicalBasis (fun j hj => ?_) n
  have h1 : (2 : ℚ) ^ j = 1 := by
    have h2 := congrArg Units.val hj
    rwa [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one] at h2
  exact zpow_right_injective₀ (by norm_num) (by norm_num) (h1.trans (zpow_zero (2 : ℚ)).symm)

/-- The variable of the field of rational functions is not a root of unity. -/
theorem ratFunc_X_zpow_eq_one (j : ℤ)
    (h : Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ j = 1) : j = 0 := by
  have key : ∀ n : ℕ, (RatFunc.X : RatFunc ℚ) ^ n = 1 → n = 0 := by
    intro n hn
    have h1 : (Polynomial.X : Polynomial ℚ) ^ n = 1 := by
      apply RatFunc.algebraMap_injective ℚ
      rw [map_pow, RatFunc.algebraMap_X, map_one, hn]
    have h2 := congrArg Polynomial.natDegree h1
    rwa [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h2
  have hval : (RatFunc.X : RatFunc ℚ) ^ j = 1 := by
    have h2 := congrArg Units.val h
    rwa [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one] at h2
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [zpow_natCast] at hval
    rw [key n hval, Nat.cast_zero]
  · rw [zpow_neg, zpow_natCast, inv_eq_one] at hval
    rw [key n hval, Nat.cast_zero, neg_zero]

/-- The source's setting: over the field `ℚ(q)` of rational functions in the parameter `q`, the
graphical basis is a basis of `Inv(n)` for every `n`, indexed by the crossingless matchings of
`2n` points. -/
theorem exists_basis_eq_graphicalBasis_ratFunc (n : ℕ) :
    ∃ b : Module.Basis (Spider.CrossinglessMatching (2 * n)) (RatFunc ℚ)
        (invSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) n),
      ∀ a, (b a : (BraidRep.tensorPow (stdModule (Units.mk0 (RatFunc.X : RatFunc ℚ)
          RatFunc.X_ne_zero)) (2 * n)).ι → RatFunc ℚ) =
        graphicalBasis (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) n a :=
  exists_basis_eq_graphicalBasis ratFunc_X_zpow_eq_one n

/-- The vector `v₀ ⊗ v₁ - q v₁ ⊗ v₀`, with the two factors of `v₁ ⊗ v₀ - q v₀ ⊗ v₁` exchanged, is
not invariant when `q² ≠ 1`: it is the invariant vector for the opposite coproduct. -/
theorem exchanged_notMem_invSpace_one (hq : (q : k) ^ 2 ≠ 1) :
    (fun p => ![![0, 1], ![-(q : k), 0]] p.1 p.2.1 :
      (BraidRep.tensorPow (stdModule q) (2 * 1)).ι → k) ∉ invSpace q 1 := by
  intro h
  obtain ⟨hE, -, -⟩ := (mem_ker_inf_iff _ _).1 h
  have h1 := ((tensorSq_E_mulVec_eq_zero_iff _).1 hE).1
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  exact hq (by linear_combination -h1)

/-- The pairing of four points that joins `0` to `2` and `1` to `3` crosses; the vector that
carries `v₁ ⊗ v₀ - q v₀ ⊗ v₁` along its two arcs is not invariant when `q ≠ 1`: the coordinate of
its image under `E` at `v₁ ⊗ v₀ ⊗ v₀ ⊗ v₀` is `q² - q`. -/
theorem crossing_notMem_invSpace_two (hq : (q : k) ≠ 1) :
    (fun p => cupEntry q p.1 p.2.2.1 * cupEntry q p.2.1 p.2.2.2.1 :
      (BraidRep.tensorPow (stdModule q) (2 * 2)).ι → k) ∉ invSpace q 2 := by
  intro h
  obtain ⟨hE, -, -⟩ := (mem_ker_inf_iff _ _).1 h
  have hE' : (tensorFour q).E.mulVec (fun p : (tensorFour q).ι =>
      cupEntry q p.1 p.2.2.1 * cupEntry q p.2.1 p.2.2.2.1) = 0 := hE
  rw [funext_iff] at hE'
  simp only [std_prod_forall, unit_forall, WeightModuleB.K, std_coprod_E_mulVec_zero,
    std_coprod_E_mulVec_one, stdModule_wt_zero, stdModule_wt_one, Matrix.zero_mulVec,
    Pi.zero_apply, add_zero, zpow_zero, Units.val_one, one_mul, zpow_one] at hE'
  obtain ⟨-, ⟨⟨h1, -⟩, -, -⟩, -⟩ := hE'
  simp [cupEntry] at h1
  have h2 : (q : k) * ((q : k) - 1) = 0 := by linear_combination h1
  exact hq (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left q.ne_zero))

/-- For every unit `q`, the combinations of the graphical basis are invariant vectors. -/
theorem span_graphicalBasis_le (q : kˣ) (n : ℕ) :
    Submodule.span k (Set.range (graphicalBasis q n)) ≤ invSpace q n :=
  Submodule.span_le.2 (Set.range_subset_iff.2 (graphicalBasis_mem_invSpace q n))

/-- A vector that is no combination of the graphical basis, for `n = 1`: the vector
`v₀ ⊗ v₁ - q v₁ ⊗ v₀`, with the two factors of `v₁ ⊗ v₀ - q v₀ ⊗ v₁` exchanged, when `q² ≠ 1`. -/
theorem exchanged_notMem_span_graphicalBasis (hq : (q : k) ^ 2 ≠ 1) :
    (fun p => ![![0, 1], ![-(q : k), 0]] p.1 p.2.1 :
      (BraidRep.tensorPow (stdModule q) (2 * 1)).ι → k) ∉
        Submodule.span k (Set.range (graphicalBasis q 1)) :=
  fun h => exchanged_notMem_invSpace_one hq (span_graphicalBasis_le q 1 h)

/-- A vector that is no combination of the graphical basis, for `n = 2`: the vector that carries
`v₁ ⊗ v₀ - q v₀ ⊗ v₁` along the two arcs of the crossing pairing `{0, 2}`, `{1, 3}`, when
`q ≠ 1`. -/
theorem crossing_notMem_span_graphicalBasis (hq : (q : k) ≠ 1) :
    (fun p => cupEntry q p.1 p.2.2.1 * cupEntry q p.2.1 p.2.2.2.1 :
      (BraidRep.tensorPow (stdModule q) (2 * 2)).ι → k) ∉
        Submodule.span k (Set.range (graphicalBasis q 2)) :=
  fun h => crossing_notMem_invSpace_two hq (span_graphicalBasis_le q 2 h)

/-- For every unit `q`, the graphical basis spans a space whose dimension is the number of
crossingless matchings of `2n` points. -/
theorem finrank_span_graphicalBasis (q : kˣ) (n : ℕ) :
    Module.finrank k (Submodule.span k (Set.range (graphicalBasis q n))) =
      Nat.card (Spider.CrossinglessMatching (2 * n)) := by
  have : Finite (Spider.CrossinglessMatching (2 * n)) :=
    Finite.of_injective _ (fun a b h => Spider.CrossinglessMatching.ext h)
  have := Fintype.ofFinite (Spider.CrossinglessMatching (2 * n))
  rw [finrank_span_eq_card (linearIndependent_graphicalBasis q n), Nat.card_eq_fintype_card]

end GraphicalBasisSanity

end QuantumSl2
