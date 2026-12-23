import Canon.RepresentationTheory.Hecke.Cells
import Mathlib.RingTheory.AdjoinRoot

noncomputable section

open LaurentPolynomial Polynomial

namespace HeckeCellsSanity

/-- The Coxeter matrix of type `A₁`. -/
abbrev M₁ : CoxeterMatrix (Fin 1) := CoxeterMatrix.A 1

/-- The Coxeter group of type `A₁`. -/
abbrev W₁ : Type := M₁.Group

/-- The Coxeter system of type `A₁`. -/
abbrev cs₁ : CoxeterSystem M₁ W₁ := M₁.toCoxeterSystem

local notation "s₁" => CoxeterSystem.simple cs₁ 0

lemma s₁_ne_one : s₁ ≠ 1 := by
  intro h
  have h0 := (cs₁).length_eq_zero_iff.mpr h
  rw [(cs₁).length_simple] at h0
  exact one_ne_zero h0

@[simp] lemma s₁_ne_one' : M₁.simple 0 ≠ 1 := s₁_ne_one

@[simp] lemma one_ne_s₁' : 1 ≠ M₁.simple 0 := s₁_ne_one.symm

lemma eq_one_or_eq_s (w : W₁) : w = 1 ∨ w = s₁ := by
  refine (cs₁).simple_induction_left (p := fun w ↦ w = 1 ∨ w = s₁) w (Or.inl rfl) ?_
  intro w i hw
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rcases hw with rfl | rfl
  · exact Or.inr (mul_one _)
  · exact Or.inl ((cs₁).simple_mul_simple_self 0)

open Classical in
/-- The enumeration `0 ↦ 1`, `1 ↦ s` of the rank-one Coxeter group. -/
def e₂ : Fin 2 ≃ W₁ where
  toFun := ![1, s₁]
  invFun w := if w = 1 then 0 else 1
  left_inv i := by fin_cases i <;> simp
  right_inv w := by rcases eq_one_or_eq_s w with rfl | rfl <;> simp

/-- `v + v⁻¹ = v_s + v_s⁻¹` for `L(s) = 1`. -/
def vv : ℤ[T;T⁻¹] := T 1 + T (-1)

/-- The quadratic relation `X(X − (v + v⁻¹))` of `c_s`. -/
def g₁ : (ℤ[T;T⁻¹])[X] := X * (X - Polynomial.C vv)

lemma g₁_monic : g₁.Monic := monic_X.mul (monic_X_sub_C _)

lemma g₁_natDegree : g₁.natDegree = 2 := by
  rw [g₁, monic_X.natDegree_mul (monic_X_sub_C _), natDegree_X, natDegree_X_sub_C]

/-- The rank-one Kazhdan–Lusztig basis `c_1 = 1`, `c_s = X`. -/
def c₁ : Module.Basis W₁ ℤ[T;T⁻¹] (AdjoinRoot g₁) :=
  (AdjoinRoot.powerBasis' g₁_monic).basis.reindex
    ((finCongr (show (AdjoinRoot.powerBasis' g₁_monic).dim = 2 from g₁_natDegree)).trans e₂)

/-- The standard trace of the rank-one Hecke algebra: `τ(c_1) = 1`, `τ(c_s) = v⁻¹`. -/
def τ₁ : AdjoinRoot g₁ →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] := c₁.coord 1 + (T (-1) : ℤ[T;T⁻¹]) • c₁.coord s₁

lemma hc1 : c₁ 1 = 1 := by
  rw [c₁, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  simp [e₂]

lemma hcs_eq : c₁ s₁ = AdjoinRoot.root g₁ := by
  rw [c₁, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  simp [e₂]

lemma hcs : c₁ s₁ * c₁ s₁ = vv • c₁ s₁ := by
  have h : AdjoinRoot.mk g₁ (X * (X - Polynomial.C vv)) = 0 := AdjoinRoot.mk_self
  rw [map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, mul_sub, sub_eq_zero] at h
  rw [hcs_eq, Algebra.smul_def, AdjoinRoot.algebraMap_eq, h, mul_comm]

lemma sc_one_left (y z : W₁) : c₁.structureConst 1 y z = Finsupp.single y 1 z := by
  rw [Module.Basis.structureConst, hc1, one_mul, Module.Basis.repr_self]

lemma sc_one_right (x z : W₁) : c₁.structureConst x 1 z = Finsupp.single x 1 z := by
  rw [Module.Basis.structureConst, hc1, mul_one, Module.Basis.repr_self]

lemma sc_s_s (z : W₁) : c₁.structureConst s₁ s₁ z = vv * Finsupp.single s₁ 1 z := by
  rw [Module.Basis.structureConst, hcs, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    smul_eq_mul]

lemma deg_one : (1 : ℤ[T;T⁻¹]).degree = ((0 : ℤ) : WithBot ℤ) := by
  simpa using LaurentPolynomial.degree_C (R := ℤ) one_ne_zero

lemma deg_vv : vv.degree = ((1 : ℤ) : WithBot ℤ) := by
  show vv.coeff.support.max = _
  apply le_antisymm
  · apply Finset.max_le
    intro m hm
    rw [Finsupp.mem_support_iff] at hm
    have hm' : m = 1 ∨ m = -1 := by
      by_contra hne
      rw [not_or] at hne
      exact hm (by simp [vv, AddMonoidAlgebra.coeff_add, T_apply, Ne.symm hne.1, Ne.symm hne.2])
    rcases hm' with rfl | rfl
    · exact le_rfl
    · exact WithBot.coe_le_coe.mpr (by norm_num)
  · exact Finset.le_max (Finsupp.mem_support_iff.mpr (by simp [vv, AddMonoidAlgebra.coeff_add,
      T_apply]))

lemma not_leftStep_one (w : W₁) : ¬(cs₁).KLLeftStep c₁ 1 w := by
  rintro ⟨i, hi⟩
  have : i = 0 := Subsingleton.elim _ _
  subst this
  apply hi
  rcases eq_one_or_eq_s w with rfl | rfl
  · rw [hc1, mul_one, Module.Basis.repr_self]; simp
  · rw [hcs, map_smul, Module.Basis.repr_self]; simp

lemma not_rightStep_one (w : W₁) : ¬(cs₁).KLRightStep c₁ 1 w := by
  rintro ⟨i, hi⟩
  have : i = 0 := Subsingleton.elim _ _
  subst this
  apply hi
  rcases eq_one_or_eq_s w with rfl | rfl
  · rw [hc1, one_mul, Module.Basis.repr_self]; simp
  · rw [hcs, map_smul, Module.Basis.repr_self]; simp

lemma eq_of_rtg_one {r : W₁ → W₁ → Prop} (hr : ∀ w, ¬r 1 w) {w : W₁}
    (h : Relation.ReflTransGen r 1 w) : w = 1 := by
  rcases h.cases_head with h | ⟨c, hc, -⟩
  · exact h.symm
  · exact absurd hc (hr c)

/-- In rank one, `s ≤L 1` (as `D_s(c_s c_1) = 1 ≠ 0`). -/
theorem klLeftLE_s_one : (cs₁).KLLeftLE c₁ s₁ 1 :=
  Relation.ReflTransGen.single ⟨0, by rw [hc1, mul_one, Module.Basis.repr_self]; simp⟩

/-- In rank one, `1 ≰L s` (no `c_s c_w` has a `c_1`-component). -/
theorem not_klLeftLE_one_s : ¬(cs₁).KLLeftLE c₁ 1 s₁ :=
  fun h ↦ s₁_ne_one (eq_of_rtg_one not_leftStep_one h)

/-- In rank one, `s <L 1`. -/
theorem klLeftLT_s_one : (cs₁).KLLeftLT c₁ s₁ 1 :=
  ⟨klLeftLE_s_one, not_klLeftLE_one_s⟩

/-- In rank one, the left cell of `1` is `{1}`. -/
theorem klLeftCell_one : (cs₁).klLeftCell c₁ 1 = {1} := by
  ext w
  simp only [CoxeterSystem.klLeftCell, AntisymmRel, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    exact eq_of_rtg_one not_leftStep_one h
  · rintro rfl
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- In rank one, the left cell of `s` is `{s}`. -/
theorem klLeftCell_s : (cs₁).klLeftCell c₁ s₁ = {s₁} := by
  ext w
  simp only [CoxeterSystem.klLeftCell, AntisymmRel, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, -⟩
    rcases eq_one_or_eq_s w with rfl | rfl
    · exact absurd h not_klLeftLE_one_s
    · rfl
  · rintro rfl
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- In rank one there are exactly two left cells, `{1}` and `{s}`. -/
theorem klLeftCells_eq : (cs₁).klLeftCells c₁ = {{1}, {s₁}} := by
  ext S
  simp only [CoxeterSystem.klLeftCells, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl⟩
    rcases eq_one_or_eq_s w with rfl | rfl
    · exact Or.inl klLeftCell_one
    · exact Or.inr klLeftCell_s
  · rintro (rfl | rfl)
    · exact ⟨1, klLeftCell_one⟩
    · exact ⟨s₁, klLeftCell_s⟩

/-- In rank one, the two-sided cell of `1` is `{1}`. -/
theorem klTwoSidedCell_one : (cs₁).klTwoSidedCell c₁ 1 = {1} := by
  ext w
  simp only [CoxeterSystem.klTwoSidedCell, AntisymmRel, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    exact eq_of_rtg_one (fun w h ↦ h.elim (not_leftStep_one w) (not_rightStep_one w)) h
  · rintro rfl
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- `a(1) = 0` (Lusztig, Proposition 13.7(a)). -/
theorem lusztigA_one : c₁.lusztigA 1 = 0 := by
  have hS : {n : ℤ | ∀ x y : W₁, (c₁.structureConst x y 1).degree ≤ n} = Set.Ici 0 := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro h
      have h11 := h 1 1
      rw [sc_one_left, Finsupp.single_eq_same, deg_one] at h11
      exact_mod_cast h11
    · intro hn x y
      rcases eq_one_or_eq_s x with rfl | rfl <;> rcases eq_one_or_eq_s y with rfl | rfl <;>
        (first | rw [sc_s_s] | rw [sc_one_left] | rw [sc_one_right]) <;>
        simp [deg_one, hn]
  rw [Module.Basis.lusztigA, hS, csInf_Ici]

/-- `a(s) = a(w₀) = L(w₀) = 1` in rank one (Lusztig, Proposition 13.8). -/
theorem lusztigA_s : c₁.lusztigA s₁ = 1 := by
  have hS : {n : ℤ | ∀ x y : W₁, (c₁.structureConst x y s₁).degree ≤ n} = Set.Ici 1 := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro h
      have hss := h s₁ s₁
      rw [sc_s_s, Finsupp.single_eq_same, mul_one, deg_vv] at hss
      exact_mod_cast hss
    · intro hn x y
      have hn0 : 0 ≤ n := by omega
      rcases eq_one_or_eq_s x with rfl | rfl <;> rcases eq_one_or_eq_s y with rfl | rfl <;>
        (first | rw [sc_s_s] | rw [sc_one_left] | rw [sc_one_right]) <;>
        simp [deg_one, deg_vv, hn, hn0]
  rw [Module.Basis.lusztigA, hS, csInf_Ici]

lemma τ₁_one : τ₁ (c₁ 1) = 1 := by
  simp [τ₁, Module.Basis.coord_apply]

lemma τ₁_s : τ₁ (c₁ s₁) = T (-1) := by
  simp [τ₁, Module.Basis.coord_apply]

/-- `Δ(1) = 0` (Lusztig §14.1). -/
theorem lusztigDelta_one : c₁.lusztigDelta τ₁ 1 = 0 := by
  rw [Module.Basis.lusztigDelta, τ₁_one, deg_one, WithBot.unbotD_coe, neg_zero]

/-- `Δ(s) = 1 = L(s)` in rank one, as `p_{1,s} = v⁻¹`. -/
theorem lusztigDelta_s : c₁.lusztigDelta τ₁ s₁ = 1 := by
  rw [Module.Basis.lusztigDelta, τ₁_s, degree_T, WithBot.unbotD_coe, neg_neg]

/-- `n_s = 1`: the leading coefficient of `p_{1,s} = v⁻¹`. -/
theorem lusztigDeltaCoeff_s : c₁.lusztigDeltaCoeff τ₁ s₁ = 1 := by
  rw [Module.Basis.lusztigDeltaCoeff, lusztigDelta_s, τ₁_s, T_apply, if_pos rfl]

/-- `γ_{1,1,1} = 1` (from `h_{1,1,1} = 1`, `a(1) = 0`). -/
theorem lusztigGamma_one_one_one : c₁.lusztigGamma 1 1 1 = 1 := by
  rw [Module.Basis.lusztigGamma, inv_one, lusztigA_one, sc_one_left, Finsupp.single_eq_same,
    ← T_zero, T_apply, if_pos rfl]

/-- `γ_{s,s,s} = 1`: the coefficient of `v^{a(s)} = v` in `h_{s,s,s} = v + v⁻¹`. -/
theorem lusztigGamma_s_s_s : c₁.lusztigGamma s₁ s₁ s₁ = 1 := by
  rw [Module.Basis.lusztigGamma, (cs₁).inv_simple, lusztigA_s, sc_s_s, Finsupp.single_eq_same,
    mul_one]
  simp [vv, AddMonoidAlgebra.coeff_add, T_apply]

/-- `γ_{1,s,s} = 0`: `h_{1,s,s} = 1` has degree `0 < a(s) = 1`, so it has no `v^{a(s)}` term. -/
theorem lusztigGamma_one_s_s : c₁.lusztigGamma 1 s₁ s₁ = 0 := by
  rw [Module.Basis.lusztigGamma, (cs₁).inv_simple, lusztigA_s, sc_one_left,
    Finsupp.single_eq_same, ← T_zero, T_apply, if_neg (by norm_num)]

end HeckeCellsSanity
