import Canon.RepresentationTheory.Hecke.Distinguished
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.RingTheory.AdjoinRoot

noncomputable section

open LaurentPolynomial Polynomial

namespace HeckeDistinguishedSanity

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

/-- `a(1) = 0` (Lusztig, Proposition 13.7(a)). -/
lemma lusztigA_one : c₁.lusztigA 1 = 0 := by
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
lemma lusztigA_s : c₁.lusztigA s₁ = 1 := by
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
lemma lusztigDelta_one : c₁.lusztigDelta τ₁ 1 = 0 := by
  rw [Module.Basis.lusztigDelta, τ₁_one, deg_one, WithBot.unbotD_coe, neg_zero]

/-- `Δ(s) = 1 = L(s)` in rank one, as `p_{1,s} = v⁻¹`. -/
lemma lusztigDelta_s : c₁.lusztigDelta τ₁ s₁ = 1 := by
  rw [Module.Basis.lusztigDelta, τ₁_s, degree_T, WithBot.unbotD_coe, neg_neg]

/-- `1 ∈ D`, since `a(1) = Δ(1) = 0` (rank one, Kazhdan–Lusztig basis). -/
theorem one_mem_distinguishedInvolutions_A₁ : (1 : W₁) ∈ c₁.distinguishedInvolutions τ₁ := by
  rw [Module.Basis.mem_distinguishedInvolutions, lusztigA_one, lusztigDelta_one]

/-- In rank one `D = W`: besides `1`, also `s ∈ D`, as `a(s) = Δ(s) = 1`. -/
theorem distinguishedInvolutions_A₁ : c₁.distinguishedInvolutions τ₁ = Set.univ := by
  ext w
  simp only [Set.mem_univ, iff_true]
  rcases eq_one_or_eq_s w with rfl | rfl
  · exact one_mem_distinguishedInvolutions_A₁
  · rw [Module.Basis.mem_distinguishedInvolutions, lusztigA_s, lusztigDelta_s]

/-- `d_x = x` whenever `x ∈ D` (for every Coxeter system, basis and trace). -/
theorem distinguishedInvolution_eq_self {B W H : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)
    (τ : H →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) {x : W} (hx : x ∈ c.distinguishedInvolutions τ) :
    cs.distinguishedInvolution c τ x = x := by
  have hxx : cs.IsDistinguishedInvolutionOf c τ x x :=
    ⟨hx, show AntisymmRel _ x x from ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩⟩
  rw [CoxeterSystem.distinguishedInvolution]
  split_ifs with h
  · exact h.unique h.exists.choose_spec hxx
  · rfl

/-- The Coxeter matrix of type `I₂(2) = A₁ × A₁`. -/
abbrev MK : CoxeterMatrix (Fin 2) := CoxeterMatrix.I 0

/-- The Klein four-group as the Coxeter group of type `I₂(2)`. -/
abbrev WK : Type := MK.Group

/-- The Coxeter system of type `I₂(2)`. -/
abbrev csK : CoxeterSystem MK WK := MK.toCoxeterSystem

local notation "sK" => CoxeterSystem.simple csK 0
local notation "tK" => CoxeterSystem.simple csK 1

/-- The group `(ℤ/2)²`, written multiplicatively. -/
abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- The images `s ↦ (1, 0)`, `t ↦ (0, 1)` of the simple reflections in `(ℤ/2)²`. -/
def genK : Fin 2 → V4 := ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]

lemma genK_liftable : MK.IsLiftable genK := by
  intro i i'
  fin_cases i <;> fin_cases i' <;> decide

/-- The isomorphism `W ≅ (ℤ/2)²`. -/
def φK : WK →* V4 := csK.lift ⟨genK, genK_liftable⟩

lemma φK_s : φK sK = Multiplicative.ofAdd (1, 0) := csK.lift_apply_simple genK_liftable 0

lemma φK_t : φK tK = Multiplicative.ofAdd (0, 1) := csK.lift_apply_simple genK_liftable 1

lemma tK_sK : tK * sK = sK * tK := by
  have h : (sK * tK) ^ 2 = 1 := csK.simple_mul_simple_pow 0 1
  rw [pow_two, mul_eq_one_iff_eq_inv, mul_inv_rev, csK.inv_simple, csK.inv_simple] at h
  exact h.symm

lemma mem_four (w : WK) : w = 1 ∨ w = sK ∨ w = tK ∨ w = sK * tK := by
  refine csK.simple_induction_left (p := fun w ↦ w = 1 ∨ w = sK ∨ w = tK ∨ w = sK * tK) w
    (Or.inl rfl) ?_
  intro w i hw
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl | rfl <;>
    rcases hw with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (mul_one _))
  · exact Or.inl (csK.simple_mul_simple_self 0)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl (csK.simple_mul_simple_cancel_left 0)))
  · exact Or.inr (Or.inr (Or.inl (mul_one _)))
  · exact Or.inr (Or.inr (Or.inr tK_sK))
  · exact Or.inl (csK.simple_mul_simple_self 1)
  · refine Or.inr (Or.inl ?_)
    rw [← mul_assoc, tK_sK, mul_assoc, csK.simple_mul_simple_self, mul_one]

lemma φK_injective : Function.Injective φK := by
  intro w w' h
  rcases mem_four w with rfl | rfl | rfl | rfl <;> rcases mem_four w' with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; revert h; simp only [map_one, map_mul, φK_s, φK_t]; decide)

lemma φK_surjective : Function.Surjective φK := by
  intro p
  rcases (show ∀ q : V4, q = 1 ∨ q = Multiplicative.ofAdd (1, 0) ∨
      q = Multiplicative.ofAdd (0, 1) ∨ q = Multiplicative.ofAdd (1, 1) by decide) p
    with rfl | rfl | rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨sK, φK_s⟩
  · exact ⟨tK, φK_t⟩
  · exact ⟨sK * tK, by rw [map_mul, φK_s, φK_t]; decide⟩

/-- The enumeration `W ≃ (ℤ/2)²`, `1 ↦ (0, 0)`, `s ↦ (1, 0)`, `t ↦ (0, 1)`, `st ↦ (1, 1)`. -/
def eK : WK ≃ ZMod 2 × ZMod 2 :=
  (Equiv.ofBijective φK ⟨φK_injective, φK_surjective⟩).trans Multiplicative.toAdd

lemma eK_one : eK 1 = (0, 0) := by
  show Multiplicative.toAdd (φK 1) = _
  rw [map_one]; rfl

lemma eK_s : eK sK = (1, 0) := by
  show Multiplicative.toAdd (φK sK) = _
  rw [φK_s]; rfl

lemma eK_t : eK tK = (0, 1) := by
  show Multiplicative.toAdd (φK tK) = _
  rw [φK_t]; rfl

/-- The matrix-unit basis `c_w = E_{eK w}` of `M₂(ℤ[v, v⁻¹])`, indexed by the Klein group. -/
def cK : Module.Basis WK ℤ[T;T⁻¹] (Matrix (ZMod 2) (ZMod 2) ℤ[T;T⁻¹]) :=
  (Matrix.stdBasis ℤ[T;T⁻¹] (ZMod 2) (ZMod 2)).reindex eK.symm

lemma cK_apply (w : WK) : cK w = Matrix.single (eK w).1 (eK w).2 1 := by
  rw [cK, Module.Basis.reindex_apply, Equiv.symm_symm, ← Matrix.stdBasis_eq_single]

lemma cK_mul (x y : WK) : cK x * cK y =
    if (eK x).2 = (eK y).1 then cK (eK.symm ((eK x).1, (eK y).2)) else 0 := by
  rw [cK_apply, cK_apply]
  split_ifs with h
  · rw [h, Matrix.single_mul_single_same, one_mul, cK_apply, Equiv.apply_symm_apply]
  · simp [h]

lemma repr_cK_mul (x y z : WK) (h1 : (eK x).2 = (eK y).1) (h2 : eK z = ((eK x).1, (eK y).2)) :
    cK.repr (cK x * cK y) z ≠ 0 := by
  rw [cK_mul, if_pos h1, ← h2, Equiv.symm_apply_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]
  exact one_ne_zero

lemma scK (x y z : WK) : cK.structureConst x y z = 0 ∨ cK.structureConst x y z = 1 := by
  classical
  rw [Module.Basis.structureConst, cK_mul]
  split_ifs
  · rw [Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [map_zero, Finsupp.zero_apply]
    exact Or.inl rfl

lemma scK_witness (z : WK) :
    cK.structureConst (eK.symm ((eK z).1, 0)) (eK.symm (0, (eK z).2)) z = 1 := by
  simp [Module.Basis.structureConst, cK_mul]

lemma lusztigA_K (z : WK) : cK.lusztigA z = 0 := by
  have hS : {n : ℤ | ∀ x y : WK, (cK.structureConst x y z).degree ≤ n} = Set.Ici 0 := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro h
      have h1 := h (eK.symm ((eK z).1, 0)) (eK.symm (0, (eK z).2))
      rw [scK_witness, deg_one] at h1
      exact_mod_cast h1
    · intro hn x y
      rcases scK x y z with h | h <;> rw [h]
      · rw [LaurentPolynomial.degree_zero]
        exact bot_le
      · rw [deg_one]
        exact_mod_cast hn
  rw [Module.Basis.lusztigA, hS, csInf_Ici]

/-- The form `τ(E_ii) = 1`, `τ(E_ij) = v⁻¹` (`i ≠ j`) on `M₂(ℤ[v, v⁻¹])`. -/
def τK : Matrix (ZMod 2) (ZMod 2) ℤ[T;T⁻¹] →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  cK.constr ℤ[T;T⁻¹] fun w ↦ if (eK w).1 = (eK w).2 then 1 else T (-1)

lemma lusztigDelta_K (w : WK) :
    cK.lusztigDelta τK w = if (eK w).1 = (eK w).2 then 0 else 1 := by
  rw [Module.Basis.lusztigDelta, τK, Module.Basis.constr_basis]
  split_ifs
  · rw [deg_one, WithBot.unbotD_coe, neg_zero]
  · rw [degree_T, WithBot.unbotD_coe, neg_neg]

lemma mem_D_K (w : WK) : w ∈ cK.distinguishedInvolutions τK ↔ (eK w).1 = (eK w).2 := by
  rw [Module.Basis.mem_distinguishedInvolutions, lusztigA_K, lusztigDelta_K]
  split_ifs with h <;> simp [h]

lemma leftLE_K {w w' : WK} (h : csK.KLLeftLE cK w w') : (eK w).2 = (eK w').2 := by
  classical
  unfold CoxeterSystem.KLLeftLE at h
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    refine ih.trans ?_
    obtain ⟨i, hi⟩ := hbc
    rw [cK_mul] at hi
    split_ifs at hi
    · rw [Module.Basis.repr_self, Finsupp.single_apply] at hi
      split_ifs at hi with he
      · rw [← he, Equiv.apply_symm_apply]
      · exact absurd rfl hi
    · simp at hi

/-- Non-instance: `s ∉ D` in the Klein test algebra, since `a(s) = 0` but `Δ(s) = 1`
(`τ(c_s) = v⁻¹`); so `D` is not the set of involutions, nor `{z | a(z) ≤ Δ(z)}`. -/
theorem s_not_mem_distinguishedInvolutions_klein : sK ∉ cK.distinguishedInvolutions τK := by
  rw [Module.Basis.mem_distinguishedInvolutions, lusztigA_K, lusztigDelta_K, eK_s]
  decide

/-- In the Klein test algebra `d_s = 1`: the left cell of `s` is `{1, s}` (a column of matrix
units) and meets `D = {1, st}` only in `1` (the right cell `{s, st}` would give `st`). -/
theorem distinguishedInvolution_s_klein : csK.distinguishedInvolution cK τK sK = 1 := by
  have hd : csK.IsDistinguishedInvolutionOf cK τK sK 1 := by
    refine ⟨?_, ?_⟩
    · rw [mem_D_K, eK_one]
    · show AntisymmRel (csK.KLLeftLE cK) 1 sK
      refine ⟨Relation.ReflTransGen.single ⟨1, ?_⟩, Relation.ReflTransGen.single ⟨0, ?_⟩⟩
      · exact repr_cK_mul _ _ _ (by rw [eK_t, eK_s]) (by rw [eK_one, eK_t, eK_s])
      · exact repr_cK_mul _ _ _ (by rw [eK_s, eK_one]) (by rw [eK_s, eK_one])
  have hu : ∀ d, csK.IsDistinguishedInvolutionOf cK τK sK d → d = 1 := by
    rintro d ⟨hD, hL⟩
    obtain ⟨hL1, -⟩ := hL
    rw [mem_D_K] at hD
    have h2 : (eK d).2 = 0 := by rw [leftLE_K hL1, eK_s]
    have h : eK d = (0, 0) := Prod.ext (hD.trans h2) h2
    exact eK.injective (h.trans eK_one.symm)
  have h : ∃! d, csK.IsDistinguishedInvolutionOf cK τK sK d := ⟨1, hd, hu⟩
  rw [CoxeterSystem.distinguishedInvolution, dif_pos h]
  exact hu _ h.exists.choose_spec

end HeckeDistinguishedSanity
