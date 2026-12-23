import Canon.TensorCat.TopologicalTMatrix
import Canon.Lemmas.TensorCat.ModularCongruence
import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.VecG.CyclicThree
import Canon.Lemmas.TensorCat.VecG.Semion

/-!
# Tests for the T-matrix of a modular category

`TensorCat.topologicalTMatrix k θ` is computed on

* the semion category, a modular category with the two labels `1` and `s`: the T-matrix is
  `diag (1, i)`, of order four, and is not the matrix `diag (1, -i)` of the inverse twists;
* the graded vector spaces of `ℤ/3` over `ℤ/7` with braiding `2 ^ (x y)`, a modular category
  with three labels: the T-matrix is `diag (2 ^ (x ^ 2)) = diag (1, 2, 2)`;
* super vector spaces, which are pre-modular and not modular: the fermion has the twist `-1`,
  and the value is the default, the zero matrix.

The general tests, in a modular category: the matrix is the T-matrix `TensorCat.twistMatrix` of
Rowell and Wang; its entries are `δ_{ab} θ_a`; over an algebraically closed field the twist acts
on every simple object `X` by the diagonal entry at the class of `X`, whichever simple object
of the class is taken, and a scalar by which the twist acts on `X` is that entry; the entry at
the unit label is `1`, and dual labels have the same entry; the T-matrix is inverse to the
T-matrix of EGNO; with the S-matrix `S` of Rowell and Wang, `(S T)³ = τ⁺ S²`; and in
characteristic zero the T-matrix has finite order (Vafa).
-/

namespace TensorCat

namespace TopologicalTMatrixSanity

universe w v u

open CategoryTheory MonoidalCategory Matrix

/-! ### The entries -/

section Entries

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [DecidableEq (SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- In a modular category the T-matrix is the matrix `TensorCat.twistMatrix`, the T-matrix of
Rowell and Wang. -/
theorem topologicalTMatrix_eq_twistMatrix (h : IsModular k θ) :
    topologicalTMatrix k θ = twistMatrix k θ := by
  rw [topologicalTMatrix, if_pos h]
  refine congrArg Matrix.diagonal (funext fun a => ?_)
  exact if_pos h.1.2

/-- Outside the domain of the source, for a twist that does not make the category modular, the
value is the zero matrix. -/
theorem topologicalTMatrix_eq_zero (h : ¬ IsModular k θ) : topologicalTMatrix k θ = 0 :=
  if_neg h

/-- The entries are `T_{ab} = δ_{ab} θ_a`, with `θ_a` the scalar of the twist on the chosen
simple object of the label `a`. -/
theorem topologicalTMatrix_apply (h : IsModular k θ) (a b : SimpleClass C) :
    topologicalTMatrix k θ a b = if a = b then twistScalar k θ a.out else 0 := by
  rw [topologicalTMatrix_eq_twistMatrix k h]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    exact twistMatrix_apply_self k θ a
  · rw [if_neg hab]
    exact twistMatrix_apply_ne k θ hab

/-- **The twist of a label does not depend on the representative.**  In a modular category
over an algebraically closed field the twist acts on every simple object `X` by the diagonal
entry of the T-matrix at the class of `X`. -/
theorem topologicalTMatrix_smul_id [IsAlgClosed k] (h : IsModular k θ) (X : C) [Simple X] :
    topologicalTMatrix k θ (SimpleClass.mk X) (SimpleClass.mk X) • 𝟙 X = θ.hom.app X := by
  have := h.1.1
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  rw [topologicalTMatrix_apply k h, if_pos rfl, twistScalar_eq_of_iso k θ e]
  exact twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k X)

/-- The scalar is determined by the twist: in a modular category, if the twist of a simple
object `X` is `c • 𝟙 X`, then the diagonal entry of the T-matrix at the class of `X` is `c`. -/
theorem topologicalTMatrix_eq_of_smul_id_eq (h : IsModular k θ) (X : C) [Simple X] {c : k}
    (hc : c • 𝟙 X = θ.hom.app X) :
    topologicalTMatrix k θ (SimpleClass.mk X) (SimpleClass.mk X) = c := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  rw [topologicalTMatrix_apply k h, if_pos rfl, twistScalar_eq_of_iso k θ e, twistScalar, ← hc]
  exact endScalar_smul_id k (id_nonzero X) c

/-- The topological twist of the unit label of a modular category is `1`. -/
theorem topologicalTMatrix_unit [IsFusion k C] (h : IsModular k θ) :
    topologicalTMatrix k θ (SimpleClass.unit k C) (SimpleClass.unit k C) = 1 := by
  rw [topologicalTMatrix_apply k h, if_pos rfl]
  exact h.1.2.1.twistScalar_unit_out k

/-- In a modular category over an algebraically closed field a label and its dual label have
the same topological twist. -/
theorem topologicalTMatrix_dual [IsAlgClosed k] [IsFusion k C] (h : IsModular k θ)
    (a : SimpleClass C) :
    topologicalTMatrix k θ (SimpleClass.dual k a) (SimpleClass.dual k a) =
      topologicalTMatrix k θ a a := by
  rw [topologicalTMatrix_apply k h, topologicalTMatrix_apply k h, if_pos rfl, if_pos rfl]
  exact h.1.2.twistScalar_dual_out k a

variable [Fintype (SimpleClass C)]

/-- In a modular category over an algebraically closed field the T-matrix is invertible: its
inverse is the T-matrix of EGNO, the diagonal matrix of the inverse twists. -/
theorem topologicalTMatrix_mul_tMatrix [IsAlgClosed k] (h : IsModular k θ) :
    topologicalTMatrix k θ * tMatrix k θ = 1 := by
  have := h.1.1
  rw [topologicalTMatrix_eq_twistMatrix k h]
  exact twistMatrix_mul_tMatrix k θ (twistScalar_out_ne_zero k θ)

/-- **The relation of the modular group.**  In a modular category over an algebraically closed
field, with the S-matrix `S_{a, b} = Tr(c_{b, a^*} ∘ c_{a^*, b})` of Rowell and Wang and the
Gauss sum `τ⁺` of the twists, `(S T)³ = τ⁺ S²`. -/
theorem dualSMatrix_mul_topologicalTMatrix_pow_three [IsAlgClosed k] (h : IsModular k θ) :
    (dualSMatrix k θ * topologicalTMatrix k θ) ^ 3 = gaussSum k θ 1 • dualSMatrix k θ ^ 2 := by
  rw [topologicalTMatrix_eq_twistMatrix k h]
  exact h.dualSMatrix_mul_twistMatrix_pow_three k

/-- **Vafa's theorem.**  In a modular category over an algebraically closed field of
characteristic zero the T-matrix has finite order. -/
theorem isOfFinOrder_topologicalTMatrix [IsAlgClosed k] [CharZero k] (h : IsModular k θ) :
    IsOfFinOrder (topologicalTMatrix k θ) := by
  rw [topologicalTMatrix_eq_twistMatrix k h]
  exact h.isOfFinOrder_diagonal_twistScalar k

end Entries

/-! ### The semion category -/

section Semion

open scoped Classical

/-- **The semion.**  The T-matrix of the semion category is `diag (1, i)`: the topological
twists are `1` for the unit label and `i` for the semion. -/
theorem topologicalTMatrix_semion (g h : Multiplicative (ZMod 2)) :
    topologicalTMatrix ℂ (VecG.twist VecG.semion) (VecG.semionClass g) (VecG.semionClass h) =
      if g = h then (if g = VecG.genTwo then Complex.I else 1) else 0 := by
  rw [topologicalTMatrix_apply ℂ VecG.isModular_semion]
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl, if_pos rfl, VecG.twistScalar_semionClass]
  · rw [if_neg hgh, if_neg fun h' => hgh (VecG.semionClass_injective h')]

/-- The T-matrix of the semion category is not the T-matrix of EGNO, whose entry at the semion
is `-i`. -/
theorem topologicalTMatrix_semion_ne_tMatrix :
    topologicalTMatrix ℂ (VecG.twist VecG.semion) ≠ tMatrix ℂ (VecG.twist VecG.semion) := by
  intro h
  have h1 := congrFun (congrFun h (VecG.semionClass VecG.genTwo)) (VecG.semionClass VecG.genTwo)
  rw [topologicalTMatrix_semion, if_pos rfl, if_pos rfl, tMatrix, Matrix.diagonal_apply_eq,
    VecG.twistScalar_semionClass, if_pos rfl, Complex.inv_I] at h1
  have h2 := congrArg Complex.im h1
  norm_num at h2

attribute [local instance] VecG.fintypeSemionClass

/-- The T-matrix of the semion category has order four. -/
theorem orderOf_topologicalTMatrix_semion :
    orderOf (topologicalTMatrix ℂ (VecG.twist VecG.semion)) = 4 := by
  have key : ∀ n : ℕ, topologicalTMatrix ℂ (VecG.twist VecG.semion) ^ n = 1 ↔
      Complex.I ^ n = 1 := by
    intro n
    rw [topologicalTMatrix_eq_twistMatrix ℂ VecG.isModular_semion, twistMatrix_pow_eq_one_iff]
    constructor
    · intro h
      have := h (VecG.semionClass VecG.genTwo)
      rwa [VecG.twistScalar_semionClass, if_pos rfl] at this
    · intro h a
      obtain ⟨g, rfl⟩ := VecG.semionClass_surjective a
      rw [VecG.twistScalar_semionClass]
      split_ifs
      · exact h
      · exact one_pow n
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨(key 4).mpr Complex.I_pow_four, fun m hm hm0 => ?_⟩
  rw [Ne, key]
  interval_cases m
  · simp [Complex.ext_iff]
  · rw [Complex.I_sq]
    norm_num
  · rw [pow_succ, Complex.I_sq]
    simp [Complex.ext_iff]

end Semion

/-! ### Graded vector spaces of `ℤ/3` over `ℤ/7` -/

section CyclicThree

open scoped Classical

attribute [local instance] Pointed.fact_prime_seven

/-- **Graded vector spaces of `ℤ/3`** over `ℤ/7` with braiding `2 ^ (x y)`: the T-matrix is
`diag (2 ^ (x ^ 2))`, relabelled by `ℤ/3`. -/
theorem topologicalTMatrix_cyclicThree :
    topologicalTMatrix (ZMod 7) (VecG.twist VecG.cyclicThree) =
      (Matrix.diagonal fun x : ZMod 3 => (2 : ZMod 7) ^ (x * x).val).submatrix
        VecG.classEquivThree VecG.classEquivThree := by
  rw [topologicalTMatrix_eq_twistMatrix (ZMod 7) VecG.isModular_cyclicThree]
  exact VecG.diagonal_twistScalar_cyclicThree

end CyclicThree

/-! ### Super vector spaces -/

section Fermion

open scoped Classical

/-- **Super vector spaces** are pre-modular and not modular: the fermion has the topological
twist `-1`, and the value of the T-matrix is the default, the zero matrix. -/
theorem topologicalTMatrix_fermion :
    ¬ IsModular ℂ (VecG.twist VecG.fermion) ∧
      SimpleClass.twist ℂ (VecG.twist VecG.fermion)
        (VecG.simpleClassEquiv ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.fermion)
          VecG.genTwo) = -1 ∧
      topologicalTMatrix ℂ (VecG.twist VecG.fermion) = 0 := by
  refine ⟨VecG.not_isModular_fermion, ?_,
    topologicalTMatrix_eq_zero ℂ VecG.not_isModular_fermion⟩
  rw [SimpleClass.twist, if_pos (VecG.isRibbon_twist _), twistScalar, VecG.endScalar_twist_out,
    VecG.fermion_braid,
    if_pos ⟨rfl, rfl⟩]
  simp

end Fermion

end TopologicalTMatrixSanity

end TensorCat
