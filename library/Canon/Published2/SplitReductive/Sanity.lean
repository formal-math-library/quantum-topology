import Canon.Lemmas.Links2.Lie.SplitReductive
import Canon.Lie.Reductive.Sanity
import Canon.Lie.SplitSemisimple
import Canon.Published2.SplitReductive

/-!
# Tests for split reductive Lie algebras

* Over an algebraically closed field every Cartan subalgebra of a reductive Lie algebra is
  splitting. The split semisimple Lie algebras of `LieAlgebra.IsSplitSemisimpleWith` are split
  reductive.
* The Cartan subalgebra is abelian, is its own centraliser and acts by diagonalizable endomorphisms.
* An abelian Lie algebra is split by itself; `gl₂`, `gl(n, ℂ)` and `sl₂` are split by their diagonal
  matrices.
* What fails: the skew-symmetric matrices, a Cartan subalgebra of the real Lie algebra `sl₂` that is
  not splitting; the upper triangular matrices of trace zero, which are not reductive; the zero
  subalgebra of `sl₂`, which is not a Cartan subalgebra.
-/

namespace Published2.SplitReductiveSanity

open LieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

section General

variable {k g : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g] {h : LieSubalgebra k g}

/-- Over an algebraically closed field every Cartan subalgebra is splitting. -/
theorem isSplitReductive_iff_of_isAlgClosed [IsAlgClosed k] :
    IsSplitReductive h ↔ IsReductive k g ∧ h.IsCartanSubalgebra := by
  refine ⟨fun S => ⟨S.1, S.2⟩, fun ⟨h1, h2⟩ => ?_⟩
  have := h1.1
  exact ⟨h1, h2, inferInstance⟩

/-- A split semisimple Lie algebra with Chevalley generators is split reductive. -/
theorem isSplitReductive_of_isSplitSemisimpleWith {ι : Type*} [Finite ι] [Module.Finite k g]
    {b : Basis ι h} {C : QuantumGroup.CartanDatum ι} (S : IsSplitSemisimpleWith b C) :
    IsSplitReductive h :=
  have := S.isKilling
  ⟨isReductive_of_isKilling, S.isCartanSubalgebra, S.isTriangularizable⟩

/-- The Cartan subalgebra is abelian. -/
theorem lie_eq_zero (S : IsSplitReductive h) {x y : g} (hx : x ∈ h) (hy : y ∈ h) : ⁅x, y⁆ = 0 :=
  S.lie_eq_zero hx hy

/-- The Cartan subalgebra is its own centraliser. -/
theorem mem_iff_forall_lie_eq_zero (S : IsSplitReductive h) (x : g) :
    x ∈ h ↔ ∀ y ∈ h, ⁅x, y⁆ = 0 :=
  ⟨fun hx _ hy => S.lie_eq_zero hx hy, mem_of_forall_lie_eq_zero S.isCartanSubalgebra⟩

/-- The elements of the Cartan subalgebra act by diagonalizable endomorphisms. -/
theorem iSup_eigenspace_eq_top (S : IsSplitReductive h) {x : g} (hx : x ∈ h) :
    ⨆ μ, (ad k g x).eigenspace μ = ⊤ :=
  S.iSup_eigenspace_eq_top hx

/-- An abelian Lie algebra of finite dimension is split by itself and by no smaller subalgebra. -/
theorem isSplitReductive_iff_of_isLieAbelian [Module.Finite k g] [IsLieAbelian g] :
    IsSplitReductive h ↔ h = ⊤ := by
  constructor
  · refine fun S => eq_top_iff.2 fun x _ => mem_of_mem_center S.isCartanSubalgebra ?_
    exact (LieModule.mem_maxTrivSubmodule k g g x).2 fun y => trivial_lie_zero g g y x
  · rintro rfl
    refine ⟨isReductive_of_isLieAbelian, inferInstance, ⟨fun x => eq_top_iff.2 fun v _ => ?_⟩⟩
    refine Submodule.mem_iSup_of_mem 0 ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩)
    rw [pow_one, zero_smul, sub_zero]
    exact trivial_lie_zero g g x v

end General

section Diagonal

variable (K : Type*) [Field K] (n : ℕ)

/-- The Lie algebra of diagonal matrices. -/
def diagonal : LieSubalgebra K (Matrix (Fin n) (Fin n) K) where
  carrier := {x | ∀ i j, i ≠ j → x i j = 0}
  add_mem' hx hy i j h := by rw [Matrix.add_apply, hx i j h, hy i j h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c x hx i j h := by rw [Matrix.smul_apply, hx i j h, smul_zero]
  lie_mem' {x y} hx hy i j h := by
    have h1 (a b : Matrix (Fin n) (Fin n) K) (ha : ∀ i j, i ≠ j → a i j = 0)
        (hb : ∀ i j, i ≠ j → b i j = 0) : (a * b) i j = 0 := by
      refine (Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun l _ => ?_)
      rcases eq_or_ne i l with rfl | hl
      · rw [hb _ _ h, mul_zero]
      · rw [ha _ _ hl, zero_mul]
    rw [Ring.lie_def, Matrix.sub_apply, h1 x y hx hy, h1 y x hy hx, sub_zero]

/-- The bracket with a diagonal matrix multiplies the entry `(i, j)` by `dᵢ - dⱼ`. -/
theorem lie_apply {d : Matrix (Fin n) (Fin n) K} (hd : d ∈ diagonal K n)
    (x : Matrix (Fin n) (Fin n) K) (i j : Fin n) : ⁅d, x⁆ i j = (d i i - d j j) * x i j := by
  have h1 : d = Matrix.diagonal fun i => d i i := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ h, hd i j h]
  rw [Ring.lie_def, Matrix.sub_apply]
  conv_lhs => rw [h1]
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- The diagonal matrices are a Cartan subalgebra of the Lie algebra of all matrices. -/
theorem isCartanSubalgebra_diagonal : (diagonal K n).IsCartanSubalgebra := by
  have hab : IsLieAbelian (diagonal K n) := ⟨fun x y => Subtype.ext (Matrix.ext fun i j => by
    change ⁅x.1, y.1⁆ i j = 0
    rw [lie_apply K n x.2]
    rcases eq_or_ne i j with rfl | h
    · rw [sub_self, zero_mul]
    · rw [y.2 i j h, mul_zero])⟩
  refine ⟨inferInstance, le_antisymm (fun x hx i j h => ?_) (LieSubalgebra.le_normalizer _)⟩
  have hi : Matrix.single i i 1 ∈ diagonal K n := fun a b hab => by
    rw [Matrix.single_apply, if_neg fun hc => hab (hc.1.symm.trans hc.2)]
  have h1 := (LieSubalgebra.mem_normalizer_iff' _ x).1 hx _ hi i j h
  rwa [lie_apply K n hi, Matrix.single_apply_same, Matrix.single_apply, if_neg fun hc => h hc.1,
    sub_zero, one_mul] at h1

/-- The diagonal matrices act by diagonalizable endomorphisms. -/
theorem isTriangularizable_diagonal :
    LieModule.IsTriangularizable K (diagonal K n) (Matrix (Fin n) (Fin n) K) := by
  refine ⟨fun d => eq_top_iff.2 fun x _ => ?_⟩
  rw [Matrix.matrix_eq_sum_single x]
  refine sum_mem fun i _ => sum_mem fun j _ => Submodule.mem_iSup_of_mem (d.1 i i - d.1 j j) ?_
  refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, sub_eq_zero]
  ext a b
  refine (lie_apply K n d.2 _ a b).trans ?_
  rw [LinearMap.smul_apply, Module.End.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  split_ifs with h
  · rw [h.1, h.2]
  · rw [mul_zero, mul_zero]

/-- The Lie algebra `gl₂` over any field of characteristic zero is split by the diagonal
matrices. -/
theorem isSplitReductive_diagonal_two [CharZero K] : IsSplitReductive (diagonal K 2) :=
  ⟨isReductive_matrix_two K, isCartanSubalgebra_diagonal K 2, isTriangularizable_diagonal K 2⟩

/-- The Lie algebra `gl(n, ℂ)` is split by the diagonal matrices. -/
theorem isSplitReductive_diagonal_complex : IsSplitReductive (diagonal ℂ n) :=
  ⟨isReductive_matrix_complex n, isCartanSubalgebra_diagonal ℂ n, isTriangularizable_diagonal ℂ n⟩

/-- The Lie algebra `sl₂` is split by its diagonal matrices. -/
theorem isSplitReductive_sl_two [CharZero K] : IsSplitReductive (Sl2Chevalley.cartan K) :=
  ⟨isReductive_sl_two K, inferInstance, inferInstance⟩

end Diagonal

section Failing

open SpecialLinear Orthogonal

/-- The matrix `J` with `J² = -1`. -/
def rotation : sl (Fin 2) ℝ := ⟨!![0, -1; 1, 0], by simp [sl, Matrix.trace_fin_two]⟩

theorem rotation_mem : rotation ∈ (so (Fin 2) ℝ).comap (sl (Fin 2) ℝ).incl := by
  change rotation.1 ∈ so (Fin 2) ℝ
  rw [mem_so]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

/-- The entries of a skew-symmetric matrix. -/
theorem mem_iff (x : sl (Fin 2) ℝ) : x ∈ (so (Fin 2) ℝ).comap (sl (Fin 2) ℝ).incl ↔
    x.1 0 0 = 0 ∧ x.1 1 1 = 0 ∧ x.1 0 1 = -x.1 1 0 := by
  change x.1 ∈ so (Fin 2) ℝ ↔ _
  rw [mem_so]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    have h2 := congrFun (congrFun h 1) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h0 h1 h2
    exact ⟨by linarith, by linarith, h2⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h.1, h.2.1, h.2.2]

/-- The bracket with `J`. -/
theorem lie_rotation (x : sl (Fin 2) ℝ) : (⁅rotation, x⁆ : sl (Fin 2) ℝ).1 =
    !![-(x.1 1 0 + x.1 0 1), x.1 0 0 - x.1 1 1; x.1 0 0 - x.1 1 1, x.1 0 1 + x.1 1 0] := by
  change rotation.1 * x.1 - x.1 * rotation.1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, rotation,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
      Fin.mk_one, Matrix.cons_val_fin_one] <;> ring

/-- The skew-symmetric matrices are a Cartan subalgebra of the real Lie algebra `sl₂` that is not
splitting: the bracket with `J` has the eigenvalues `0`, `2i` and `-2i`. -/
theorem so_two_not_splitting :
    ((so (Fin 2) ℝ).comap (sl (Fin 2) ℝ).incl).IsCartanSubalgebra ∧
      ¬ IsSplitReductive ((so (Fin 2) ℝ).comap (sl (Fin 2) ℝ).incl) := by
  constructor
  · have hab : IsLieAbelian ((so (Fin 2) ℝ).comap (sl (Fin 2) ℝ).incl) := by
      refine ⟨fun x y => Subtype.ext (Subtype.ext ?_)⟩
      have hx := (mem_iff x.1).1 x.2
      have hy := (mem_iff y.1).1 y.2
      change x.1.1 * y.1.1 - y.1.1 * x.1.1 = 0
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2] <;> ring
    refine ⟨inferInstance, le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)⟩
    have h1 := (mem_iff _).1 ((LieSubalgebra.mem_normalizer_iff' _ x).1 hx _ rotation_mem)
    have h2 : x.1 1 1 = -x.1 0 0 := Sl2Chevalley.val_one_one ℝ x
    simp only [lie_rotation, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact (mem_iff x).2 ⟨by linarith [h1.2.2], by linarith [h1.2.2], by linarith [h1.1]⟩
  · intro S
    have h1 (x : sl (Fin 2) ℝ) (hx : x ∈ ⨆ μ, (ad ℝ _ rotation).eigenspace μ) :
        ⁅rotation, x⁆ = 0 := by
      induction hx using Submodule.iSup_induction' with
      | mem μ x hx =>
        have e1 : ⁅rotation, x⁆ = μ • x := Module.End.mem_eigenspace_iff.1 hx
        have e2 : ⁅rotation, ⁅rotation, ⁅rotation, x⁆⁆⁆ = (-4 : ℝ) • ⁅rotation, x⁆ := by
          refine Subtype.ext ?_
          change _ = (-4 : ℝ) • (⁅rotation, x⁆ : sl (Fin 2) ℝ).1
          rw [lie_rotation, lie_rotation, lie_rotation]
          ext i j
          fin_cases i <;> fin_cases j <;> simp <;> ring
        simp only [e1, lie_smul, smul_smul] at e2
        rw [e1]
        have e3 : (μ ^ 2 + 4) • μ • x = 0 := by
          rw [smul_smul, show (μ ^ 2 + 4) * μ = μ * μ * μ - -4 * μ by ring, sub_smul, e2, sub_self]
        exact (smul_eq_zero.1 e3).resolve_left (by positivity)
      | zero => exact lie_zero _
      | add x y _ _ hx hy => rw [lie_add, hx, hy, add_zero]
    have h2 := h1 (Sl2Chevalley.h ℝ) (S.iSup_eigenspace_eq_top rotation_mem ▸ trivial)
    have h3 := congrFun (congrFun (congrArg Subtype.val h2) 0) 1
    rw [lie_rotation] at h3
    simp [Sl2Chevalley.h, val_singleSubSingle] at h3

/-- The Lie algebra of upper triangular matrices of trace zero is not reductive, so no subalgebra
splits it. -/
theorem not_isSplitReductive_upper (h : LieSubalgebra ℚ (Sl2Chevalley.upper ℚ)) :
    ¬ IsSplitReductive h := by
  intro S
  let E : Sl2Chevalley.upper ℚ := ⟨Sl2Chevalley.e ℚ, (Sl2Chevalley.e_val ℚ).2.2⟩
  have h1 (y : Sl2Chevalley.upper ℚ) : ⁅y, E⁆ = (2 * y.1.1 0 0) • E := by
    have hy := Sl2Chevalley.decomp ℚ y.1
    rw [(Sl2Chevalley.mem_upper_iff ℚ _).1 y.2, zero_smul, zero_add] at hy
    refine Subtype.ext ?_
    change ⁅y.1, Sl2Chevalley.e ℚ⁆ = (2 * y.1.1 0 0) • Sl2Chevalley.e ℚ
    conv_lhs => rw [hy]
    rw [add_lie, smul_lie, smul_lie, lie_self, smul_zero, zero_add, Sl2Chevalley.lie_h_e, smul_smul,
      mul_comm]
  have h2 := S.isReductive.lie_eq_zero_of_forall_lie_mem_span
    (fun y => h1 y ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self E))
    ⟨Sl2Chevalley.h ℚ, (Sl2Chevalley.h_val ℚ).2.2⟩
  rw [h1] at h2
  have h3 := congrArg (fun x : Sl2Chevalley.upper ℚ => x.1.1 0 1) h2
  change (2 * (Sl2Chevalley.h ℚ).1 0 0) * (Sl2Chevalley.e ℚ).1 0 1 = 0 at h3
  rw [(Sl2Chevalley.h_val ℚ).1, (Sl2Chevalley.e_val ℚ).2.1] at h3
  norm_num at h3

/-- The zero subalgebra of `sl₂` is not a Cartan subalgebra. -/
theorem not_isSplitReductive_bot : ¬ IsSplitReductive (⊥ : LieSubalgebra ℚ (sl (Fin 2) ℚ)) := by
  intro S
  have h1 : Sl2Chevalley.h ℚ ∈ (⊥ : LieSubalgebra ℚ (sl (Fin 2) ℚ)) :=
    (mem_iff_forall_lie_eq_zero S _).2 fun y hy => by
      rw [(LieSubalgebra.mem_bot _).1 hy, lie_zero]
  have h2 := (Sl2Chevalley.h_val ℚ).1
  rw [(LieSubalgebra.mem_bot _).1 h1] at h2
  exact zero_ne_one h2

end Failing

end Published2.SplitReductiveSanity
