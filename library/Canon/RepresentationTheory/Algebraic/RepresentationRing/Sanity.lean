import Canon.RepresentationTheory.Algebraic.RepresentationRing
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Field.ZMod

open CategoryTheory MonoidalCategory Matrix

namespace RepresentationRingSanity

/-- The determinant character `g ↦ det g` of `GL_n(K)` on the line `K`. -/
noncomputable def detRep (K : Type*) [Field K] (n : ℕ) : Representation K (GL (Fin n) K) K where
  toFun g := (g : Matrix (Fin n) (Fin n) K).det • (1 : Module.End K K)
  map_one' := by simp
  map_mul' g h := by
    simp only [Units.val_mul, Matrix.det_mul, smul_mul_smul_comm, mul_one]

/-- The standard representation of `GL_n(ℚ)` on `ℚⁿ`. -/
def stdRep (n : ℕ) : Representation ℚ (GL (Fin n) ℚ) (Fin n → ℚ) where
  toFun g := Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) ℚ)
  map_one' := LinearMap.ext fun v => by simp
  map_mul' g h := LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec]

/-- The character `m ↦ 2 ^ m` of `ℤ` on the line `ℚ`. -/
noncomputable def twoPow : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun g := ((2 : ℚ) ^ Multiplicative.toAdd g) • (1 : Module.End ℚ ℚ)
  map_one' := by simp
  map_mul' g h := by
    simp only [toAdd_mul, zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0), smul_mul_smul_comm, mul_one]

/-- The degree `ℤ → ℝ`, the inclusion. -/
def degZ : Multiplicative ℤ →* Multiplicative ℝ := AddMonoidHom.toMultiplicative (Int.castAddHom ℝ)

/-- `ω_s ⊕ ω_s` for `q = 2`: `ℤ` acting on `ℂ²` by the scalar `2 ^ (s m)`. -/
noncomputable def scalarPlane (s : ℂ) : Representation ℂ (Multiplicative ℤ) (Fin 2 → ℂ) where
  toFun x := Complex.exp (s * (Multiplicative.toAdd (degZ x) : ℝ) * Real.log 2) • 1
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, toAdd_mul, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add,
      smul_mul_smul_comm, mul_one]

/-- The character `t ↦ t ^ n` of `G_m(k) = (Spec k[T, T⁻¹])(k)` on the line `k`: a point `g` acts
by `g(T ^ n)`. -/
noncomputable def gmChar (k : Type) [Field k] (n : ℤ) :
    Representation k (HopfAlgebra.Points k (LaurentPolynomial k) k) k where
  toFun g := g.val.ofConv (LaurentPolynomial.T n) • (1 : Module.End k k)
  map_one' := by
    simp only [Units.val_one, AlgHom.convOne_apply, Algebra.algebraMap_self,
      LaurentPolynomial.counit_T, RingHom.id_apply, one_smul]
  map_mul' g h := by
    simp only [Units.val_mul, AlgHom.convMul_apply, LaurentPolynomial.comul_T,
      Algebra.TensorProduct.lift_tmul, Algebra.mul_smul_comm, mul_one]
    rw [mul_comm, mul_smul]

/-- Every representation on a line is irreducible. -/
theorem isIrreducible_of_line {K : Type*} [Field K] {G : Type*} [Group G]
    (ρ : Representation K G K) : ρ.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top
    (congrArg Subrepresentation.toSubmodule h : (⊥ : Submodule K K) = ⊤)⟩
  eq_bot_or_eq_top W := by
    rcases Ideal.eq_bot_or_top W.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- `(2, 0, -1)` is dominant. -/
theorem dominantWeights_example :
    (![2, 0, -1] : Fin 3 → ℤ) ∈ GeneralLinearGroup.dominantWeights 3 :=
  fun i j h => (by decide : ∀ i j : Fin 3, i ≤ j →
    (![2, 0, -1] : Fin 3 → ℤ) j ≤ ![2, 0, -1] i) i j h

/-- `(0, 1)` is not dominant. -/
theorem not_mem_dominantWeights : (![0, 1] : Fin 2 → ℤ) ∉ GeneralLinearGroup.dominantWeights 2 :=
  fun h => absurd (h (show (0 : Fin 2) ≤ 1 by decide)) (by decide)

/-- `w₀` reverses strings: `w₀ · (1, 2, 3) = (3, 2, 1)`. -/
theorem longestWeylElement_reverses :
    (![1, 2, 3] : Fin 3 → ℤ) ∘ GeneralLinearGroup.longestWeylElement 3 = ![3, 2, 1] := by
  funext i; fin_cases i <;> rfl

/-- `μ` is dominant iff `w₀ · μ` is anti-dominant (increasing). -/
theorem mem_dominantWeights_iff_monotone (n : ℕ) (μ : Fin n → ℤ) :
    μ ∈ GeneralLinearGroup.dominantWeights n ↔
      Monotone (μ ∘ GeneralLinearGroup.longestWeylElement n) := by
  show Antitone μ ↔ Monotone (fun i => μ (Fin.rev i))
  constructor
  · intro h a b hab
    exact h (Fin.rev_le_rev.mpr hab)
  · intro h a b hab
    simpa using h (Fin.rev_le_rev.mpr hab)

/-- `det` is a regular function on `GL_ι(K)`. -/
theorem det_mem_coordinateRing (K : Type*) [Field K] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (fun g : GL ι K => (g : Matrix ι ι K).det) ∈ GeneralLinearGroup.coordinateRing K ι := by
  have : (fun g : GL ι K => (g : Matrix ι ι K).det) = ∑ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ∏ i, fun g : GL ι K => (g : Matrix ι ι K) (σ i) i := by
    funext g
    simp [Matrix.det_apply, Finset.sum_apply, Finset.prod_apply, Units.smul_def]
  rw [this]
  exact Subalgebra.sum_mem _ fun σ _ => Subalgebra.zsmul_mem _
    (Subalgebra.prod_mem _ fun i _ => Algebra.subset_adjoin
      (Set.mem_union_left _ (Set.mem_range_self (σ i, i)))) _

/-- `det` is a unit among regular functions on `GL_ι(K)`: some regular `f` has `f · det = 1`. -/
theorem det_isUnit_coordinateRing (K : Type*) [Field K] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ f ∈ GeneralLinearGroup.coordinateRing K ι, ∀ g : GL ι K, f g * (g : Matrix ι ι K).det = 1 :=
  ⟨_, Algebra.subset_adjoin (Or.inr rfl), fun g => by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]⟩

/-- The character `m ↦ 2 ^ m` of `ℤ` is not regular for the constant functions. -/
theorem twoPow_not_isRegular_bot :
    ¬ Representation.IsRegular (⊥ : Subalgebra ℚ (Multiplicative ℤ → ℚ)) twoPow := by
  intro h
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (h 1 LinearMap.id)
  have h0 : c = 1 := by simpa [twoPow] using congrFun hc (Multiplicative.ofAdd 0)
  have h1 : c = 2 := by simpa [twoPow] using congrFun hc (Multiplicative.ofAdd 1)
  rw [h0] at h1
  norm_num at h1

/-- The determinant character of `GL_n(ℚ)` is regular. -/
theorem detRep_isRegular (n : ℕ) :
    Representation.IsRegular (GeneralLinearGroup.coordinateRing ℚ (Fin n)) (detRep ℚ n) := by
  intro v f
  have : (fun g => f (detRep ℚ n g v)) =
      f v • fun g : GL (Fin n) ℚ => (g : Matrix (Fin n) (Fin n) ℚ).det := by
    funext g
    show f ((g : Matrix (Fin n) (Fin n) ℚ).det • v) = f v * (g : Matrix (Fin n) (Fin n) ℚ).det
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [this]
  exact Subalgebra.smul_mem _ (det_mem_coordinateRing ℚ (Fin n)) _

/-- The standard representation of `GL_n(ℚ)` is regular. -/
theorem stdRep_isRegular (n : ℕ) :
    Representation.IsRegular (GeneralLinearGroup.coordinateRing ℚ (Fin n)) (stdRep n) := by
  intro v f
  have : (fun g => f (stdRep n g v)) = ∑ i, ∑ j,
      (f (fun k => if i = k then 1 else 0) * v j) •
        fun g : GL (Fin n) ℚ => (g : Matrix (Fin n) (Fin n) ℚ) i j := by
    funext g
    rw [LinearMap.pi_apply_eq_sum_univ f]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [stdRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ =>
    Subalgebra.smul_mem _
      (Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range_self (i, j)))) _

/-- The determinant character is `V^{(1,…,1)}`. -/
theorem detRep_isHighestWeightIrreducible (n : ℕ) :
    GeneralLinearGroup.IsHighestWeightIrreducible (detRep ℚ n) (fun _ => 1) := by
  refine ⟨antitone_const, inferInstance, detRep_isRegular n, isIrreducible_of_line _, 1,
    one_ne_zero, ?_, ?_⟩
  · intro t ht
    have hdet : (t : Matrix (Fin n) (Fin n) ℚ).det = ∏ i, (t : Matrix (Fin n) (Fin n) ℚ) i i := by
      conv_lhs => rw [← ht.diagonal_diag]
      rw [Matrix.det_diagonal]; rfl
    simp [detRep, hdet]
  · intro u hu h1
    simp [detRep, Matrix.det_of_isUpperTriangular hu, h1]

/-- The determinant character is `V_{(1,…,1)}`. -/
theorem detRep_isLowestWeightIrreducible (n : ℕ) :
    GeneralLinearGroup.IsLowestWeightIrreducible (detRep ℚ n) (fun _ => 1) := by
  refine ⟨inferInstance, detRep_isRegular n, isIrreducible_of_line _, 1, one_ne_zero, ?_, ?_⟩
  · intro t ht
    have hdet : (t : Matrix (Fin n) (Fin n) ℚ).det = ∏ i, (t : Matrix (Fin n) (Fin n) ℚ) i i := by
      conv_lhs => rw [← ht.diagonal_diag]
      rw [Matrix.det_diagonal]; rfl
    simp [detRep, hdet]
  · intro u hu h1
    simp [detRep, Matrix.det_of_isLowerTriangular _ hu, h1]

/-- For `GL_1`, `V_{(1)}` (the determinant) is not `V^{(-1)} = V^{-w₀(1)}`: as we read it, the ⸢i.e.⸣
`V_μ ≃ V^{-w₀ μ}` fails in Lean; the identity that holds here is `V_μ ≃ V^{w₀ μ}`. -/
theorem detRep_not_isHighestWeightIrreducible_neg :
    ¬ GeneralLinearGroup.IsHighestWeightIrreducible (detRep ℚ 1) (fun _ => -1) := by
  rintro ⟨-, -, -, -, v, hv, ht, -⟩
  have h := ht (GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun _ => (2 : ℚ)) (by simp))
    (Matrix.isDiag_diagonal _)
  have h2 : (2 : ℚ) * v = 2⁻¹ * v := by simpa [detRep] using h
  exact hv (by linarith)

/-- The upper unitriangular matrix `[[1, 1], [0, 1]]` as an element of `GL_2(ℚ)`. -/
def upperU : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp)

/-- The lower unitriangular matrix `[[1, 0], [1, 1]]` as an element of `GL_2(ℚ)`. -/
def lowerU : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp)

/-- The diagonal matrix `diag(2, 1)` as an element of `GL_2(ℚ)`. -/
def diagT : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![2, 1]) (by simp)

/-- The standard representation of `GL_2` is not `V^{(0,1)}`: `(0,1)` is its lowest weight, and the
lowest weight vector `e₂` is not fixed by the upper unipotent radical. -/
theorem stdRep_not_isHighestWeightIrreducible :
    ¬ GeneralLinearGroup.IsHighestWeightIrreducible (stdRep 2) ![0, 1] := by
  rintro ⟨-, -, -, -, v, hv, ht, hu⟩
  have h1 : (2 : ℚ) * v 0 = v 0 := by
    simpa [stdRep, diagT, Fin.prod_univ_two, Matrix.mulVec_diagonal] using
      congrFun (ht diagT (Matrix.isDiag_diagonal _)) 0
  have hup : (upperU : Matrix (Fin 2) (Fin 2) ℚ).IsUpperTriangular := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [upperU]
  have h2 : v 0 + v 1 = v 0 := by
    simpa [stdRep, upperU, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun (hu upperU hup (fun i => by fin_cases i <;> rfl)) 0
  have e0 : v 0 = 0 := by linarith
  have e1 : v 1 = 0 := by linarith
  exact hv (funext fun i => by fin_cases i <;> first | exact e0 | exact e1)

/-- The standard representation of `GL_2` is not `V_{(1,0)}`: `(1,0)` is its highest weight. -/
theorem stdRep_not_isLowestWeightIrreducible :
    ¬ GeneralLinearGroup.IsLowestWeightIrreducible (stdRep 2) ![1, 0] := by
  rintro ⟨-, -, -, v, hv, ht, hu⟩
  have h1 : v 1 = 2 * v 1 := by
    simpa [stdRep, diagT, Fin.prod_univ_two, Matrix.mulVec_diagonal] using
      congrFun (ht diagT (Matrix.isDiag_diagonal _)) 1
  have hlow : (lowerU : Matrix (Fin 2) (Fin 2) ℚ).IsLowerTriangular := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have h2 : v 0 + v 1 = v 1 := by
    simpa [stdRep, lowerU, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun (hu lowerU hlow (fun i => by fin_cases i <;> rfl)) 1
  have e1 : v 1 = 0 := by linarith
  have e0 : v 0 = 0 := by linarith
  exact hv (funext fun i => by fin_cases i <;> first | exact e0 | exact e1)

/-- The trivial representation on `ℚ²` is not `V^0`: it is not irreducible. -/
theorem trivial_plane_not_isHighestWeightIrreducible (n : ℕ) :
    ¬ GeneralLinearGroup.IsHighestWeightIrreducible
      (Representation.trivial ℚ (GL (Fin n) ℚ) (Fin 2 → ℚ)) 0 := by
  rintro ⟨-, -, -, hirr, -⟩
  let W : Subrepresentation (Representation.trivial ℚ (GL (Fin n) ℚ) (Fin 2 → ℚ)) :=
    ⟨ℚ ∙ (Pi.single 0 1 : Fin 2 → ℚ), fun _ _ hv => by simpa using hv⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top W with h | h
  · have hm : (Pi.single 0 1 : Fin 2 → ℚ) ∈ W.toSubmodule := Submodule.mem_span_singleton_self _
    rw [h] at hm
    have := (Submodule.mem_bot ℚ).1 hm
    simpa using congrFun this 0
  · have hm : (Pi.single 1 1 : Fin 2 → ℚ) ∈ W.toSubmodule := by
      rw [h]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
    simpa using congrFun ha 1

/-- The swap matrix `[[0, 1], [1, 0]]` as an element of `GL_2(ℚ)`. -/
def swapW : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by
  simp only [det_fin_two_of, mul_zero, mul_one, zero_sub, ne_eq, neg_eq_zero, one_ne_zero,
    not_false_eq_true])

/-- The standard representation of `GL_2(ℚ)` is irreducible. -/
theorem stdRep_two_isIrreducible : (stdRep 2).IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => by
    have hm : (Pi.single 0 1 : Fin 2 → ℚ) ∈ (⊤ : Subrepresentation (stdRep 2)).toSubmodule :=
      Submodule.mem_top
    rw [← h] at hm
    simpa only [Fin.isValue, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] using
      congrFun ((Submodule.mem_bot ℚ).1 hm) 0⟩
  eq_bot_or_eq_top W := by
    have hfirst : ∀ w ∈ W.toSubmodule, (Pi.single 0 (w 0) : Fin 2 → ℚ) ∈ W.toSubmodule := by
      intro w hw
      have h := W.toSubmodule.sub_mem (W.apply_mem_toSubmodule diagT hw) hw
      convert h using 1
      funext i
      fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, Pi.single_eq_same, stdRep, diagT, MonoidHom.coe_mk,
          OneHom.coe_mk, GeneralLinearGroup.val_mkOfDetNeZero, mulVecBilin_apply, Pi.sub_apply,
          mulVec_diagonal, cons_val_zero]
        ring
      · simp only [Fin.isValue, Fin.mk_one, ne_eq, one_ne_zero, not_false_eq_true,
          Pi.single_eq_of_ne, stdRep, diagT, MonoidHom.coe_mk, OneHom.coe_mk,
          GeneralLinearGroup.val_mkOfDetNeZero, mulVecBilin_apply, Pi.sub_apply, mulVec_diagonal,
          cons_val_one, cons_val_fin_one, one_mul, sub_self]
    have hswap : ∀ w ∈ W.toSubmodule, (![w 1, w 0] : Fin 2 → ℚ) ∈ W.toSubmodule := by
      intro w hw
      convert W.apply_mem_toSubmodule swapW hw using 1
      funext i
      fin_cases i <;>
        simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one,
          cons_val_zero, cons_val_one, cons_val_fin_one, stdRep, swapW, MonoidHom.coe_mk,
          OneHom.coe_mk, GeneralLinearGroup.val_mkOfDetNeZero, mulVecBilin_apply, mulVec,
          dotProduct, of_apply, cons_val', Fin.sum_univ_two, zero_mul, one_mul, zero_add, add_zero]
    by_cases hW : W.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.toSubmodule_injective hW)
    right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have he0 : (Pi.single 0 1 : Fin 2 → ℚ) ∈ W.toSubmodule := by
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 =>
          hv0 (funext fun i => by fin_cases i <;> first | exact h0 | exact h1)
        have := W.toSubmodule.smul_mem (v 1)⁻¹ (hfirst _ (hswap v hv))
        convert this using 1
        funext i
        fin_cases i <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.single_eq_same, cons_val_zero,
            Pi.smul_apply, smul_eq_mul, ne_eq, h1, not_false_eq_true, inv_mul_cancel₀,
            one_ne_zero, Pi.single_eq_of_ne, mul_zero]
      · have := W.toSubmodule.smul_mem (v 0)⁻¹ (hfirst v hv)
        convert this using 1
        funext i
        fin_cases i <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.single_eq_same, Pi.smul_apply,
            smul_eq_mul, ne_eq, h0, not_false_eq_true, inv_mul_cancel₀, one_ne_zero,
            Pi.single_eq_of_ne, mul_zero]
    have he1 : (Pi.single 1 1 : Fin 2 → ℚ) ∈ W.toSubmodule := by
      convert hswap _ he0 using 1
      funext i
      fin_cases i <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, Pi.single_eq_of_ne, Pi.single_eq_same, cons_val_zero, cons_val_one,
          cons_val_fin_one]
    apply Subrepresentation.toSubmodule_injective
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x = x 0 • (Pi.single 0 1 : Fin 2 → ℚ) + x 1 • (Pi.single 1 1 : Fin 2 → ℚ) := by
      funext i
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply,
          Pi.single_eq_same, smul_eq_mul, mul_one, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero, zero_add]
    rw [hx]
    exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ he0) (W.toSubmodule.smul_mem _ he1)

/-- A diagonal matrix in `GL_2(𝔽_2)` is the identity: its diagonal entries are nonzero. -/
theorem diag_entry_eq_one_F2 (t : GL (Fin 2) (ZMod 2))
    (ht : (t : Matrix (Fin 2) (Fin 2) (ZMod 2)).IsDiag) (i : Fin 2) :
    (t : Matrix (Fin 2) (Fin 2) (ZMod 2)) i i = 1 := by
  have hdet : (t : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ≠ 0 := (Matrix.isUnits_det_units t).ne_zero
  rw [← ht.diagonal_diag, Matrix.det_diagonal] at hdet
  have hi : (t : Matrix (Fin 2) (Fin 2) (ZMod 2)) i i ≠ 0 :=
    Finset.prod_ne_zero_iff.1 hdet i (Finset.mem_univ _)
  generalize (t : Matrix (Fin 2) (Fin 2) (ZMod 2)) i i = x at hi ⊢
  revert x
  decide

/-- The standard representation of `GL_2(ℚ)` is `V^{(1,0)}`: `e₁` has weight `(1, 0)` and is
fixed by the upper unitriangular matrices. -/
theorem stdRep_isHighestWeightIrreducible :
    GeneralLinearGroup.IsHighestWeightIrreducible (stdRep 2) ![1, 0] := by
  refine ⟨fun i j h => (by decide : ∀ i j : Fin 2, i ≤ j →
      (![1, 0] : Fin 2 → ℤ) j ≤ ![1, 0] i) i j h, inferInstance, stdRep_isRegular 2,
    stdRep_two_isIrreducible, Pi.single 0 1, fun h => by
      simpa only [Fin.isValue, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] using
        congrFun h 0, ?_, ?_⟩
  · intro t ht
    funext i
    fin_cases i
    · simp only [stdRep, MonoidHom.coe_mk, OneHom.coe_mk, Fin.isValue, Fin.zero_eta,
        mulVecBilin_apply, mulVec, dotProduct, Fin.sum_univ_two, Pi.single_eq_same, mul_one, ne_eq,
        one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero, Fin.prod_univ_two,
        cons_val_zero, zpow_ofNat, pow_one, cons_val_one, cons_val_fin_one, pow_zero,
        Pi.smul_apply, smul_eq_mul]
    · simp only [stdRep, MonoidHom.coe_mk, OneHom.coe_mk, Fin.isValue, Fin.mk_one,
        mulVecBilin_apply, mulVec, dotProduct, Fin.sum_univ_two,
        ht (show (1 : Fin 2) ≠ 0 by decide), Pi.single_eq_same, mul_one, ne_eq, one_ne_zero,
        not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero, Fin.prod_univ_two,
        cons_val_zero, zpow_ofNat, pow_one, cons_val_one, cons_val_fin_one, pow_zero,
        Pi.smul_apply, smul_eq_mul]
  · intro u hu h1
    funext i
    fin_cases i
    · simp only [stdRep, MonoidHom.coe_mk, OneHom.coe_mk, Fin.isValue, Fin.zero_eta,
        mulVecBilin_apply, mulVec, dotProduct, Fin.sum_univ_two, h1, Pi.single_eq_same, mul_one,
        ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero]
    · simp only [stdRep, MonoidHom.coe_mk, OneHom.coe_mk, Fin.isValue, Fin.mk_one,
        mulVecBilin_apply, mulVec, dotProduct, Fin.sum_univ_two,
        hu (show (0 : Fin 2) < 1 by decide), Pi.single_eq_same, mul_one, ne_eq, one_ne_zero,
        not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero]

/-- The trivial line of `GL_2(𝔽_2)` is not `V^{(0,1)}`: `(0, 1)` has `d₁ < d₂`, so it is not
dominant. -/
theorem trivial_F2_not_isHighestWeightIrreducible :
    ¬ GeneralLinearGroup.IsHighestWeightIrreducible
      (Representation.trivial (ZMod 2) (GL (Fin 2) (ZMod 2)) (ZMod 2)) ![0, 1] := by
  intro h
  have hμ : (![0, 1] : Fin 2 → ℤ) ∈ GeneralLinearGroup.dominantWeights 2 := h.1
  exact absurd (hμ (show (0 : Fin 2) ≤ 1 by decide)) (by decide)

/-- The trivial line of `GL_2(𝔽_2)` meets every clause of `V^μ` but dominance, at every weight `μ`:
the only diagonal element is `1`, so the weight clause says nothing. -/
theorem trivial_F2_clauses_but_dominance (μ : Fin 2 → ℤ) :
    FiniteDimensional (ZMod 2) (ZMod 2) ∧
      (Representation.trivial (ZMod 2) (GL (Fin 2) (ZMod 2)) (ZMod 2)).IsRegular
        (GeneralLinearGroup.coordinateRing (ZMod 2) (Fin 2)) ∧
      (Representation.trivial (ZMod 2) (GL (Fin 2) (ZMod 2)) (ZMod 2)).IsIrreducible ∧
      ∃ v : ZMod 2, v ≠ 0 ∧
        (∀ t : GL (Fin 2) (ZMod 2), (t : Matrix (Fin 2) (Fin 2) (ZMod 2)).IsDiag →
          Representation.trivial (ZMod 2) (GL (Fin 2) (ZMod 2)) (ZMod 2) t v =
            (∏ i, (t : Matrix (Fin 2) (Fin 2) (ZMod 2)) i i ^ μ i) • v) ∧
        ∀ u : GL (Fin 2) (ZMod 2), (u : Matrix (Fin 2) (Fin 2) (ZMod 2)).IsUpperTriangular →
          (∀ i, (u : Matrix (Fin 2) (Fin 2) (ZMod 2)) i i = 1) →
            Representation.trivial (ZMod 2) (GL (Fin 2) (ZMod 2)) (ZMod 2) u v = v := by
  refine ⟨inferInstance, fun v f => ?_, isIrreducible_of_line _, 1, one_ne_zero, ?_, ?_⟩
  · have key : (fun g => f (Representation.trivial (ZMod 2) (GL (Fin 2) (ZMod 2)) (ZMod 2) g v)) =
        algebraMap (ZMod 2) (GL (Fin 2) (ZMod 2) → ZMod 2) (f v) := by
      funext g
      simp only [Representation.isTrivial_def, LinearMap.id_coe, id_eq, Pi.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [key]
    exact Subalgebra.algebraMap_mem _ _
  · intro t ht
    simp only [Representation.isTrivial_def, LinearMap.id_coe, id_eq, diag_entry_eq_one_F2 t ht,
      one_zpow, Finset.prod_const_one, smul_eq_mul, mul_one]
  · intro u _ _
    simp only [Representation.isTrivial_def, LinearMap.id_coe, id_eq]

/-- Over `𝔽_2` the weight is not determined: the trivial line of `GL_2(𝔽_2)` is `V^{(0,0)}` and
`V^{(1,0)}`. -/
theorem trivial_F2_isHighestWeightIrreducible_zero_and_10 :
    GeneralLinearGroup.IsHighestWeightIrreducible
        (Representation.trivial (ZMod 2) (GL (Fin 2) (ZMod 2)) (ZMod 2)) 0 ∧
      GeneralLinearGroup.IsHighestWeightIrreducible
        (Representation.trivial (ZMod 2) (GL (Fin 2) (ZMod 2)) (ZMod 2)) ![1, 0] :=
  ⟨⟨fun _ _ _ => le_rfl, trivial_F2_clauses_but_dominance 0⟩,
    ⟨fun i j h => (by decide : ∀ i j : Fin 2, i ≤ j → (![1, 0] : Fin 2 → ℤ) j ≤ ![1, 0] i) i j h,
      trivial_F2_clauses_but_dominance ![1, 0]⟩⟩

/-- `[V ⊞ W] = [V] + [W]`. -/
theorem exactGrothendieckRing_of_biprod {k : Type} [Field k] {Γ : Type} [Group Γ]
    (V W : FDRep k Γ) :
    FDRep.ExactGrothendieckRing.of (V ⊞ W) =
      FDRep.ExactGrothendieckRing.of V + FDRep.ExactGrothendieckRing.of W := by
  have hS := (ShortComplex.Splitting.ofHasBinaryBiproduct V W).shortExact
  have h : (Ideal.Quotient.mk _ (FreeAbelianGroup.of (toSkeleton (V ⊞ W)) -
      FreeAbelianGroup.of (toSkeleton V) - FreeAbelianGroup.of (toSkeleton W)) :
        FDRep.ExactGrothendieckRing k Γ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨_, hS, rfl⟩)
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h
  exact h

/-- The unit `𝟙` (the trivial line) has class `1`. -/
theorem exactGrothendieckRing_of_unit {k : Type} [Field k] {Γ : Type} [Group Γ] :
    FDRep.ExactGrothendieckRing.of (𝟙_ (FDRep k Γ)) = 1 := by
  rw [FDRep.ExactGrothendieckRing.of, ← map_one (Ideal.Quotient.mk _)]
  rfl

/-- `[V ⊗ W] = [V] * [W]`: the class map is multiplicative on `⊗`. -/
theorem exactGrothendieckRing_of_tensor {k : Type} [Field k] {Γ : Type} [Group Γ]
    (V W : FDRep k Γ) :
    FDRep.ExactGrothendieckRing.of (V ⊗ W) =
      FDRep.ExactGrothendieckRing.of V * FDRep.ExactGrothendieckRing.of W := by
  rw [FDRep.ExactGrothendieckRing.of, Skeleton.toSkeleton_tensorObj,
    ← FreeAbelianGroup.of_mul_of, map_mul]
  rfl

/-- `[V₂] = [V₁] + [V₃]` for a short exact sequence `0 → V₁ → V₂ → V₃ → 0`. -/
theorem exactGrothendieckRing_of_shortExact {k : Type} [Field k] {Γ : Type} [Group Γ]
    {S : ShortComplex (FDRep k Γ)} (hS : S.ShortExact) :
    FDRep.ExactGrothendieckRing.of S.X₂ =
      FDRep.ExactGrothendieckRing.of S.X₁ + FDRep.ExactGrothendieckRing.of S.X₃ := by
  have h : (Ideal.Quotient.mk _ (FreeAbelianGroup.of (toSkeleton S.X₂) -
      FreeAbelianGroup.of (toSkeleton S.X₁) - FreeAbelianGroup.of (toSkeleton S.X₃)) :
        FDRep.ExactGrothendieckRing k Γ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨S, hS, rfl⟩)
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h
  exact h

/-- Isomorphic finite-dimensional representations have the same dimension. -/
theorem finrank_eq_of_iso {k : Type} [Field k] {Γ : Type} [Group Γ] {V W : FDRep k Γ}
    (e : V ≅ W) : Module.finrank k V = Module.finrank k W :=
  ((forget₂ (Rep k Γ) (ModuleCat k)).mapIso
    ((forget₂ (FDRep k Γ) (Rep k Γ)).mapIso e)).toLinearEquiv.finrank_eq

/-- The dimension of the chosen representative of the class of `V` is that of `V`. -/
theorem finrank_fromSkeleton_toSkeleton {k : Type} [Field k] {Γ : Type} [Group Γ]
    (V : FDRep k Γ) :
    Module.finrank k ((fromSkeleton (FDRep k Γ)).obj (toSkeleton V)) = Module.finrank k V :=
  finrank_eq_of_iso (fromSkeletonToSkeletonIso V)

/-- `dim V₂ = dim V₁ + dim V₃` for a short exact sequence of finite-dimensional representations. -/
theorem finrank_shortExact {k : Type} [Field k] {Γ : Type} [Group Γ]
    {S : ShortComplex (FDRep k Γ)} (hS : S.ShortExact) :
    Module.finrank k S.X₂ = Module.finrank k S.X₁ + Module.finrank k S.X₃ := by
  have h1 := hS.map_of_exact (forget₂ (FDRep k Γ) (Rep k Γ))
  have h2 := h1.map_of_exact (forget₂ (Rep k Γ) (ModuleCat k))
  have : Module.Finite k ((S.map (forget₂ (FDRep k Γ) (Rep k Γ))).map
      (forget₂ (Rep k Γ) (ModuleCat k))).X₁ := inferInstanceAs (Module.Finite k S.X₁)
  have : Module.Finite k ((S.map (forget₂ (FDRep k Γ) (Rep k Γ))).map
      (forget₂ (Rep k Γ) (ModuleCat k))).X₃ := inferInstanceAs (Module.Finite k S.X₃)
  exact ModuleCat.free_shortExact_finrank_add h2 rfl rfl

/-- `dim (V ⊗ W) = dim V · dim W`. -/
theorem finrank_tensor {k : Type} [Field k] {Γ : Type} [Group Γ] (V W : FDRep k Γ) :
    Module.finrank k (V ⊗ W : FDRep k Γ) = Module.finrank k V * Module.finrank k W :=
  Module.finrank_tensorProduct (R := k) (S := k) (M := V) (M' := W)

/-- The rank `[V] ↦ dim V`, a ring map from the free abelian group on the isomorphism classes
(the skeleton) of finite-dimensional representations to `ℤ`. -/
noncomputable def rankHom (k : Type) [Field k] (Γ : Type) [Group Γ] :
    FreeAbelianGroup (Skeleton (FDRep k Γ)) →+* ℤ :=
  FreeAbelianGroup.liftMonoid
    { toFun := fun X => (Module.finrank k ((fromSkeleton (FDRep k Γ)).obj X) : ℤ)
      map_one' := by
        rw [Skeleton.one_eq, finrank_fromSkeleton_toSkeleton]
        exact congrArg Nat.cast (Module.finrank_self k)
      map_mul' X Y := by
        rw [Skeleton.mul_eq, finrank_fromSkeleton_toSkeleton, finrank_tensor, Nat.cast_mul]
        rfl }

/-- The rank of the generator `[V]` is `dim V`. -/
theorem rankHom_of {k : Type} [Field k] {Γ : Type} [Group Γ] (V : FDRep k Γ) :
    rankHom k Γ (FreeAbelianGroup.of (toSkeleton V)) = Module.finrank k V := by
  rw [rankHom, FreeAbelianGroup.liftMonoid_coe, FreeAbelianGroup.lift_apply_of]
  exact congrArg Nat.cast (finrank_fromSkeleton_toSkeleton V)

/-- The Grothendieck ring is not the zero ring: the rank kills the short-exact relations, so it
descends to a ring map to `ℤ` sending `1` to `1`. -/
theorem exactGrothendieckRing_one_ne_zero {k : Type} [Field k] {Γ : Type} [Group Γ] :
    (1 : FDRep.ExactGrothendieckRing k Γ) ≠ 0 := by
  let r : FDRep.ExactGrothendieckRing k Γ →+* ℤ :=
    Ideal.Quotient.lift _ (rankHom k Γ) fun x hx => by
      refine Submodule.span_induction (fun y ⟨S, hS, hy⟩ => ?_) (map_zero _)
        (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun a _ _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hx
      rw [hy, map_sub, map_sub, rankHom_of, rankHom_of, rankHom_of, finrank_shortExact hS]
      push_cast
      ring
  intro h
  simpa using congrArg r h

/-- The character `t ↦ t ^ n` of `G_m(k)` is regular: its matrix coefficient is evaluation at
`f(v) T ^ n ∈ k[T, T⁻¹]`. -/
theorem gmChar_isRegular (k : Type) [Field k] (n : ℤ) :
    Representation.IsRegular
      (AlgHom.pi fun g : HopfAlgebra.Points k (LaurentPolynomial k) k => g.val.ofConv).range
      (gmChar k n) := by
  intro v f
  refine ⟨f v • LaurentPolynomial.T n, funext fun g => ?_⟩
  simp [gmChar]
  rw [← smul_eq_mul _ v, map_smul, smul_eq_mul, mul_comm]

/-- `ω_1(1) = 2` for `q = 2`. -/
theorem quasiCharacter_one_one :
    Representation.quasiCharacter 2 degZ 1 (Multiplicative.ofAdd 1) 1 = 2 := by
  simp [Representation.quasiCharacter, degZ, Complex.exp_log]

/-- `σ(ω_s) = Re s`, read off at the central element `2` of degree `2`. -/
theorem realPart_quasiCharacter (s : ℂ) :
    Representation.realPart 2 degZ (Multiplicative.ofAdd 2)
      (Representation.quasiCharacter 2 degZ s) = s.re := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hdet : LinearMap.det (Representation.quasiCharacter 2 degZ s (Multiplicative.ofAdd 2)) =
      Complex.exp (s * 2 * Real.log 2) := by
    simp [Representation.quasiCharacter, degZ]
  have h2 : ((Module.finrank ℂ ℂ : ℝ) *
      Multiplicative.toAdd (degZ (Multiplicative.ofAdd 2))) = 2 := by
    simp [degZ]
  rw [Representation.realPart, hdet, Complex.norm_exp, Real.logb, Real.log_exp,
    Complex.re_mul_ofReal, h2]
  simp
  field_simp

/-- `σ(ω_s ⊕ ω_s) = Re s`: the real part does not scale with the dimension. -/
theorem realPart_scalarPlane (s : ℂ) :
    Representation.realPart 2 degZ (Multiplicative.ofAdd 1) (scalarPlane s) = s.re := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hdet : LinearMap.det (scalarPlane s (Multiplicative.ofAdd 1)) =
      Complex.exp (s * Real.log 2) ^ 2 := by
    simp [scalarPlane, degZ, LinearMap.det_smul]
  have h2 : ((Module.finrank ℂ (Fin 2 → ℂ) : ℝ) *
      Multiplicative.toAdd (degZ (Multiplicative.ofAdd 1))) = 2 := by
    simp [degZ]
  rw [Representation.realPart, hdet, norm_pow, Complex.norm_exp, Real.logb, Real.log_pow,
    Real.log_exp, Complex.re_mul_ofReal, h2]
  field_simp
  push_cast
  ring

/-- Degenerate case: at an element `g` of degree `0`, `σ(T) = 0`. -/
theorem realPart_deg_zero {G : Type*} [Group G] (q : ℝ) (deg : G →* Multiplicative ℝ) (g : G)
    (hg : Multiplicative.toAdd (deg g) = 0) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Representation ℂ G V) : Representation.realPart q deg g T = 0 := by
  simp only [Representation.realPart, hg, mul_zero, div_zero]

/-- Degenerate case: the trivial representation has real part `0`. -/
theorem realPart_trivial {G : Type*} [Group G] (q : ℝ) (deg : G →* Multiplicative ℝ) (g : G)
    (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Representation.realPart q deg g (Representation.trivial ℂ G V) = 0 := by
  simp only [Representation.realPart, Representation.isTrivial_def, LinearMap.det_id, norm_one,
    Real.logb_one, zero_div]

/-- The twist law `σ(T ⊗ ω_s) = σ(T) + Re s`, for `T` finite-dimensional and nonzero. -/
theorem realPart_tprod_quasiCharacter {G : Type*} [Group G] (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1)
    (deg : G →* Multiplicative ℝ) (g : G) (hg : Multiplicative.toAdd (deg g) ≠ 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (T : Representation ℂ G V) (s : ℂ) :
    Representation.realPart q deg g (T.tprod (Representation.quasiCharacter q deg s)) =
      Representation.realPart q deg g T + s.re := by
  have hL : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq0 hq1
  have hd : (Module.finrank ℂ V : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have hdetT : LinearMap.det (T g) ≠ 0 := by
    intro h
    have := congrArg LinearMap.det (map_mul T g g⁻¹)
    simp [h] at this
  set c : ℂ := Complex.exp (s * (Multiplicative.toAdd (deg g) : ℝ) * (Real.log q : ℂ)) with hc
  have hω : Representation.quasiCharacter q deg s g = c • LinearMap.id := by
    ext
    simp [Representation.quasiCharacter, hc]
  let e : V ≃ₗ[ℂ] TensorProduct ℂ V ℂ := (TensorProduct.rid ℂ V).symm
  have hr : TensorProduct.map (T g) (LinearMap.id : ℂ →ₗ[ℂ] ℂ) =
      (e : V →ₗ[ℂ] TensorProduct ℂ V ℂ) ∘ₗ T g ∘ₗ (e.symm : TensorProduct ℂ V ℂ →ₗ[ℂ] V) := by
    apply TensorProduct.ext'
    intro v z
    simp [e]
    rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
  have hdet : LinearMap.det ((T.tprod (Representation.quasiCharacter q deg s)) g) =
      c ^ Module.finrank ℂ V * LinearMap.det (T g) := by
    rw [Representation.tprod_apply, hω, TensorProduct.map_smul_right, LinearMap.det_smul, hr,
      LinearMap.det_conj, Module.finrank_tensorProduct, Module.finrank_self, mul_one]
  unfold Representation.realPart
  rw [hdet, norm_mul, norm_pow, Real.logb_mul
    (pow_ne_zero _ (norm_ne_zero_iff.2 (by rw [hc]; exact Complex.exp_ne_zero _)))
    (by simpa using hdetT),
    Real.logb_pow, Module.finrank_tensorProduct, Module.finrank_self, mul_one, hc,
    Complex.norm_exp]
  simp [Real.logb, Real.log_exp]
  field_simp
  ring

/-- The standard representation `g ↦ (v ↦ g v)` of `GL_2(ℚ)` on `ℚ²`, written out, is `V^{(1,0)}`:
`e₁` has weight `(1, 0)` and is fixed by the upper unitriangular matrices (the upper Borel), not
by the lower ones.
Catalogue: rt-not-dominant-weights-irreducible-representations-gl-n. -/
theorem mulVecLin_GL2_isHighestWeightIrreducible_10 :
    Matrix.GeneralLinearGroup.IsHighestWeightIrreducible
      ({ toFun := fun g => Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) ℚ)
         map_one' := LinearMap.ext fun v => by simp
         map_mul' := fun g h => LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec] } :
        Representation ℚ (GL (Fin 2) ℚ) (Fin 2 → ℚ)) ![1, 0] :=
  stdRep_isHighestWeightIrreducible

/-- The determinant of `GL_1(ℚ)` acting on the line `ℚ`, written out, is `V^{(1)}`: a diagonal `t`
acts by `t₁₁ ^ 1`, not by `t₁₁ ^ (-1)`.
Catalogue: rt-not-dominant-weights-irreducible-representations-gl-n. -/
theorem det_GL1_isHighestWeightIrreducible_one :
    Matrix.GeneralLinearGroup.IsHighestWeightIrreducible
      ({ toFun := fun g => (g : Matrix (Fin 1) (Fin 1) ℚ).det • (1 : Module.End ℚ ℚ)
         map_one' := by simp
         map_mul' := fun g h => by
           simp only [Units.val_mul, Matrix.det_mul, smul_mul_smul_comm, mul_one] } :
        Representation ℚ (GL (Fin 1) ℚ) ℚ) (fun _ => 1) :=
  detRep_isHighestWeightIrreducible 1

/-- The standard representation `g ↦ (v ↦ g v)` of `GL_2(ℚ)` on `ℚ²`, written out, is `V_{(0,1)}`:
`e₂` has weight `(0, 1)` and is fixed by the lower unitriangular matrices, not by the upper ones.
Catalogue: rt-not-dominant-weights-irreducible-representations-gl-n. -/
theorem mulVecLin_GL2_isLowestWeightIrreducible_01 :
    Matrix.GeneralLinearGroup.IsLowestWeightIrreducible
      ({ toFun := fun g => Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) ℚ)
         map_one' := LinearMap.ext fun v => by simp
         map_mul' := fun g h => LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec] } :
        Representation ℚ (GL (Fin 2) ℚ) (Fin 2 → ℚ)) ![0, 1] := by
  refine ⟨inferInstance, stdRep_isRegular 2, stdRep_two_isIrreducible, Pi.single 1 1, fun h => by
    simpa using congrFun h 1, ?_, ?_⟩
  · intro t ht
    have h01 : (t : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := ht (show (0 : Fin 2) ≠ 1 by decide)
    funext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.prod_univ_two, h01]
  · intro u hu h1
    have h01 : (u : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := hu (show (0 : Fin 2) < 1 by decide)
    funext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h1]

/-- The character `m ↦ 2 ^ m` of `ℤ` on the line `ℚ`, written out, is not regular for the constant
functions: regularity is a real restriction, as its matrix coefficient takes the values `1` and `2`.
Catalogue: rt-def-representation-ring-2. -/
theorem zpowTwo_not_isRegular_bot :
    ¬ Representation.IsRegular (⊥ : Subalgebra ℚ (Multiplicative ℤ → ℚ))
      ({ toFun := fun g => ((2 : ℚ) ^ Multiplicative.toAdd g) • (1 : Module.End ℚ ℚ)
         map_one' := by simp
         map_mul' := fun g h => by
           simp only [toAdd_mul, zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0), smul_mul_smul_comm,
             mul_one] } : Representation ℚ (Multiplicative ℤ) ℚ) :=
  twoPow_not_isRegular_bot

end RepresentationRingSanity

namespace AlgebraicRepresentationRingFallback

open RepresentationRingSanity

/-- With `q = 2 > 0`, `ω_1` is not the trivial character (the fallback at `q = 0`): `ω_1(1) = 2`. -/
theorem quasiCharacter_ne_fallback :
    Representation.quasiCharacter 2 degZ 1 ≠
      Representation.trivial ℂ (Multiplicative ℤ) ℂ := by
  intro h
  have h1 := quasiCharacter_one_one
  rw [h] at h1
  norm_num [Representation.trivial] at h1

/-- With `dim = 1` and `deg g = 2`, `σ(ω_1) = 1`, not the fallback `0`. -/
theorem realPart_ne_fallback :
    Representation.realPart 2 degZ (Multiplicative.ofAdd 2)
      (Representation.quasiCharacter 2 degZ 1) ≠ 0 := by
  rw [realPart_quasiCharacter]
  norm_num

end AlgebraicRepresentationRingFallback
