import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.TraceValue
import Canon.Models.QuantumSlTwoQuasiR
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

noncomputable section

namespace TraceValueSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo QuantumGroup.WeightCartan QuantumGroup.TraceValue
  Finsupp TensorProduct
open scoped Matrix

open SlTwoQuasiRModel (sl2 gram_sl2 sl2QuasiR)

/-- The matrix unit `E₁₂` of `ℚ²`.
See more: Murakami, An introduction to the volume conjecture, Definition 2.3, pdf p. 4.
Catalogue: qt-con-quantum-group-invariant. -/
def e12 : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![0, 1; 0, 0]

/-- The matrix unit `E₂₁` of `ℚ²`.
See more: Murakami, An introduction to the volume conjecture, Definition 2.3, pdf p. 4.
Catalogue: qt-con-quantum-group-invariant. -/
def e21 : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![0, 0; 1, 0]

/-- `Tr₂(P (E₁₂ ⊗ E₂₁)) = E₂₁ E₁₂ = E₂₂`: `partialTrace_comm_mul_map` applied, the product
computed; the order matters (`E₁₂ E₂₁ = E₁₁`). See more: Murakami, An introduction to the volume
conjecture, Definition 2.3, pdf p. 4.
Catalogue: qt-con-quantum-group-invariant. -/
theorem partialTrace_comm_e12_e21 :
    LinearMap.partialTrace ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)
        ((TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap * TensorProduct.map e12 e21) =
      Matrix.toLin' !![0, 0; 0, 1] ∧ e12 * e21 ≠ e21 * e12 := by
  have h1 : e21 * e12 = Matrix.toLin' !![0, 0; 0, 1] := by
    refine LinearMap.ext fun x => funext fun i => ?_
    fin_cases i <;> simp [e12, e21, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : e12 * e21 = Matrix.toLin' !![1, 0; 0, 0] := by
    refine LinearMap.ext fun x => funext fun i => ?_
    fin_cases i <;> simp [e12, e21, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨by rw [partialTrace_comm_mul_map, h1], ?_⟩
  rw [h1, h2]
  intro h
  have := congrArg (fun f : Module.End ℚ (Fin 2 → ℚ) => f (Pi.single 0 1) 0) h
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this

/-- `det (2) = 2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem det_sl2 : (Matrix.of sl2.pairing).det = 2 := by
  rw [Matrix.det_unique]
  exact gram_sl2

/-- `det (2) ≠ 0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem det_sl2_ne : (Matrix.of sl2.pairing).det ≠ 0 := by
  rw [det_sl2]
  norm_num

/-- `v_i = v` for `sl₂`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_sl2 : (SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) = ratParam ℚ := by
  rw [SlTwoModule.param, Matrix.of_apply, gram_sl2]
  norm_num

/-- The weight of `e_j` in `V_N`, as a function on the one vertex.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def wt (N : ℕ) (j : Fin N) : Unit → ℤ := fun _ => SlTwoModule.weight N j

/-- The weights of `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def wts (N : ℕ) : Finset (Unit → ℤ) := Finset.univ.image (wt N)

/-- The projection of `V_N` onto the span of the `e_j` of weight `w`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def proj (N : ℕ) (w : Unit → ℤ) : Module.End (RatFunc ℚ) (Fin N → RatFunc ℚ) :=
  Matrix.toLin' (Matrix.diagonal fun j => if SlTwoModule.weight N j = w () then 1 else 0)

/-- The weights `N - 1 - 2j` are distinct.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem weight_inj {N : ℕ} {i j : Fin N} :
    SlTwoModule.weight N i = SlTwoModule.weight N j ↔ i = j := by
  constructor
  · intro h
    simp only [SlTwoModule.weight] at h
    exact Fin.ext (by omega)
  · rintro rfl
    rfl

/-- `proj N w` at a vector.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem proj_apply (N : ℕ) (w : Unit → ℤ) (x : Fin N → RatFunc ℚ) (i : Fin N) :
    proj N w x i = if SlTwoModule.weight N i = w () then x i else 0 := by
  simp only [proj, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- The weight decomposition of `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isWeightDecomposition (N : ℕ) :
    IsWeightDecomposition (SlTwoModule.rep ℚ sl2 N) (wts N) (proj N) where
  sum_eq_one := by
    rw [wts, Finset.sum_image fun a _ b _ h => weight_inj.1 (congrFun h ())]
    refine LinearMap.ext fun x => funext fun i => ?_
    rw [LinearMap.sum_apply, Finset.sum_apply]
    simp only [proj_apply, wt, weight_inj, Module.End.one_apply]
    rw [Finset.sum_ite_eq]
    simp
  mul_self w _ := by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp only [Module.End.mul_apply, proj_apply]
    split_ifs <;> rfl
  mul_of_ne w w' _ _ hne := by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp only [Module.End.mul_apply, proj_apply, LinearMap.zero_apply, Pi.zero_apply]
    split_ifs with h1 h2
    · exact absurd (funext fun u => by rw [Subsingleton.elim u (), ← h1, ← h2]) hne
    · rfl
    · rfl
  K_mul β w _ := by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, proj_apply,
      SlTwoModule.rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
      SlTwoModule.matRep_K, SlTwoModule.kMat, Matrix.toLinAlgEquiv'_apply,
      Matrix.mulVec_diagonal]
    split_ifs with h
    · rw [param_sl2, h, smul_eq_mul]
      congr 2
      simp [dotProduct]
    · simp

/-- `e_j` lies in its weight piece.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem proj_single (N : ℕ) (j : Fin N) :
    proj N (wt N j) (Pi.single j 1) = Pi.single j 1 := by
  funext i
  rw [proj_apply]
  split_ifs with h
  · rfl
  · rw [wt, weight_inj] at h
    simp [h]

/-- `V_3` is generated over `U⁻` by its highest vector `e_0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem gen_three (x : Fin 3 → RatFunc ℚ) :
    ∃ y ∈ negativePart ℚ (Matrix.of sl2.pairing) (Matrix.of sl2.pairing) 1,
      SlTwoModule.rep ℚ sl2 3 y (Pi.single 0 1) = x := by
  have hF1 : SlTwoModule.rep ℚ sl2 3 (F ()) (Pi.single 0 1) = Pi.single 1 1 :=
    SlTwoTrace.rep_F_single_succ sl2 3 0 1 rfl
  have hF2 : SlTwoModule.rep ℚ sl2 3 (F ()) (Pi.single 1 1) = Pi.single 2 1 :=
    SlTwoTrace.rep_F_single_succ sl2 3 1 2 rfl
  have hFmem : (F () : UqRoot ℚ (Matrix.of sl2.pairing)) ∈ negativePart ℚ (Matrix.of sl2.pairing) (Matrix.of sl2.pairing) 1 :=
    Algebra.subset_adjoin (Set.mem_range_self ())
  refine ⟨algebraMap (RatFunc ℚ) (UqRoot ℚ (Matrix.of sl2.pairing)) (x 0) + x 1 • F () + x 2 • (F () * F ()),
    add_mem (add_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.smul_mem _ hFmem _))
      (Subalgebra.smul_mem _ (mul_mem hFmem hFmem) _), ?_⟩
  rw [map_add, map_add, AlgHom.commutes, map_smul, map_smul, map_mul]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, hF1, hF2,
    Module.algebraMap_end_apply]
  funext j
  fin_cases j <;> simp

/-- The weight-`2` space of `V_3` is the line through `e_0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem line_three (x : Fin 3 → RatFunc ℚ) :
    ∃ c : RatFunc ℚ, proj 3 (wt 3 0) x = c • Pi.single 0 1 := by
  refine ⟨x 0, funext fun i => ?_⟩
  rw [proj_apply]
  fin_cases i <;> simp [wt, SlTwoModule.weight]

/-- `V_3` is generated over `U⁺` by its lowest vector `e_2`:
`x = ρ(x₂ + (x₁ / c) E + (x₀ / c²) E²) e_2`, `c = [2][1] = [1][2]`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem gen_up_three (x : Fin 3 → RatFunc ℚ) :
    ∃ y ∈ positivePart ℚ (Matrix.of sl2.pairing) (Matrix.of sl2.pairing) 1,
      SlTwoModule.rep ℚ sl2 3 y (Pi.single 2 1) = x := by
  obtain ⟨c, hc0, hE2⟩ : ∃ c : RatFunc ℚ, c ≠ 0 ∧
      SlTwoModule.rep ℚ sl2 3 (E ()) (Pi.single 2 1) = c • Pi.single 1 1 :=
    ⟨_, mul_ne_zero (SlTwoTrace.balancedInt_param_ne_zero sl2 (by norm_num))
      (SlTwoTrace.balancedInt_param_ne_zero sl2 (by norm_num)),
      SlTwoTrace.rep_E_single_succ sl2 3 1 2 rfl⟩
  obtain ⟨c', hc0', hE1⟩ : ∃ c : RatFunc ℚ, c ≠ 0 ∧
      SlTwoModule.rep ℚ sl2 3 (E ()) (Pi.single 1 1) = c • Pi.single 0 1 :=
    ⟨_, mul_ne_zero (SlTwoTrace.balancedInt_param_ne_zero sl2 (by norm_num))
      (SlTwoTrace.balancedInt_param_ne_zero sl2 (by norm_num)),
      SlTwoTrace.rep_E_single_succ sl2 3 0 1 rfl⟩
  have hEmem : (E () : UqRoot ℚ (Matrix.of sl2.pairing)) ∈ positivePart ℚ (Matrix.of sl2.pairing) (Matrix.of sl2.pairing) 1 :=
    Algebra.subset_adjoin (Set.mem_range_self ())
  refine ⟨algebraMap (RatFunc ℚ) (UqRoot ℚ (Matrix.of sl2.pairing)) (x 2) + (x 1 / c) • E () +
    (x 0 / (c * c')) • (E () * E ()),
    add_mem (add_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.smul_mem _ hEmem _))
      (Subalgebra.smul_mem _ (mul_mem hEmem hEmem) _), ?_⟩
  rw [map_add, map_add, AlgHom.commutes, map_smul, map_smul, map_mul]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, hE2, map_smul,
    hE1, smul_smul, Module.algebraMap_end_apply]
  funext j
  fin_cases j
  · simp
    field_simp
  · simp
    field_simp
  · simp

/-- `det (2)` divides `adj (2) diag (2) = 2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem dvd_sl2 (j : Unit) :
    (Matrix.of sl2.pairing).det ∣ ((Matrix.of sl2.pairing).adjugate *ᵥ fun i => (Matrix.of sl2.pairing) i i) j := by
  rw [det_sl2]
  simp [Matrix.adjugate_subsingleton, Matrix.mulVec, dotProduct, gram_sl2]

/-- At `sl₂` the twist is `-α`: `twist (2) = -1` (the `K_{-α}` of the print's `µ`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem twist_sl2 : twist (Matrix.of sl2.pairing) = fun _ => -1 := by
  funext j
  simp [twist, Matrix.adjugate_subsingleton, Matrix.mulVec, dotProduct, gram_sl2]

/-- At `sl₂` the twist meets `(e + β, α) = 0`: `twist_spec` applied.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem twist_spec_sl2 (i : Unit) :
    (((1 : Matrix Unit Unit ℤ) i + twist (Matrix.of sl2.pairing)) ᵥ* (Matrix.of sl2.pairing)) i = 0 :=
  twist_spec (Matrix.of sl2.pairing) (gram_transpose sl2) det_sl2_ne dvd_sl2 i

/-- At the Gram matrix of `sl₃`: `twist = (-2, -2)`, i.e. `-2ρ = -2α₁ - 2α₂` in root coordinates
(a reading with `ρ` for `2ρ` gives `(-1, -1)`). See more: Murakami, An introduction to the volume
conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem twist_sl3 : twist !![(2 : ℤ), -1; -1, 2] = ![-2, -2] := by
  funext i
  fin_cases i <;> simp [twist, Matrix.adjugate_fin_two_of, Matrix.det_fin_two_of, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

/-- At `sl₃` the twist meets `(e_i + β, α_i) = 0` at both vertices: `twist_spec` applied at a
Gram matrix of rank two that is not diagonal. See more: Murakami, An introduction to the volume
conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem twist_spec_sl3 (i : Fin 2) :
    (((1 : Matrix (Fin 2) (Fin 2) ℤ) i + twist !![(2 : ℤ), -1; -1, 2]) ᵥ*
      !![(2 : ℤ), -1; -1, 2]) i = 0 := by
  refine twist_spec _ (by ext a b; fin_cases a <;> fin_cases b <;> rfl)
    (by simp [Matrix.det_fin_two_of]) (fun j => ?_) i
  fin_cases j <;> simp [Matrix.adjugate_fin_two_of, Matrix.det_fin_two_of, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

/-- A non-example: `β = -ρ = (-1, -1)` does not meet the twist condition at `sl₃`
(`(e₁ + β, α₁) = 1`). See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem not_twist_half_sl3 :
    (((1 : Matrix (Fin 2) (Fin 2) ℤ) 0 + ![-1, -1]) ᵥ* !![(2 : ℤ), -1; -1, 2]) 0 ≠ 0 := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- `e_0 ≠ 0` in `V_3`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem single_ne_zero (j : Fin 3) : (Pi.single j 1 : Fin 3 → RatFunc ℚ) ≠ 0 := fun h => by
  simpa using congrFun h j

/-- The highest weight of `V_3` is `2`, the lowest `-2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem wt_three : wt 3 0 = (fun _ => 2) ∧ wt 3 2 = (fun _ => -2) := by
  constructor <;> funext u <;> simp [wt, SlTwoModule.weight]

/-- `(2, 2) = 2` and `(-2, -2) = 2` at `sl₂`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanExponent_sl2 :
    cartanExponent (Matrix.of sl2.pairing) (fun _ => 2) (fun _ => 2) = 2 ∧
      cartanExponent (Matrix.of sl2.pairing) (fun _ => -2) (fun _ => -2) = 2 := by
  constructor <;> simp [cartanExponent, Matrix.adjugate_subsingleton, dotProduct, gram_sl2]

/-- In `V_3` (generated over `U⁻` by `e_0`) no weight lies above `2` in height: the weight pieces
of height above `h(2)` vanish.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem high_three : ∀ a ∈ wts 3, height (Matrix.of sl2.pairing) (wt 3 0) < height (Matrix.of sl2.pairing) a → proj 3 a = 0 :=
  fun _ ha hh => proj_eq_zero_of_height_lt_highest (isWeightDecomposition 3)
    (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) (proj_single 3 0) gen_three ha hh

/-- In `V_3` (generated over `U⁺` by `e_2`) no weight lies below `-2` in height.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem low_three : ∀ a ∈ wts 3, height (Matrix.of sl2.pairing) a < height (Matrix.of sl2.pairing) (wt 3 2) → proj 3 a = 0 :=
  fun _ ha hh => proj_eq_zero_of_height_lt_lowest (isWeightDecomposition 3)
    (Finset.mem_image_of_mem _ (Finset.mem_univ 2)) (proj_single 3 2) gen_up_three ha hh

/-- The scalar `a` at `(sl₂, V_3)`: `kinkScalar = v^{-4} = v^{-(N²-1)/2}` at `N = 3` (the print's
`q^{(N²−1)/4}` at `q = v^{-2}`). See more: Murakami, An introduction to the volume conjecture,
§2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem kinkScalar_three :
    kinkScalar ℚ (Matrix.of sl2.pairing) (twist (Matrix.of sl2.pairing)) (wt 3 0) = ratParam ℚ ^ (-4 : ℤ) := by
  rw [kinkScalar, twist_sl2, wt_three.1, cartanExponent_sl2.1]
  simp [dotProduct]

/-- `e_j` is an eigenvector of `ρ(K_α)` on `V_3`, with eigenvalue `v^{2 - 2j}`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem eigen_three (j : Fin 3) :
    (SlTwoModule.rep ℚ sl2 3 (K (Pi.single () 1))).HasEigenvector
      ((ratParam ℚ ^ SlTwoModule.weight 3 j : (RatFunc ℚ)ˣ) : RatFunc ℚ) (Pi.single j 1) := by
  refine Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, single_ne_zero j⟩
  have h := LinearMap.congr_fun ((isWeightDecomposition 3).K_mul (Pi.single () 1) (wt 3 j)
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))) (Pi.single j 1)
  rw [Module.End.mul_apply, proj_single, LinearMap.smul_apply, proj_single] at h
  rw [h]
  congr 3
  simp [dotProduct, wt]

/-- `ρ(K_α)` on `V_3` is annihilated by `Π_{m ∈ T} (X - v^m)` for every `T` containing the weights
`2, 0, -2`: `V_3` is of type 1.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem typeOne_V3 (T : Finset ℤ) (hsub : ∀ j : Fin 3, SlTwoModule.weight 3 j ∈ T) (i : Unit) :
    Polynomial.aeval (SlTwoModule.rep ℚ sl2 3 (K (Pi.single i 1)))
      (Lagrange.nodal T fun m : ℤ => ((ratParam ℚ ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ)) = 0 := by
  cases i
  refine (Pi.basisFun (RatFunc ℚ) (Fin 3)).ext fun j => ?_
  have h0 := Lagrange.eval_nodal_at_node (s := T)
    (v := fun m : ℤ => ((ratParam ℚ ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ)) (hsub j)
  rw [Pi.basisFun_apply, Module.End.aeval_apply_of_hasEigenvector (eigen_three j), h0,
    zero_smul, LinearMap.zero_apply]

/-- `ρ(K_α)` on `V_3` is annihilated by `(X - v²)(X - 1)(X - v⁻²)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem typeOne_three (i : Unit) :
    Polynomial.aeval (SlTwoModule.rep ℚ sl2 3 (K (Pi.single i 1)))
      (Lagrange.nodal ({2, 0, -2} : Finset ℤ)
        fun m : ℤ => ((ratParam ℚ ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ)) = 0 :=
  typeOne_V3 _ (fun j => by fin_cases j <;> simp [SlTwoModule.weight]) i

/-- The weight decomposition of `V_3` built from its type-1 data (the Lagrange idempotents of
`ρ(K_α)` at `v², 1, v⁻²`): `isWeightDecomposition_weightProj` applied.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isWeightDecomposition_weightProj_three :
    IsWeightDecomposition (SlTwoModule.rep ℚ sl2 3)
      (Fintype.piFinset fun _ => ({2, 0, -2} : Finset ℤ))
      (weightProj (SlTwoModule.rep ℚ sl2 3) {2, 0, -2}) :=
  isWeightDecomposition_weightProj typeOne_three ⟨2, by simp⟩

/-- The weight projection built from the type-1 data, computed on `V_3`: `π_n e_j = e_j` if
`e_j` has weight `n`, `0` otherwise (a reading with the Lagrange polynomial at the wrong node
would send `e_0` to `0` under `π_2`). See more: Murakami, An introduction to the volume conjecture,
§2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem weightProj_V3_apply (T : Finset ℤ) (hsub : ∀ j : Fin 3, SlTwoModule.weight 3 j ∈ T)
    (j : Fin 3) {n : ℤ} (hn : n ∈ T) :
    weightProj (SlTwoModule.rep ℚ sl2 3) T (fun _ => n) (Pi.single j 1) =
      if SlTwoModule.weight 3 j = n then Pi.single j 1 else 0 := by
  have hj := hsub j
  have hinj : Set.InjOn (fun m : ℤ => ((ratParam ℚ ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ)) T :=
    fun a _ b _ h => ratParam_zpow_inj h
  have h : weightProj (SlTwoModule.rep ℚ sl2 3) T (fun _ => n) =
      Polynomial.aeval (SlTwoModule.rep ℚ sl2 3 (K (Pi.single () 1)))
        (Lagrange.basis T (fun m : ℤ => ((ratParam ℚ ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ)) n) := by
    simp only [weightProj, lagrangeProj, Fintype.prod_unique]
    exact (Polynomial.aeval_algHom_apply (Algebra.adjoin (RatFunc ℚ)
      (Set.range fun i => SlTwoModule.rep ℚ sl2 3 (K (Pi.single i 1)))).val _ _).symm
  rw [h, Module.End.aeval_apply_of_hasEigenvector (eigen_three j)]
  split_ifs with hjn
  · have h1 := Lagrange.eval_basis_self hinj hn
    rw [hjn, h1, one_smul]
  · have h1 := Lagrange.eval_basis_of_ne
      (v := fun m : ℤ => ((ratParam ℚ ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ)) (Ne.symm hjn) hj
    rw [h1, zero_smul]

/-- At `e_0` (weight `2`): `π_2 e_0 = e_0` and `π_0 e_0 = 0`. See more: Murakami, An introduction to
the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem weightProj_three_values :
    weightProj (SlTwoModule.rep ℚ sl2 3) {2, 0, -2} (fun _ => 2) (Pi.single 0 1) =
        Pi.single 0 1 ∧
      weightProj (SlTwoModule.rep ℚ sl2 3) {2, 0, -2} (fun _ => 0) (Pi.single 0 1) = 0 := by
  have hsub : ∀ j : Fin 3, SlTwoModule.weight 3 j ∈ ({2, 0, -2} : Finset ℤ) := fun j => by
    fin_cases j <;> simp [SlTwoModule.weight]
  constructor
  · rw [weightProj_V3_apply _ hsub 0 (by simp), if_pos (by simp [SlTwoModule.weight])]
  · rw [weightProj_V3_apply _ hsub 0 (by simp), if_neg (by simp [SlTwoModule.weight])]

/-- The weights of `V_3` lie in the larger set of weights `4, 2, 0, -2, -4`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem sub_five (j : Fin 3) : SlTwoModule.weight 3 j ∈ ({4, 2, 0, -2, -4} : Finset ℤ) := by
  fin_cases j <;> simp [SlTwoModule.weight]

/-- No weight of `V_3` lies above its highest weight `2`: over the wider index set
`{4, 2, 0, -2, -4}`, the weight projection `π_4` built from the type-1 data is `0`:
`proj_eq_zero_of_height_lt_highest` applied (`h(2) = 4 < 8 = h(4)`), with `V_3 = U⁻ e_0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem weightProj_four_eq_zero :
    weightProj (SlTwoModule.rep ℚ sl2 3) {4, 2, 0, -2, -4} (fun _ => 4) = 0 :=
  proj_eq_zero_of_height_lt_highest
    (isWeightDecomposition_weightProj (typeOne_V3 _ sub_five) ⟨4, by simp⟩)
    (l := fun _ => 2) (by simp [Fintype.mem_piFinset])
    (by rw [weightProj_V3_apply _ sub_five 0 (by simp), if_pos (by simp [SlTwoModule.weight])])
    gen_three (by simp [Fintype.mem_piFinset])
    (by norm_num [height, Matrix.adjugate_subsingleton, Matrix.mulVec, dotProduct, gram_sl2])

/-- No weight of `V_3` lies below its lowest weight `-2`: `π_{-4} = 0` over `{4, 2, 0, -2, -4}`:
`proj_eq_zero_of_height_lt_lowest` applied (`h(-4) = -8 < -4 = h(-2)`), with `V_3 = U⁺ e_2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem weightProj_neg_four_eq_zero :
    weightProj (SlTwoModule.rep ℚ sl2 3) {4, 2, 0, -2, -4} (fun _ => -4) = 0 :=
  proj_eq_zero_of_height_lt_lowest
    (isWeightDecomposition_weightProj (typeOne_V3 _ sub_five) ⟨4, by simp⟩)
    (m := fun _ => -2) (by simp [Fintype.mem_piFinset])
    (by rw [weightProj_V3_apply _ sub_five 2 (by simp), if_pos (by simp [SlTwoModule.weight])])
    gen_up_three (by simp [Fintype.mem_piFinset])
    (by norm_num [height, Matrix.adjugate_subsingleton, Matrix.mulVec, dotProduct, gram_sl2])

end TraceValueSanity
