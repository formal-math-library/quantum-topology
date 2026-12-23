import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.WeightCartan
import Canon.Models.QuantumSlTwoQuasiR

noncomputable section

namespace WeightCartanSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo QuantumGroup.WeightCartan Finsupp TensorProduct
open scoped Matrix

open SlTwoQuasiRModel (sl2 gram_sl2 sl2QuasiR)

/-- `det (2) = 2 ≠ 0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem det_sl2 : (Matrix.of sl2.pairing).det = 2 := by
  rw [Matrix.det_unique]
  exact gram_sl2

/-- `v_i = v` for `sl₂`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_sl2 : (SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) = ratParam ℚ := by
  rw [SlTwoModule.param, Matrix.of_apply, gram_sl2]
  norm_num

/-- At `sl₃` (Gram matrix `!![2, -1; -1, 2]`), with `α₁ = (2, -1)`, `α₂ = (-1, 2)` written as
their pairings with the simple roots: `(α₁, α₁) = 2`. A reading with `A` in place of
`adj(A)/det A` gives `14`. See more: Murakami, An introduction to the volume conjecture, §2.4,
pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanExponent_sl3_11 :
    cartanExponent !![(2 : ℤ), -1; -1, 2] ![2, -1] ![2, -1] = 2 := by
  simp [cartanExponent, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

/-- At `sl₃`: `(α₁, α₂) = -1` (the reading with `A` gives `-13`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanExponent_sl3_12 :
    cartanExponent !![(2 : ℤ), -1; -1, 2] ![2, -1] ![-1, 2] = -1 := by
  simp [cartanExponent, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

/-- At `sl₂`: `(2, 2) = 2·2/2 = 2`, the exponent of the Cartan part on `e_0 ⊗ e_0` of `V_3`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanExponent_sl2_two : cartanExponent (Matrix.of sl2.pairing) (fun _ => 2) (fun _ => 2) = 2 := by
  simp [cartanExponent, Matrix.adjugate_subsingleton, dotProduct, gram_sl2]

/-- The shift rule applied at `sl₃`, `w = α₁`, `w' = α₂`: `(α₁ + α₁, α₂) = (α₁, α₂) + (α₂)₁`,
that is `-2 = -1 + (-1)`. See more: Murakami, An introduction to the volume conjecture, §2.4,
pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanExponent_add_left_sl3 :
    cartanExponent !![(2 : ℤ), -1; -1, 2] (![2, -1] + rootWeight !![(2 : ℤ), -1; -1, 2] 0)
        ![-1, 2] = -2 := by
  rw [cartanExponent_add_left _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by simp [Matrix.det_fin_two_of]), cartanExponent_sl3_12]
  simp

/-- The shift rule on the right at `sl₃`: `(α₁, α₂ + α₂) = (α₁, α₂) + (α₁)₂ = -2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanExponent_add_right_sl3 :
    cartanExponent !![(2 : ℤ), -1; -1, 2] ![2, -1]
        (![-1, 2] + rootWeight !![(2 : ℤ), -1; -1, 2] 1) = -2 := by
  rw [cartanExponent_add_right _ (by simp [Matrix.det_fin_two_of]), cartanExponent_sl3_12]
  simp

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

/-- The weight decomposition of `V_N`: the coordinate projections grouped by weight, with
`K_β` acting on the weight-`w` piece by `v^{β · w}`. See more: Murakami, An introduction to the
volume conjecture, §2.4, pdf p. 8.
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

/-- The basis vector `e_j` lies in its weight space: `proj N (wt N j) e_j = e_j`.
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

/-- The weight decomposition of `V_3`: three weight spaces, of weights `2`, `0`, `-2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isWeightDecomposition_three :
    IsWeightDecomposition (SlTwoModule.rep ℚ sl2 3) (wts 3) (proj 3) :=
  isWeightDecomposition 3

/-- `V_3` has three distinct weights (the decomposition above is not a single block).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem card_wts_three : (wts 3).card = 3 := by
  rw [wts, Finset.card_image_of_injective _ fun a b h => weight_inj.1 (congrFun h ())]
  rfl

/-- On `V_3`: `π_2 ρ(E) π_2 = 0`, since `E` sends weight `2` to weight `4`, not `2`: the
theorem `proj_E_proj` applied (a reading in which `E` keeps the weight fails: `π_0 ρ(E) π_{-2}`
is not zero, `E e_2 = [2][1] e_1`). See more: Murakami, An introduction to the volume conjecture,
§2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem proj_E_proj_three :
    proj 3 (wt 3 0) * SlTwoModule.rep ℚ sl2 3 (E ()) * proj 3 (wt 3 0) = 0 := by
  refine (isWeightDecomposition 3).proj_E_proj (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)) () fun h => ?_
  have := congrFun h ()
  simp [wt, rootWeight, gram_sl2, SlTwoModule.weight] at this

/-- On `V_3`: `π_{-2} ρ(F) π_{-2} = 0` (`F` lowers the weight by `2`): `proj_F_proj` applied.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem proj_F_proj_three :
    proj 3 (wt 3 2) * SlTwoModule.rep ℚ sl2 3 (F ()) * proj 3 (wt 3 2) = 0 := by
  refine (isWeightDecomposition 3).proj_F_proj (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)) () fun h => ?_
  have := congrFun h ()
  simp [wt, rootWeight, gram_sl2, SlTwoModule.weight] at this

/-- The Cartan part built from the weights of `V_N` meets the rules `IsCartanPart`, for every
`N`: the main theorem applied at `(sl₂, V_N)`. See more: Murakami, An introduction to the volume
conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isCartanPart_V (N : ℕ) :
    QuasiRAction.IsCartanPart (SlTwoModule.rep ℚ sl2 N) (cartanPart (Matrix.of sl2.pairing) (wts N) (proj N)) :=
  isCartanPart_cartanPart (isWeightDecomposition N) (by rw [det_sl2]; norm_num)

/-- At `N = 3`, a closed term. See more: Murakami, An introduction to the volume conjecture, §2.4,
pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isCartanPart_three :
    QuasiRAction.IsCartanPart (SlTwoModule.rep ℚ sl2 3) (cartanPart (Matrix.of sl2.pairing) (wts 3) (proj 3)) :=
  isCartanPart_V 3

/-- The value of the Cartan part on `e_0 ⊗ e_0` in `V_3 ⊗ V_3`: `v^{-(2, 2)} = v^{-2}`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanPart_single_zero :
    cartanPart (Matrix.of sl2.pairing) (wts 3) (proj 3) ((Pi.single 0 1 : Fin 3 → RatFunc ℚ) ⊗ₜ Pi.single 0 1) =
      ((ratParam ℚ ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((Pi.single 0 1 : Fin 3 → RatFunc ℚ) ⊗ₜ Pi.single 0 1) := by
  have hm : wt 3 0 ∈ wts 3 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h := LinearMap.congr_fun ((isWeightDecomposition 3).cartanPart_mul_proj (Matrix.of sl2.pairing) hm hm)
    ((Pi.single 0 1 : Fin 3 → RatFunc ℚ) ⊗ₜ Pi.single 0 1)
  simp only [Module.End.mul_apply, TensorProduct.map_tmul, proj_single, LinearMap.smul_apply]
    at h
  rw [h]
  have he : cartanExponent (Matrix.of sl2.pairing) (wt 3 0) (wt 3 0) = 2 := by
    have : wt 3 0 = fun _ => 2 := by
      funext u
      simp [wt, SlTwoModule.weight]
    rw [this, cartanExponent_sl2_two]
  rw [he]

/-- The height at `sl₃`: `h(α₁) = det A · Σ (adj(A) α₁)_i = 3 · (3 + 0) = 9` (a reading without
the adjugate, `det A · Σ (A α₁)_i = 3 · (5 - 4)`, gives `3`). See more: Murakami, An introduction
to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem height_sl3 : height !![(2 : ℤ), -1; -1, 2] ![2, -1] = 9 := by
  simp [height, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- The height rises along the positive cone: at `sl₃`, `h(0 + A (1, 1)) = h(0) + 9 · 2 = 18`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem height_add_sl3 :
    height !![(2 : ℤ), -1; -1, 2] (0 + !![(2 : ℤ), -1; -1, 2] *ᵥ ![1, 1]) = 18 := by
  rw [height_add_mulVec]
  simp [height, Matrix.det_fin_two_of, Fin.sum_univ_two]

/-- `det (2) ≠ 0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem det_sl2_ne : (Matrix.of sl2.pairing).det ≠ 0 := by
  rw [det_sl2]
  norm_num

/-- `V_3` is generated over `U⁻` by its highest vector `e_0`: `x = ρ(x₀ + x₁ F + x₂ F²) e_0`.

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

/-- The twist `β = -α` meets `(e + β, α) = 0` at `sl₂`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem twist_sl2 (i : Unit) :
    (((1 : Matrix Unit Unit ℤ) i + fun _ => -1) ᵥ* (Matrix.of sl2.pairing)) i = 0 := by
  simp [Matrix.vecMul, dotProduct]

end WeightCartanSanity
