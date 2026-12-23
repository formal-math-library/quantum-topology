import Canon.RepresentationTheory.GeometricLanglands.Whittaker.Character

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.WhittakerCharacterSanity

/-- A commutative algebra is an abelian Lie algebra, `[A, A] = 0`. -/
lemma derived_eq_bot (A : Type) [CommRing A] [Algebra ℚ A] :
    (derivedSeries ℚ A 1).toSubmodule = ⊥ := by
  rw [LieSubmodule.toSubmodule_eq_bot]
  change ⁅(⊤ : LieIdeal ℚ A), (⊤ : LieIdeal ℚ A)⁆ = ⊥
  rw [LieSubmodule.lie_eq_bot_iff]
  intro x _ y _
  exact sub_eq_zero.mpr (mul_comm _ _)

/-- The simple-root basis of `n/[n,n]` for `𝔰𝔩₂` (`n = ℚ e`). -/
def basisSl2 : Module.Basis Unit ℚ (ℚ ⧸ (derivedSeries ℚ ℚ 1).toSubmodule) :=
  (Module.Basis.singleton Unit ℚ).map (Submodule.quotEquivOfEqBot _ (derived_eq_bot ℚ)).symm

/-- The simple-root basis of `n/[n,n]` for `𝔰𝔩₂ × 𝔰𝔩₂` (`n = ℚ e₁ ⊕ ℚ e₂`). -/
def basisSl2Sq :
    Module.Basis (Fin 2) ℚ ((Fin 2 → ℚ) ⧸ (derivedSeries ℚ (Fin 2 → ℚ) 1).toSubmodule) :=
  (Pi.basisFun ℚ (Fin 2)).map (Submodule.quotEquivOfEqBot _ (derived_eq_bot (Fin 2 → ℚ))).symm

/-- `∑_i ē_i^*` on `n/[n,n]` for `𝔰𝔩₂`. -/
lemma coordSum_sl2 (x : ℚ) : (∑ i, basisSl2.coord i) (Submodule.Quotient.mk x) = x := by
  simp only [basisSl2, Finset.univ_unique, Finset.sum_singleton, Module.Basis.coord_apply,
    Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Submodule.quotEquivOfEqBot_apply_mk, Module.Basis.singleton_repr]

/-- `∑_i ē_i^*` on `n/[n,n]` for `𝔰𝔩₂ × 𝔰𝔩₂`. -/
lemma coordSum_sl2Sq (x : Fin 2 → ℚ) :
    (∑ i, basisSl2Sq.coord i) (Submodule.Quotient.mk x) = x 0 + x 1 := by
  simp only [basisSl2Sq, Fin.sum_univ_two, LinearMap.add_apply, Module.Basis.coord_apply,
    Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Submodule.quotEquivOfEqBot_apply_mk, Pi.basisFun_repr]

/-- Test (`𝔰𝔩₂`): `ψ(e t⁻¹) = Res_{t=0} t⁻¹ dt = 1`.
Catalogue: rt-def-affine-whittaker-character. -/
theorem affineWhittakerCharacter_sl2_residue :
    affineWhittakerCharacter basisSl2 (HahnSeries.single (-1 : ℤ) (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 1 := by
  refine (affineWhittakerCharacter_tmul basisSl2 _ _).trans ?_
  rw [coordSum_sl2, HahnSeries.coeff_single, if_pos rfl, one_mul]

/-- The affine Whittaker character of `𝔰𝔩₂` vanishes on the constant loop `t⁰ ⊗ 1`: only the
`t⁻¹` coefficient contributes to the residue.
Catalogue: rt-def-affine-whittaker-character. -/
theorem affineWhittakerCharacter_sl2_constant :
    affineWhittakerCharacter basisSl2 (HahnSeries.single (0 : ℤ) (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 0 := by
  refine (affineWhittakerCharacter_tmul basisSl2 _ _).trans ?_
  rw [coordSum_sl2, HahnSeries.coeff_single, if_neg (by norm_num), zero_mul]

/-- Test (Frenkel's formula, `𝔰𝔩₂ × 𝔰𝔩₂`): `χ((x₁, x₂) t⁻¹) = x₁ + x₂`, the sum over both simple
roots of the residues.
Catalogue: rt-def-character-n-used-drinfeld-sokolov-reduction. -/
theorem affineWhittakerLoopCharacter_sl2Sq (x : Fin 2 → ℚ) :
    (affineWhittakerLoopCharacter basisSl2Sq).toLinearMap
      (HahnSeries.single (-1 : ℤ) (1 : ℚ) ⊗ₜ[ℚ] x) = x 0 + x 1 := by
  refine (affineWhittakerCharacter_tmul basisSl2Sq _ _).trans ?_
  rw [coordSum_sl2Sq, HahnSeries.coeff_single, if_pos rfl, one_mul]

/-- The Heisenberg nilradical `n` of `𝔰𝔩₃`, the strictly upper triangular matrices. -/
def heis : LieSubalgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ) where
  carrier := {x | ∀ i j, j ≤ i → x i j = 0}
  add_mem' {x y} hx hy i j hij := by rw [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' t x hx i j hij := by rw [Matrix.smul_apply, hx i j hij, smul_zero]
  lie_mem' {x y} hx hy i j hij := by
    have h (a b : Matrix (Fin 3) (Fin 3) ℚ) (ha : ∀ i j, j ≤ i → a i j = 0)
        (hb : ∀ i j, j ≤ i → b i j = 0) : (a * b) i j = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun l _ => (le_or_gt l i).elim
        (fun hl => by rw [ha i l hl, zero_mul]) fun hl => by rw [hb l j (hij.trans hl.le), mul_zero]
    rw [Ring.lie_def, Matrix.sub_apply, h x y hx hy, h y x hy hx, sub_self]

/-- `e₁₂ ∈ n`. -/
def heisE12 : heis := ⟨Matrix.single 0 1 1, fun i j hij => by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)⟩

/-- `e₂₃ ∈ n`. -/
def heisE23 : heis := ⟨Matrix.single 1 2 1, fun i j hij => by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)⟩

/-- The projection `n → ℚ²`, `x ↦ (x₁₂, x₂₃)`, the coordinates of `n/[n,n]`. -/
def heisProj : heis →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x := ![(x : Matrix (Fin 3) (Fin 3) ℚ) 0 1, (x : Matrix (Fin 3) (Fin 3) ℚ) 1 2]
  map_add' x y := by
    ext i; fin_cases i <;> rfl
  map_smul' t x := by
    ext i; fin_cases i <;> rfl

/-- `[e₁₂, e₂₃] = e₁₃`. -/
lemma coe_lie_heisE12_heisE23 :
    ((⁅heisE12, heisE23⁆ : heis) : Matrix (Fin 3) (Fin 3) ℚ) = Matrix.single 0 2 1 := by
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  change Matrix.single 0 1 1 * Matrix.single 1 2 1 - Matrix.single 1 2 1 * Matrix.single 0 1 1 = _
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (1 : ℚ) (1 : Fin 3) (2 : Fin 3)
    0 (by decide), mul_one, sub_zero]

/-- The vanishing entries of `x ∈ n`. -/
lemma heis_low (x : Matrix (Fin 3) (Fin 3) ℚ) (hx : x ∈ heis) :
    x 0 0 = 0 ∧ x 1 0 = 0 ∧ x 1 1 = 0 ∧ x 2 1 = 0 ∧ x 2 2 = 0 :=
  ⟨hx 0 0 le_rfl, hx 1 0 (by decide), hx 1 1 le_rfl, hx 2 1 (by decide), hx 2 2 le_rfl⟩

/-- `[n, n] = ker (x ↦ (x₁₂, x₂₃))`. -/
lemma heis_derived : (derivedSeries ℚ heis 1).toSubmodule = LinearMap.ker heisProj := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  refine le_antisymm ?_ fun x hx => ?_
  · rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨⟨x, hx⟩, -, ⟨y, hy⟩, -, rfl⟩
    obtain ⟨hx00, hx10, hx11, hx21, hx22⟩ := heis_low x hx
    obtain ⟨hy00, hy10, hy11, hy21, hy22⟩ := heis_low y hy
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext i
    fin_cases i <;>
      simp only [heisProj, LinearMap.coe_mk, AddHom.coe_mk, LieSubalgebra.coe_bracket,
        Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        hx00, hx10, hx11, hx21, hx22, hy00, hy10, hy11, hy21, hy22, zero_mul, mul_zero, add_zero,
        sub_self]
  · obtain ⟨x, hx0⟩ := x
    obtain ⟨hx00, hx10, hx11, hx21, hx22⟩ := heis_low x hx0
    have h01 : x 0 1 = 0 := congrFun hx 0
    have h12 : x 1 2 = 0 := congrFun hx 1
    have hx20 : x 2 0 = 0 := hx0 2 0 (by decide)
    have h : (⟨x, hx0⟩ : heis) = x 0 2 • ⁅heisE12, heisE23⁆ := by
      refine Subtype.ext ?_
      rw [SetLike.val_smul, coe_lie_heisE12_heisE23]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, and_true, and_false, and_self,
          if_true, if_false, mul_one, mul_zero, hx00, hx10, hx11, hx21, hx22, h01, h12,
          hx20]
    rw [LieSubmodule.mem_toSubmodule, h]
    exact Submodule.smul_mem _ _
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))

/-- `heisProj x = (x₁₂, x₂₃)`. -/
lemma heisProj_apply (x : heis) :
    heisProj x = ![(x : Matrix (Fin 3) (Fin 3) ℚ) 0 1, (x : Matrix (Fin 3) (Fin 3) ℚ) 1 2] :=
  rfl

/-- `x ↦ (x₁₂, x₂₃)` is onto `ℚ²`. -/
lemma heisProj_surjective : Function.Surjective heisProj := fun v =>
  ⟨v 0 • heisE12 + v 1 • heisE23, by
    ext i
    fin_cases i <;>
      simp only [heisProj, heisE12, heisE23, LinearMap.coe_mk, AddHom.coe_mk,
        AddMemClass.coe_add, SetLike.val_smul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, and_self, if_true, if_false,
        mul_one, mul_zero, add_zero, zero_add]⟩

/-- The basis `ē₁₂, ē₂₃` of `n/[n,n]` for the Heisenberg nilradical of `𝔰𝔩₃`. -/
def basisHeis : Module.Basis (Fin 2) ℚ (heis ⧸ (derivedSeries ℚ heis 1).toSubmodule) :=
  (Pi.basisFun ℚ (Fin 2)).map
    ((Submodule.quotEquivOfEq _ _ heis_derived).trans
      (heisProj.quotKerEquivOfSurjective heisProj_surjective)).symm

/-- `∑_i ē_i^*` on `n/[n,n]` for the Heisenberg nilradical: `x̄ ↦ x₁₂ + x₂₃`. -/
lemma coordSum_heis (x : heis) :
    (∑ i, basisHeis.coord i) (Submodule.Quotient.mk x) =
      (x : Matrix (Fin 3) (Fin 3) ℚ) 0 1 + (x : Matrix (Fin 3) (Fin 3) ℚ) 1 2 := by
  simp only [basisHeis, Fin.sum_univ_two, LinearMap.add_apply, Module.Basis.coord_apply,
    Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk, Pi.basisFun_repr,
    heisProj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Non-abelian `n` (the Heisenberg nilradical of `𝔰𝔩₃`, `[n, n] = ℚ e₁₃ ≠ 0`): `χ` factors through
`n/[n,n]`, `χ(t⁻¹ ⊗ [e₁₂, e₂₃]) = 0`, while `χ(t⁻¹ ⊗ e₁₂) = 1`.
Catalogue: rt-def-character-n-used-drinfeld-sokolov-reduction. -/
theorem affineWhittakerLoopCharacter_heis :
    (affineWhittakerLoopCharacter basisHeis).toLinearMap
        (HahnSeries.single (-1 : ℤ) (1 : ℚ) ⊗ₜ[ℚ] ⁅heisE12, heisE23⁆) = 0 ∧
      (affineWhittakerLoopCharacter basisHeis).toLinearMap
        (HahnSeries.single (-1 : ℤ) (1 : ℚ) ⊗ₜ[ℚ] heisE12) = 1 := by
  refine ⟨(affineWhittakerCharacter_tmul basisHeis _ _).trans ?_,
    (affineWhittakerCharacter_tmul basisHeis _ _).trans ?_⟩
  · rw [coordSum_heis, coe_lie_heisE12_heisE23, HahnSeries.coeff_single, if_pos rfl, one_mul]
    simp only [Matrix.single_apply, Fin.isValue, Fin.reduceEq, and_false, false_and, if_false,
      add_zero]
  · rw [coordSum_heis, HahnSeries.coeff_single, if_pos rfl, one_mul]
    simp only [heisE12, Matrix.single_apply, Fin.isValue, Fin.reduceEq, and_self,
      if_true, if_false, add_zero]

/-- `f dt` realises the Whittaker character: `⟨f dt, e_i t⁻¹⟩ = κ(f, e_i) = 1` for each simple root.
Catalogue: rt-con-principal-nilpotent-element-f-realizing-whittaker-character-. -/
theorem whittakerFunctional_simple {k g I : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    [Fintype I] [DecidableEq I] (D : PrincipalNilpotentDatum k g I) (i : I) :
    D.whittakerFunctional (HahnSeries.single (-1 : ℤ) (1 : k) ⊗ₜ D.e i) = 1 := by
  show (1 * HahnSeries.single (-1 : ℤ) (1 : k)).coeff (-1) * D.form D.principalNilpotent (D.e i) = 1
  rw [one_mul, HahnSeries.coeff_single, if_pos rfl, one_mul,
    PrincipalNilpotentDatum.principalNilpotent, map_sum, LinearMap.sum_apply]
  have hs (j : I) : D.form (D.f j) (D.e i) = if i = j then 1 else 0 := by
    rw [D.isSymm.eq, D.form_e_f]
  simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Conductor `0`: `⟨f dt, e_i t⁰⟩ = 0`.
Catalogue: rt-con-principal-nilpotent-element-f-realizing-whittaker-character-. -/
theorem whittakerFunctional_constant {k g I : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    [Fintype I] [DecidableEq I] (D : PrincipalNilpotentDatum k g I) (i : I) :
    D.whittakerFunctional (1 ⊗ₜ D.e i) = 0 := by
  show (1 * 1 : LaurentSeries k).coeff (-1) * D.form D.principalNilpotent (D.e i) = 0
  rw [one_mul, HahnSeries.coeff_one, if_neg (by norm_num), zero_mul]

/-- The trace form `κ(x, y) = tr(xy)` of `𝔤𝔩₂`. -/
def traceForm2 : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  (LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂ (Matrix.traceLinearMap (Fin 2) ℚ ℚ)

/-- `traceForm2 x y = tr(xy)`. -/
lemma traceForm2_apply (x y : Matrix (Fin 2) (Fin 2) ℚ) : traceForm2 x y = (x * y).trace := rfl

/-- The diagonal Cartan subalgebra of `𝔤𝔩₂`. -/
def diagGl2 : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {x | x 0 1 = 0 ∧ x 1 0 = 0}
  add_mem' {x y} hx hy := ⟨by rw [Matrix.add_apply, hx.1, hy.1, add_zero],
    by rw [Matrix.add_apply, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' t x hx := ⟨by rw [Matrix.smul_apply, hx.1, smul_zero],
    by rw [Matrix.smul_apply, hx.2, smul_zero]⟩
  lie_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, hx.1, hx.2, hy.1, hy.2, mul_zero, zero_mul, add_zero, sub_self,
      and_self]

/-- Membership in the diagonal Cartan subalgebra. -/
lemma mem_diagGl2 (x : Matrix (Fin 2) (Fin 2) ℚ) : x ∈ diagGl2 ↔ x 0 1 = 0 ∧ x 1 0 = 0 :=
  Iff.rfl

/-- `E₁₁` is diagonal. -/
lemma single_zero_zero_mem_diagGl2 : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ diagGl2 :=
  ⟨rfl, rfl⟩

/-- The diagonal subalgebra is abelian. -/
instance : IsLieAbelian diagGl2 where
  trivial x y := by
    obtain ⟨x, hx01, hx10⟩ := x
    obtain ⟨y, hy01, hy10⟩ := y
    refine Subtype.ext ?_
    change x * y - y * x = 0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply,
        hx01, hx10, hy01, hy10, mul_zero, zero_mul, add_zero, zero_add, sub_self, mul_comm,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]

/-- The diagonal subalgebra is a Cartan subalgebra of `𝔤𝔩₂` (abelian, self-normalizing). -/
instance : diagGl2.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) diagGl2.le_normalizer
    have h := (diagGl2.mem_normalizer_iff x).1 hx _ single_zero_zero_mem_diagGl2
    rw [mem_diagGl2, Ring.lie_def] at h
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply,
      Fin.isValue, zero_ne_one, and_true, true_and, and_false, and_self, if_true, if_false,
      mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_sub, sub_zero, neg_eq_zero] at h
    exact ⟨h.1, h.2⟩

/-- The simple root `α = ε₁ - ε₂` of `𝔤𝔩₂` on the diagonal Cartan subalgebra. -/
def alphaGl2 : diagGl2 → ℚ := fun h =>
  (h : Matrix (Fin 2) (Fin 2) ℚ) 0 0 - (h : Matrix (Fin 2) (Fin 2) ℚ) 1 1

/-- `E₁₂` spans the root space of `α`. -/
lemma single_zero_one_mem_rootSpace :
    (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ rootSpace diagGl2 alphaGl2 := by
  refine (LieModule.mem_genWeightSpace _ _ _).2 fun h => ⟨1, ?_⟩
  obtain ⟨h, h01, h10⟩ := h
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply,
    Module.End.one_apply, LieSubalgebra.coe_bracket_of_module, Ring.lie_def]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [alphaGl2, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, and_true, true_and, and_false,
      false_and, and_self, if_true, if_false, mul_one, mul_zero, one_mul, zero_mul, add_zero,
      zero_add, sub_self, h01, h10]

/-- `E₂₁` spans the root space of `-α`. -/
lemma single_one_zero_mem_rootSpace :
    (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ rootSpace diagGl2 (-alphaGl2) := by
  refine (LieModule.mem_genWeightSpace _ _ _).2 fun h => ⟨1, ?_⟩
  obtain ⟨h, h01, h10⟩ := h
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply,
    Module.End.one_apply, LieSubalgebra.coe_bracket_of_module, Ring.lie_def]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [alphaGl2, Pi.neg_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, and_true, true_and, and_false,
      false_and, and_self, if_true, if_false, mul_one, mul_zero, one_mul, zero_mul, add_zero,
      zero_add, sub_self, h01, h10]
  ring

/-- A diagonal `h` acts on the matrix units by `[h, y]_{ij} = (h_ii - h_jj) y_ij`. -/
lemma lie_diagGl2_apply (h : diagGl2) (y : Matrix (Fin 2) (Fin 2) ℚ) (i j : Fin 2) :
    ⁅(h : Matrix (Fin 2) (Fin 2) ℚ), y⁆ i j =
      ((h : Matrix (Fin 2) (Fin 2) ℚ) i i - (h : Matrix (Fin 2) (Fin 2) ℚ) j j) * y i j := by
  obtain ⟨h, h01, h10⟩ := h
  fin_cases i <;> fin_cases j <;>
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, h01, h10, zero_mul, mul_zero, add_zero, zero_add] <;> ring

/-- `((ad h - c)^n y)_{ij} = (h_ii - h_jj - c)^n y_ij` for diagonal `h`. -/
lemma pow_toEnd_diagGl2_apply (h : diagGl2) (c : ℚ) (n : ℕ) (y : Matrix (Fin 2) (Fin 2) ℚ)
    (i j : Fin 2) :
    (((LieModule.toEnd ℚ diagGl2 (Matrix (Fin 2) (Fin 2) ℚ) h - c • 1) ^ n) y) i j =
      ((h : Matrix (Fin 2) (Fin 2) ℚ) i i - (h : Matrix (Fin 2) (Fin 2) ℚ) j j - c) ^ n *
        y i j := by
  induction n generalizing y with
  | zero => rw [pow_zero, pow_zero, one_mul, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
      LinearMap.smul_apply, Module.End.one_apply, LieSubalgebra.coe_bracket_of_module,
      Matrix.sub_apply, Matrix.smul_apply, lie_diagGl2_apply, smul_eq_mul]
    ring

/-- The roots of `(𝔤𝔩₂, diagonal)` are `0` and `±α`. -/
lemma eq_of_rootSpace_diagGl2_ne_bot (χ : diagGl2 → ℚ) (hχ : rootSpace diagGl2 χ ≠ ⊥) :
    χ = 0 ∨ χ = alphaGl2 ∨ χ = -alphaGl2 := by
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ rootSpace diagGl2 χ, x ≠ 0 := by
    by_contra! h
    exact hχ ((LieSubmodule.eq_bot_iff _).2 h)
  obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ 0 := by
    by_contra! h
    exact hx0 (Matrix.ext h)
  have hχh (h : diagGl2) :
      χ h = (h : Matrix (Fin 2) (Fin 2) ℚ) i i - (h : Matrix (Fin 2) (Fin 2) ℚ) j j := by
    obtain ⟨n, hn⟩ := (LieModule.mem_genWeightSpace _ _ _).1 hx h
    have h' := congrFun (congrFun hn i) j
    rw [pow_toEnd_diagGl2_apply, Matrix.zero_apply, mul_eq_zero] at h'
    exact (sub_eq_zero.1 (eq_zero_of_pow_eq_zero (h'.resolve_right hij))).symm
  fin_cases i <;> fin_cases j
  · exact Or.inl (funext fun h => (hχh h).trans (sub_self _))
  · exact Or.inr (Or.inl (funext hχh))
  · exact Or.inr (Or.inr (funext fun h => (hχh h).trans (neg_sub _ _).symm))
  · exact Or.inl (funext fun h => (hχh h).trans (sub_self _))

/-- The diagonal subalgebra splits `𝔤𝔩₂`: `𝔤𝔩₂ = 𝔥 ⊕ 𝔤_α ⊕ 𝔤_{-α}`. -/
lemma iSup_rootSpace_diagGl2 :
    ⨆ χ : diagGl2 → ℚ, rootSpace diagGl2 χ = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hd : x - x 1 0 • Matrix.single 1 0 1 - x 0 1 • Matrix.single 0 1 1 ∈ diagGl2 := by
    refine ⟨?_, ?_⟩ <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        Fin.isValue, zero_ne_one, one_ne_zero, and_self, if_true, if_false, mul_one, mul_zero,
        sub_zero, sub_self]
  rw [← sub_add_cancel x (x 1 0 • Matrix.single 1 0 1),
    ← sub_add_cancel (x - _) (x 0 1 • Matrix.single 0 1 1)]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact LieSubmodule.mem_iSup_of_mem 0 (toLieSubmodule_le_rootSpace_zero ℚ _ diagGl2 hd)
  · exact LieSubmodule.mem_iSup_of_mem alphaGl2
      (Submodule.smul_mem _ _ single_zero_one_mem_rootSpace)
  · exact LieSubmodule.mem_iSup_of_mem (-alphaGl2)
      (Submodule.smul_mem _ _ single_one_zero_mem_rootSpace)

/-- The principal nilpotent datum of `𝔤𝔩₂`: trace form, the diagonal Cartan subalgebra,
`α = ε₁ - ε₂`, `e = E₁₂`, `f = E₂₁`. -/
def gl2Datum : PrincipalNilpotentDatum ℚ (Matrix (Fin 2) (Fin 2) ℚ) Unit where
  form := traceForm2
  lieInvariant := by
    intro x y z
    show ((x * y - y * x) * z).trace = -(y * (x * z - z * x)).trace
    have h := Matrix.trace_mul_comm x (y * z)
    simp only [sub_mul, mul_sub, Matrix.trace_sub, Matrix.mul_assoc] at h ⊢
    linear_combination h
  nondegenerate := by
    refine (show LinearMap.SeparatingLeft _ ∧ LinearMap.SeparatingRight _ from ⟨?_, ?_⟩)
    · intro x hx
      ext i j
      have h := hx (Matrix.single j i 1)
      rw [traceForm2_apply, Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at h
      rw [h, Matrix.zero_apply]
    · intro y hy
      ext i j
      have h := hy (Matrix.single j i 1)
      rw [traceForm2_apply, Matrix.trace_single_mul, one_smul] at h
      rw [h, Matrix.zero_apply]
  isSymm := ⟨fun x y => Matrix.trace_mul_comm x y⟩
  cartan := diagGl2
  iSup_rootSpace_eq_top := iSup_rootSpace_diagGl2
  simpleRoot _ := alphaGl2
  linearIndependent_simpleRoot := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    have h1 := congrFun h ⟨Matrix.single 0 0 1, single_zero_zero_mem_diagGl2⟩
    simp only [alphaGl2, Matrix.single_apply, Pi.zero_apply, Fin.isValue, and_self, if_true,
      zero_ne_one, if_false, sub_zero] at h1
    exact one_ne_zero h1
  exists_eq_sum_simpleRoot χ hχ := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rcases eq_of_rootSpace_diagGl2_ne_bot χ hχ with rfl | rfl | rfl
    · exact ⟨0, Or.inl (zero_smul ℕ _).symm⟩
    · exact ⟨1, Or.inl (one_smul ℕ _).symm⟩
    · exact ⟨1, Or.inr (by rw [Pi.one_apply, one_smul])⟩
  e _ := Matrix.single 0 1 1
  f _ := Matrix.single 1 0 1
  e_mem_rootSpace _ := single_zero_one_mem_rootSpace
  f_mem_rootSpace _ := single_one_zero_mem_rootSpace
  f_ne_zero _ h := one_ne_zero
    ((Matrix.single_apply_same (1 : Fin 2) (0 : Fin 2) (1 : ℚ)).symm.trans
      (congrFun (congrFun h 1) 0))
  form_e_f := by
    intros
    simp only [traceForm2_apply, Matrix.single_mul_single_same, mul_one,
      Matrix.trace_single_eq_same, if_true]

/-- Non-instance (`𝔤𝔩₂`): `f dt` does not see the negative part, `⟨f dt, E₂₁ t⁻¹⟩ = tr(E₂₁²) = 0`,
so the functional is `κ(f, -)`, not `κ(e, -)`.
Catalogue: rt-con-principal-nilpotent-element-f-realizing-whittaker-character-. -/
theorem gl2_whittakerFunctional_f :
    gl2Datum.whittakerFunctional
      (HahnSeries.single (-1 : ℤ) (1 : ℚ) ⊗ₜ Matrix.single 1 0 1) = 0 := by
  show (1 * HahnSeries.single (-1 : ℤ) (1 : ℚ)).coeff (-1) *
    gl2Datum.form gl2Datum.principalNilpotent (Matrix.single 1 0 1) = 0
  simp only [gl2Datum, PrincipalNilpotentDatum.principalNilpotent, Finset.univ_unique,
    Finset.sum_singleton, traceForm2_apply,
    Matrix.single_mul_single_of_ne (1 : ℚ) (1 : Fin 2) (0 : Fin 2) 1 (zero_ne_one (α := Fin 2)),
    Matrix.trace_zero, mul_zero]

/-- Non-instance (`𝔤𝔩₂`): `𝔤𝔩₂` has no principal nilpotent datum without its simple root. With
`I = ∅` every root would be `0`, so `𝔤𝔩₂ = 𝔤_0 = 𝔥` and `E₁₁ ∈ 𝔥`; but `ad E₁₁` fixes `E₁₂ ∈ 𝔤_0`.
Catalogue: rt-con-principal-nilpotent-element-f-realizing-whittaker-character-. -/
theorem isEmpty_principalNilpotentDatum_gl2_empty :
    IsEmpty (PrincipalNilpotentDatum ℚ (Matrix (Fin 2) (Fin 2) ℚ) Empty) := by
  refine ⟨fun D => ?_⟩
  have h0 : rootSpace D.cartan 0 = ⊤ := by
    refine eq_top_iff.2 (D.iSup_rootSpace_eq_top ▸ iSup_le fun χ => ?_)
    by_cases hχ : rootSpace D.cartan χ = ⊥
    · rw [hχ]
      exact bot_le
    · obtain ⟨c, hc | hc⟩ := D.exists_eq_sum_simpleRoot χ hχ <;>
        simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero] at hc <;> rw [hc]
  have hE11 : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ D.cartan := by
    have h := rootSpace_zero_eq ℚ (Matrix (Fin 2) (Fin 2) ℚ) D.cartan
    rw [h0] at h
    exact (LieSubalgebra.mem_toLieSubmodule _).1 (h ▸ LieSubmodule.mem_top _)
  have hE12 : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ rootSpace D.cartan 0 :=
    h0 ▸ LieSubmodule.mem_top _
  obtain ⟨n, hn⟩ := (LieModule.mem_genWeightSpace _ _ _).1 hE12 ⟨_, hE11⟩
  have hfix (m : ℕ) : ((LieModule.toEnd ℚ D.cartan (Matrix (Fin 2) (Fin 2) ℚ) ⟨_, hE11⟩ -
      (0 : D.cartan → ℚ) ⟨_, hE11⟩ • 1) ^ m) (Matrix.single 0 1 1) = Matrix.single 0 1 1 := by
    induction m with
    | zero => rw [pow_zero, Module.End.one_apply]
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, Pi.zero_apply, zero_smul, sub_zero,
        LieModule.toEnd_apply_apply, LieSubalgebra.coe_bracket_of_module, Ring.lie_def]
      change Matrix.single 0 0 1 * Matrix.single 0 1 1 - Matrix.single 0 1 1 * Matrix.single 0 0 1 =
        (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ)
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (1 : ℚ) (0 : Fin 2)
        (1 : Fin 2) (0 : Fin 2) (one_ne_zero (α := Fin 2)), mul_one, sub_zero]
  rw [hfix] at hn
  exact one_ne_zero ((Matrix.single_apply_same (0 : Fin 2) (1 : Fin 2) (1 : ℚ)).symm.trans
    (congrFun (congrFun hn 0) 1))

/-- `prim → 𝔤^∨` lifts the action: `ρ(φ(x)) = σ(x)`.
Catalogue: rt-con-nilpotent-homomorphism-prim-g. -/
theorem tannakianLift_spec {k P G V : Type*} [Field k] [LieRing P] [LieAlgebra k P] [LieRing G]
    [LieAlgebra k G] [AddCommGroup V] [Module k V] (ρ : G →ₗ⁅k⁆ Module.End k V)
    (hρ : Function.Injective ρ) (σ : P →ₗ⁅k⁆ Module.End k V) (hσ : ∀ x, σ x ∈ ρ.range) (x : P) :
    ρ (LieHom.tannakianLift ρ hρ σ hσ x) = σ x := by
  change ρ ((LieEquiv.ofInjective ρ hρ).symm ⟨σ x, hσ x⟩) = σ x
  rw [← LieEquiv.ofInjective_apply ρ hρ, LieEquiv.apply_symm_apply]

/-- `prim → 𝔤^∨` is the unique Lie homomorphism lifting the action.
Catalogue: rt-con-nilpotent-homomorphism-prim-g. -/
theorem tannakianLift_unique {k P G V : Type*} [Field k] [LieRing P] [LieAlgebra k P] [LieRing G]
    [LieAlgebra k G] [AddCommGroup V] [Module k V] (ρ : G →ₗ⁅k⁆ Module.End k V)
    (hρ : Function.Injective ρ) (σ : P →ₗ⁅k⁆ Module.End k V) (hσ : ∀ x, σ x ∈ ρ.range)
    (φ : P →ₗ⁅k⁆ G) (hφ : ∀ x, ρ (φ x) = σ x) : φ = LieHom.tannakianLift ρ hρ σ hσ :=
  LieHom.ext fun x => hρ ((hφ x).trans (tannakianLift_spec ρ hρ σ hσ x).symm)

/-- Test (`𝔰𝔩₂`): `e t⁻¹` acts on `k_ψ` by `ψ(e t⁻¹) = 1`: `k_ψ` is neither trivial nor `k_{-ψ}`.
Catalogue: rt-def-character-module-k-factorization-algebra. -/
theorem characterModule_sl2 :
    ⁅HahnSeries.single (-1 : ℤ) (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ),
      (show (affineWhittakerLoopCharacter basisSl2).CharacterModule from (1 : ℚ))⁆ =
      (show (affineWhittakerLoopCharacter basisSl2).CharacterModule from (1 : ℚ)) := by
  change (affineWhittakerLoopCharacter basisSl2).toLinearMap
    (HahnSeries.single (-1 : ℤ) (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) • (1 : ℚ) = 1
  rw [smul_eq_mul, mul_one]
  exact affineWhittakerCharacter_sl2_residue

/-- Unitality: `n[[t]]` acts trivially on `k_χ`.
Catalogue: rt-def-character-module-k-factorization-algebra. -/
theorem characterModule_arc {k n : Type*} [Field k] [LieRing n] [LieAlgebra k n]
    (χ : LoopCharacter k n) (f : PowerSeries k) (x : n) (a : χ.CharacterModule) :
    ⁅(f : LaurentSeries k) ⊗ₜ[k] x, a⁆ = 0 := by
  change χ.toLinearMap ((f : LaurentSeries k) ⊗ₜ[k] x) • a = 0
  rw [χ.map_arc, zero_smul]

end LieAlgebra.WhittakerCharacterSanity

namespace LieAlgebra.WhittakerCharacterSanity

/-- The datum's character takes the value `1` on every simple root vector:
`ψ(t⁻¹ ⊗ e_i) = κ(f, e_i) = 1`, so no simple root is degenerate.
Catalogue: rt-def-affine-whittaker-character. -/
theorem affineWhittakerCharacter_e {k g I : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    [Fintype I] [DecidableEq I] (D : PrincipalNilpotentDatum k g I) (i : I) :
    D.affineWhittakerCharacter (HahnSeries.single (-1 : ℤ) (1 : k) ⊗ₜ
      ⟨D.e i, LieSubalgebra.subset_lieSpan ⟨i, rfl⟩⟩) = 1 :=
  whittakerFunctional_simple D i

/-- The bridge: in characteristic `0`, the basis form of the affine Whittaker character on the
nilradical, taken in any basis `b` of `n/[n,n]` whose vectors are the images of the `e_i`
(that one exists is not proved here), is the datum's character, the restriction of
`whittakerFunctional`.
Catalogue: rt-def-affine-whittaker-character. -/
theorem affineWhittakerCharacter_bridge {k g I : Type*} [Field k] [CharZero k] [LieRing g]
    [LieAlgebra k g] [Fintype I] [DecidableEq I] (D : PrincipalNilpotentDatum k g I)
    (b : Module.Basis I k (D.nilradical ⧸ (derivedSeries k D.nilradical 1).toSubmodule))
    (hb : ∀ i, b i = Submodule.Quotient.mk ⟨D.e i, LieSubalgebra.subset_lieSpan ⟨i, rfl⟩⟩) :
    affineWhittakerCharacter b = D.affineWhittakerCharacter := by
  have hφ : (derivedSeries k D.nilradical 1).toSubmodule ≤
      LinearMap.ker (D.form D.principalNilpotent ∘ₗ D.nilradical.incl.toLinearMap) := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨x, -, y, -, rfl⟩
    have h := D.affineWhittakerLoopCharacter.map_lie (HahnSeries.single (-1 : ℤ) 1) 1 x y
    change (1 * (HahnSeries.single (-1 : ℤ) (1 : k) * 1)).coeff (-1) *
      D.form D.principalNilpotent ((⁅x, y⁆ : D.nilradical) : g) = 0 at h
    rw [mul_one, one_mul, HahnSeries.coeff_single, if_pos rfl, one_mul] at h
    exact h
  have hb' : (∑ i, b.coord i) = (derivedSeries k D.nilradical 1).toSubmodule.liftQ _ hφ := by
    refine b.ext fun i => ?_
    have h1 : (∑ j, b.coord j) (b i) = 1 := by
      simp only [LinearMap.sum_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
    rw [h1, hb i]
    change 1 = D.form D.principalNilpotent (D.e i)
    rw [PrincipalNilpotentDatum.principalNilpotent, map_sum, LinearMap.sum_apply]
    have hs (j : I) : D.form (D.f j) (D.e i) = if i = j then 1 else 0 := by
      rw [D.isSymm.eq, D.form_e_f]
    simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine TensorProduct.ext' fun f x => ?_
  rw [affineWhittakerCharacter_tmul, hb']
  change f.coeff (-1) * D.form D.principalNilpotent (x : g) =
    (1 * f).coeff (-1) * D.form D.principalNilpotent (x : g)
  rw [one_mul]

end LieAlgebra.WhittakerCharacterSanity
