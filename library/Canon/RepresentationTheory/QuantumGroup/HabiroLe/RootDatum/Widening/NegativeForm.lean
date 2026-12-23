import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum

noncomputable section

namespace HabiroLeRootDatumWidening.NegativeForm

open RootPairing

/-- The multiplication pairing `ℚ × ℚ → ℚ` is perfect.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, p. 43.
Catalogue: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
theorem isPerfPair_mul : (LinearMap.mul ℚ ℚ).IsPerfPair :=
  ⟨⟨fun a b h => by
        simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
      fun f => ⟨f 1, by ext; simp only [LinearMap.mul_apply_apply, mul_one]⟩⟩,
    ⟨fun a b h => by
        simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
          LinearMap.congr_fun h 1,
      fun f => ⟨f 1, by ext; simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one]⟩⟩⟩

/-- The root system `A₁` in `𝔥^* = ℚ`: roots `±1`, coroots `±2` in `𝔥 = ℚ`, paired by
multiplication.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, p. 43.
Catalogue: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
def pA1 : RootPairing (Fin 2) ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  isPerfPair_toLinearMap := isPerfPair_mul
  root := ⟨![1, -1], by decide⟩
  coroot := ⟨![2, -2], by decide⟩
  root_coroot_two := by
    intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Function.Embedding.coeFn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg,
        LinearMap.neg_apply, LinearMap.mul_apply_apply, one_mul, neg_neg]
  reflectionPerm := fun _ => Equiv.swap 0 1
  reflectionPerm_root := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Function.Embedding.coeFn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg,
        LinearMap.neg_apply, LinearMap.mul_apply_apply, mul_neg, one_mul, neg_neg, smul_eq_mul,
        mul_one, sub_neg_eq_add, Equiv.swap_apply_left, Equiv.swap_apply_right] <;> norm_num
  reflectionPerm_coroot := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Function.Embedding.coeFn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg,
        LinearMap.neg_apply, LinearMap.mul_apply_apply, mul_neg, one_mul, neg_neg, smul_eq_mul,
        neg_mul, sub_neg_eq_add, Equiv.swap_apply_left, Equiv.swap_apply_right] <;> norm_num

/-- The negative definite invariant form `(x, y) = -x y` on `𝔥^* = ℚ` for `A₁`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, p. 43.
Catalogue: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
def negForm : pA1.InvariantForm where
  form := -LinearMap.mul ℚ ℚ
  symm := ⟨fun x y => by simp [mul_comm]⟩
  ne_zero := by
    intro i
    fin_cases i <;> simp [pA1]
  isOrthogonal_reflection := by
    intro i x y
    simp only [Fin.isValue, reflection_apply, LinearMap.flip_apply, LinearMap.neg_apply,
      Function.Embedding.coeFn_mk, LinearMap.mul_apply_apply, smul_eq_mul, map_sub,
      LinearMap.sub_apply, pA1]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, mul_one, neg_neg] <;> ring

/-- The positive definite invariant form `(x, y) = x y` on `𝔥^* = ℚ` for `A₁`, of the source's
sign.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, p. 43.
Catalogue: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
def posForm : pA1.InvariantForm where
  form := LinearMap.mul ℚ ℚ
  symm := ⟨fun x y => by simp [mul_comm]⟩
  ne_zero := by
    intro i
    fin_cases i <;> simp [pA1]
  isOrthogonal_reflection := by
    intro i x y
    simp only [Fin.isValue, reflection_apply, LinearMap.flip_apply,
      Function.Embedding.coeFn_mk, LinearMap.mul_apply_apply, smul_eq_mul, map_sub,
      LinearMap.sub_apply, pA1]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, mul_one, neg_neg] <;> ring

/-- The source's assumption fails at this instance: `(·,·) = -x y` is not an inner product,
since `(1, 1) = -1`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, p. 43.
Catalogue: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
theorem not_pos_negForm : ¬ ∀ x : ℚ, x ≠ 0 → 0 < negForm.form x x := fun h => by
  have h1 := h 1 one_ne_zero
  norm_num [negForm] at h1

/-- `H_1 = -1` for the form `-x y`: `⟨y, H_1⟩ = (1, y) = -y`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, p. 43.
Catalogue: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
theorem cartanElement_negForm_one : negForm.cartanElement 1 = -1 := by
  have h : pA1.toLinearMap 1 (negForm.cartanElement 1) = negForm.form 1 1 := by
    change pA1.toLinearMap.flip.toPerfPair (pA1.toLinearMap.flip.toPerfPair.symm
      (negForm.form 1)) 1 = _
    rw [LinearEquiv.apply_symm_apply]
  simpa [pA1, negForm] using h

/-- The printed sign comes back with the form `x y`: `H_1 = 1`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, p. 43.
Catalogue: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
theorem cartanElement_posForm_one : posForm.cartanElement 1 = 1 := by
  have h : pA1.toLinearMap 1 (posForm.cartanElement 1) = posForm.form 1 1 := by
    change pA1.toLinearMap.flip.toPerfPair (pA1.toLinearMap.flip.toPerfPair.symm
      (posForm.form 1)) 1 = _
    rw [LinearEquiv.apply_symm_apply]
  simpa [pA1, posForm] using h

/-- The form `-x y` is non-degenerate, though not an inner product.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, p. 43.
Catalogue: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
theorem nondegenerate_negForm : negForm.form.Nondegenerate :=
  ⟨fun x hx => by simpa [negForm] using hx 1, fun y hy => by simpa [negForm] using hy 1⟩

/-- `x ↦ H_x` as an isomorphism `𝔥^* ≃ 𝔥` for the form `-x y`, at `x = 1`: the value `-1`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, p. 43.
Catalogue: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
theorem cartanEquiv_negForm_one : negForm.cartanEquiv nondegenerate_negForm 1 = -1 := by
  have h : pA1.toLinearMap 1 (negForm.cartanEquiv nondegenerate_negForm 1) =
      negForm.form 1 1 := by
    change pA1.toLinearMap.flip.toPerfPair (pA1.toLinearMap.flip.toPerfPair.symm
      (negForm.form.toDual nondegenerate_negForm 1)) 1 = _
    rw [LinearEquiv.apply_symm_apply, LinearMap.BilinForm.toDual_def]
  simpa [pA1, negForm] using h

/-- `A₁` in `ℚ` is a root system: its roots span `𝔥^* = ℚ` and its coroots span `𝔥 = ℚ`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, p. 43.
Catalogue: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
instance isRootSystem_pA1 : pA1.IsRootSystem where
  span_root_eq_top := by
    rw [eq_top_iff]
    intro x _
    have h1 : (1 : ℚ) ∈ Submodule.span ℚ (Set.range pA1.root) :=
      Submodule.subset_span ⟨0, by simp [pA1]⟩
    simpa using Submodule.smul_mem _ x h1
  span_coroot_eq_top := by
    rw [eq_top_iff]
    intro x _
    have h2 : (2 : ℚ) ∈ Submodule.span ℚ (Set.range pA1.coroot) :=
      Submodule.subset_span ⟨0, by simp [pA1]⟩
    have h := Submodule.smul_mem _ (x / 2) h2
    rwa [smul_eq_mul, div_mul_cancel₀ x two_ne_zero] at h

/-- The base `{α}` of `A₁` in `ℚ`, with `α = 1` the root of index `0`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, p. 43.
Catalogue: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
def baseA1 : pA1.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (pA1.ne_zero 0)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (pA1.ne_zero' 0)
  root_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure (by simp [pA1]))
    · exact Or.inr (AddSubmonoid.subset_closure (by simp [pA1]))
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure (by simp [pA1]))
    · exact Or.inr (AddSubmonoid.subset_closure (by simp [pA1]))

/-- The fundamental weight of `A₁` in `ℚ` is `1 / 2`. It is computed from its pairing with the
coroot, via the coweight basis of `baseA1`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, p. 43.
Catalogue: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
theorem fundamentalWeight_baseA1 :
    baseA1.fundamentalWeight ⟨0, Finset.mem_singleton_self 0⟩ = 1 / 2 := by
  have h : pA1.toLinearMap (baseA1.fundamentalWeight ⟨0, Finset.mem_singleton_self 0⟩)
      (pA1.coroot 0) = baseA1.toCoweightBasis.coord ⟨0, Finset.mem_singleton_self 0⟩
        (baseA1.toCoweightBasis ⟨0, Finset.mem_singleton_self 0⟩) := by
    rw [Base.toCoweightBasis_apply]
    change pA1.toPerfPair (pA1.toPerfPair.symm _) _ = _
    rw [LinearEquiv.apply_symm_apply]
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h
  simp only [pA1, LinearMap.mul_apply_apply, Function.Embedding.coeFn_mk,
    Matrix.cons_val_zero] at h
  exact (eq_div_iff two_ne_zero).2 h

/-- `H̆_α = H_{ϖ_α} = -1/2` for the form `-x y`, on `A₁` in `ℚ` with its base `{α}`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, p. 43.
Catalogue: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
theorem cartanElement_fundamentalWeight_negForm :
    negForm.cartanElement (baseA1.fundamentalWeight ⟨0, Finset.mem_singleton_self 0⟩) = -1 / 2 := by
  rw [fundamentalWeight_baseA1]
  have h := map_smul negForm.cartanElement (1 / 2 : ℚ) (1 : ℚ)
  rw [smul_eq_mul, mul_one, cartanElement_negForm_one] at h
  rw [h]
  norm_num

end HabiroLeRootDatumWidening.NegativeForm
