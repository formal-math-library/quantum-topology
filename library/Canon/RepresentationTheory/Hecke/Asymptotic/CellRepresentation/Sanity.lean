import Canon.RepresentationTheory.Hecke.Asymptotic.CellRepresentation
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.Ideal.Maximal

noncomputable section

open LaurentPolynomial TensorProduct

section Cell

variable {W H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)

/-- On basis vectors, `c_x · c_y = Σ_{z ∈ Γ} h_{x,y,z} c_z` (left multiplication, `x` first).
Catalogue: rt-con-kazhdan-lusztig-cell-representation. -/
theorem cellAction_single (Γ : Set W) (x : W) (y z : Γ) :
    c.cellAction Γ (c x) (Finsupp.single y 1) z = c.structureConst x y z := by
  simp [Module.Basis.cellAction, Module.Basis.structureConst, Finsupp.lsubtypeDomain_apply,
    Finsupp.mapDomain_single]

/-- The unit of `H` acts as the identity on the cell module.
Catalogue: rt-con-kazhdan-lusztig-cell-representation. -/
theorem cellAction_one (Γ : Set W) : c.cellAction Γ 1 = 1 := by
  refine Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring (Finsupp.ext fun z ↦ ?_)
  simp [Module.Basis.cellAction, Finsupp.lsubtypeDomain_apply, Finsupp.mapDomain_single,
    Finsupp.single_apply_left Subtype.val_injective]

/-- After change of scalars the unit still acts as the identity.
Catalogue: rt-con-kazhdan-lusztig-cell-representation. -/
theorem specializedCellAction_one (Γ : Set W) (K : Type*) [CommRing K] [Algebra ℤ[T;T⁻¹] K] :
    c.specializedCellAction Γ K 1 = 1 := by
  simp [Module.Basis.specializedCellAction, cellAction_one]

/-- After change of scalars, `c_x` sends `1 ⊗ c_y` to `1 ⊗ Σ_{z ∈ Γ} h_{x,y,z} c_z`.
Catalogue: rt-con-kazhdan-lusztig-cell-representation. -/
theorem specializedCellAction_tmul (Γ : Set W) (K : Type*) [CommRing K] [Algebra ℤ[T;T⁻¹] K]
    (x : W) (y : Γ) :
    c.specializedCellAction Γ K (c x) ((1 : K) ⊗ₜ Finsupp.single y 1) =
      (1 : K) ⊗ₜ Finsupp.subtypeDomain (· ∈ Γ) (c.repr (c x * c y)) := by
  show LinearMap.baseChange K (c.cellAction Γ (c x)) _ = _
  rw [LinearMap.baseChange_tmul]
  congr 1
  simp [Module.Basis.cellAction, Finsupp.lsubtypeDomain_apply, Finsupp.mapDomain_single]

end Cell

section Trace

variable {W H : Type*} [Group W] [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)
  (τ : H →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) (A : Type*) [CommRing A]

/-- For `x ∈ D`, `τ(t_x) = n_x`.
Catalogue: rt-con-subalgebra-jc-1-trace-bilinear-form. -/
theorem asymptoticTrace_basis_of_mem {x : W} (hx : x ∈ c.distinguishedInvolutions τ) :
    c.asymptoticTrace τ A (c.asymptoticBasis A x) = c.lusztigDeltaCoeff τ x := by
  rw [Module.Basis.asymptoticTrace, Module.Basis.constr_basis, if_pos hx]

/-- For `x ∉ D`, `τ(t_x) = 0`.
Catalogue: rt-con-subalgebra-jc-1-trace-bilinear-form. -/
theorem asymptoticTrace_basis_of_not_mem {x : W} (hx : x ∉ c.distinguishedInvolutions τ) :
    c.asymptoticTrace τ A (c.asymptoticBasis A x) = 0 := by
  rw [Module.Basis.asymptoticTrace, Module.Basis.constr_basis, if_neg hx]

end Trace

section GroupAlgebra

variable {G : Type*} [Group G] [DecidableEq G] (A : Type*) [CommRing A]

/-- The structure constants of the group-algebra basis are `δ_{xy,z}`. -/
private theorem ga_structureConst (x y z : G) :
    (MonoidAlgebra.basis G ℤ[T;T⁻¹]).structureConst x y z = if x * y = z then 1 else 0 := by
  show (MonoidAlgebra.basis G ℤ[T;T⁻¹] x * MonoidAlgebra.basis G ℤ[T;T⁻¹] y).coeff z = _
  rw [MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single,
    one_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem ga_degree_one : (1 : ℤ[T;T⁻¹]).degree = 0 := by
  simpa using degree_T (R := ℤ) 0

/-- `a(z) = 0` for the group-algebra basis. -/
private theorem ga_lusztigA (z : G) : (MonoidAlgebra.basis G ℤ[T;T⁻¹]).lusztigA z = 0 := by
  have hs : {n : ℤ | ∀ x y : G,
      ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).structureConst x y z).degree ≤ n} = Set.Ici 0 := by
    ext n
    simp only [ga_structureConst, Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro h
      have h' := h z 1
      rw [if_pos (mul_one z), ga_degree_one] at h'
      exact_mod_cast h'
    · intro hn x y
      split_ifs
      · rw [ga_degree_one]; exact_mod_cast hn
      · rw [degree_zero]; exact bot_le
  rw [Module.Basis.lusztigA, hs, csInf_Ici]

/-- `γ_{x,y,z⁻¹} = δ_{xy,z}` for the group-algebra basis. -/
private theorem ga_lusztigGamma (x y z : G) :
    (MonoidAlgebra.basis G ℤ[T;T⁻¹]).lusztigGamma x y z⁻¹ = if x * y = z then 1 else 0 := by
  rw [Module.Basis.lusztigGamma, inv_inv, ga_lusztigA, ga_structureConst]
  split_ifs
  · simp only [AddMonoidAlgebra.coeff_one_zero]
  · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- `τ(c_z) = δ_{z,1}` for `τ` the coefficient of `1`. -/
private theorem ga_coord (z : G) :
    (MonoidAlgebra.basis G ℤ[T;T⁻¹]).coord 1 (MonoidAlgebra.basis G ℤ[T;T⁻¹] z) =
      if z = 1 then 1 else 0 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- `Δ(z) = 0` and `n_z = δ_{z,1}`, so `D = W`. -/
private theorem ga_delta (z : G) :
    (MonoidAlgebra.basis G ℤ[T;T⁻¹]).lusztigDelta ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).coord 1) z
      = 0 ∧ (MonoidAlgebra.basis G ℤ[T;T⁻¹]).lusztigDeltaCoeff
        ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).coord 1) z = if z = 1 then 1 else 0 := by
  have hΔ : (MonoidAlgebra.basis G ℤ[T;T⁻¹]).lusztigDelta
      ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).coord 1) z = 0 := by
    rw [Module.Basis.lusztigDelta, ga_coord]
    split_ifs <;> simp [ga_degree_one]
  refine ⟨hΔ, ?_⟩
  rw [Module.Basis.lusztigDeltaCoeff, hΔ, neg_zero, ga_coord]
  split_ifs
  · simp only [AddMonoidAlgebra.coeff_one_zero]
  · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- For the group-algebra basis and `τ` the coefficient of `1`: `τ(t_w) = δ_{w,1}`.
Catalogue: rt-con-subalgebra-jc-1-trace-bilinear-form. -/
theorem groupAlgebra_asymptoticTrace (w : G) :
    (MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticTrace ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).coord 1) A
      ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticBasis A w) = if w = 1 then 1 else 0 := by
  have hD : w ∈ (MonoidAlgebra.basis G ℤ[T;T⁻¹]).distinguishedInvolutions
      ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).coord 1) := by
    rw [Module.Basis.mem_distinguishedInvolutions, ga_lusztigA, (ga_delta w).1]
  rw [asymptoticTrace_basis_of_mem _ _ _ hD, (ga_delta w).2]
  split_ifs <;> simp

/-- The notion in the group-algebra case: `(t_x, t_y) = τ(t_x t_y) = δ_{xy,1}`.
Catalogue: rt-con-subalgebra-jc-1-trace-bilinear-form. -/
theorem groupAlgebra_asymptoticTraceForm (x y : G) :
    (MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticTraceForm
      ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).coord 1) A
      ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticBasis A x)
      ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticBasis A y) = if x * y = 1 then 1 else 0 := by
  have hmul : (MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticBasis A x *
      (MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticBasis A y =
        (MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticBasis A (x * y) := by
    show (MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticMul A (Finsupp.basisSingleOne x)
      (Finsupp.basisSingleOne y) = Finsupp.basisSingleOne (x * y)
    ext z
    simp only [Module.Basis.asymptoticMul, Module.Basis.constr_basis,
      Module.Basis.asymptoticMulBasis, Finsupp.onFinset_apply, ga_lusztigGamma]
    rw [Finsupp.coe_basisSingleOne, Finsupp.single_apply]
    split_ifs <;> simp
  rw [Module.Basis.asymptoticTraceForm, LinearMap.compr₂_apply, LinearMap.mul_apply', hmul,
    groupAlgebra_asymptoticTrace]

/-- The bases `(t_x)` and `(t_{x⁻¹})` are dual: `(t_x, t_{x⁻¹}) = 1` and `(t_x, t_x) = 0` for
`x² ≠ 1`.
Catalogue: rt-con-subalgebra-jc-1-trace-bilinear-form. -/
theorem groupAlgebra_asymptoticTraceForm_dual (x : G) (hx : x * x ≠ 1) :
    (MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticTraceForm
      ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).coord 1) A
      ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticBasis A x)
      ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticBasis A x⁻¹) = 1 ∧
    (MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticTraceForm
      ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).coord 1) A
      ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticBasis A x)
      ((MonoidAlgebra.basis G ℤ[T;T⁻¹]).asymptoticBasis A x) = 0 := by
  rw [groupAlgebra_asymptoticTraceForm, groupAlgebra_asymptoticTraceForm, if_pos (mul_inv_cancel x),
    if_neg hx]
  exact ⟨rfl, rfl⟩

end GroupAlgebra

section TraceForm

/-- For `A = R`, `τ = id` is a trace form.
Catalogue: rt-def-semisimple-split-algebra-trace-form. -/
theorem isTraceForm_id : (LinearMap.id : ℚ →ₗ[ℚ] ℚ).IsTraceForm :=
  ⟨⟨fun a h ↦ by simpa using h 1, fun b h ↦ by simpa using h 1⟩, fun a b ↦ by simp [mul_comm]⟩

/-- Non-instance: `τ = 0` on `ℚ` is not a trace form (its form is degenerate).
Catalogue: rt-def-semisimple-split-algebra-trace-form. -/
theorem not_isTraceForm_zero : ¬(0 : ℚ →ₗ[ℚ] ℚ).IsTraceForm := fun h ↦
  one_ne_zero (h.nondegenerate.1 1 fun y ↦ by simp)

/-- A field is a split semisimple algebra over itself.
Catalogue: rt-def-semisimple-split-algebra-trace-form. -/
theorem isSplitSemisimple_self (R : Type*) [Field R] : Algebra.IsSplitSemisimple R R := by
  refine ⟨inferInstance, inferInstance, fun m _ f ↦ ?_⟩
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective m (f (Submodule.Quotient.mk 1))
  refine ⟨b, fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective m x
  have ha : (Submodule.Quotient.mk a : R ⧸ m) = a • Submodule.Quotient.mk 1 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [ha, map_smul, ← hb]
  simp only [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, mul_comm]

/-- Non-instance: `ℂ` is semisimple over `ℝ` but not split (`End_ℂ(ℂ) = ℂ ≠ ℝ`).
Catalogue: rt-def-semisimple-split-algebra-trace-form. -/
theorem not_isSplitSemisimple_complex : ¬Algebra.IsSplitSemisimple ℝ ℂ := by
  intro h
  obtain ⟨r, hr⟩ := h.endomorphism_scalar ⊥ isCoatom_bot (Complex.I • LinearMap.id)
  have h1 := hr (Submodule.Quotient.mk 1)
  rw [LinearMap.smul_apply, LinearMap.id_apply, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_bot, sub_eq_zero] at h1
  have h2 := congrArg Complex.im h1
  simp at h2

end TraceForm

section Specialization

/-- Under the specialisation, `v^n ↦ v₀^n`.
Catalogue: rt-con-specialization-v-set-i-simple-modules. -/
theorem specializationAlgebra_T (K : Type*) [CommRing K] (v₀ : Kˣ) (n : ℤ) :
    letI := LaurentPolynomial.specializationAlgebra K v₀
    algebraMap ℤ[T;T⁻¹] K (T n) = ↑(v₀ ^ n) := by
  show eval₂ (Int.castRingHom K) v₀ (T n) = _
  exact eval₂_T _ _ n

/-- At `v₀ = 2` over `ℚ`: `v ↦ 2` and `v⁻¹ ↦ 1/2`.
Catalogue: rt-con-specialization-v-set-i-simple-modules. -/
theorem specializationAlgebra_two :
    letI := LaurentPolynomial.specializationAlgebra ℚ (Units.mk0 2 two_ne_zero)
    algebraMap ℤ[T;T⁻¹] ℚ (T 1) = 2 ∧ algebraMap ℤ[T;T⁻¹] ℚ (T (-1)) = 1 / 2 := by
  show eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero) (T 1) = 2 ∧
    eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero) (T (-1)) = 1 / 2
  simp

/-- A field has at most one simple module up to isomorphism.
Catalogue: rt-con-specialization-v-set-i-simple-modules. -/
theorem subsingleton_simpleIsoClasses_field (K : Type*) [Field K] :
    Subsingleton (Module.SimpleIsoClasses K) := by
  unfold Module.SimpleIsoClasses
  refine ⟨fun a b ↦ Quotient.inductionOn₂ a b fun m m' ↦ congrArg _ (Subtype.ext ?_)⟩
  rw [(eq_bot_or_eq_top m.1).resolve_right m.2.1, (eq_bot_or_eq_top m'.1).resolve_right m'.2.1]

/-- A field has at least one simple module (itself).
Catalogue: rt-con-specialization-v-set-i-simple-modules. -/
theorem nonempty_simpleIsoClasses_field (K : Type*) [Field K] :
    Nonempty (Module.SimpleIsoClasses K) := by
  unfold Module.SimpleIsoClasses
  exact ⟨Quotient.mk _ ⟨⊥, isCoatom_bot⟩⟩

/-- `ℤ` has simple modules (`ℤ/p`), although it has no minimal ideals.
Catalogue: rt-con-specialization-v-set-i-simple-modules. -/
theorem nonempty_simpleIsoClasses_int : Nonempty (Module.SimpleIsoClasses ℤ) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal ℤ
  unfold Module.SimpleIsoClasses
  exact ⟨Quotient.mk _ ⟨M, hM.out⟩⟩

/-- The zero ring has no simple modules.
Catalogue: rt-con-specialization-v-set-i-simple-modules. -/
theorem isEmpty_simpleIsoClasses_punit : IsEmpty (Module.SimpleIsoClasses PUnit.{1}) := by
  unfold Module.SimpleIsoClasses
  refine ⟨fun a ↦ Quotient.inductionOn a fun m ↦ m.2.1 ?_⟩
  exact Submodule.eq_top_iff'.2 fun x ↦ Subsingleton.elim (0 : PUnit.{1}) x ▸ m.1.zero_mem

variable (K : Type*) [CommRing K] [Algebra ℤ[T;T⁻¹] K] {ι : Type*} (H : ι → Type*)
  [∀ i, Ring (H i)] [∀ i, Algebra ℤ[T;T⁻¹] (H i)]

/-- If `Ω` permutes the disjoint union transitively, `I` is at most a point: the quotient by `Ω`
is taken.
Catalogue: rt-con-specialization-v-set-i-simple-modules. -/
theorem subsingleton_specializedSimpleModules_perm :
    Subsingleton (SpecializedSimpleModules K H
      (Equiv.Perm (Σ i, Module.SimpleIsoClasses (K ⊗[ℤ[T;T⁻¹]] H i)))) := by
  classical
  unfold LaurentPolynomial.SpecializedSimpleModules
  refine ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound ⟨Equiv.swap x y, ?_⟩⟩
  simp [Equiv.Perm.smul_def]

/-- With no pairs `(J, E)`, `I` is empty.
Catalogue: rt-con-specialization-v-set-i-simple-modules. -/
theorem isEmpty_specializedSimpleModules_empty (Ω : Type*) [Group Ω]
    [MulAction Ω (Σ i : Empty, Module.SimpleIsoClasses (K ⊗[ℤ[T;T⁻¹]] (fun _ ↦ ℤ[T;T⁻¹]) i))] :
    IsEmpty (SpecializedSimpleModules K (fun _ : Empty ↦ ℤ[T;T⁻¹]) Ω) := by
  unfold LaurentPolynomial.SpecializedSimpleModules
  exact ⟨fun a ↦ Quotient.inductionOn a fun x ↦ x.1.elim⟩

end Specialization
