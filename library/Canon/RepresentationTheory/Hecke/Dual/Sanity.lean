import Canon.RepresentationTheory.Hecke.Dual

noncomputable section

open LaurentPolynomial

namespace HeckeDualSanity

section Dual

variable {R H : Type*} [CommRing R] [Ring H] [Algebra R H]

/-- `H'` is a left `H`-module: `(h h') φ = h (h' φ)`. -/
theorem bimoduleLeft_mul (h h' : H) :
    Module.Dual.bimoduleLeft R H (h * h') =
      Module.Dual.bimoduleLeft R H h * Module.Dual.bimoduleLeft R H h' := by
  ext φ x
  simp [Module.Dual.bimoduleLeft, Module.Dual.transpose_apply, mul_assoc]

/-- `H'` is a right `H`-module: `φ (h h') = (φ h) h'`. -/
theorem bimoduleRight_mul (h h' : H) :
    Module.Dual.bimoduleRight R H (h * h') =
      Module.Dual.bimoduleRight R H h' * Module.Dual.bimoduleRight R H h := by
  ext φ x
  simp [Module.Dual.bimoduleRight, Module.Dual.transpose_apply, mul_assoc]

/-- The two actions commute: `(h φ) h' = h (φ h')`, so `H'` is an `H`-bimodule. -/
theorem bimodule_commute (h h' : H) :
    Module.Dual.bimoduleLeft R H h * Module.Dual.bimoduleRight R H h' =
      Module.Dual.bimoduleRight R H h' * Module.Dual.bimoduleLeft R H h := by
  ext φ x
  simp [Module.Dual.bimoduleLeft, Module.Dual.bimoduleRight, Module.Dual.transpose_apply,
    mul_assoc]

/-- Agreement with Mathlib: the right action is `DomMulAct` of `H` acting on itself by left
multiplication (`DomMulAct.mk_smul_linearMap_apply`). -/
theorem bimoduleRight_eq_domMulAct_smul (h : H) (φ : Module.Dual R H) :
    Module.Dual.bimoduleRight R H h φ = DomMulAct.mk h • φ := by
  ext x; rfl

/-- Agreement with Mathlib: the left action is `DomMulAct` of `Hᵐᵒᵖ` acting on `H` by right
multiplication (`DomMulAct.mk_smul_linearMap_apply`). -/
theorem bimoduleLeft_eq_domMulAct_smul (h : H) (φ : Module.Dual R H) :
    Module.Dual.bimoduleLeft R H h φ = DomMulAct.mk (MulOpposite.op h) • φ := by
  ext x; rfl

/-- The left action is unital: `1 φ = φ`. -/
theorem bimoduleLeft_one : Module.Dual.bimoduleLeft R H 1 = 1 := by
  ext φ x
  simp [Module.Dual.bimoduleLeft, Module.Dual.transpose_apply]

/-- The right action is unital: `φ 1 = φ`. -/
theorem bimoduleRight_one : Module.Dual.bimoduleRight R H 1 = 1 := by
  ext φ x
  simp [Module.Dual.bimoduleRight, Module.Dual.transpose_apply]

end Dual

/-- Degenerate case: for commutative `H` the left and right actions on `H'` coincide. -/
theorem bimoduleLeft_eq_bimoduleRight {R H : Type*} [CommRing R] [CommRing H] [Algebra R H]
    (h : H) : Module.Dual.bimoduleLeft R H h = Module.Dual.bimoduleRight R H h := by
  ext φ x
  simp [Module.Dual.bimoduleLeft, Module.Dual.bimoduleRight, Module.Dual.transpose_apply]

section FormalSum

variable {R W M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Group W]
  (T : Module.Basis W R M)

lemma dualEquivFormalSum_toDualFormalSum (m : M) :
    T.dualEquivFormalSum (T.toDualFormalSum m) = ⇑(T.repr m) := by
  simp [Module.Basis.toDualFormalSum]

lemma toDualFormalSum_apply_basis (m : M) (z : W) :
    T.toDualFormalSum m (T z) = T.repr m z⁻¹ := by
  have h := congrFun (dualEquivFormalSum_toDualFormalSum T m) z⁻¹
  simpa [Module.Basis.dualEquivFormalSum, LinearMap.funLeft_apply] using h

/-- Lusztig 10.4(a): under `H ⊂ H'`, `T_y` pairs with `T_z` to `1` if `yz = 1` and `0` otherwise. -/
theorem toDualFormalSum_basis_basis [DecidableEq W] (y z : W) :
    T.toDualFormalSum (T y) (T z) = if y * z = 1 then 1 else 0 := by
  rw [toDualFormalSum_apply_basis, T.repr_self, Finsupp.single_apply]
  simp [eq_inv_iff_mul_eq_one]

/-- `H ⊂ H'` is an inclusion. -/
theorem toDualFormalSum_injective : Function.Injective T.toDualFormalSum := by
  intro m m' h
  apply T.repr.injective
  apply DFunLike.coe_injective
  rw [← dualEquivFormalSum_toDualFormalSum, ← dualEquivFormalSum_toDualFormalSum, h]

/-- `H = H'` (the inclusion is onto) exactly when `W` is finite. -/
theorem toDualFormalSum_surjective_iff [Nontrivial R] :
    Function.Surjective T.toDualFormalSum ↔ Finite W := by
  constructor
  · intro hs
    obtain ⟨m, hm⟩ := hs (T.dualEquivFormalSum.symm fun _ ↦ 1)
    have key : ⇑(T.repr m) = fun _ ↦ (1 : R) := by
      rw [← dualEquivFormalSum_toDualFormalSum, hm, LinearEquiv.apply_symm_apply]
    have hfin : (Function.support ⇑(T.repr m)).Finite := by
      rw [Finsupp.fun_support_eq]; exact Finset.finite_toSet _
    rw [key, Function.support_const one_ne_zero] at hfin
    exact Set.finite_univ_iff.mp hfin
  · intro _ φ
    refine ⟨T.repr.symm (Finsupp.equivFunOnFinite.symm (T.dualEquivFormalSum φ)), ?_⟩
    apply T.dualEquivFormalSum.injective
    rw [dualEquivFormalSum_toDualFormalSum]
    simp

end FormalSum

section Filtration

variable {W H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H] (c b : Module.Basis W ℤ[T;T⁻¹] H)

/-- If `c_1 = 1` then `a(z) ≥ 0` for all `z` (as `h_{1,z,z} = 1`). -/
lemma lusztigA_nonneg [Group W] (h1 : c 1 = 1) (z : W) : 0 ≤ c.lusztigA z := by
  have hdeg : (c.structureConst 1 z z).degree = 0 := by
    rw [Module.Basis.structureConst, h1, one_mul, c.repr_self, Finsupp.single_eq_same,
      ← map_one C, degree_C one_ne_zero]
  show 0 ≤ sInf {n : ℤ | ∀ x y : W, (c.structureConst x y z).degree ≤ n}
  rcases Set.eq_empty_or_nonempty {n : ℤ | ∀ x y : W, (c.structureConst x y z).degree ≤ n}
    with he | hne
  · rw [he, Int.csInf_empty]
  · refine le_csInf hne fun n hn ↦ ?_
    have := hn 1 z
    rw [hdeg] at this
    exact_mod_cast this

/-- Degenerate case: `H_{≥0} = H` when `c_1 = 1`. -/
theorem lusztigAFiltration_zero [Group W] (h1 : c 1 = 1) : c.lusztigAFiltration b 0 = ⊤ := by
  have hu : {w | ((0 : ℕ) : ℤ) ≤ c.lusztigA w} = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ by simpa using lusztigA_nonneg c h1 w
  rw [Module.Basis.lusztigAFiltration, hu, Set.image_univ, b.span_eq]

/-- The filtration is descending: `H_{≥a+1} ⊆ H_{≥a}`. -/
theorem lusztigAFiltration_succ_le (a : ℕ) :
    c.lusztigAFiltration b (a + 1) ≤ c.lusztigAFiltration b a :=
  Submodule.span_mono <| Set.image_mono fun w hw ↦ by
    simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one] at hw ⊢
    omega

/-- `c†_w ∈ H_{≥a(w)}` (for `a(w) ≥ 0`). -/
theorem basis_mem_lusztigAFiltration (w : W) (hw : 0 ≤ c.lusztigA w) :
    b w ∈ c.lusztigAFiltration b (c.lusztigA w).toNat :=
  Submodule.subset_span ⟨w, by simp [Int.toNat_of_nonneg hw], rfl⟩

/-- Non-instance: `c†_w ∉ H_{≥a(w)+1}`. -/
theorem basis_notMem_lusztigAFiltration_succ (w : W) :
    b w ∉ c.lusztigAFiltration b ((c.lusztigA w).toNat + 1) := by
  refine b.linearIndependent.notMem_span_image ?_
  have := Int.self_le_toNat (c.lusztigA w)
  simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one, not_le]
  omega

/-- `c†_w ∈ H_{a(w)}` (for `a(w) ≥ 0`). -/
theorem basis_mem_lusztigAGraded (w : W) (hw : 0 ≤ c.lusztigA w) :
    b w ∈ c.lusztigAGraded b (c.lusztigA w).toNat :=
  Submodule.subset_span ⟨w, by simp [Int.toNat_of_nonneg hw], rfl⟩

/-- Non-instance: `c†_w ∉ H_{a(w)+1}`. -/
theorem basis_notMem_lusztigAGraded_succ (w : W) :
    b w ∉ c.lusztigAGraded b ((c.lusztigA w).toNat + 1) := by
  refine b.linearIndependent.notMem_span_image ?_
  have := Int.self_le_toNat (c.lusztigA w)
  simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one]
  omega

end Filtration

section Tilde

variable {W H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)

local notation "Ã" => AddMonoidAlgebra ℤ (ℤ × ℤ)
local notation "ι₁" => AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inl ℤ ℤ)
local notation "ι₂" => AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inr ℤ ℤ)

lemma mapRange_smul' (ι : ℤ[T;T⁻¹] →+* Ã) (a : ℤ[T;T⁻¹]) (f : W →₀ ℤ[T;T⁻¹]) :
    Finsupp.mapRange ι (map_zero ι) (a • f) = ι a • Finsupp.mapRange ι (map_zero ι) f := by
  ext w; simp

lemma mapRange_add' (ι : ℤ[T;T⁻¹] →+* Ã) (f g : W →₀ ℤ[T;T⁻¹]) :
    Finsupp.mapRange ι (map_zero ι) (f + g) =
      Finsupp.mapRange ι (map_zero ι) f + Finsupp.mapRange ι (map_zero ι) g := by
  ext w; simp

lemma single_eq_mapRange (ι : ℤ[T;T⁻¹] →+* Ã) (w : W) :
    Finsupp.single w (1 : Ã) = Finsupp.mapRange ι (map_zero ι) (Finsupp.single w 1) := by
  simp

lemma tildeLeftAction_mapRange (h : H) (f : W →₀ ℤ[T;T⁻¹]) :
    c.tildeLeftAction h (Finsupp.mapRange ι₁ (map_zero _) f) =
      Finsupp.mapRange ι₁ (map_zero _) (c.repr (h * c.repr.symm f)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [mapRange_add', map_add, hf, hg, mul_add]
  | single w a =>
    simp [Module.Basis.tildeLeftAction, mapRange_smul']

lemma tildeRightAction_mapRange (h : H) (f : W →₀ ℤ[T;T⁻¹]) :
    c.tildeRightAction h (Finsupp.mapRange ι₂ (map_zero _) f) =
      Finsupp.mapRange ι₂ (map_zero _) (c.repr (c.repr.symm f * h)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [mapRange_add', map_add, hf, hg, add_mul]
  | single w a =>
    simp [Module.Basis.tildeRightAction, mapRange_smul']

/-- `H̃` is a left `H`-module: `(h h') · e = h · (h' · e)`. -/
theorem tildeLeftAction_mul (h h' : H) :
    c.tildeLeftAction (h * h') = c.tildeLeftAction h * c.tildeLeftAction h' := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply]
  rw [single_eq_mapRange ι₁]
  simp only [tildeLeftAction_mapRange, LinearEquiv.symm_apply_apply, mul_assoc]

/-- `H̃` is a right `H'`-module: `e · (h h') = (e · h) · h'`. -/
theorem tildeRightAction_mul (h h' : H) :
    c.tildeRightAction (h * h') = c.tildeRightAction h' * c.tildeRightAction h := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply]
  rw [single_eq_mapRange ι₂]
  simp only [tildeRightAction_mapRange, LinearEquiv.symm_apply_apply, mul_assoc]

lemma inl_T : ι₁ (T 1 : ℤ[T;T⁻¹]) = AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : ℤ) := by
  show AddMonoidAlgebra.mapDomain (AddMonoidHom.inl ℤ ℤ) (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) = _
  rw [AddMonoidAlgebra.mapDomain_single]; rfl

lemma inr_T : ι₂ (T 1 : ℤ[T;T⁻¹]) = AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : ℤ) := by
  show AddMonoidAlgebra.mapDomain (AddMonoidHom.inr ℤ ℤ) (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) = _
  rw [AddMonoidAlgebra.mapDomain_single]; rfl

/-- `v ∈ H` acts on the left of `H̃` as the scalar `v = (1, 0) ∈ Ã`. -/
theorem tildeLeftAction_v :
    c.tildeLeftAction (algebraMap ℤ[T;T⁻¹] H (T 1)) =
      AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : ℤ) • LinearMap.id := by
  rw [← inl_T]
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, single_eq_mapRange ι₁,
    tildeLeftAction_mapRange]
  simp [← Algebra.smul_def]

/-- `v ∈ H`, read in `H'` as `v'`, acts on the right of `H̃` as the scalar `v' = (0, 1) ∈ Ã`. -/
theorem tildeRightAction_v :
    c.tildeRightAction (algebraMap ℤ[T;T⁻¹] H (T 1)) =
      AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : ℤ) • LinearMap.id := by
  rw [← inr_T]
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, single_eq_mapRange ι₂,
    tildeRightAction_mapRange]
  simp [← Algebra.commutes, ← Algebra.smul_def]

/-- The filtration of `H̃` is descending: `H̃_{≥a+1} ⊆ H̃_{≥a}`. -/
theorem tildeFiltration_succ_le (a : ℕ) : c.tildeFiltration (a + 1) ≤ c.tildeFiltration a :=
  Finsupp.supported_mono fun w hw ↦ by
    simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one] at hw ⊢
    omega

/-- Under P4 in the form `D_x(h c_w) ≠ 0 ⇒ a(w) ≤ a(x)`, `H̃_{≥a}` is a left `H`-submodule. -/
theorem tildeLeftAction_mem_tildeFiltration
    (hP4 : ∀ (h : H) (w x : W), c.repr (h * c w) x ≠ 0 → c.lusztigA w ≤ c.lusztigA x)
    (h : H) (a : ℕ) {f : W →₀ Ã} (hf : f ∈ c.tildeFiltration a) :
    c.tildeLeftAction h f ∈ c.tildeFiltration a := by
  rw [Module.Basis.tildeLeftAction, Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun w hw ↦ Submodule.smul_mem _ _ ?_
  have hw' : (a : ℤ) ≤ c.lusztigA w :=
    (Finsupp.mem_supported _ f).mp hf (Finsupp.mem_support_iff.mpr hw)
  rw [Module.Basis.tildeFiltration, Finsupp.mem_supported]
  intro x hx
  have hx' : c.repr (h * c w) x ≠ 0 := Finsupp.mem_support_iff.mp (Finsupp.support_mapRange hx)
  exact le_trans hw' (hP4 h w x hx')

/-- `gr H̃ ≠ 0` as soon as some `a(w) ≥ 0`: the class of `e_w` in `H̃_{≥a(w)} / H̃_{≥a(w)+1}`. -/
theorem tildeGraded_nontrivial (w : W) (hw : 0 ≤ c.lusztigA w) : Nontrivial c.tildeGraded := by
  have hmem : Finsupp.single w (1 : Ã) ∈ c.tildeFiltration (c.lusztigA w).toNat :=
    Finsupp.single_mem_supported _ _ (by simp [Int.toNat_of_nonneg hw])
  have hnot : Finsupp.single w (1 : Ã) ∉ c.tildeFiltration ((c.lusztigA w).toNat + 1) := by
    rw [Module.Basis.tildeFiltration, Finsupp.mem_supported, Finsupp.support_single _
      one_ne_zero, Finset.coe_singleton, Set.singleton_subset_iff]
    have := Int.self_le_toNat (c.lusztigA w)
    simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one, not_le]
    omega
  refine ⟨DirectSum.of _ (c.lusztigA w).toNat ⟨_, Submodule.mem_map_of_mem hmem⟩, 0, ?_⟩
  rw [Ne, ← map_zero (DirectSum.of _ (c.lusztigA w).toNat), (DirectSum.of_injective _).eq_iff,
    Submodule.mk_eq_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hnot

/-- `gr H̃` is an abelian group: subtraction is available on it. -/
theorem tildeGraded_sub_self (x : c.tildeGraded) : x - x = 0 :=
  sub_self x

end Tilde

end HeckeDualSanity
