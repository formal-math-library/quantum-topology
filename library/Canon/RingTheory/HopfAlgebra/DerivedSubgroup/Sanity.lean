/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.BorelTwo
import Canon.Lemmas.Hopf.GeneralLinearTwoDerived
import Canon.RingTheory.HopfAlgebra.DerivedSubgroup

/-!
# Tests for the derived subgroup of an affine group scheme

* The ideal of the derived subgroup consists of the functions that vanish on the commutator
  subgroup of the group of points in the algebraic closure (`IsDerivedSubgroup.mem_iff`), so
  the derived subgroup is unique (`IsDerivedSubgroup.eq`).  Its functions vanish at every
  commutator of points (`IsDerivedSubgroup.commutator_apply`), and it is the smallest closed
  subgroup scheme through the commutators (`IsDerivedSubgroup.le_of_isHopfIdeal`).  The empty
  subscheme is no derived subgroup (`not_isDerivedSubgroup_top`).
* Commutative groups: the derived subgroup is the trivial subgroup
  (`isDerivedSubgroup_ker_counit`, `isDerivedSubgroup_iff_of_isCocomm`).  For the torus `𝔾ₘ`
  over `ℚ` it is trivial (`isDerivedSubgroup_gm`); the whole torus is not its derived subgroup
  (`not_isDerivedSubgroup_gm_bot`), not even over the field with two elements, where the torus
  has a single rational point (`not_isDerivedSubgroup_gm_bot_two`); and in characteristic `2`
  the subgroup `μ₂`, which has the points of the trivial subgroup but is not smooth, is not
  the derived subgroup (`not_isDerivedSubgroup_mu_two`).
* Constant groups: in the constant group scheme of a finite group `Γ`, the constant subgroup
  scheme of a subgroup `H` is the derived subgroup exactly if `H` is the commutator subgroup
  of `Γ` (`isDerivedSubgroup_vanishingIdeal_iff`,
  `isDerivedSubgroup_vanishingIdeal_commutator`).  For the symmetric group `S₃` the derived
  subgroup is that of the alternating group `A₃` (`isDerivedSubgroup_perm_three`), and neither
  the trivial subgroup nor the whole group (`not_isDerivedSubgroup_perm_three_bot`,
  `not_isDerivedSubgroup_perm_three_top`).
* A connected group that is not commutative: the derived subgroup of the group of the
  invertible upper triangular `2 × 2` matrices is the subgroup of the unipotent matrices
  (`isDerivedSubgroup_borelTwo`), neither trivial nor the whole group
  (`not_isDerivedSubgroup_borelTwo_ker_counit`, `not_isDerivedSubgroup_borelTwo_bot`).
* A connected reductive group that is not commutative: the derived subgroup of the general
  linear group `GL₂` is the special linear group `SL₂` (`isDerivedSubgroup_glTwo`), neither
  the whole group nor trivial (`not_isDerivedSubgroup_glTwo_bot`,
  `not_isDerivedSubgroup_glTwo_ker_counit`).
-/

namespace HopfAlgebra

namespace DerivedSubgroupSanity

open scoped TensorProduct LaurentPolynomial

open WithConv HopfPoint

section General

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [HopfAlgebra k A] {I J : Ideal A}

/-- The derived subgroup is cut out by the functions that vanish on the commutator subgroup of
the group of points in the algebraic closure. -/
theorem IsDerivedSubgroup.mem_iff (h : IsDerivedSubgroup k I) (a : A) :
    a ∈ I ↔ ∀ g ∈ commutator (WithConv (A →ₐ[k] AlgebraicClosure k))ˣ, g.val.ofConv a = 0 := by
  obtain ⟨-, hft, hred, hpts⟩ := h
  constructor
  · intro ha g hg
    have hg' : g ∈ {g : (WithConv (A →ₐ[k] AlgebraicClosure k))ˣ |
        ∀ a ∈ I, g.val.ofConv a = 0} := by
      rw [hpts]; exact hg
    exact hg' a ha
  · intro ha
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine eq_zero_of_forall_algHom_eq_zero (k := k) (AlgebraicClosure k) fun φ => ?_
    have hmem : HopfPoint.ofAlgHom (φ.comp (Ideal.Quotient.mkₐ k I)) ∈
        {g : (WithConv (A →ₐ[k] AlgebraicClosure k))ˣ | ∀ a ∈ I, g.val.ofConv a = 0} := by
      intro b hb
      change φ (Ideal.Quotient.mk I b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero]
    rw [hpts] at hmem
    exact ha _ hmem

/-- The derived subgroup is unique: smoothness makes the subgroup scheme determined by its
points in the algebraic closure. -/
theorem IsDerivedSubgroup.eq (hI : IsDerivedSubgroup k I) (hJ : IsDerivedSubgroup k J) :
    I = J :=
  Ideal.ext fun a => (IsDerivedSubgroup.mem_iff hI a).trans (IsDerivedSubgroup.mem_iff hJ a).symm

/-- The functions of the derived subgroup vanish at every commutator `x y x⁻¹ y⁻¹` of points of
the group in the algebraic closure. -/
theorem IsDerivedSubgroup.commutator_apply (h : IsDerivedSubgroup k I)
    (x y : (WithConv (A →ₐ[k] AlgebraicClosure k))ˣ) {a : A} (ha : a ∈ I) :
    (x * y * x⁻¹ * y⁻¹).val.ofConv a = 0 :=
  (IsDerivedSubgroup.mem_iff h a).1 ha _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top x)
    (Subgroup.mem_top y))

/-- The derived subgroup is the smallest closed subgroup scheme through the commutators: every
Hopf ideal whose functions vanish at all commutators of points in the algebraic closure lies in
the ideal of the derived subgroup. -/
theorem IsDerivedSubgroup.le_of_isHopfIdeal (h : IsDerivedSubgroup k I) (hJ : J.IsHopfIdeal k)
    (hc : ∀ (x y : (WithConv (A →ₐ[k] AlgebraicClosure k))ˣ), ∀ a ∈ J,
      (x * y * x⁻¹ * y⁻¹).val.ofConv a = 0) : J ≤ I := by
  intro a ha
  rw [IsDerivedSubgroup.mem_iff h]
  intro g hg
  have hall : (∀ b ∈ J, g.val.ofConv b = 0) ∧ ∀ b ∈ J, g⁻¹.val.ofConv b = 0 := by
    rw [commutator_eq_closure] at hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨x, y, rfl⟩ := mem_commutatorSet_iff.1 hg
      refine ⟨hc x y, ?_⟩
      rw [commutatorElement_inv]
      exact hc y x
    | one =>
      have h1 : ∀ b ∈ J, (1 : (WithConv (A →ₐ[k] AlgebraicClosure k))ˣ).val.ofConv b = 0 :=
        fun b hb => by rw [one_apply, hJ.counit_eq_zero hb, map_zero]
      exact ⟨h1, by rw [inv_one]; exact h1⟩
    | mul g₁ g₂ _ _ h₁ h₂ =>
      refine ⟨fun b hb => mul_apply_eq_zero J h₁.1 h₂.1 hb, fun b hb => ?_⟩
      rw [mul_inv_rev]
      exact mul_apply_eq_zero J h₂.2 h₁.2 hb
    | inv g _ h₁ => exact ⟨h₁.2, by rw [inv_inv]; exact h₁.1⟩
  exact hall.1 a ha

/-- The unit ideal, which cuts out the empty subscheme, is never the derived subgroup. -/
theorem not_isDerivedSubgroup_top : ¬ IsDerivedSubgroup k (⊤ : Ideal A) := fun h =>
  one_ne_zero (α := k) ((Bialgebra.counit_one (R := k) (A := A)).symm.trans
    (h.1.counit_eq_zero (x := 1) Submodule.mem_top))

end General


section Commutative

variable (k : Type*) [Field k] (A : Type*) [CommRing A] [HopfAlgebra k A]

/-- The derived subgroup of a commutative affine group scheme, one whose Hopf algebra is
cocommutative, is the trivial subgroup, cut out by the augmentation ideal. -/
theorem isDerivedSubgroup_ker_counit [Coalgebra.IsCocomm k A] :
    IsDerivedSubgroup k (RingHom.ker (Bialgebra.counitAlgHom k A)) := by
  refine ⟨isHopfIdeal_ker_counit k A, finiteType_quotient_ker_counit k A,
    isGeometricallyReduced_quotient_ker_counit k A, Set.ext fun g => ?_⟩
  rw [Set.mem_ofPred_eq, forall_mem_ker_counit_iff, commutator_eq_bot k A, SetLike.mem_coe,
    Subgroup.mem_bot]

variable {A} in
/-- For a commutative affine group scheme the only ideal that cuts out the derived subgroup is
the augmentation ideal. -/
theorem isDerivedSubgroup_iff_of_isCocomm [Coalgebra.IsCocomm k A] (I : Ideal A) :
    IsDerivedSubgroup k I ↔ I = RingHom.ker (Bialgebra.counitAlgHom k A) :=
  ⟨fun h => IsDerivedSubgroup.eq h (isDerivedSubgroup_ker_counit k A),
    fun h => h ▸ isDerivedSubgroup_ker_counit k A⟩

/-- The derived subgroup of the torus `𝔾ₘ = Spec ℚ[T, T⁻¹]` over the rational numbers, a
connected reductive group, is the trivial subgroup. -/
theorem isDerivedSubgroup_gm :
    IsDerivedSubgroup ℚ (RingHom.ker (Bialgebra.counitAlgHom ℚ ℚ[T;T⁻¹])) :=
  isDerivedSubgroup_ker_counit ℚ ℚ[T;T⁻¹]

/-- The whole torus `𝔾ₘ` over a field `k`, cut out by the zero ideal, is not its derived
subgroup: it has points in the algebraic closure other than the unit. -/
theorem not_isDerivedSubgroup_gm_bot : ¬ IsDerivedSubgroup k (⊥ : Ideal k[T;T⁻¹]) := by
  intro h
  obtain ⟨u, hu⟩ := exists_gmPoint_ne_one k (AlgebraicClosure k)
  have hmem : u ∈ {g : (WithConv (k[T;T⁻¹] →ₐ[k] AlgebraicClosure k))ˣ |
      ∀ a ∈ (⊥ : Ideal k[T;T⁻¹]), g.val.ofConv a = 0} := fun a ha => by
    rw [(Submodule.mem_bot _).1 ha, map_zero]
  rw [h.2.2.2, commutator_eq_bot k, SetLike.mem_coe, Subgroup.mem_bot] at hmem
  exact hu hmem

/-- Over the field with two elements the torus `𝔾ₘ` has a single rational point, but it is
still not its own derived subgroup: the points are taken in the algebraic closure. -/
theorem not_isDerivedSubgroup_gm_bot_two :
    ¬ IsDerivedSubgroup (ZMod 2) (⊥ : Ideal (ZMod 2)[T;T⁻¹]) :=
  not_isDerivedSubgroup_gm_bot (ZMod 2)

/-- In characteristic `2` the subgroup scheme `μ₂` of the torus `𝔾ₘ`, cut out by `T ^ 2 - 1`,
has the same points as the trivial subgroup in every field, but it is not the derived subgroup:
it is not smooth. -/
theorem not_isDerivedSubgroup_mu_two :
    ¬ IsDerivedSubgroup (ZMod 2)
      (Ideal.span {(LaurentPolynomial.T 2 - 1 : (ZMod 2)[T;T⁻¹])}) := by
  intro h
  rw [isDerivedSubgroup_iff_of_isCocomm] at h
  refine T_sub_one_notMem_span ?_
  rw [h, RingHom.mem_ker, map_sub, map_one]
  change Coalgebra.counit (R := ZMod 2) (LaurentPolynomial.T 1 : (ZMod 2)[T;T⁻¹]) - 1 = 0
  rw [LaurentPolynomial.counit_T, sub_self]

end Commutative

section Constant

variable (k : Type*) [Field k] {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- In the constant group scheme of a finite group `Γ`, the constant subgroup scheme of a
subgroup `H` of `Γ` is the derived subgroup exactly if `H` is the commutator subgroup of
`Γ`. -/
theorem isDerivedSubgroup_vanishingIdeal_iff (H : Subgroup Γ) :
    IsDerivedSubgroup k (Constant.vanishingIdeal k H) ↔ H = commutator Γ := by
  have key : ∀ x : Γ, Constant.evalPoint k (AlgebraicClosure k) x ∈
      commutator (WithConv ((Γ → k) →ₐ[k] AlgebraicClosure k))ˣ ↔ x ∈ commutator Γ := by
    intro x
    rw [← Constant.map_commutator, ← Constant.evalEquiv_apply]
    exact Subgroup.mem_map_iff_mem (Constant.evalEquiv k (AlgebraicClosure k)).injective
  constructor
  · intro h
    refine Subgroup.ext fun x => ?_
    have hx : Constant.evalPoint k (AlgebraicClosure k) x ∈
        {g : (WithConv ((Γ → k) →ₐ[k] AlgebraicClosure k))ˣ |
          ∀ a ∈ Constant.vanishingIdeal k H, g.val.ofConv a = 0} ↔ x ∈ H :=
      Constant.forall_mem_vanishingIdeal_iff x
    rw [h.2.2.2, SetLike.mem_coe, key] at hx
    exact hx.symm
  · rintro rfl
    refine ⟨Constant.isHopfIdeal_vanishingIdeal k _,
      Constant.finiteType_quotient_vanishingIdeal k _,
      Constant.isGeometricallyReduced_quotient_vanishingIdeal k _, Set.ext fun g => ?_⟩
    obtain ⟨x, rfl⟩ := Constant.evalPoint_surjective g
    rw [Set.mem_ofPred_eq, Constant.forall_mem_vanishingIdeal_iff, SetLike.mem_coe, key]

/-- The derived subgroup of the constant group scheme of a finite group `Γ` is the constant
group scheme of the commutator subgroup of `Γ`. -/
theorem isDerivedSubgroup_vanishingIdeal_commutator :
    IsDerivedSubgroup k (Constant.vanishingIdeal k (commutator Γ)) :=
  (isDerivedSubgroup_vanishingIdeal_iff k _).2 rfl

/-- The derived subgroup of the constant group scheme of the symmetric group `S₃` over the
rational numbers is the constant group scheme of the alternating group `A₃`. -/
theorem isDerivedSubgroup_perm_three :
    IsDerivedSubgroup ℚ (Constant.vanishingIdeal ℚ (alternatingGroup (Fin 3))) :=
  (isDerivedSubgroup_vanishingIdeal_iff ℚ _).2 commutator_perm_three.symm

/-- The trivial subgroup of the constant group scheme of `S₃` is not its derived subgroup:
`S₃` is not commutative. -/
theorem not_isDerivedSubgroup_perm_three_bot :
    ¬ IsDerivedSubgroup ℚ
      (Constant.vanishingIdeal ℚ (⊥ : Subgroup (Equiv.Perm (Fin 3)))) := fun h =>
  alternatingGroup_three_ne_bot
    (commutator_perm_three.symm.trans ((isDerivedSubgroup_vanishingIdeal_iff ℚ _).1 h).symm)

/-- The constant group scheme of `S₃` is not its own derived subgroup: `S₃` is not perfect. -/
theorem not_isDerivedSubgroup_perm_three_top :
    ¬ IsDerivedSubgroup ℚ
      (Constant.vanishingIdeal ℚ (⊤ : Subgroup (Equiv.Perm (Fin 3)))) := fun h =>
  alternatingGroup_three_ne_top
    (commutator_perm_three.symm.trans ((isDerivedSubgroup_vanishingIdeal_iff ℚ _).1 h).symm)

end Constant

section Borel

variable (k : Type*) [Field k]

/-- The derived subgroup of the group `B` of the invertible upper triangular `2 × 2` matrices,
a connected solvable group that is not commutative, is the subgroup of the unipotent matrices
`(1, b; 0, 1)`, cut out by the kernel of the restriction of functions to these matrices: it is
an additive group, and in the algebraic closure the matrix `(1, b; 0, 1)` is the commutator of
`(t, 0; 0, 1)` and `(1, b / (t - 1); 0, 1)`. -/
theorem isDerivedSubgroup_borelTwo :
    IsDerivedSubgroup k (RingHom.ker (BorelTwo.unipotentRes k)) := by
  refine ⟨BorelTwo.isHopfIdeal_ker_unipotentRes k,
    BorelTwo.finiteType_quotient_ker_unipotentRes k,
    BorelTwo.isGeometricallyReduced_quotient_ker_unipotentRes k, Set.ext fun g => ?_⟩
  rw [Set.mem_ofPred_eq, BorelTwo.forall_mem_ker_unipotentRes_iff, SetLike.mem_coe,
    BorelTwo.mem_commutator_iff]

/-- The trivial subgroup is not the derived subgroup of the group of the upper triangular
matrices: the group is not commutative. -/
theorem not_isDerivedSubgroup_borelTwo_ker_counit :
    ¬ IsDerivedSubgroup k
      (RingHom.ker (Bialgebra.counitAlgHom k (BorelTwo.CoordRing k))) := fun h =>
  BorelTwo.y_one_notMem_ker_unipotentRes k
    (IsDerivedSubgroup.eq h (isDerivedSubgroup_borelTwo k) ▸ BorelTwo.y_one_mem_ker_counit k)

/-- The group of the upper triangular matrices is not its own derived subgroup: it is not
perfect. -/
theorem not_isDerivedSubgroup_borelTwo_bot :
    ¬ IsDerivedSubgroup k (⊥ : Ideal (BorelTwo.CoordRing k)) := fun h => by
  have h1 := BorelTwo.y_zero_sub_one_mem_ker_unipotentRes k
  rw [← IsDerivedSubgroup.eq h (isDerivedSubgroup_borelTwo k), Ideal.mem_bot] at h1
  refine BorelTwo.y_zero_sub_one_notMem_ker_scalarRes k ?_
  rw [h1]
  exact zero_mem _

end Borel

section GeneralLinear

variable (k : Type*) [Field k]

/-- The derived subgroup of the general linear group `GL₂`, a connected reductive group that is
not commutative, is the special linear group `SL₂`, cut out by the determinant minus one: it is
smooth, and in the algebraic closure the matrices of determinant one are the products of
commutators of invertible matrices. -/
theorem isDerivedSubgroup_glTwo : IsDerivedSubgroup k (GLTwo.detIdeal k) := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset (AlgebraicClosure k))
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at ha
  refine ⟨GLTwo.isHopfIdeal_detIdeal k, GLTwo.finiteType_quotient_detIdeal k,
    GLTwo.isGeometricallyReduced_quotient_detIdeal k, Set.ext fun g => ?_⟩
  rw [Set.mem_ofPred_eq, GLTwo.forall_mem_detIdeal_iff, SetLike.mem_coe,
    GLTwo.mem_commutator_iff ha.1 fun h => (sq_eq_one_iff.1 h).elim ha.2.1 ha.2.2]

/-- The general linear group `GL₂` over the rational numbers is not its own derived subgroup:
the matrix `(2, 0; 0, 1)` has determinant `2`. -/
theorem not_isDerivedSubgroup_glTwo_bot : ¬ IsDerivedSubgroup ℚ (⊥ : Ideal (GLTwo ℚ)) :=
  fun h => by
  have hu : IsUnit ((![![2, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ) 0 0 *
      (![![2, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ) 1 1 -
      (![![2, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ) 0 1 *
        (![![2, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ) 1 0) := by
    simp
  have h0 : (GLTwo.x 0 0 * GLTwo.x 1 1 - GLTwo.x 0 1 * GLTwo.x 1 0 - 1 : GLTwo ℚ) = 0 :=
    (Submodule.mem_bot (GLTwo ℚ)).1 (IsDerivedSubgroup.eq h (isDerivedSubgroup_glTwo ℚ) ▸
      GLTwo.det_sub_one_mem_detIdeal ℚ)
  have h1 := congrArg (GLTwo.lift (k := ℚ) ![![2, 0], ![0, 1]] hu) h0
  simp only [map_sub, map_mul, map_one, map_zero, GLTwo.lift_x, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1
  norm_num at h1

/-- The trivial subgroup is not the derived subgroup of the general linear group `GL₂`: the
matrix `(1, 1; 0, 1)` has determinant one. -/
theorem not_isDerivedSubgroup_glTwo_ker_counit :
    ¬ IsDerivedSubgroup k (RingHom.ker (Bialgebra.counitAlgHom k (GLTwo k))) := fun h => by
  have hu : IsUnit ((![![1, 1], ![0, 1]] : Fin 2 → Fin 2 → k) 0 0 *
      (![![1, 1], ![0, 1]] : Fin 2 → Fin 2 → k) 1 1 -
      (![![1, 1], ![0, 1]] : Fin 2 → Fin 2 → k) 0 1 *
        (![![1, 1], ![0, 1]] : Fin 2 → Fin 2 → k) 1 0) := by simp
  have hm : (GLTwo.x 0 1 : GLTwo k) ∈ GLTwo.detIdeal k := by
    rw [← IsDerivedSubgroup.eq h (isDerivedSubgroup_glTwo k), RingHom.mem_ker]
    change Coalgebra.counit (R := k) (GLTwo.x 0 1 : GLTwo k) = 0
    rw [GLTwo.counit_x]
    simp
  have h1 := (GLTwo.forall_mem_detIdeal_iff (GLTwo.lift (k := k) ![![1, 1], ![0, 1]] hu)).2
    (by simp [GLTwo.lift_x]) _ hm
  rw [GLTwo.lift_x] at h1
  exact one_ne_zero h1

end GeneralLinear

end DerivedSubgroupSanity

end HopfAlgebra
