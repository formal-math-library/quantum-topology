/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.CentralPoints
import Canon.Lemmas.Hopf.GeneralLinearTwoDerived
import Canon.Lemmas.Hopf.PermFive
import Canon.RingTheory.HopfAlgebra.Center
import Canon.RingTheory.HopfAlgebra.DerivedSubgroup.Sanity

/-!
# Tests for the centre of an affine group scheme and of its derived subgroup

* A point of the centre commutes with every point in the same algebra (`center_mul_comm`).
  Each of the two centres is unique (`center_eq`, `derivedCenter_eq`), hence so is the pair
  (`isCenterPair_eq`).  The centre of the derived subgroup lies in the derived subgroup
  (`derivedCenter_le`) and contains the part of the centre of the group that lies in the
  derived subgroup (`isCenterPair_le_sup`).
* Commutative groups: the centre is the whole group and the centre of the derived subgroup is
  trivial (`center_bot`, `center_iff_of_isCocomm`, `derivedCenter_ker_counit`,
  `isCenterPair_iff_of_isCocomm`).  For the torus `𝔾ₘ` over `ℚ`: `isCenterPair_gm`,
  `derivedCenter_gm`; the trivial subgroup is not the centre (`not_center_gm_ker_counit`,
  `not_isCenterPair_gm_ker_ker`) and the torus is not the centre of its derived subgroup
  (`not_derivedCenter_gm_bot`, `not_isCenterPair_gm_bot_bot`).
* Constant groups: in the constant group scheme of a finite group `Γ`, the constant subgroup
  schemes of subgroups `H` and `K` are the two centres exactly if `H` is the centre of `Γ` and
  `K` is the centre of the commutator subgroup of `Γ` (`center_vanishingIdeal_iff`,
  `derivedCenter_vanishingIdeal_iff`, `isCenterPair_vanishingIdeal_iff`).  For the symmetric
  group `S₃` the centre is trivial and the centre of the derived subgroup is given by the
  alternating group `A₃` (`isCenterPair_perm_three`, `derivedCenter_perm_three`); the centre
  is neither the whole group nor the alternating group (`not_center_perm_three_top`,
  `not_center_perm_three_alternatingGroup`), the centre of the derived subgroup is not trivial
  (`not_derivedCenter_perm_three_bot`), and the two may not be exchanged
  (`not_isCenterPair_perm_three_swap`).  For the symmetric group `S₅` the derived subgroup,
  given by the alternating group `A₅`, is not commutative: the centre of the derived subgroup
  is trivial and is not the derived subgroup (`derivedCenter_perm_five`,
  `not_derivedCenter_perm_five_commutator`).
* A connected group that is not commutative, the group of the invertible upper triangular
  `2 × 2` matrices: the centre is the subgroup of the scalar matrices and the centre of the
  derived subgroup is the subgroup of the unipotent matrices (`center_borelTwo`,
  `derivedCenter_borelTwo`, `isCenterPair_borelTwo`); the centre is not trivial and the two
  may not be exchanged (`not_center_borelTwo_ker_counit`, `not_isCenterPair_borelTwo_swap`).
  Over the field with two elements a matrix that is not scalar commutes with every point in
  that field, and still the centre is the subgroup of the scalar matrices
  (`center_borelTwo_two`): the points must be central after every change of the algebra.
* A connected reductive group that is not commutative, the general linear group `GL₂`: the
  centre is the subgroup of the scalar matrices and the centre of the derived subgroup `SL₂`
  is the subgroup `μ₂` of the scalar matrices of determinant one (`center_glTwo`,
  `derivedCenter_glTwo`, `isCenterPair_glTwo`).  The centre is neither the whole group nor,
  over `ℚ`, trivial (`not_center_glTwo_bot`, `not_center_glTwo_ker_counit`); the centre of the
  derived subgroup is neither `SL₂` nor, over `ℚ`, trivial nor the centre of `GL₂`
  (`not_derivedCenter_glTwo_detIdeal`, `not_derivedCenter_glTwo_ker_counit`,
  `not_isCenterPair_glTwo_scalar_scalar`).
-/

namespace HopfAlgebra

namespace CenterSanity

open scoped TensorProduct LaurentPolynomial

open WithConv HopfPoint

universe u

section General

variable {k : Type*} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {I J I' J' D : Ideal A}

/-- A point of the centre commutes with every point of the group in the same algebra. -/
theorem center_mul_comm (h : IsCenterPair.center k I) {R : Type u} [CommRing R] [Algebra k R]
    (g : A →ₐ[k] R) (hg : ∀ a ∈ I, g a = 0) (x : WithConv (A →ₐ[k] R)) :
    toConv g * x = x * toConv g :=
  (h.2 R g).1 hg R (AlgHom.id k R) x

/-- The centre is unique: the ideal is determined by the points of the subgroup in all
algebras. -/
theorem center_eq (hI : IsCenterPair.center k I) (hJ : IsCenterPair.center k J) : I = J := by
  have key : ∀ {I J : Ideal A}, IsCenterPair.center k I → IsCenterPair.center k J → J ≤ I := by
    intro I J hI hJ a ha
    have h1 := (hJ.2 (A ⧸ I) (Ideal.Quotient.mkₐ k I)).2
      ((hI.2 (A ⧸ I) (Ideal.Quotient.mkₐ k I)).1 fun b hb => Ideal.Quotient.eq_zero_iff_mem.2 hb)
    exact Ideal.Quotient.eq_zero_iff_mem.1 (h1 a ha)
  exact le_antisymm (key hJ hI) (key hI hJ)

/-- The centre of the derived subgroup is unique. -/
theorem derivedCenter_eq (hI : IsCenterPair.derivedCenter k I)
    (hJ : IsCenterPair.derivedCenter k J) : I = J := by
  have key : ∀ {I J : Ideal A}, IsCenterPair.derivedCenter k I →
      IsCenterPair.derivedCenter k J → J ≤ I := by
    rintro I J ⟨-, D, hD, hI⟩ ⟨-, D', hD', hJ⟩ a ha
    obtain rfl := DerivedSubgroupSanity.IsDerivedSubgroup.eq hD hD'
    have h1 := (hJ (A ⧸ I) (Ideal.Quotient.mkₐ k I)).2
      ((hI (A ⧸ I) (Ideal.Quotient.mkₐ k I)).1 fun b hb => Ideal.Quotient.eq_zero_iff_mem.2 hb)
    exact Ideal.Quotient.eq_zero_iff_mem.1 (h1 a ha)
  exact le_antisymm (key hJ hI) (key hI hJ)

/-- The centre of the derived subgroup lies in the derived subgroup. -/
theorem derivedCenter_le (hJ : IsCenterPair.derivedCenter k J) (hD : IsDerivedSubgroup k D) :
    D ≤ J := by
  obtain ⟨-, D', hD', hJ⟩ := hJ
  obtain rfl := DerivedSubgroupSanity.IsDerivedSubgroup.eq hD' hD
  intro a ha
  exact Ideal.Quotient.eq_zero_iff_mem.1 (((hJ (A ⧸ J) (Ideal.Quotient.mkₐ k J)).1
    fun b hb => Ideal.Quotient.eq_zero_iff_mem.2 hb).1 a ha)

/-- The pair of the two centres is unique. -/
theorem isCenterPair_eq [CharZero k] (h : IsCenterPair k I J) (h' : IsCenterPair k I' J') :
    I = I' ∧ J = J' :=
  ⟨center_eq h.1 h'.1, derivedCenter_eq h.2 h'.2⟩

/-- The part of the centre of the group that lies in the derived subgroup is contained in the
centre of the derived subgroup: a point that vanishes on the ideal of the centre and on the
ideal of the derived subgroup vanishes on the ideal of the centre of the derived subgroup. -/
theorem isCenterPair_le_sup [CharZero k] (h : IsCenterPair k I J)
    (hD : IsDerivedSubgroup k D) :
    J ≤ I ⊔ D := by
  obtain ⟨hI, -, D', hD', hJ⟩ := h
  obtain rfl := DerivedSubgroupSanity.IsDerivedSubgroup.eq hD' hD
  intro a ha
  have hc := (hI.2 (A ⧸ I ⊔ D') (Ideal.Quotient.mkₐ k (I ⊔ D'))).1 fun b hb =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left hb)
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((hJ (A ⧸ I ⊔ D') (Ideal.Quotient.mkₐ k (I ⊔ D'))).2
    ⟨fun b hb => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right hb),
      fun S _ _ φ x _ => hc S φ x⟩ a ha)

end General

section Commutative

variable (k : Type*) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]

/-- The centre of a commutative affine group scheme, one whose Hopf algebra is cocommutative,
is the whole group, cut out by the zero ideal. -/
theorem center_bot [Coalgebra.IsCocomm k A] : IsCenterPair.center k (⊥ : Ideal A) :=
  ⟨isHopfIdeal_bot k, fun _ _ _ _ => ⟨fun _ _ _ _ _ _ => mul_comm _ _,
    fun _ a ha => by rw [(Submodule.mem_bot A).1 ha, map_zero]⟩⟩

variable {A} in
/-- For a commutative affine group scheme the only ideal that cuts out the centre is zero. -/
theorem center_iff_of_isCocomm [Coalgebra.IsCocomm k A] (I : Ideal A) :
    IsCenterPair.center k I ↔ I = ⊥ :=
  ⟨fun h => center_eq h (center_bot k A), fun h => h ▸ center_bot k A⟩

/-- The derived subgroup of a commutative affine group scheme is trivial, and so is its centre:
it is cut out by the augmentation ideal. -/
theorem derivedCenter_ker_counit [Coalgebra.IsCocomm k A] :
    IsCenterPair.derivedCenter k (RingHom.ker (Bialgebra.counitAlgHom k A)) :=
  ⟨isHopfIdeal_ker_counit k A, _, DerivedSubgroupSanity.isDerivedSubgroup_ker_counit k A,
    fun _ _ _ _ => ⟨fun h => ⟨h, fun _ _ _ _ _ _ => mul_comm _ _⟩, fun h => h.1⟩⟩

variable {A} in
/-- For a commutative affine group scheme the centre is the whole group and the centre of the
derived subgroup is the trivial subgroup, and no other pair of ideals cuts them out. -/
theorem isCenterPair_iff_of_isCocomm [CharZero k] [Coalgebra.IsCocomm k A] (I J : Ideal A) :
    IsCenterPair k I J ↔ I = ⊥ ∧ J = RingHom.ker (Bialgebra.counitAlgHom k A) :=
  ⟨fun h => isCenterPair_eq h ⟨center_bot k A, derivedCenter_ker_counit k A⟩,
    fun h => h.1 ▸ h.2 ▸ ⟨center_bot k A, derivedCenter_ker_counit k A⟩⟩

/-- The torus `𝔾ₘ` over the rational numbers, a connected reductive group, is its own centre,
and the centre of its derived subgroup is the trivial subgroup. -/
theorem isCenterPair_gm :
    IsCenterPair ℚ (⊥ : Ideal ℚ[T;T⁻¹]) (RingHom.ker (Bialgebra.counitAlgHom ℚ ℚ[T;T⁻¹])) :=
  (isCenterPair_iff_of_isCocomm ℚ _ _).2 ⟨rfl, rfl⟩

/-- The trivial subgroup of the torus `𝔾ₘ` is not its centre. -/
theorem not_center_gm_ker_counit :
    ¬ IsCenterPair.center ℚ (RingHom.ker (Bialgebra.counitAlgHom ℚ ℚ[T;T⁻¹])) := fun h =>
  ker_counit_laurentPolynomial_ne_bot ℚ ((center_iff_of_isCocomm ℚ _).1 h)

/-- The centre of the derived subgroup of the torus `𝔾ₘ` over the rational numbers is the
trivial subgroup. -/
theorem derivedCenter_gm :
    IsCenterPair.derivedCenter ℚ (RingHom.ker (Bialgebra.counitAlgHom ℚ ℚ[T;T⁻¹])) :=
  derivedCenter_ker_counit ℚ ℚ[T;T⁻¹]

/-- The torus `𝔾ₘ`, which is its own centre, is not the centre of its derived subgroup. -/
theorem not_derivedCenter_gm_bot :
    ¬ IsCenterPair.derivedCenter ℚ (⊥ : Ideal ℚ[T;T⁻¹]) := fun h =>
  ker_counit_laurentPolynomial_ne_bot ℚ (derivedCenter_eq derivedCenter_gm h)

/-- For the torus `𝔾ₘ` the trivial subgroup may not be taken for both centres: it is not the
centre of the torus. -/
theorem not_isCenterPair_gm_ker_ker :
    ¬ IsCenterPair ℚ (RingHom.ker (Bialgebra.counitAlgHom ℚ ℚ[T;T⁻¹]))
      (RingHom.ker (Bialgebra.counitAlgHom ℚ ℚ[T;T⁻¹])) := fun h =>
  not_center_gm_ker_counit h.1

/-- For the torus `𝔾ₘ` the whole torus may not be taken for both centres: it is not the centre
of its derived subgroup. -/
theorem not_isCenterPair_gm_bot_bot :
    ¬ IsCenterPair ℚ (⊥ : Ideal ℚ[T;T⁻¹]) (⊥ : Ideal ℚ[T;T⁻¹]) := fun h =>
  not_derivedCenter_gm_bot h.2

end Commutative

section Constant

variable (k : Type*) [Field k] {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- In the constant group scheme of a finite group `Γ`, the constant subgroup scheme of a
subgroup `H` is the centre exactly if `H` is the centre of `Γ`. -/
theorem center_vanishingIdeal_iff (H : Subgroup Γ) :
    IsCenterPair.center k (Constant.vanishingIdeal k H) ↔ H = Subgroup.center Γ := by
  have hc : IsCenterPair.center k (Constant.vanishingIdeal k (Subgroup.center Γ)) := by
    refine ⟨Constant.isHopfIdeal_vanishingIdeal k _, fun R _ _ g => ?_⟩
    rw [← Constant.top_inf_centralizer]
    refine (Constant.forall_mem_vanishingIdeal_centre_iff ⊤ g).trans
      ⟨fun h S _ _ φ x => h.2 S φ x fun f hf => ?_, fun h => ⟨fun f hf => ?_,
        fun S _ _ φ x _ => h S φ x⟩⟩
    · rw [Constant.vanishingIdeal_top, Ideal.mem_bot] at hf
      rw [hf, map_zero]
    · rw [Constant.vanishingIdeal_top, Ideal.mem_bot] at hf
      rw [hf, map_zero]
  exact ⟨fun h => Constant.vanishingIdeal_injective (center_eq h hc), fun h => h ▸ hc⟩

/-- In the constant group scheme of a finite group `Γ`, the constant subgroup scheme of a
subgroup `H` is the centre of the derived subgroup exactly if `H` is the centre of the
commutator subgroup of `Γ`, the subgroup of its elements that commute with all of it. -/
theorem derivedCenter_vanishingIdeal_iff (H : Subgroup Γ) :
    IsCenterPair.derivedCenter k (Constant.vanishingIdeal k H) ↔
      H = commutator Γ ⊓ Subgroup.centralizer (commutator Γ : Set Γ) := by
  have hc : IsCenterPair.derivedCenter k (Constant.vanishingIdeal k
      (commutator Γ ⊓ Subgroup.centralizer (commutator Γ : Set Γ))) :=
    ⟨Constant.isHopfIdeal_vanishingIdeal k _, _,
      DerivedSubgroupSanity.isDerivedSubgroup_vanishingIdeal_commutator k,
      fun _ _ _ g => Constant.forall_mem_vanishingIdeal_centre_iff _ g⟩
  exact ⟨fun h => Constant.vanishingIdeal_injective (derivedCenter_eq h hc), fun h => h ▸ hc⟩

/-- In the constant group scheme of a finite group `Γ`, the constant subgroup schemes of
subgroups `H` and `K` are the centre and the centre of the derived subgroup exactly if `H` is
the centre of `Γ` and `K` is the centre of the commutator subgroup of `Γ`. -/
theorem isCenterPair_vanishingIdeal_iff [CharZero k] (H K : Subgroup Γ) :
    IsCenterPair k (Constant.vanishingIdeal k H) (Constant.vanishingIdeal k K) ↔
      H = Subgroup.center Γ ∧
        K = commutator Γ ⊓ Subgroup.centralizer (commutator Γ : Set Γ) :=
  and_congr (center_vanishingIdeal_iff k H) (derivedCenter_vanishingIdeal_iff k K)

/-- For the constant group scheme of the symmetric group `S₃` over the rational numbers, the
centre is the trivial subgroup and the centre of the derived subgroup is the constant group
scheme of the alternating group `A₃`: here the centre of the derived subgroup is larger than
the part of the centre that lies in the derived subgroup. -/
theorem isCenterPair_perm_three :
    IsCenterPair ℚ (Constant.vanishingIdeal ℚ (⊥ : Subgroup (Equiv.Perm (Fin 3))))
      (Constant.vanishingIdeal ℚ (alternatingGroup (Fin 3))) :=
  (isCenterPair_vanishingIdeal_iff ℚ _ _).2 ⟨center_perm_three.symm,
    by rw [commutator_perm_three, alternatingGroup_three_inf_centralizer]⟩

/-- The constant group scheme of `S₃` is not its own centre: `S₃` is not commutative. -/
theorem not_center_perm_three_top :
    ¬ IsCenterPair.center ℚ (Constant.vanishingIdeal ℚ (⊤ : Subgroup (Equiv.Perm (Fin 3)))) :=
  fun h => top_ne_bot (((center_vanishingIdeal_iff ℚ _).1 h).trans center_perm_three)

/-- The alternating group `A₃`, which gives the derived subgroup of the constant group scheme
of `S₃`, does not give its centre. -/
theorem not_center_perm_three_alternatingGroup :
    ¬ IsCenterPair.center ℚ (Constant.vanishingIdeal ℚ (alternatingGroup (Fin 3))) := fun h =>
  alternatingGroup_three_ne_bot (((center_vanishingIdeal_iff ℚ _).1 h).trans center_perm_three)

/-- The centre of the derived subgroup of the constant group scheme of `S₃` is the constant
group scheme of the alternating group `A₃`, which is commutative. -/
theorem derivedCenter_perm_three :
    IsCenterPair.derivedCenter ℚ (Constant.vanishingIdeal ℚ (alternatingGroup (Fin 3))) :=
  isCenterPair_perm_three.2

/-- The trivial subgroup, the centre of the constant group scheme of `S₃`, is not the centre of
its derived subgroup. -/
theorem not_derivedCenter_perm_three_bot :
    ¬ IsCenterPair.derivedCenter ℚ
      (Constant.vanishingIdeal ℚ (⊥ : Subgroup (Equiv.Perm (Fin 3)))) := fun h =>
  alternatingGroup_three_ne_bot (by
    have h1 := (derivedCenter_vanishingIdeal_iff ℚ _).1 h
    rw [commutator_perm_three, alternatingGroup_three_inf_centralizer] at h1
    exact h1.symm)

/-- For the constant group scheme of `S₃` the two centres may not be exchanged: the pair is
ordered, the centre of the group first. -/
theorem not_isCenterPair_perm_three_swap :
    ¬ IsCenterPair ℚ (Constant.vanishingIdeal ℚ (alternatingGroup (Fin 3)))
      (Constant.vanishingIdeal ℚ (⊥ : Subgroup (Equiv.Perm (Fin 3)))) := fun h =>
  not_center_perm_three_alternatingGroup h.1

/-- For the constant group scheme of the symmetric group `S₅`, whose derived subgroup is the
constant group scheme of the alternating group `A₅` and is not commutative, the centre of the
derived subgroup is trivial. -/
theorem derivedCenter_perm_five :
    IsCenterPair.derivedCenter ℚ
      (Constant.vanishingIdeal ℚ (⊥ : Subgroup (Equiv.Perm (Fin 5)))) :=
  (derivedCenter_vanishingIdeal_iff ℚ _).2 commutator_perm_five_inf_centralizer.symm

/-- The derived subgroup of the constant group scheme of `S₅` is not the centre of the derived
subgroup: the derived subgroup is not commutative. -/
theorem not_derivedCenter_perm_five_commutator :
    ¬ IsCenterPair.derivedCenter ℚ
      (Constant.vanishingIdeal ℚ (commutator (Equiv.Perm (Fin 5)))) := fun h =>
  commutator_perm_five_ne_bot
    (((derivedCenter_vanishingIdeal_iff ℚ _).1 h).trans commutator_perm_five_inf_centralizer)

end Constant

section Borel

variable (k : Type u) [Field k]

/-- The centre of the group `B` of the invertible upper triangular `2 × 2` matrices, a
connected solvable group that is not commutative, is the subgroup of the scalar matrices, cut
out by the kernel of the restriction of functions to these matrices. A point `(a, b; 0, d)` in
`R` that is central after the change to the Laurent polynomials over `R` commutes with
`(T, 0; 0, 1)`, which gives `b = 0`. -/
theorem center_borelTwo : IsCenterPair.center k (RingHom.ker (BorelTwo.scalarRes k)) := by
  refine ⟨BorelTwo.isHopfIdeal_ker_scalarRes k, fun R _ _ g => ?_⟩
  rw [BorelTwo.forall_mem_ker_scalarRes_iff]
  constructor
  · rintro ⟨h1, h02⟩ S _ _ φ h
    refine BorelTwo.conv_ext fun i => ?_
    fin_cases i
    · exact ((BorelTwo.convMul_apply_y_zero _ _).trans (mul_comm _ _)).trans
        (BorelTwo.convMul_apply_y_zero _ _).symm
    · refine (BorelTwo.convMul_apply_y_one _ _).trans
        (Eq.trans ?_ (BorelTwo.convMul_apply_y_one _ _).symm)
      change φ (g (BorelTwo.y 0)) * h.ofConv (BorelTwo.y 1) +
          φ (g (BorelTwo.y 1)) * h.ofConv (BorelTwo.y 2) =
        h.ofConv (BorelTwo.y 0) * φ (g (BorelTwo.y 1)) +
          h.ofConv (BorelTwo.y 1) * φ (g (BorelTwo.y 2))
      rw [h1, h02, map_zero]
      ring
    · exact ((BorelTwo.convMul_apply_y_two _ _).trans (mul_comm _ _)).trans
        (BorelTwo.convMul_apply_y_two _ _).symm
  · intro H
    constructor
    · have hu : IsUnit ((![LaurentPolynomial.T 1, 0, 1] : Fin 3 → R[T;T⁻¹]) 0 *
          (![LaurentPolynomial.T 1, 0, 1] : Fin 3 → R[T;T⁻¹]) 2) := by
        simpa using LaurentPolynomial.isUnit_T (R := R) 1
      have h := congrArg (fun f : WithConv (BorelTwo.CoordRing k →ₐ[k] R[T;T⁻¹]) =>
        f.ofConv (BorelTwo.y 1)) (H R[T;T⁻¹] (IsScalarTower.toAlgHom k R R[T;T⁻¹])
          (toConv (BorelTwo.lift ![LaurentPolynomial.T 1, 0, 1] hu)))
      simp only [BorelTwo.convMul_apply_y_one] at h
      change algebraMap R R[T;T⁻¹] (g (BorelTwo.y 0)) *
            BorelTwo.lift ![LaurentPolynomial.T 1, 0, 1] hu (BorelTwo.y 1) +
          algebraMap R R[T;T⁻¹] (g (BorelTwo.y 1)) *
            BorelTwo.lift ![LaurentPolynomial.T 1, 0, 1] hu (BorelTwo.y 2) =
        BorelTwo.lift ![LaurentPolynomial.T 1, 0, 1] hu (BorelTwo.y 0) *
            algebraMap R R[T;T⁻¹] (g (BorelTwo.y 1)) +
          BorelTwo.lift ![LaurentPolynomial.T 1, 0, 1] hu (BorelTwo.y 1) *
            algebraMap R R[T;T⁻¹] (g (BorelTwo.y 2)) at h
      rw [BorelTwo.lift_y, BorelTwo.lift_y, BorelTwo.lift_y] at h
      change algebraMap R R[T;T⁻¹] (g (BorelTwo.y 0)) * 0 +
          algebraMap R R[T;T⁻¹] (g (BorelTwo.y 1)) * 1 =
        LaurentPolynomial.T 1 * algebraMap R R[T;T⁻¹] (g (BorelTwo.y 1)) +
          0 * algebraMap R R[T;T⁻¹] (g (BorelTwo.y 2)) at h
      rw [mul_zero, zero_add, mul_one, zero_mul, add_zero, LaurentPolynomial.algebraMap_apply,
        Algebra.algebraMap_self_apply, mul_comm, ← LaurentPolynomial.single_eq_C_mul_T,
        ← mul_one (LaurentPolynomial.C (g (BorelTwo.y 1))), ← LaurentPolynomial.T_zero,
        ← LaurentPolynomial.single_eq_C_mul_T] at h
      by_contra hne
      exact zero_ne_one ((AddMonoidAlgebra.single_left_inj hne).1 h)
    · have hu : IsUnit ((![1, 1, 1] : Fin 3 → R) 0 * (![1, 1, 1] : Fin 3 → R) 2) := by simp
      have h := congrArg (fun f : WithConv (BorelTwo.CoordRing k →ₐ[k] R) =>
        f.ofConv (BorelTwo.y 1)) (H R (AlgHom.id k R) (toConv (BorelTwo.lift ![1, 1, 1] hu)))
      simp only [BorelTwo.convMul_apply_y_one] at h
      change g (BorelTwo.y 0) * BorelTwo.lift ![1, 1, 1] hu (BorelTwo.y 1) +
          g (BorelTwo.y 1) * BorelTwo.lift ![1, 1, 1] hu (BorelTwo.y 2) =
        BorelTwo.lift ![1, 1, 1] hu (BorelTwo.y 0) * g (BorelTwo.y 1) +
          BorelTwo.lift ![1, 1, 1] hu (BorelTwo.y 1) * g (BorelTwo.y 2) at h
      rw [BorelTwo.lift_y, BorelTwo.lift_y, BorelTwo.lift_y] at h
      change g (BorelTwo.y 0) * 1 + g (BorelTwo.y 1) * 1 =
        1 * g (BorelTwo.y 1) + 1 * g (BorelTwo.y 2) at h
      rw [mul_one, mul_one, one_mul, one_mul, add_comm] at h
      exact add_left_cancel h

/-- The centre of the derived subgroup of the group `B` of the invertible upper triangular
`2 × 2` matrices is the derived subgroup itself, the subgroup of the unipotent matrices
`(1, b; 0, 1)`, which is commutative. -/
theorem derivedCenter_borelTwo :
    IsCenterPair.derivedCenter k (RingHom.ker (BorelTwo.unipotentRes k)) := by
  refine ⟨BorelTwo.isHopfIdeal_ker_unipotentRes k, RingHom.ker (BorelTwo.unipotentRes k),
    DerivedSubgroupSanity.isDerivedSubgroup_borelTwo k,
    fun R _ _ g => ⟨fun hg => ⟨hg, fun S _ _ φ h hh => ?_⟩, fun hg => hg.1⟩⟩
  obtain ⟨g0, g2⟩ := (BorelTwo.forall_mem_ker_unipotentRes_iff k g).1 hg
  obtain ⟨h0, h2⟩ := (BorelTwo.forall_mem_ker_unipotentRes_iff k h.ofConv).1 hh
  refine BorelTwo.conv_ext fun i => ?_
  fin_cases i
  · exact ((BorelTwo.convMul_apply_y_zero _ _).trans (mul_comm _ _)).trans
      (BorelTwo.convMul_apply_y_zero _ _).symm
  · refine (BorelTwo.convMul_apply_y_one _ _).trans
      (Eq.trans ?_ (BorelTwo.convMul_apply_y_one _ _).symm)
    change φ (g (BorelTwo.y 0)) * h.ofConv (BorelTwo.y 1) +
        φ (g (BorelTwo.y 1)) * h.ofConv (BorelTwo.y 2) =
      h.ofConv (BorelTwo.y 0) * φ (g (BorelTwo.y 1)) +
        h.ofConv (BorelTwo.y 1) * φ (g (BorelTwo.y 2))
    rw [g0, g2, h0, h2, map_one]
    ring
  · exact ((BorelTwo.convMul_apply_y_two _ _).trans (mul_comm _ _)).trans
      (BorelTwo.convMul_apply_y_two _ _).symm

/-- For the group `B` of the invertible upper triangular `2 × 2` matrices, connected and not
commutative, the centre is the subgroup of the scalar matrices and the centre of the derived
subgroup is the subgroup of the unipotent matrices `(1, b; 0, 1)`. -/
theorem isCenterPair_borelTwo [CharZero k] :
    IsCenterPair k (RingHom.ker (BorelTwo.scalarRes k))
      (RingHom.ker (BorelTwo.unipotentRes k)) :=
  ⟨center_borelTwo k, derivedCenter_borelTwo k⟩

/-- The centre of the group of the upper triangular matrices is not trivial: it contains the
scalar matrices. -/
theorem not_center_borelTwo_ker_counit :
    ¬ IsCenterPair.center k
      (RingHom.ker (Bialgebra.counitAlgHom k (BorelTwo.CoordRing k))) := fun h =>
  BorelTwo.y_zero_sub_one_notMem_ker_scalarRes k
    (center_eq h (center_borelTwo k) ▸ BorelTwo.y_zero_sub_one_mem_ker_counit k)

/-- The two centres of the group of the upper triangular matrices may not be exchanged: the
unipotent matrices are not central. -/
theorem not_isCenterPair_borelTwo_swap [CharZero k] :
    ¬ IsCenterPair k (RingHom.ker (BorelTwo.unipotentRes k))
      (RingHom.ker (BorelTwo.scalarRes k)) := fun h =>
  BorelTwo.y_one_notMem_ker_unipotentRes k
    ((isCenterPair_eq h (isCenterPair_borelTwo k)).2 ▸ BorelTwo.y_one_mem_ker_scalarRes k)

/-- Central points in the base field do not decide the centre. Over the field with two
elements the centre of the group of the upper triangular matrices is the subgroup of the
scalar matrices, although the matrix `(1, 1; 0, 1)` commutes with every point of the group in
that field, whose only points are `1` and this matrix: it is not central after the change to
the Laurent polynomials. -/
theorem center_borelTwo_two :
    IsCenterPair.center (ZMod 2) (RingHom.ker (BorelTwo.scalarRes (ZMod 2))) ∧
      ∃ g : BorelTwo.CoordRing (ZMod 2) →ₐ[ZMod 2] ZMod 2,
        (∀ h : WithConv (BorelTwo.CoordRing (ZMod 2) →ₐ[ZMod 2] ZMod 2),
          toConv g * h = h * toConv g) ∧
        ¬ ∀ a ∈ RingHom.ker (BorelTwo.scalarRes (ZMod 2)), g a = 0 :=
  ⟨center_borelTwo (ZMod 2), BorelTwo.exists_forall_mul_comm⟩

end Borel

section GeneralLinear

variable (k : Type u) [Field k]

/-- The centre of the general linear group `GL₂`, a connected reductive group that is not
commutative, is the subgroup of the scalar matrices, cut out by the two matrix entries off the
diagonal and by the difference of the two diagonal entries. -/
theorem center_glTwo : IsCenterPair.center k (GLTwo.scalarIdeal k) :=
  ⟨GLTwo.isHopfIdeal_scalarIdeal k, fun R _ _ g => by
    rw [GLTwo.forall_mem_scalarIdeal_iff]
    exact (GLTwo.forall_comp_mul_comm_iff g).symm⟩

/-- The general linear group `GL₂` is not its own centre: it is not commutative. -/
theorem not_center_glTwo_bot : ¬ IsCenterPair.center k (⊥ : Ideal (GLTwo k)) := fun h => by
  have hu : IsUnit ((![![1, 1], ![0, 1]] : Fin 2 → Fin 2 → k) 0 0 *
      (![![1, 1], ![0, 1]] : Fin 2 → Fin 2 → k) 1 1 -
      (![![1, 1], ![0, 1]] : Fin 2 → Fin 2 → k) 0 1 *
        (![![1, 1], ![0, 1]] : Fin 2 → Fin 2 → k) 1 0) := by simp
  have h0 : (GLTwo.x 0 1 : GLTwo k) = 0 :=
    (Submodule.mem_bot (GLTwo k)).1 (center_eq h (center_glTwo k) ▸
      GLTwo.x_zero_one_mem_scalarIdeal)
  have h1 := congrArg (GLTwo.lift (k := k) ![![1, 1], ![0, 1]] hu) h0
  rw [GLTwo.lift_x, map_zero] at h1
  exact one_ne_zero h1

/-- The centre of the general linear group `GL₂` over the rational numbers is not trivial: the
scalar matrix `(2, 0; 0, 2)` is a point of the centre. -/
theorem not_center_glTwo_ker_counit :
    ¬ IsCenterPair.center ℚ (RingHom.ker (Bialgebra.counitAlgHom ℚ (GLTwo ℚ))) := fun h => by
  have hu : IsUnit ((![![2, 0], ![0, 2]] : Fin 2 → Fin 2 → ℚ) 0 0 *
      (![![2, 0], ![0, 2]] : Fin 2 → Fin 2 → ℚ) 1 1 -
      (![![2, 0], ![0, 2]] : Fin 2 → Fin 2 → ℚ) 0 1 *
        (![![2, 0], ![0, 2]] : Fin 2 → Fin 2 → ℚ) 1 0) := by
    simp
  have hm : (GLTwo.x 0 0 - 1 : GLTwo ℚ) ∈ GLTwo.scalarIdeal ℚ := by
    rw [← center_eq h (center_glTwo ℚ), RingHom.mem_ker, map_sub, map_one]
    change Coalgebra.counit (R := ℚ) (GLTwo.x 0 0 : GLTwo ℚ) - 1 = 0
    rw [GLTwo.counit_x]
    simp
  have h1 := (GLTwo.forall_mem_scalarIdeal_iff (GLTwo.lift (k := ℚ) ![![2, 0], ![0, 2]] hu)).2
    ⟨by rw [GLTwo.lift_x]; rfl, by rw [GLTwo.lift_x]; rfl,
      by rw [GLTwo.lift_x, GLTwo.lift_x]; rfl⟩ _ hm
  rw [map_sub, GLTwo.lift_x, map_one] at h1
  norm_num at h1

/-- The centre of the derived subgroup of the general linear group `GL₂` is the centre of the
special linear group `SL₂`: the subgroup `μ₂` of the scalar matrices of determinant one.  A
point of `SL₂` that commutes with `(1, 1; 0, 1)` and `(1, 0; 1, 1)` is a scalar matrix. -/
theorem derivedCenter_glTwo : IsCenterPair.derivedCenter k (GLTwo.muTwoIdeal k) := by
  refine ⟨GLTwo.isHopfIdeal_muTwoIdeal k, GLTwo.detIdeal k,
    DerivedSubgroupSanity.isDerivedSubgroup_glTwo k, fun R _ _ g => ?_⟩
  rw [GLTwo.forall_mem_muTwoIdeal_iff, and_comm, GLTwo.forall_mem_scalarIdeal_iff]
  refine and_congr_right fun _ => ⟨fun hg S _ _ φ h _ =>
    GLTwo.comp_mul_comm_of_scalar hg.1 hg.2.1 hg.2.2 φ h, fun H => ?_⟩
  exact GLTwo.scalar_of_mul_comm fun h hh =>
    H R (AlgHom.id k R) h ((GLTwo.forall_mem_detIdeal_iff h.ofConv).2 hh)

/-- For the general linear group `GL₂`, a connected reductive group that is not commutative,
the centre is the subgroup of the scalar matrices, a torus of rank one, and the centre of the
derived subgroup `SL₂` is the subgroup `μ₂` of the scalar matrices of determinant one. -/
theorem isCenterPair_glTwo [CharZero k] :
    IsCenterPair k (GLTwo.scalarIdeal k) (GLTwo.muTwoIdeal k) :=
  ⟨center_glTwo k, derivedCenter_glTwo k⟩

/-- The derived subgroup `SL₂` of the general linear group `GL₂` is not the centre of the
derived subgroup: `SL₂` is not commutative. -/
theorem not_derivedCenter_glTwo_detIdeal : ¬ IsCenterPair.derivedCenter k (GLTwo.detIdeal k) :=
  fun h => by
  have hu : IsUnit ((![![1, 1], ![0, 1]] : Fin 2 → Fin 2 → k) 0 0 *
      (![![1, 1], ![0, 1]] : Fin 2 → Fin 2 → k) 1 1 -
      (![![1, 1], ![0, 1]] : Fin 2 → Fin 2 → k) 0 1 *
        (![![1, 1], ![0, 1]] : Fin 2 → Fin 2 → k) 1 0) := by simp
  have hm : (GLTwo.x 0 1 : GLTwo k) ∈ GLTwo.detIdeal k :=
    derivedCenter_eq (derivedCenter_glTwo k) h ▸
      Ideal.mem_sup_left GLTwo.x_zero_one_mem_scalarIdeal
  have h1 := (GLTwo.forall_mem_detIdeal_iff (GLTwo.lift (k := k) ![![1, 1], ![0, 1]] hu)).2
    (by simp [GLTwo.lift_x]) _ hm
  rw [GLTwo.lift_x] at h1
  exact one_ne_zero h1

/-- The centre of the derived subgroup of the general linear group `GL₂` over the rational
numbers is not trivial: the matrix `(-1, 0; 0, -1)` is a point of it. -/
theorem not_derivedCenter_glTwo_ker_counit :
    ¬ IsCenterPair.derivedCenter ℚ (RingHom.ker (Bialgebra.counitAlgHom ℚ (GLTwo ℚ))) :=
  fun h => by
  have hu : IsUnit ((![![-1, 0], ![0, -1]] : Fin 2 → Fin 2 → ℚ) 0 0 *
      (![![-1, 0], ![0, -1]] : Fin 2 → Fin 2 → ℚ) 1 1 -
      (![![-1, 0], ![0, -1]] : Fin 2 → Fin 2 → ℚ) 0 1 *
        (![![-1, 0], ![0, -1]] : Fin 2 → Fin 2 → ℚ) 1 0) := by
    simp
  have hm : (GLTwo.x 0 0 - 1 : GLTwo ℚ) ∈ GLTwo.muTwoIdeal ℚ := by
    rw [← derivedCenter_eq h (derivedCenter_glTwo ℚ), RingHom.mem_ker, map_sub, map_one]
    change Coalgebra.counit (R := ℚ) (GLTwo.x 0 0 : GLTwo ℚ) - 1 = 0
    rw [GLTwo.counit_x]
    simp
  have h1 := (GLTwo.forall_mem_muTwoIdeal_iff
    (GLTwo.lift (k := ℚ) ![![-1, 0], ![0, -1]] hu)).2
    ⟨(GLTwo.forall_mem_scalarIdeal_iff _).2 (by simp [GLTwo.lift_x]),
      (GLTwo.forall_mem_detIdeal_iff _).2 (by simp [GLTwo.lift_x])⟩ _ hm
  rw [map_sub, GLTwo.lift_x, map_one] at h1
  norm_num at h1

/-- For the general linear group `GL₂` over the rational numbers the centre is not the centre
of the derived subgroup: the scalar matrix `(2, 0; 0, 2)` does not have determinant one. -/
theorem not_isCenterPair_glTwo_scalar_scalar :
    ¬ IsCenterPair ℚ (GLTwo.scalarIdeal ℚ) (GLTwo.scalarIdeal ℚ) := fun h => by
  have hu : IsUnit ((![![2, 0], ![0, 2]] : Fin 2 → Fin 2 → ℚ) 0 0 *
      (![![2, 0], ![0, 2]] : Fin 2 → Fin 2 → ℚ) 1 1 -
      (![![2, 0], ![0, 2]] : Fin 2 → Fin 2 → ℚ) 0 1 *
        (![![2, 0], ![0, 2]] : Fin 2 → Fin 2 → ℚ) 1 0) := by
    simp
  have hm : (GLTwo.x 0 0 * GLTwo.x 1 1 - GLTwo.x 0 1 * GLTwo.x 1 0 - 1 : GLTwo ℚ) ∈
      GLTwo.scalarIdeal ℚ :=
    (isCenterPair_eq (isCenterPair_glTwo ℚ) h).2 ▸
      Ideal.mem_sup_right (GLTwo.det_sub_one_mem_detIdeal ℚ)
  have h1 := (GLTwo.forall_mem_scalarIdeal_iff (GLTwo.lift (k := ℚ) ![![2, 0], ![0, 2]] hu)).2
    (by simp [GLTwo.lift_x]) _ hm
  simp only [map_sub, map_mul, map_one, GLTwo.lift_x, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1
  norm_num at h1

end GeneralLinear

end CenterSanity

end HopfAlgebra
