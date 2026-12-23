/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.BorelTwoBaseChange
import Canon.Lemmas.Hopf.BorelTwoUnipotent
import Canon.Lemmas.Hopf.GeneralLinearTwoBorel
import Canon.Lemmas.Hopf.GeneralLinearTwoTorus
import Canon.Lemmas.Hopf.GeneralLinearTwoUpper
import Canon.Lemmas.Hopf.QuadraticUnits
import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Sanity checks for the unipotent radical, the radical and reductive groups

The notions are tested on the additive group `𝔾ₐ = Spec k[X]`, the multiplicative group
`𝔾ₘ = Spec k[T, T⁻¹]`, the constant group scheme of a finite group `Γ`, whose Hopf algebra is
the algebra of functions `Γ → k`, and the general linear group `GL₂`.

* Every point of `𝔾ₐ` is unipotent, the only unipotent point of `𝔾ₘ` is the unit.
* The unipotent radical of `𝔾ₐ` is `𝔾ₐ` and that of `𝔾ₘ` is trivial, both over the base field
  and over its algebraic closure; `𝔾ₘ` is reductive and `𝔾ₐ` is not.
* The radical of `𝔾ₘ` is `𝔾ₘ`.
* A connected subgroup of a finite constant group is trivial, so a finite constant group is
  reductive, though not connected, and its radical is trivial, even if `Γ` is solvable.
* In characteristic `2` the subgroup `μ₂` of `𝔾ₘ` is not smooth, and the group scheme `μ₂` is
  not reductive.
* The group `GL₂` is reductive: the subgroup of upper unitriangular matrices is smooth,
  connected and unipotent, but it is not normal.  The radical of `GL₂` is not the whole group,
  which is not solvable.
* The group `B` of upper triangular matrices in `GL₂`, taken as a group of its own with the
  Hopf algebra `k[GL₂] ⧸ (x₁₀)`, is its own radical: it is smooth, connected and solvable. Its
  group of points over the algebraic closure is neither commutative nor nilpotent.
* The unipotent radical of the group of the invertible upper triangular matrices
  `(a, b; 0, d)`, with the Hopf algebra `k[a, b, d, (a d)⁻¹]`, is the subgroup of the matrices
  `(1, b; 0, 1)`: it is neither trivial nor the whole group.
* Over a field of characteristic `2` with an element `t` that is not a square, the group of the
  units `x + y √t` is not reductive, although it has no smooth connected normal unipotent subgroup
  over the base field except the trivial one.
* Each of the three radicals is unique.
-/

namespace HopfAlgebra

namespace RadicalSanity

open scoped TensorProduct LaurentPolynomial

open WithConv HopfPoint HopfPoint.AdditiveGroup Polynomial

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra
  HopfPoint.AdditiveGroup.isCocomm

section General

variable (K : Type*) [Field K] (B : Type*) [CommRing B] [HopfAlgebra K B]

/-- Right translation by the unit of the group, the counit, is the identity. -/
theorem rightTranslation_counit :
    rightTranslation K (Bialgebra.counitAlgHom K B) = AlgHom.id K B :=
  translate_counit

/-- The unit of the group is a unipotent point. -/
theorem isUnipotentPoint_counit : IsUnipotentPoint K (Bialgebra.counitAlgHom K B) := fun b =>
  ⟨1, by rw [pow_one, rightTranslation_counit]; exact sub_self b⟩

/-- The trivial subgroup, cut out by the augmentation ideal, is a smooth connected normal
subgroup. -/
theorem isSmoothConnectedNormal_ker_counit :
    IsSmoothConnectedNormal K (RingHom.ker (Bialgebra.counitAlgHom K B)) where
  isHopfIdeal := isHopfIdeal_ker_counit K B
  smooth := smooth_quotient_ker_counit K B
  connected := connectedSpace_quotient_ker_counit K B
  normal := fun R _ _ g h hh => by
    rw [(forall_mem_ker_counit_iff h).1 hh, mul_one, mul_inv_cancel]
    exact (forall_mem_ker_counit_iff 1).2 rfl

variable {K B} in
/-- Every smooth connected normal subgroup contains the trivial subgroup: its ideal lies in the
augmentation ideal. -/
theorem le_ker_counit_of_isSmoothConnectedNormal {J : Ideal B} (hJ : IsSmoothConnectedNormal K J) :
    J ≤ RingHom.ker (Bialgebra.counitAlgHom K B) :=
  fun _ hb => hJ.isHopfIdeal.counit_eq_zero hb

variable {K B} in
/-- The only point of the trivial subgroup with values in the base field is unipotent. -/
theorem isUnipotentPoint_of_forall_mem_ker_counit {h : B →ₐ[K] K}
    (hh : ∀ b ∈ RingHom.ker (Bialgebra.counitAlgHom K B), h b = 0) : IsUnipotentPoint K h := by
  rw [eq_counitAlgHom_of_forall_mem_ker hh]
  exact isUnipotentPoint_counit K B

end General

section Uniqueness

variable (k : Type*) [Field k] {A : Type*} [CommRing A] [HopfAlgebra k A]

/-- The unipotent radical of the base change to the algebraic closure is unique. -/
theorem isGeometricUnipotentRadical_unique {J J' : Ideal (AlgebraicClosure k ⊗[k] A)}
    (h : IsUnipotentRadicalOverClosure k J) (h' : IsUnipotentRadicalOverClosure k J') : J = J' :=
  IsLeast.unique h h'

/-- The unipotent radical of a smooth group over a perfect field is unique. -/
theorem isUnipotentRadical_unique [PerfectField k] [Algebra.Smooth k A] {I I' : Ideal A}
    (h : IsUnipotentRadical k I) (h' : IsUnipotentRadical k I') : I = I' :=
  IsLeast.unique h h'

/-- The radical of a smooth group over a perfect field is unique. -/
theorem isRadical_unique [PerfectField k] [Algebra.Smooth k A]
    {J J' : Ideal (AlgebraicClosure k ⊗[k] A)} (h : IsRadical k J) (h' : IsRadical k J') :
    J = J' :=
  IsLeast.unique h h'

/-- A reductive group is smooth, and every smooth connected normal subgroup of its base change
to the algebraic closure all of whose points are unipotent is trivial. -/
theorem eq_ker_counit_of_isReductive (h : IsReductive k A) {J : Ideal (AlgebraicClosure k ⊗[k] A)}
    (hJ : IsSmoothConnectedNormal (AlgebraicClosure k) J)
    (hu : ∀ x : AlgebraicClosure k ⊗[k] A →ₐ[AlgebraicClosure k] AlgebraicClosure k,
      (∀ b ∈ J, x b = 0) → IsUnipotentPoint (AlgebraicClosure k) x) :
    J = RingHom.ker (Bialgebra.counitAlgHom (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) :=
  le_antisymm (le_ker_counit_of_isSmoothConnectedNormal hJ) (h.2.2 ⟨hJ, hu⟩)

end Uniqueness

section Ga

variable (k : Type) [Field k] (K : Type*) [Field K] [Algebra k K]

/-- Every point of the additive group is unipotent. -/
theorem isUnipotentPoint_ga (h : K ⊗[k] k[X] →ₐ[K] K) : IsUnipotentPoint K h :=
  ga_exists_pow_sub_one_eq_zero h

/-- The additive group is a smooth connected normal subgroup of itself. -/
theorem isSmoothConnectedNormal_bot_ga :
    IsSmoothConnectedNormal K (⊥ : Ideal (K ⊗[k] k[X])) where
  isHopfIdeal := isHopfIdeal_bot K
  smooth := smooth_quotient_bot K _
  connected := connectedSpace_quotient_bot _
  normal := fun R _ _ g h hh b hb => by
    rw [conj_eq_of_isCocomm]
    exact hh b hb

/-- The unipotent radical of the additive group over the algebraic closure is the whole
group. -/
theorem isGeometricUnipotentRadical_ga :
    IsUnipotentRadicalOverClosure k (⊥ : Ideal (AlgebraicClosure k ⊗[k] k[X])) :=
  ⟨⟨isSmoothConnectedNormal_bot_ga k _, fun h _ => isUnipotentPoint_ga k _ h⟩, fun _ _ => bot_le⟩

/-- The additive group is not reductive. -/
theorem not_isReductive_ga : ¬ IsReductive k k[X] := fun h =>
  ga_one_tmul_X_ne_zero k (AlgebraicClosure k)
    ((Submodule.mem_bot _).1 (h.2.2 (isGeometricUnipotentRadical_ga k).1
      (ga_counit_one_tmul_X k (AlgebraicClosure k))))

/-- The unipotent radical of the additive group over the algebraic closure of the rational
numbers is the whole group. -/
theorem isGeometricUnipotentRadical_ga_rat :
    IsUnipotentRadicalOverClosure ℚ (⊥ : Ideal (AlgebraicClosure ℚ ⊗[ℚ] ℚ[X])) :=
  isGeometricUnipotentRadical_ga ℚ

/-- The additive group over the rational numbers is not reductive. -/
theorem not_isReductive_ga_rat : ¬ IsReductive ℚ ℚ[X] :=
  not_isReductive_ga ℚ

/-- The unipotent radical of the additive group over a perfect field is the whole group. -/
theorem isUnipotentRadical_ga [PerfectField k] : IsUnipotentRadical k (⊥ : Ideal k[X]) :=
  ⟨⟨{ isHopfIdeal := isHopfIdeal_bot k
      smooth := smooth_quotient_bot k _
      connected := connectedSpace_quotient_bot _
      normal := fun R _ _ g h hh b hb => by
        rw [conj_eq_of_isCocomm]
        exact hh b hb },
    fun h _ => isUnipotentPoint_ga k _ h⟩, fun _ _ => bot_le⟩

end Ga

section Gm

variable (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]

/-- The only unipotent point of the multiplicative group is the unit. -/
theorem isUnipotentPoint_gm_iff (h : K ⊗[k] k[T;T⁻¹] →ₐ[K] K) :
    IsUnipotentPoint K h ↔ h = Bialgebra.counitAlgHom K (K ⊗[k] k[T;T⁻¹]) :=
  ⟨gm_eq_counit_of_forall_exists_pow h, fun hh => hh ▸ isUnipotentPoint_counit K _⟩

/-- The multiplicative group is a smooth connected normal subgroup of itself. -/
theorem isSmoothConnectedNormal_bot_gm :
    IsSmoothConnectedNormal K (⊥ : Ideal (K ⊗[k] k[T;T⁻¹])) where
  isHopfIdeal := isHopfIdeal_bot K
  smooth := smooth_quotient_bot K _
  connected := connectedSpace_quotient_bot _
  normal := fun R _ _ g h hh b hb => by
    rw [conj_eq_of_isCocomm]
    exact hh b hb

/-- The unipotent radical of the multiplicative group over the algebraic closure is trivial. -/
theorem isGeometricUnipotentRadical_gm :
    IsUnipotentRadicalOverClosure k (RingHom.ker (Bialgebra.counitAlgHom (AlgebraicClosure k)
      (AlgebraicClosure k ⊗[k] k[T;T⁻¹]))) :=
  ⟨⟨isSmoothConnectedNormal_ker_counit _ _,
    fun _ hh => isUnipotentPoint_of_forall_mem_ker_counit hh⟩, fun J hJ => by
    have := hJ.1.smooth
    have : Algebra.FiniteType (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] k[T;T⁻¹]) :=
      Algebra.FiniteType.baseChange _
    exact ker_counit_le_of_forall_eq_counit hJ.1.isHopfIdeal fun h hh =>
      gm_eq_counit_of_forall_exists_pow h (hJ.2 h hh)⟩

/-- The unipotent radical of the multiplicative group over the algebraic closure of the
rational numbers is trivial. -/
theorem isGeometricUnipotentRadical_gm_rat :
    IsUnipotentRadicalOverClosure ℚ (RingHom.ker (Bialgebra.counitAlgHom (AlgebraicClosure ℚ)
      (AlgebraicClosure ℚ ⊗[ℚ] ℚ[T;T⁻¹]))) :=
  isGeometricUnipotentRadical_gm ℚ

/-- The multiplicative group is reductive. -/
theorem isReductive_gm : IsReductive k k[T;T⁻¹] :=
  ⟨gm_smooth k, isGeometricUnipotentRadical_gm k⟩

/-- The multiplicative group over the rational numbers is reductive. -/
theorem isReductive_gm_rat : IsReductive ℚ ℚ[T;T⁻¹] :=
  isReductive_gm ℚ

/-- The unipotent radical of the multiplicative group over a perfect field is trivial. -/
theorem isUnipotentRadical_gm [PerfectField k] :
    IsUnipotentRadical k (RingHom.ker (Bialgebra.counitAlgHom k k[T;T⁻¹])) :=
  ⟨⟨isSmoothConnectedNormal_ker_counit _ _, fun _ hh =>
    (eq_counitAlgHom_of_forall_one_tmul hh) ▸ isUnipotentPoint_counit _ _⟩, fun I hI => by
    have := hI.1.smooth
    refine ker_counit_le_of_forall_algHom_eq (AlgebraicClosure k) hI.1.isHopfIdeal
      fun φ hφ a => ?_
    have h1 := gm_eq_counit_of_forall_exists_pow _
      (hI.2 (baseChangePoint k (AlgebraicClosure k) φ) fun a ha => by
        rw [baseChangePoint_one_tmul]
        exact hφ a ha)
    rw [← baseChangePoint_one_tmul k (AlgebraicClosure k) φ a, h1, counit_one_tmul]
    rfl⟩

/-- The unipotent radical of the multiplicative group over the rational numbers is trivial. -/
theorem isUnipotentRadical_gm_rat :
    IsUnipotentRadical ℚ (RingHom.ker (Bialgebra.counitAlgHom ℚ ℚ[T;T⁻¹])) :=
  isUnipotentRadical_gm ℚ

/-- The radical of the multiplicative group is the whole group. -/
theorem isRadical_gm [PerfectField k] :
    IsRadical k (⊥ : Ideal (AlgebraicClosure k ⊗[k] k[T;T⁻¹])) :=
  ⟨⟨isSmoothConnectedNormal_bot_gm k _, isSolvable_closure_of_isCocomm _⟩, fun _ _ => bot_le⟩

/-- The radical of the multiplicative group over the rational numbers is the whole group. -/
theorem isRadical_gm_rat : IsRadical ℚ (⊥ : Ideal (AlgebraicClosure ℚ ⊗[ℚ] ℚ[T;T⁻¹])) :=
  isRadical_gm ℚ

end Gm

section MuTwo

/-- In characteristic `2` the subgroup `μ₂` of the multiplicative group is connected and normal
and its only point is the unit, but it is not smooth: it is not a smooth connected normal
subgroup.  Without smoothness the multiplicative group would have no unipotent radical. -/
theorem not_isSmoothConnectedNormal_muTwoIdeal :
    ¬ IsSmoothConnectedNormal (AlgebraicClosure (ZMod 2))
      (muTwoIdeal (AlgebraicClosure (ZMod 2))) := fun hJ => by
  have := hJ.smooth
  have : Algebra.FiniteType (AlgebraicClosure (ZMod 2))
      (AlgebraicClosure (ZMod 2) ⊗[ZMod 2] (ZMod 2)[T;T⁻¹]) := Algebra.FiniteType.baseChange _
  exact one_tmul_T_sub_one_notMem_muTwoIdeal _
    (ker_counit_le_of_forall_eq_counit hJ.isHopfIdeal
      (fun _ hh => eq_counit_of_forall_mem_muTwoIdeal hh)
      (gm_counit_one_tmul_T_sub_one (ZMod 2) _))

/-- The multiplicative group over the field with two elements is reductive. -/
theorem isReductive_gm_two : IsReductive (ZMod 2) (ZMod 2)[T;T⁻¹] :=
  isReductive_gm (ZMod 2)

/-- The group scheme `μ₂` over the field with two elements, whose Hopf algebra is the group
algebra of the group of order two, is not smooth, so it is not reductive. -/
theorem not_isReductive_muTwo :
    ¬ IsReductive (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) := fun h =>
  muTwo_not_formallySmooth h.1.formallySmooth

end MuTwo

section Constant

variable (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]
  {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

variable {k K} in
/-- A smooth connected normal subgroup of a finite constant group is trivial. -/
theorem eq_ker_counit_of_isSmoothConnectedNormal_constant {J : Ideal (K ⊗[k] (Γ → k))}
    (hJ : IsSmoothConnectedNormal K J) :
    J = RingHom.ker (Bialgebra.counitAlgHom K (K ⊗[k] (Γ → k))) :=
  have := hJ.connected
  le_antisymm (le_ker_counit_of_isSmoothConnectedNormal hJ)
    (Constant.ker_counit_le_of_connectedSpace k K fun _ hb => hJ.isHopfIdeal.counit_eq_zero hb)

/-- The unipotent radical of a finite constant group over the algebraic closure is trivial. -/
theorem isGeometricUnipotentRadical_constant :
    IsUnipotentRadicalOverClosure k (RingHom.ker (Bialgebra.counitAlgHom (AlgebraicClosure k)
      (AlgebraicClosure k ⊗[k] (Γ → k)))) :=
  ⟨⟨isSmoothConnectedNormal_ker_counit _ _,
    fun _ hh => isUnipotentPoint_of_forall_mem_ker_counit hh⟩,
    fun _ hJ => (eq_ker_counit_of_isSmoothConnectedNormal_constant hJ.1).ge⟩

/-- A finite constant group is reductive, although it is not connected unless it is trivial. -/
theorem isReductive_constant : IsReductive k (Γ → k) :=
  ⟨inferInstance, isGeometricUnipotentRadical_constant k⟩

/-- The radical of a finite constant group is trivial, whether or not the group is solvable. -/
theorem isRadical_constant [PerfectField k] :
    IsRadical k (RingHom.ker (Bialgebra.counitAlgHom (AlgebraicClosure k)
      (AlgebraicClosure k ⊗[k] (Γ → k)))) :=
  ⟨⟨isSmoothConnectedNormal_ker_counit _ _,
    isSolvable_closure_of_forall_eq_one fun x hx => (forall_mem_ker_counit_iff x).1 hx⟩,
    fun _ hJ => (eq_ker_counit_of_isSmoothConnectedNormal_constant hJ.1).ge⟩

/-- The radical of the constant group of order two over the rational numbers is trivial. -/
theorem isRadical_constant_two :
    IsRadical ℚ (RingHom.ker (Bialgebra.counitAlgHom (AlgebraicClosure ℚ)
      (AlgebraicClosure ℚ ⊗[ℚ] (Multiplicative (ZMod 2) → ℚ)))) :=
  isRadical_constant ℚ

end Constant

section GLTwo

variable (k : Type*) [Field k]

/-- The unipotent radical of the general linear group `GL₂` over the algebraic closure is
trivial: a smooth connected normal subgroup all of whose points are unipotent matrices is
trivial, while the subgroup of upper unitriangular matrices is not normal. -/
theorem isGeometricUnipotentRadical_glTwo :
    IsUnipotentRadicalOverClosure k (RingHom.ker (Bialgebra.counitAlgHom (AlgebraicClosure k)
      (AlgebraicClosure k ⊗[k] GLTwo k))) :=
  ⟨⟨isSmoothConnectedNormal_ker_counit _ _,
    fun _ hh => isUnipotentPoint_of_forall_mem_ker_counit hh⟩, fun J hJ => by
    have := hJ.1.smooth
    exact GLTwo.ker_counit_le_of_normal_of_unipotent hJ.1.isHopfIdeal
      (fun g h hh => hJ.1.normal _ g h hh) hJ.2⟩

/-- The general linear group `GL₂` is reductive. -/
theorem isReductive_glTwo : IsReductive k (GLTwo k) :=
  ⟨GLTwo.smooth k, isGeometricUnipotentRadical_glTwo k⟩

/-- The general linear group `GL₂` over the rational numbers is reductive. -/
theorem isReductive_glTwo_rat : IsReductive ℚ (GLTwo ℚ) :=
  isReductive_glTwo ℚ

/-- The general linear group `GL₂` is a smooth connected normal subgroup of itself. -/
theorem isSmoothConnectedNormal_bot_glTwo (K : Type*) [Field K] [Algebra k K] :
    IsSmoothConnectedNormal K (⊥ : Ideal (K ⊗[k] GLTwo k)) where
  isHopfIdeal := isHopfIdeal_bot K
  smooth := smooth_quotient_bot K _
  connected := connectedSpace_quotient_bot _
  normal := fun R _ _ g h _ b hb => by
    rw [(Submodule.mem_bot _).1 hb, map_zero]

/-- The upper unitriangular matrices form a smooth connected subgroup of `GL₂` that is not
normal: the antidiagonal matrix conjugates an upper unitriangular matrix to a lower
unitriangular one. -/
theorem not_isSmoothConnectedNormal_upperUnipotent_glTwo_rat :
    ¬ IsSmoothConnectedNormal (AlgebraicClosure ℚ)
      ((Ideal.span {(GLTwo.x 1 0 : GLTwo ℚ), GLTwo.x 0 0 - 1, GLTwo.x 1 1 - 1}).map
        (Algebra.TensorProduct.includeRight :
          GLTwo ℚ →ₐ[ℚ] AlgebraicClosure ℚ ⊗[ℚ] GLTwo ℚ)) := fun h => by
  obtain ⟨g, x, hx, hgx⟩ := GLTwo.exists_conj_notMem_upperUnipotent ℚ (AlgebraicClosure ℚ)
  exact hgx (h.normal _ g x hx)

/-- The radical of the general linear group `GL₂` is not the whole group: the group of
invertible matrices over the algebraic closure is not solvable. -/
theorem not_isRadical_bot_glTwo [PerfectField k] :
    ¬ IsRadical k (⊥ : Ideal (AlgebraicClosure k ⊗[k] GLTwo k)) := fun h =>
  GLTwo.not_isSolvable_closure_bot k (AlgebraicClosure k) h.1.2

/-- The radical of the general linear group `GL₂` over the rational numbers is not the whole
group. -/
theorem not_isRadical_bot_glTwo_rat :
    ¬ IsRadical ℚ (⊥ : Ideal (AlgebraicClosure ℚ ⊗[ℚ] GLTwo ℚ)) :=
  not_isRadical_bot_glTwo ℚ

end GLTwo

section Upper

variable (k : Type*) [Field k]

/-- The group `B` of upper triangular matrices, the closed subgroup of `GL₂` cut out by the
matrix entry `x₁₀`, taken as a group of its own, is a smooth connected normal subgroup of
itself. -/
theorem isSmoothConnectedNormal_bot_upper (K : Type*) [Field K] [Algebra k K] :
    IsSmoothConnectedNormal K
      (⊥ : Ideal (K ⊗[k] (GLTwo k ⧸ Ideal.span {(GLTwo.x 1 0 : GLTwo k)}))) where
  isHopfIdeal := isHopfIdeal_bot K
  smooth := smooth_quotient_bot K _
  connected := connectedSpace_quotient_bot _
  normal := fun R _ _ g h _ b hb => by
    rw [(Submodule.mem_bot _).1 hb, map_zero]

/-- The radical of the group `B` of upper triangular matrices is the whole group: `B` is
smooth, connected and solvable. It is not nilpotent, so this radical is not a nilpotent or a
commutative group. -/
theorem isRadical_bot_upper [PerfectField k] :
    IsRadical k
      (⊥ : Ideal (AlgebraicClosure k ⊗[k] (GLTwo k ⧸ Ideal.span {(GLTwo.x 1 0 : GLTwo k)}))) :=
  ⟨⟨isSmoothConnectedNormal_bot_upper k _, GLTwo.isSolvable_closure_upperQuotient k _ _⟩,
    fun _ _ => bot_le⟩

/-- The radical of the group of upper triangular matrices over the rational numbers is the
whole group. -/
theorem isRadical_bot_upper_rat :
    IsRadical ℚ
      (⊥ : Ideal (AlgebraicClosure ℚ ⊗[ℚ] (GLTwo ℚ ⧸ Ideal.span {(GLTwo.x 1 0 : GLTwo ℚ)}))) :=
  isRadical_bot_upper ℚ

/-- The group of points of `B` over the algebraic closure, which the radical of `B` cuts out,
is not nilpotent: the radical is the largest solvable subgroup, not the largest nilpotent
one. -/
theorem not_isNilpotent_points_upper :
    ¬ Group.IsNilpotent (Subgroup.closure
      {h : (WithConv (AlgebraicClosure k ⊗[k] (GLTwo k ⧸ Ideal.span {(GLTwo.x 1 0 : GLTwo k)})
          →ₐ[AlgebraicClosure k] AlgebraicClosure k))ˣ |
        ∀ b ∈ (⊥ : Ideal (AlgebraicClosure k ⊗[k]
          (GLTwo k ⧸ Ideal.span {(GLTwo.x 1 0 : GLTwo k)}))), h.val.ofConv b = 0}) :=
  GLTwo.not_isNilpotent_closure_upperQuotient k (AlgebraicClosure k) fun u b hb => by
    rw [(Submodule.mem_bot _).1 hb, map_zero]

/-- Two points of `B` over the algebraic closure need not commute. -/
theorem exists_points_upper_not_commute :
    ∃ u v : (WithConv (AlgebraicClosure k ⊗[k] (GLTwo k ⧸ Ideal.span {(GLTwo.x 1 0 : GLTwo k)})
        →ₐ[AlgebraicClosure k] AlgebraicClosure k))ˣ, u * v ≠ v * u :=
  GLTwo.exists_upperQuotient_not_commute k (AlgebraicClosure k)

end Upper

section Borel

variable (k : Type*) [Field k]

/-- A point `(a, b; 0, d)` of the group `B` of the invertible upper triangular matrices with
values in an extension `K` of the base field is unipotent exactly if `a = d = 1`.  The ring of
functions of `B` is `BorelTwo.CoordRing k = k[a, b, d, (a d)⁻¹]` with `Δ a = a ⊗ a`,
`Δ b = a ⊗ b + b ⊗ d` and `Δ d = d ⊗ d`; the functions `a`, `b`, `d` are `BorelTwo.y 0`,
`BorelTwo.y 1`, `BorelTwo.y 2`. -/
theorem isUnipotentPoint_borel_iff (K : Type*) [Field K] [Algebra k K]
    (h : K ⊗[k] BorelTwo.CoordRing k →ₐ[K] K) :
    IsUnipotentPoint K h ↔ h (1 ⊗ₜ BorelTwo.y 0) = 1 ∧ h (1 ⊗ₜ BorelTwo.y 2) = 1 :=
  ⟨BorelTwo.apply_y_eq_one_of_unipotent h,
    fun hh => BorelTwo.exists_pow_sub_one_eq_zero_of_apply_y h hh.1 hh.2⟩

/-- In the group `B` of the invertible upper triangular matrices `(a, b; 0, d)`, the subgroup
`U` of the matrices `(1, b; 0, 1)`, cut out by the functions `a - 1` and `d - 1`, is smooth,
connected and normal. -/
theorem isSmoothConnectedNormal_span_borel :
    IsSmoothConnectedNormal k
      (Ideal.span {(BorelTwo.y 0 : BorelTwo.CoordRing k) - 1, BorelTwo.y 2 - 1}) := by
  rw [← BorelTwo.ker_unipotentRes_eq_span]
  exact
    { isHopfIdeal := BorelTwo.isHopfIdeal_ker_unipotentRes k
      smooth := BorelTwo.smooth_quotient_ker_unipotentRes k
      connected := BorelTwo.connectedSpace_quotient_ker_unipotentRes k
      normal := fun R _ _ g h hh =>
        BorelTwo.conj_apply_eq_zero_of_mem_ker_unipotentRes g h hh }

/-- The unipotent radical of the group `B` of the invertible upper triangular matrices
`(a, b; 0, d)` over a perfect field is the subgroup `U` of the matrices `(1, b; 0, 1)`, cut out
by the functions `a - 1` and `d - 1`: a subgroup that is neither trivial nor the whole group.
Every smooth connected normal subgroup of `B` all of whose points over the algebraic closure
are unipotent lies in `U`. -/
theorem isUnipotentRadical_borel [PerfectField k] :
    IsUnipotentRadical k
      (Ideal.span {(BorelTwo.y 0 : BorelTwo.CoordRing k) - 1, BorelTwo.y 2 - 1}) := by
  rw [← BorelTwo.ker_unipotentRes_eq_span]
  refine ⟨⟨?_, fun h hh => ?_⟩, fun I hI => ?_⟩
  · rw [BorelTwo.ker_unipotentRes_eq_span]
    exact isSmoothConnectedNormal_span_borel k
  · obtain ⟨h0, h2⟩ := BorelTwo.apply_y_eq_one_of_forall_mem_ker_unipotentRes h hh
    exact BorelTwo.exists_pow_sub_one_eq_zero_of_apply_y h h0 h2
  · have := hI.1.smooth
    exact BorelTwo.ker_unipotentRes_le_of_unipotent k (AlgebraicClosure k) hI.2

/-- The unipotent radical of the group of the invertible upper triangular matrices over the
rational numbers is the subgroup of the matrices `(1, b; 0, 1)`. -/
theorem isUnipotentRadical_borel_rat :
    IsUnipotentRadical ℚ
      (Ideal.span {(BorelTwo.y 0 : BorelTwo.CoordRing ℚ) - 1, BorelTwo.y 2 - 1}) :=
  isUnipotentRadical_borel ℚ

/-- The group `B` of the invertible upper triangular matrices is a smooth connected normal
subgroup of itself. -/
theorem isSmoothConnectedNormal_bot_borel :
    IsSmoothConnectedNormal k (⊥ : Ideal (BorelTwo.CoordRing k)) where
  isHopfIdeal := isHopfIdeal_bot k
  smooth := smooth_quotient_bot k _
  connected := connectedSpace_quotient_bot _
  normal := fun R _ _ g h _ b hb => by
    rw [(Submodule.mem_bot _).1 hb, map_zero]

/-- The unipotent radical of the group `B` of the invertible upper triangular matrices is not
the whole group, although `B` is smooth, connected and normal in itself: the diagonal matrices
of `B` are not unipotent, and the function `a - 1`, which vanishes on the unipotent radical,
is not zero. -/
theorem not_isUnipotentRadical_bot_borel [PerfectField k] :
    ¬ IsUnipotentRadical k (⊥ : Ideal (BorelTwo.CoordRing k)) := fun h =>
  BorelTwo.y_zero_sub_one_ne_zero k ((Submodule.mem_bot _).1
    (isUnipotentRadical_unique k (isUnipotentRadical_borel k) h ▸
      Ideal.subset_span (Set.mem_insert _ _)))

/-- The unipotent radical of the group `B` of the invertible upper triangular matrices is not
trivial: the function `b` vanishes at the unit matrix, but not on the unipotent radical. -/
theorem not_isUnipotentRadical_ker_counit_borel [PerfectField k] :
    ¬ IsUnipotentRadical k
      (RingHom.ker (Bialgebra.counitAlgHom k (BorelTwo.CoordRing k))) := fun h =>
  BorelTwo.y_one_notMem_ker_unipotentRes k (by
    rw [BorelTwo.ker_unipotentRes_eq_span,
      isUnipotentRadical_unique k (isUnipotentRadical_borel k) h]
    exact BorelTwo.y_one_mem_ker_counit k)

end Borel

section Closure

variable (k : Type*) [Field k]

/-- After base change to an extension `K` of the base field, the subgroup `U` of the matrices
`(1, b; 0, 1)` of the group `B` of the invertible upper triangular matrices `(a, b; 0, d)` is
again smooth, connected and normal. -/
theorem isSmoothConnectedNormal_map_span_borel (K : Type*) [Field K] [Algebra k K] :
    IsSmoothConnectedNormal K
      ((Ideal.span {(BorelTwo.y 0 : BorelTwo.CoordRing k) - 1, BorelTwo.y 2 - 1}).map
        (Algebra.TensorProduct.includeRight :
          BorelTwo.CoordRing k →ₐ[k] K ⊗[k] BorelTwo.CoordRing k)) := by
  have hI := BorelTwo.isHopfIdeal_ker_unipotentRes k
  have hs := BorelTwo.smooth_quotient_ker_unipotentRes k
  rw [BorelTwo.ker_unipotentRes_eq_span] at hI hs
  have := BorelTwo.isPrime_map_span k K
  exact
    { isHopfIdeal := isHopfIdeal_map_includeRight k _ K
      smooth := smooth_quotient_map_includeRight k _ K
      connected := inferInstance
      normal := fun R _ _ g h hh => BorelTwo.conj_apply_eq_zero_of_mem_map_span g h hh }

/-- The unipotent radical of the base change to the algebraic closure of the group `B` of the
invertible upper triangular matrices `(a, b; 0, d)` is the base change of the subgroup `U` of
the matrices `(1, b; 0, 1)`, cut out by the functions `a - 1` and `d - 1`. -/
theorem isGeometricUnipotentRadical_borel :
    IsUnipotentRadicalOverClosure k
      ((Ideal.span {(BorelTwo.y 0 : BorelTwo.CoordRing k) - 1, BorelTwo.y 2 - 1}).map
        (Algebra.TensorProduct.includeRight :
          BorelTwo.CoordRing k →ₐ[k] AlgebraicClosure k ⊗[k] BorelTwo.CoordRing k)) :=
  ⟨⟨isSmoothConnectedNormal_map_span_borel k _, fun h hh =>
      (isUnipotentPoint_borel_iff k _ h).2 ((BorelTwo.forall_mem_map_span_iff_apply_y h).1 hh)⟩,
    fun J hJ => by
      have := hJ.1.smooth
      exact BorelTwo.map_span_le_of_unipotent hJ.2⟩

/-- The group `B` of the invertible upper triangular matrices is not reductive, although it is
smooth and connected and its diagonal matrices are not unipotent: the unipotent radical of its
base change to the algebraic closure is not trivial, since the function `b` vanishes at the
unit matrix but not on the matrices `(1, b; 0, 1)`. -/
theorem not_isReductive_borel : ¬ IsReductive k (BorelTwo.CoordRing k) := fun h =>
  BorelTwo.one_tmul_y_one_notMem_map_span k (AlgebraicClosure k)
    (isGeometricUnipotentRadical_unique k (isGeometricUnipotentRadical_borel k) h.2 ▸
      BorelTwo.one_tmul_y_one_mem_ker_counit k (AlgebraicClosure k))

/-- The group of the invertible upper triangular matrices over the rational numbers is not
reductive. -/
theorem not_isReductive_borel_rat : ¬ IsReductive ℚ (BorelTwo.CoordRing ℚ) :=
  not_isReductive_borel ℚ

/-- For the group `B` of the invertible upper triangular matrices over a perfect field, the
unipotent radical over the base field and the unipotent radical of the base change to the
algebraic closure agree: the base change of the first is the second. -/
theorem isGeometricUnipotentRadical_map_of_isUnipotentRadical_borel [PerfectField k]
    {I : Ideal (BorelTwo.CoordRing k)} (hI : IsUnipotentRadical k I) :
    IsUnipotentRadicalOverClosure k (I.map (Algebra.TensorProduct.includeRight :
      BorelTwo.CoordRing k →ₐ[k] AlgebraicClosure k ⊗[k] BorelTwo.CoordRing k)) := by
  rw [isUnipotentRadical_unique k hI (isUnipotentRadical_borel k)]
  exact isGeometricUnipotentRadical_borel k

/-- For the multiplicative group over a perfect field, the base change of the unipotent radical
over the base field is the unipotent radical of the base change to the algebraic closure: both
are trivial. -/
theorem isGeometricUnipotentRadical_map_of_isUnipotentRadical_gm [PerfectField k]
    {I : Ideal k[T;T⁻¹]} (hI : IsUnipotentRadical k I) :
    IsUnipotentRadicalOverClosure k (I.map (Algebra.TensorProduct.includeRight :
      k[T;T⁻¹] →ₐ[k] AlgebraicClosure k ⊗[k] k[T;T⁻¹])) := by
  rw [isUnipotentRadical_unique k hI (isUnipotentRadical_gm k), map_ker_counit]
  exact isGeometricUnipotentRadical_gm k

/-- For the additive group over a perfect field, the base change of the unipotent radical over
the base field is the unipotent radical of the base change to the algebraic closure: both are
the whole group. -/
theorem isGeometricUnipotentRadical_map_of_isUnipotentRadical_ga (k : Type) [Field k]
    [PerfectField k] {I : Ideal k[X]} (hI : IsUnipotentRadical k I) :
    IsUnipotentRadicalOverClosure k (I.map (Algebra.TensorProduct.includeRight :
      k[X] →ₐ[k] AlgebraicClosure k ⊗[k] k[X])) := by
  rw [isUnipotentRadical_unique k hI (isUnipotentRadical_ga k), Ideal.map_bot]
  exact isGeometricUnipotentRadical_ga k

end Closure

section RationalPoints

/-- For the diagonal torus of `GL₂` over the field with two elements, cut out by the matrix
entries `x₁₀` and `x₀₁`, being a smooth connected normal subgroup comes down to normality: the
torus is a smooth connected subgroup, so the remaining condition is that in every algebra `R`
the conjugates of its points by points of `GL₂` are points of the torus. -/
theorem isSmoothConnectedNormal_diag_glTwo_two_iff :
    IsSmoothConnectedNormal (ZMod 2)
      ((Ideal.span {(GLTwo.x 1 0 : GLTwo (ZMod 2))} ⊔
          Ideal.span {(GLTwo.x 0 1 : GLTwo (ZMod 2))}).map
        (Algebra.TensorProduct.includeRight :
          GLTwo (ZMod 2) →ₐ[ZMod 2] ZMod 2 ⊗[ZMod 2] GLTwo (ZMod 2))) ↔
      ∀ (R : Type) [CommRing R] [Algebra (ZMod 2) R]
        (g h : (WithConv (ZMod 2 ⊗[ZMod 2] GLTwo (ZMod 2) →ₐ[ZMod 2] R))ˣ),
        (∀ b ∈ (Ideal.span {(GLTwo.x 1 0 : GLTwo (ZMod 2))} ⊔
            Ideal.span {(GLTwo.x 0 1 : GLTwo (ZMod 2))}).map
          (Algebra.TensorProduct.includeRight :
            GLTwo (ZMod 2) →ₐ[ZMod 2] ZMod 2 ⊗[ZMod 2] GLTwo (ZMod 2)), h.val.ofConv b = 0) →
        ∀ b ∈ (Ideal.span {(GLTwo.x 1 0 : GLTwo (ZMod 2))} ⊔
            Ideal.span {(GLTwo.x 0 1 : GLTwo (ZMod 2))}).map
          (Algebra.TensorProduct.includeRight :
            GLTwo (ZMod 2) →ₐ[ZMod 2] ZMod 2 ⊗[ZMod 2] GLTwo (ZMod 2)),
          (g * h * g⁻¹).val.ofConv b = 0 := by
  rw [GLTwo.span_diag]
  exact ⟨fun h R _ _ g x hx => h.normal R g x hx, fun hn =>
    { isHopfIdeal := GLTwo.isHopfIdeal_map_entryIdeal fun i j l h1 h2 => h1.trans h2
      smooth := GLTwo.smooth_quotient_map_entryIdeal (k := ZMod 2) (ZMod 2) _
      connected := GLTwo.connectedSpace_quotient_map_entryIdeal (k := ZMod 2) (ZMod 2) _
      normal := hn }⟩

/-- Normality is asked of the points with values in every algebra, not only of the points with
values in the base field.  Over the field with two elements the only rational point of the
diagonal torus of `GL₂` is the unit, so every conjugate of a rational point of the torus by a
rational point of `GL₂` lies in the torus; yet the torus is not a smooth connected normal
subgroup, since over the algebraic closure a diagonal matrix with two different diagonal
entries has a conjugate that is not diagonal. -/
theorem forall_conj_apply_eq_zero_and_not_isSmoothConnectedNormal_diag_glTwo_two :
    (∀ g h : (WithConv (ZMod 2 ⊗[ZMod 2] GLTwo (ZMod 2) →ₐ[ZMod 2] ZMod 2))ˣ,
      (∀ b ∈ (Ideal.span {(GLTwo.x 1 0 : GLTwo (ZMod 2))} ⊔
          Ideal.span {(GLTwo.x 0 1 : GLTwo (ZMod 2))}).map
        (Algebra.TensorProduct.includeRight :
          GLTwo (ZMod 2) →ₐ[ZMod 2] ZMod 2 ⊗[ZMod 2] GLTwo (ZMod 2)), h.val.ofConv b = 0) →
      ∀ b ∈ (Ideal.span {(GLTwo.x 1 0 : GLTwo (ZMod 2))} ⊔
          Ideal.span {(GLTwo.x 0 1 : GLTwo (ZMod 2))}).map
        (Algebra.TensorProduct.includeRight :
          GLTwo (ZMod 2) →ₐ[ZMod 2] ZMod 2 ⊗[ZMod 2] GLTwo (ZMod 2)),
        (g * h * g⁻¹).val.ofConv b = 0) ∧
    ¬ IsSmoothConnectedNormal (ZMod 2)
      ((Ideal.span {(GLTwo.x 1 0 : GLTwo (ZMod 2))} ⊔
          Ideal.span {(GLTwo.x 0 1 : GLTwo (ZMod 2))}).map
        (Algebra.TensorProduct.includeRight :
          GLTwo (ZMod 2) →ₐ[ZMod 2] ZMod 2 ⊗[ZMod 2] GLTwo (ZMod 2))) := by
  rw [GLTwo.span_diag]
  refine ⟨fun g h hh => GLTwo.conj_apply_eq_zero_of_mem_map_diag_two g h hh, fun h => ?_⟩
  obtain ⟨g, x, hx, hgx⟩ :=
    GLTwo.exists_conj_notMem_diag (ZMod 2) (ZMod 2) (AlgebraicClosure (ZMod 2))
  exact hgx (h.normal _ g x hx)

end RationalPoints

section Inseparable

/-- After base change to a field `K` that contains a square root `s` of `t`, the group of the
units `x + y √t` over a field of characteristic `2` has the smooth connected normal subgroup of
the units with `x + s y = 1`, an additive group. -/
theorem isSmoothConnectedNormal_quadraticUnits {k : Type*} [Field k] [CharP k 2] (t : k)
    {K : Type*} [Field K] [Algebra k K] {s : K} (hs : s ^ 2 = algebraMap k K t) :
    IsSmoothConnectedNormal K
      (RingHom.ker (Supplements.QuadraticUnits.unipotentRes t hs)) where
  isHopfIdeal := Supplements.QuadraticUnits.isHopfIdeal_ker_unipotentRes t hs
  smooth := Supplements.QuadraticUnits.smooth_quotient_ker_unipotentRes t hs
  connected := Supplements.QuadraticUnits.connectedSpace_quotient_ker_unipotentRes t hs
  normal := fun R _ _ g h hh b hb => by
    rw [conj_eq_of_isCocomm]
    exact hh b hb

/-- The group of the units `x + y √t` over a field `k` of characteristic `2` is not reductive:
over the algebraic closure, which contains a square root `s` of `t`, the units with
`x + s y = 1` form a smooth connected normal subgroup with unipotent points.  The ring of
functions is `k[x, y, (x² - t y²)⁻¹]` with `Δ x = x ⊗ x + t y ⊗ y` and `Δ y = x ⊗ y + y ⊗ x`. -/
theorem not_isReductive_quadraticUnits (k : Type*) [Field k] [CharP k 2] (t : k) :
    ¬ IsReductive k (Supplements.QuadraticUnits.CoordRing t) := fun h => by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k (AlgebraicClosure k) t) two_pos
  have h1 := eq_ker_counit_of_isReductive k h (isSmoothConnectedNormal_quadraticUnits t hs)
    fun x hx b => ⟨2, congrArg (fun f : Module.End _ _ => f b)
      (Supplements.QuadraticUnits.pow_two_eq_zero_of_forall_mem_ker_unipotentRes t hs x hx)⟩
  refine Supplements.QuadraticUnits.one_tmul_y_notMem_ker_unipotentRes t hs ?_
  rw [h1, RingHom.mem_ker, counit_one_tmul, Supplements.QuadraticUnits.counit_y, map_zero]

/-- The unipotent radical that decides whether a group is reductive is that of the base change to
the algebraic closure, not the largest unipotent subgroup over the base field: if `t` is not a
square in `k`, the group of the units `x + y √t` has no smooth connected normal subgroup over `k`
with unipotent points except the trivial one, in characteristic `2` as well, where the group is
not reductive. -/
theorem eq_ker_counit_quadraticUnits {k : Type*} [Field k] {t : k} (ht : ¬ IsSquare t)
    {I : Ideal (Supplements.QuadraticUnits.CoordRing t)} (hI : IsSmoothConnectedNormal k I)
    (hu : ∀ h : AlgebraicClosure k ⊗[k] Supplements.QuadraticUnits.CoordRing t
        →ₐ[AlgebraicClosure k] AlgebraicClosure k,
      (∀ a ∈ I, h (1 ⊗ₜ[k] a) = 0) → IsUnipotentPoint (AlgebraicClosure k) h) :
    I = RingHom.ker
      (Bialgebra.counitAlgHom k (Supplements.QuadraticUnits.CoordRing t)) := by
  have := hI.smooth
  exact le_antisymm (le_ker_counit_of_isSmoothConnectedNormal hI)
    (Supplements.QuadraticUnits.ker_counit_le_of_unipotent ht (AlgebraicClosure k) hu)

end Inseparable

end RadicalSanity

end HopfAlgebra
