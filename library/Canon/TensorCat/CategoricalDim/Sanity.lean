import Canon.TensorCat.CategoricalDim
import Canon.TensorCat.Component
import Canon.TensorCat.GlobalDim
import Canon.TensorCat.GlobalDim.Sanity
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.TensorCat.ComponentZero
import Canon.Lemmas.TensorCat.SimpleClassSum
import Canon.Lemmas.TensorCat.UnitEndTrace.Idempotents
import Canon.Lemmas.TensorCat.UnitEndTrace.Multifusion
import Canon.Lemmas.TensorCat.UnitEndTrace.Pair
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.Witnesses.PairCategory

/-!
# Tests for the squared norm and the categorical dimension of a multifusion category

* The definitions unfolded: the squared norm of an object is the product of scalars common to
  all its isomorphisms with the double dual, and `0` when there is none, when two of them
  give different products, or when the endomorphisms of the unit object have no finite basis;
  the categorical dimension is the sum over all classes of simple objects when no
  endomorphisms of the unit object are given; a class lies in a component whatever simple
  object is chosen in it; the zero endomorphism, on either side, cuts out no simple object
  and gives the dimension `0`.
* Multifusion categories over an algebraically closed field, the setting of the source: a
  simple object is isomorphic to its double dual; the product of scalars does not depend on
  the isomorphism, on the object in its isomorphism class, or on the right duals chosen for
  the category, so that the default `0` is not used and the categorical dimension is the sum
  of the products `Tr(ψ) · Tr((ψ⁻¹)*)` over any system of simple objects, one in each class.
* The components: for an object of the component subcategory `𝟙ᵢ ⊗ C ⊗ 𝟙ⱼ`, the first trace
  is a multiple of the identity of `𝟙ᵢ`, the second a multiple of the identity of `𝟙ⱼ`, and
  the product of scalars is the product of the two coefficients.  For the idempotents of a
  decomposition of the unit object, every simple object lies in exactly one component
  subcategory and the categorical dimension is the sum of the dimensions of the components.
* Fusion categories, over any field: the squared norm is Müger's squared norm and the
  categorical dimension is the global dimension; over an algebraically closed field the
  squared norm of a simple object is not zero and is that of its dual.
* The direct sum of a multifusion category with itself, whose unit object is not simple: the
  squared norm of a simple pair is that of its non-zero component, the dimension is twice
  that of the category, each diagonal component has the dimension of the category and the two
  other components have dimension `0`.
* Values: lines have squared norm `1` and vector spaces have dimension `1`; on the line `ℚ`
  twice the canonical isomorphism gives `2 · (1 / 2) = 1`; the plane, not simple, has squared
  norm `0` by the convention; the pair `(ℂ, 0)` has squared norm `1`, and pairs of complex
  vector spaces have dimension `2 = 1 + 0 + 0 + 1`; the plane representation of the dihedral
  group of order six has squared norm `4`, and its representations have dimension
  `6 = 1 + 1 + 4`.
-/

namespace TensorCat

namespace CategoricalDimSanity

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-! ### The definitions unfolded -/

section Unfold

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- If every isomorphism of `X` with its double dual gives the same product of scalars as `ψ`,
the squared norm of `X` is that product. -/
theorem multifusionSquaredNorm_eq_of_forall {X : C} (ψ : X ≅ ((Xᘁ : C)ᘁ : C))
    (h : ∀ φ : X ≅ ((Xᘁ : C)ᘁ : C),
      multifusionSquaredNormOf k φ = multifusionSquaredNormOf k ψ) :
    multifusionSquaredNorm k X = multifusionSquaredNormOf k ψ := by
  unfold multifusionSquaredNorm
  exact dite_range_eq_singleton_of_forall _ ψ h

/-- An object with two isomorphisms to its double dual that give different products of
scalars has squared norm `0`. -/
theorem multifusionSquaredNorm_of_ne {X : C} (ψ φ : X ≅ ((Xᘁ : C)ᘁ : C))
    (h : multifusionSquaredNormOf k ψ ≠ multifusionSquaredNormOf k φ) :
    multifusionSquaredNorm k X = 0 := by
  unfold multifusionSquaredNorm
  exact dite_range_eq_singleton_of_ne _ h

/-- An object that is not isomorphic to its double dual has squared norm `0`. -/
theorem multifusionSquaredNorm_of_isEmpty (X : C) [IsEmpty (X ≅ ((Xᘁ : C)ᘁ : C))] :
    multifusionSquaredNorm k X = 0 := by
  unfold multifusionSquaredNorm
  exact dite_range_eq_singleton_of_isEmpty _

/-- When the space of endomorphisms of the unit object has no finite basis over `k`, the trace
of every linear map of this space is `0` by Mathlib's convention, so that every product of
scalars is `0`, and the squared norm of every object is `0`. -/
theorem multifusionSquaredNorm_of_not_finite (h : ¬ Module.Finite k (𝟙_ C ⟶ 𝟙_ C)) (X : C) :
    multifusionSquaredNorm k X = 0 := by
  classical
  have hb : ¬ ∃ s : Finset (𝟙_ C ⟶ 𝟙_ C), Nonempty (Module.Basis s k (𝟙_ C ⟶ 𝟙_ C)) := by
    rintro ⟨s, ⟨b⟩⟩
    exact h (Module.Finite.of_basis b)
  have h0 : ∀ f : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C),
      LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) f = 0 := fun f => by
    unfold LinearMap.trace
    rw [dif_neg hb]
    rfl
  have key : ∀ ψ : X ≅ ((Xᘁ : C)ᘁ : C), multifusionSquaredNormOf k ψ = 0 := fun ψ => by
    unfold multifusionSquaredNormOf
    rw [h0, zero_mul]
  unfold multifusionSquaredNorm
  split_ifs with hc
  · have hmem := Set.mem_singleton hc.choose
    rw [← hc.choose_spec] at hmem
    obtain ⟨ψ, hψ⟩ := hmem
    exact hψ.symm.trans (key ψ)
  · rfl

variable (C) in
/-- With the endomorphisms of the unit object left out, the categorical dimension is the sum
of the squared norms over all the classes of simple objects. -/
theorem categoricalDim_eq_finsum :
    categoricalDim k C = ∑ᶠ a : SimpleClass C, multifusionSquaredNorm k a.out := by
  unfold categoricalDim
  have h : {a : SimpleClass C | componentSubcategory (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) a.out} = Set.univ :=
    Set.eq_univ_of_forall fun a => ⟨by simp, by simp⟩
  rw [h]
  exact finsum_mem_univ _

omit [Preadditive C] [Linear k C] [RightRigidCategory C] in
/-- A class of simple objects lies in a component whatever simple object is chosen in it: the
chosen object of the class of a simple object `X` lies in a component subcategory exactly when
`X` does. -/
theorem componentSubcategory_out_mk_iff [Limits.HasZeroMorphisms C] (p q : 𝟙_ C ⟶ 𝟙_ C)
    (X : C) [Simple X] :
    componentSubcategory p q (SimpleClass.mk X).out ↔ componentSubcategory p q X := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  exact ⟨fun h => (componentSubcategory p q).prop_of_iso e h,
    fun h => (componentSubcategory p q).prop_of_iso e.symm h⟩

variable (C) in
/-- The zero endomorphism of the unit object, the idempotent of the zero summand, cuts out on
the left a component without simple objects: the dimension is `0`. -/
theorem categoricalDim_zero_left [MonoidalPreadditive C] (q : 𝟙_ C ⟶ 𝟙_ C) :
    categoricalDim k C 0 q = 0 := by
  unfold categoricalDim
  have h : {a : SimpleClass C | componentSubcategory 0 q a.out} = ∅ :=
    Set.eq_empty_of_forall_notMem fun a ha =>
      Simple.not_isZero a.out (isZero_of_componentSubcategory_zero_left ha)
  rw [h]
  exact finsum_mem_empty

variable (C) in
/-- The zero endomorphism of the unit object cuts out on the right a component without simple
objects: the dimension is `0`. -/
theorem categoricalDim_zero_right [MonoidalPreadditive C] (p : 𝟙_ C ⟶ 𝟙_ C) :
    categoricalDim k C p 0 = 0 := by
  unfold categoricalDim
  have h : {a : SimpleClass C | componentSubcategory p 0 a.out} = ∅ :=
    Set.eq_empty_of_forall_notMem fun a ha =>
      Simple.not_isZero a.out (isZero_of_componentSubcategory_zero_right ha)
  rw [h]
  exact finsum_mem_empty

end Unfold

/-! ### Multifusion categories over an algebraically closed field -/

section General

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

omit [IsAlgClosed k] in
/-- In a multifusion category over any field, whose unit object need not be simple, every
simple object is isomorphic to its double dual. -/
theorem nonempty_iso_doubleDual [RightRigidCategory C] [IsMultifusion k C] (X : C) [Simple X] :
    Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) :=
  nonempty_iso_rightDual_rightDual_of_isMultifusion k X

/-- For isomorphic simple objects of a multifusion category over an algebraically closed
field, the products of scalars computed with any two isomorphisms to the double duals agree:
the product does not depend on the isomorphism, nor on the object in its class. -/
theorem multifusionSquaredNormOf_eq_of_iso [RightRigidCategory C] [IsMultifusion k C] {X Y : C}
    [Simple X] (e : X ≅ Y) (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (φ : Y ≅ ((Yᘁ : C)ᘁ : C)) :
    multifusionSquaredNormOf k φ = multifusionSquaredNormOf k ψ :=
  trace_quantumTraceB_mul_eq_of_simple k e ψ φ

/-- The squared norm of a simple object of a multifusion category over an algebraically
closed field is the product of scalars computed with any isomorphism to the double dual: the
default `0` is not used. -/
theorem multifusionSquaredNorm_eq_multifusionSquaredNormOf [RightRigidCategory C]
    [IsMultifusion k C] (X : C) [Simple X] (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    multifusionSquaredNorm k X = multifusionSquaredNormOf k ψ :=
  multifusionSquaredNorm_eq_of_forall k ψ fun φ =>
    multifusionSquaredNormOf_eq_of_iso k (Iso.refl X) ψ φ

/-- The squared norm depends only on the isomorphism class: isomorphic simple objects of a
multifusion category over an algebraically closed field have the same squared norm. -/
theorem multifusionSquaredNorm_eq_of_iso [RightRigidCategory C] [IsMultifusion k C] {X Y : C}
    [Simple X] (e : X ≅ Y) : multifusionSquaredNorm k X = multifusionSquaredNorm k Y := by
  have : Simple Y := Simple.of_iso e.symm
  obtain ⟨ψ⟩ := nonempty_iso_doubleDual k X
  obtain ⟨φ⟩ := nonempty_iso_doubleDual k Y
  rw [multifusionSquaredNorm_eq_multifusionSquaredNormOf k X ψ,
    multifusionSquaredNorm_eq_multifusionSquaredNormOf k Y φ,
    multifusionSquaredNormOf_eq_of_iso k e ψ φ]

/-- The categorical dimension as the source writes it: for any isomorphisms `ψ a` of the
chosen simple objects of the classes with their double duals, the categorical dimension of a
multifusion category over an algebraically closed field is the sum of the products
`Tr(ψ a) · Tr(((ψ a)⁻¹)*)`. -/
theorem categoricalDim_eq_finsum_multifusionSquaredNormOf [RightRigidCategory C]
    [IsMultifusion k C] (ψ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C)) :
    categoricalDim k C = ∑ᶠ a : SimpleClass C, multifusionSquaredNormOf k (ψ a) := by
  rw [categoricalDim_eq_finsum]
  exact finsum_congr fun a => multifusionSquaredNorm_eq_multifusionSquaredNormOf k a.out (ψ a)

/-- The simple objects chosen in the classes do not matter: for a finite family of pairwise
non-isomorphic simple objects containing a copy of every simple object, the categorical
dimension of a multifusion category over an algebraically closed field is the sum of their
squared norms. -/
theorem categoricalDim_eq_sum_of_complete [RightRigidCategory C] [IsMultifusion k C]
    {ι : Type*} [Fintype ι] (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    categoricalDim k C = ∑ i, multifusionSquaredNorm k (S i) := by
  rw [categoricalDim_eq_finsum,
    SimpleClass.finsum_eq_sum_of_complete S hinj hsurj fun a => multifusionSquaredNorm k a.out]
  exact Finset.sum_congr rfl fun i _ =>
    multifusionSquaredNorm_eq_of_iso k (SimpleClass.nonempty_out_mk_iso (S i)).some

/-- The squared norm from any two-sided dual: for a simple object `X` of a multifusion
category over an algebraically closed field and an object `X'` that is both a right and a
left dual of `X`, with right trace `dR • p` and left trace `dL • q` of the identity of `X`
for idempotents `p` and `q` of the unit object whose multiples are the only endomorphisms of
the forms `g ≫ p` and `g ≫ q`, the squared norm of `X` is `dL * dR`. -/
theorem multifusionSquaredNorm_eq_mul_of_exactPairing [RightRigidCategory C] [IsMultifusion k C]
    (X : C) [Simple X] (X' : C) [ExactPairing X X'] [ExactPairing X' X] {p q : 𝟙_ C ⟶ 𝟙_ C}
    (hp : p ≫ p = p) (hp0 : p ≠ 0) (hp1 : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, g ≫ p = a • p)
    (hq : q ≫ q = q) (hq0 : q ≠ 0) (hq1 : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, g ≫ q = a • q)
    {dL dR : k} (hL : Pivotal.leftTrace X X' (𝟙 X) = dL • q)
    (hR : Pivotal.rightTrace X X' (𝟙 X) = dR • p) : multifusionSquaredNorm k X = dL * dR := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (𝟙_ C)
  obtain ⟨ψ⟩ := nonempty_iso_doubleDual k X
  rw [multifusionSquaredNorm_eq_multifusionSquaredNormOf k X ψ]
  unfold multifusionSquaredNormOf
  rw [trace_quantumTraceB_mul_eq_of_exactPairing k (IsLocallyFinite.bijective_algebraMap_end k X)
      ψ X' (Iso.refl X), hL, hR, trace_rightComp_smul_of_idempotent hp hp0 hp1,
    trace_rightComp_smul_of_idempotent hq hq0 hq1, mul_comm]

/-- The product of scalars from any two-sided dual: for a simple object `X` of a multifusion
category over an algebraically closed field, an isomorphism `ψ` of `X` with its double dual
and an object `X'` that is both a right and a left dual of `X`, the product of scalars of `ψ`
is the product of the scalars of the right and of the left trace of the identity of `X`. -/
theorem multifusionSquaredNormOf_eq_of_exactPairing [RightRigidCategory C] [IsMultifusion k C]
    (X : C) [Simple X] (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (X' : C) [ExactPairing X X']
    [ExactPairing X' X] :
    multifusionSquaredNormOf k ψ =
      LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C)
          (Linear.rightComp k (𝟙_ C) (Pivotal.rightTrace X X' (𝟙 X))) *
        LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C)
          (Linear.rightComp k (𝟙_ C) (Pivotal.leftTrace X X' (𝟙 X))) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  exact trace_quantumTraceB_mul_eq_of_exactPairing k
    (IsLocallyFinite.bijective_algebraMap_end k X) ψ X' (Iso.refl X)

omit [IsAlgClosed k] in
/-- The squared norm of `X` computed with the right duals of the structure `R`: the evaluations
and coevaluations of the two quantum traces, and the double dual, are those of `R`. -/
noncomputable def multifusionSquaredNormWith (R : RightRigidCategory C) (X : C) : k :=
  letI := R
  multifusionSquaredNorm k X

variable (C) in
omit [IsAlgClosed k] in
/-- The categorical dimension of the component cut out by `p` and `q`, computed with the right
duals of the structure `R`. -/
noncomputable def categoricalDimWith (R : RightRigidCategory C) (p q : 𝟙_ C ⟶ 𝟙_ C) : k :=
  letI := R
  categoricalDim k C p q

/-- The right duals chosen for the category are harmless: two structures of right duals on a
multifusion category over an algebraically closed field give the same squared norm of a
simple object. -/
theorem multifusionSquaredNorm_eq_of_rightRigidCategory [IsMultifusion k C]
    (R₁ R₂ : RightRigidCategory C) (X : C) [Simple X] :
    multifusionSquaredNormWith k R₁ X = multifusionSquaredNormWith k R₂ X := by
  change @multifusionSquaredNorm k _ C _ _ _ _ R₁ X = @multifusionSquaredNorm k _ C _ _ _ _ R₂ X
  obtain ⟨ψ₁⟩ := @nonempty_iso_doubleDual k _ C _ _ _ _ R₁ _ X _
  obtain ⟨ψ₂⟩ := @nonempty_iso_doubleDual k _ C _ _ _ _ R₂ _ X _
  rw [@multifusionSquaredNorm_eq_multifusionSquaredNormOf k _ _ C _ _ _ _ R₁ _ X _ ψ₁,
    @multifusionSquaredNorm_eq_multifusionSquaredNormOf k _ _ C _ _ _ _ R₂ _ X _ ψ₂]
  let X' : C := @HasRightDual.rightDual C _ _ X (@RightRigidCategory.rightDual C _ _ R₂ X)
  let p₁ : ExactPairing X X' := @HasRightDual.exact C _ _ X (@RightRigidCategory.rightDual C _ _ R₂ X)
  let p₂ : ExactPairing X' X := @exactPairingCongrRight C _ _ _ _ _ (@HasRightDual.exact C _ _ X'
    (@RightRigidCategory.rightDual C _ _ R₂ X')) ψ₂
  rw [@multifusionSquaredNormOf_eq_of_exactPairing k _ _ C _ _ _ _ R₁ _ X _ ψ₁ X' p₁ p₂,
    @multifusionSquaredNormOf_eq_of_exactPairing k _ _ C _ _ _ _ R₂ _ X _ ψ₂ X' p₁ p₂]

variable (C) in
/-- Two structures of right duals on a multifusion category over an algebraically closed
field give the same categorical dimension, of the category and of each of its component
subcategories. -/
theorem categoricalDim_eq_of_rightRigidCategory [IsMultifusion k C]
    (R₁ R₂ : RightRigidCategory C) (p q : 𝟙_ C ⟶ 𝟙_ C) :
    categoricalDimWith k C R₁ p q = categoricalDimWith k C R₂ p q := by
  change @categoricalDim k _ C _ _ _ _ R₁ p q = @categoricalDim k _ C _ _ _ _ R₂ p q
  unfold categoricalDim
  exact finsum_congr fun a => finsum_congr fun _ =>
    multifusionSquaredNorm_eq_of_rightRigidCategory k R₁ R₂ a.out

end General

/-! ### The two traces lie in the components of the unit object -/

section Component

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- Let `p` and `q` be idempotents of the unit object, not zero, whose multiples are the only
endomorphisms of the forms `g ≫ p` and `g ≫ q`: the identities of two simple summands `𝟙ᵢ`
and `𝟙ⱼ` of the unit object, with `End 𝟙ᵢ = k` and `End 𝟙ⱼ = k`.  For an object `X` of the
component subcategory `𝟙ᵢ ⊗ C ⊗ 𝟙ⱼ` and an isomorphism `ψ : X ≅ Xᘁᘁ`, the quantum trace of `ψ`
is a multiple `c • p` of the identity of `𝟙ᵢ`, the quantum trace of the dual of `ψ⁻¹` is a
multiple `c' • q` of the identity of `𝟙ⱼ`, and the product of scalars of `ψ` is `c * c'`. -/
theorem multifusionSquaredNormOf_eq_mul_of_componentSubcategory
    [Module.Finite k (𝟙_ C ⟶ 𝟙_ C)] {p q : 𝟙_ C ⟶ 𝟙_ C}
    (hp : p ≫ p = p) (hp0 : p ≠ 0) (hp1 : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, g ≫ p = a • p)
    (hq : q ≫ q = q) (hq0 : q ≠ 0) (hq1 : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, g ≫ q = a • q)
    {X : C} (hX : componentSubcategory p q X) (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    ∃ c c' : k, quantumTraceB ψ.hom = c • p ∧ quantumTraceB (ψ.invᘁ) = c' • q ∧
      multifusionSquaredNormOf k ψ = c * c' := by
  obtain ⟨c, hc⟩ := hp1 (quantumTraceB ψ.hom)
  obtain ⟨c', hc'⟩ := hq1 (quantumTraceB (ψ.invᘁ))
  have h1 : quantumTraceB ψ.hom = c • p := by
    rw [← hc, unit_end_comm, comp_quantumTraceB_of_whiskerRight_eq_id hX.1]
  have h2 : quantumTraceB (ψ.invᘁ) = c' • q := by
    rw [← hc', quantumTraceB_mate_inv_comp_of_whiskerLeft_eq_id hX.2]
  refine ⟨c, c', h1, h2, ?_⟩
  unfold multifusionSquaredNormOf
  rw [h1, h2, trace_rightComp_smul_of_idempotent hp hp0 hp1,
    trace_rightComp_smul_of_idempotent hq hq0 hq1]

end Component

/-! ### Fusion categories -/

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- In a fusion category, where the endomorphisms of the unit object are the scalars, the
product of scalars of an isomorphism `ψ : X ≅ Xᘁᘁ` is the scalar `d₊ d₋` of Müger's squared
norm: the two loops are read as scalars in the same way. -/
theorem multifusionSquaredNormOf_eq_squaredNormOf {X : C} [Simple X]
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) : multifusionSquaredNormOf k ψ = squaredNormOf k ψ := by
  have hu := IsTensor.unit_end (k := k) (C := C)
  unfold multifusionSquaredNormOf squaredNormOf
  rw [trace_rightComp_of_bijective_algebraMap k hu, trace_rightComp_of_bijective_algebraMap k hu,
    quantumTrace_rightAdjointMate]
  rfl

/-- In a fusion category the squared norm of a simple object is the squared norm of Müger,
over any field. -/
theorem multifusionSquaredNorm_eq_squaredNorm (X : C) [Simple X] :
    multifusionSquaredNorm k X = squaredNorm k X := by
  unfold multifusionSquaredNorm squaredNorm
  exact dite_range_eq_singleton_congr (multifusionSquaredNormOf_eq_squaredNormOf k)

/-- In a fusion category over an algebraically closed field the squared norm of a simple
object is not zero. -/
theorem multifusionSquaredNorm_ne_zero [IsAlgClosed k] (X : C) [Simple X] :
    multifusionSquaredNorm k X ≠ 0 := by
  rw [multifusionSquaredNorm_eq_squaredNorm]
  exact GlobalDimSanity.squaredNorm_ne_zero k X

/-- In a fusion category over an algebraically closed field a simple object and its dual have
the same squared norm. -/
theorem multifusionSquaredNorm_rightDual [IsAlgClosed k] (X : C) [Simple X]
    [Simple (Xᘁ : C)] : multifusionSquaredNorm k (Xᘁ : C) = multifusionSquaredNorm k X := by
  rw [multifusionSquaredNorm_eq_squaredNorm, multifusionSquaredNorm_eq_squaredNorm]
  exact GlobalDimSanity.squaredNorm_rightDual k X

variable (C) in
/-- The categorical dimension of a fusion category is its global dimension, over any
field. -/
theorem categoricalDim_eq_globalDim : categoricalDim k C = globalDim k C := by
  rw [categoricalDim_eq_finsum]
  unfold globalDim
  rw [dif_pos ‹IsFusion k C›]
  exact finsum_congr fun a => multifusionSquaredNorm_eq_squaredNorm k a.out

end Fusion

/-! ### The decomposition into component subcategories -/

section Decomposition

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C]

omit [RightRigidCategory C] in
include k in
/-- Let `p i` be finitely many endomorphisms of the unit object of a multifusion category,
pairwise orthogonal and with sum the identity: the idempotents of a decomposition
`𝟙 = ⨁ 𝟙ᵢ` of the unit object.  Every simple object lies in exactly one component subcategory
`Cᵢⱼ = 𝟙ᵢ ⊗ C ⊗ 𝟙ⱼ`. -/
theorem existsUnique_componentSubcategory_of_simple {ι : Type*} [Fintype ι]
    (p : ι → (𝟙_ C ⟶ 𝟙_ C)) (horth : ∀ i j, i ≠ j → p i ≫ p j = 0)
    (hsum : ∑ i, p i = 𝟙 (𝟙_ C)) (X : C) [Simple X] :
    ∃! ij : ι × ι, componentSubcategory (p ij.1) (p ij.2) X := by
  let _ := IsLocallyFinite.toAbelian k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  exact existsUnique_componentSubcategory p horth hsum X

variable (C) in
/-- For the idempotents `p i` of a decomposition `𝟙 = ⨁ 𝟙ᵢ` of the unit object of a
multifusion category, the categorical dimension of the category is the sum of the
dimensions `dim Cᵢⱼ` of its component subcategories, the dimension of `Cᵢⱼ` being the sum of
the squared norms over the classes of the simple objects of `Cᵢⱼ`. -/
theorem categoricalDim_eq_sum_componentSubcategory {ι : Type*} [Fintype ι]
    (p : ι → (𝟙_ C ⟶ 𝟙_ C)) (horth : ∀ i j, i ≠ j → p i ≫ p j = 0)
    (hsum : ∑ i, p i = 𝟙 (𝟙_ C)) :
    categoricalDim k C = ∑ i, ∑ j, categoricalDim k C (p i) (p j) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have key := fun a : SimpleClass C =>
    existsUnique_componentSubcategory_of_simple k p horth hsum a.out
  have hdisj : Pairwise (Function.onFun Disjoint fun ij : ι × ι =>
      {a : SimpleClass C | componentSubcategory (p ij.1) (p ij.2) a.out}) := by
    intro ij ij' hne
    refine Set.disjoint_left.2 fun a ha ha' => hne ?_
    obtain ⟨_, -, huniq⟩ := key a
    exact (huniq ij ha).trans (huniq ij' ha').symm
  have hunion : (⋃ ij : ι × ι,
      {a : SimpleClass C | componentSubcategory (p ij.1) (p ij.2) a.out}) = Set.univ := by
    refine Set.eq_univ_of_forall fun a => ?_
    obtain ⟨ij, hij, -⟩ := key a
    exact Set.mem_iUnion.2 ⟨ij, hij⟩
  rw [categoricalDim_eq_finsum k C]
  unfold categoricalDim
  rw [← finsum_mem_univ, ← hunion, finsum_mem_iUnion hdisj fun _ => Set.toFinite _,
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]

end Decomposition

/-! ### The direct sum of a multifusion category with itself -/

section Pair

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- In the category of pairs of objects of `C`, the direct sum of `C` with itself, whose unit
object `(𝟙, 𝟙)` is not simple: for a pair `X` whose component at the other index is zero, the
product of scalars of an isomorphism `ψ : X ≅ Xᘁᘁ` is the product of scalars, in `C`, of the
component of `ψ` at the index. -/
theorem multifusionSquaredNormOf_pair [MonoidalPreadditive C] [Module.Finite k (𝟙_ C ⟶ 𝟙_ C)]
    {X : Discrete WalkingPair ⥤ C} {j : WalkingPair}
    (hz : IsZero (X.obj ⟨WalkingPair.swap j⟩))
    (ψ : X ≅ ((Xᘁ : Discrete WalkingPair ⥤ C)ᘁ : Discrete WalkingPair ⥤ C)) :
    multifusionSquaredNormOf k ψ = multifusionSquaredNormOf k (ψ.app ⟨j⟩) :=
  pair_trace_quantumTraceB_mul k hz ψ

variable [IsAlgClosed k] [IsMultifusion k C]

/-- The squared norm of a simple pair `(X, 0)` or `(0, X)` of objects of a multifusion
category over an algebraically closed field is the squared norm of `X`. -/
theorem multifusionSquaredNorm_pair (X : Discrete WalkingPair ⥤ C) [Simple X] {j : WalkingPair}
    (hz : IsZero (X.obj ⟨WalkingPair.swap j⟩)) :
    multifusionSquaredNorm k X = multifusionSquaredNorm k (X.obj ⟨j⟩) := by
  have hmf := isMultifusion_pair k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (𝟙_ C)
  have hs : Simple (X.obj ⟨j⟩) := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst ha
    exact pair_simple_at_of_simple j inferInstance hz
  obtain ⟨ψ⟩ := nonempty_iso_doubleDual k X
  rw [multifusionSquaredNorm_eq_multifusionSquaredNormOf k X ψ,
    multifusionSquaredNormOf_pair k hz ψ,
    ← multifusionSquaredNorm_eq_multifusionSquaredNormOf k (X.obj ⟨j⟩) (ψ.app ⟨j⟩)]

variable (C) in
/-- The diagonal component subcategories of the direct sum of `C` with itself, for the
idempotents `(𝟙, 0)` and `(0, 𝟙)` of its unit object: the pairs with a zero component at the
other index, the simple objects of one summand, have the dimension of `C`. -/
theorem categoricalDim_pair_diagonal (j : WalkingPair) :
    categoricalDim k (Discrete WalkingPair ⥤ C) (pairUnitIdempotent j) (pairUnitIdempotent j) =
      categoricalDim k C := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hset : {i : SimpleClass (Discrete WalkingPair ⥤ C) |
      componentSubcategory (pairUnitIdempotent j) (pairUnitIdempotent j) i.out} =
      {i | IsZero (i.out.obj ⟨WalkingPair.swap j⟩)} := by
    ext i
    exact (componentSubcategory_pairUnitIdempotent_iff j j i.out).trans and_self_iff
  rw [categoricalDim_eq_finsum k C]
  unfold categoricalDim
  rw [hset]
  refine ((finsum_mem_univ _).symm.trans
    (finsum_mem_eq_of_bijOn (pairClass (C := C) j) (pairClass_bijOn j) fun a _ => ?_)).symm
  obtain ⟨e⟩ := pairClass_out_iso j a
  have hs : Simple ((pairClass j a).out.obj ⟨j⟩) := Simple.of_iso e
  rw [multifusionSquaredNorm_pair k _ (pairClass_out_isZero j a),
    multifusionSquaredNorm_eq_of_iso k e]

variable (C) in
/-- The component subcategories of the direct sum of a multifusion category `C` with itself,
for the two idempotents `(𝟙, 0)` and `(0, 𝟙)` of its unit object: the diagonal components
have the categorical dimension of `C`, and the two other components, which have no simple
object, have dimension `0`. -/
theorem categoricalDim_pair_componentSubcategory (j l : WalkingPair) :
    categoricalDim k (Discrete WalkingPair ⥤ C) (pairUnitIdempotent j) (pairUnitIdempotent l) =
      if j = l then categoricalDim k C else 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  by_cases hjl : j = l
  · subst hjl
    rw [if_pos rfl, categoricalDim_pair_diagonal k C j]
  · rw [if_neg hjl]
    have hempty : {i : SimpleClass (Discrete WalkingPair ⥤ C) |
        componentSubcategory (pairUnitIdempotent j) (pairUnitIdempotent l) i.out} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun i hi => ?_
      obtain ⟨h1, h2⟩ := (componentSubcategory_pairUnitIdempotent_iff j l i.out).1 hi
      have hl : WalkingPair.swap j = l := by
        cases j <;> cases l <;> first | rfl | exact absurd rfl hjl
      rw [hl] at h1
      exact Simple.not_isZero i.out ((pair_isZero_iff_at l i.out).2 ⟨h1, h2⟩)
    unfold categoricalDim
    rw [hempty]
    exact finsum_mem_empty

variable (C) in
/-- The direct sum of a multifusion category `C` over an algebraically closed field with
itself has twice the categorical dimension of `C`: the sum of the dimensions of its four
component subcategories. -/
theorem categoricalDim_pair :
    categoricalDim k (Discrete WalkingPair ⥤ C) = 2 * categoricalDim k C := by
  have hmf := isMultifusion_pair k C
  rw [categoricalDim_eq_sum_componentSubcategory k (Discrete WalkingPair ⥤ C)
    (fun j : WalkingPair => pairUnitIdempotent (C := C) j)
    (fun _ _ hij => pairUnitIdempotent_comp_of_ne hij) sum_pairUnitIdempotent]
  simp_rw [categoricalDim_pair_componentSubcategory k C, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card WalkingPair = 2 := rfl
  rw [hcard, Nat.cast_ofNat]

end Pair

/-! ### Vector spaces, pairs of vector spaces, representations of a finite group -/

section Vec

variable (K : Type u) [Field K]

attribute [local instance] fgModuleCat_isFusion fgModuleCat_simple_field

/-- In the category of finite-dimensional vector spaces, let `j : V ≅ Vᘁᘁ` be the canonical
isomorphism and `e` an automorphism of a vector space `V`.  The product of scalars computed
with `j ∘ e` is `tr e · tr e⁻¹`. -/
theorem multifusionSquaredNormOf_vec {V : Type u} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (e : V ≃ₗ[K] V) :
    multifusionSquaredNormOf K
        (e.toFGModuleCatIso ≪≫ fgModuleCatDoubleDualIso K (FGModuleCat.of K V)) =
      LinearMap.trace K V e.toLinearMap * LinearMap.trace K V e.symm.toLinearMap := by
  unfold multifusionSquaredNormOf
  rw [trace_rightComp_of_bijective_algebraMap K fgModuleCat_unit_end,
    trace_rightComp_of_bijective_algebraMap K fgModuleCat_unit_end,
    fgModuleCat_endScalar_quantumTrace_linearEquiv,
    fgModuleCat_endScalar_quantumTrace_rightAdjointMate_linearEquiv]

/-- On the line `ℚ`, the isomorphism to the double dual that is twice the canonical one gives
the product `2 · (1 / 2) = 1`, not `2 · 2`. -/
theorem multifusionSquaredNormOf_two_smul :
    multifusionSquaredNormOf ℚ
        ((LinearEquiv.smulOfNeZero ℚ ℚ (2 : ℚ) two_ne_zero).toFGModuleCatIso ≪≫
          fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ ℚ)) = 1 := by
  rw [multifusionSquaredNormOf_vec, trace_smulOfNeZero, trace_smulOfNeZero_symm]
  norm_num

/-- A line, a simple object of the category of vector spaces, has squared norm `1`, over any
field: every isomorphism to the double dual gives the product `1`. -/
theorem multifusionSquaredNorm_vec (V : FGModuleCat.{u} K) [Simple V] :
    multifusionSquaredNorm K V = 1 := by
  have h1 : ∀ ψ : V ≅ ((Vᘁ : FGModuleCat.{u} K)ᘁ : FGModuleCat.{u} K),
      multifusionSquaredNormOf K ψ = 1 := fun ψ => by
    unfold multifusionSquaredNormOf
    rw [trace_rightComp_of_bijective_algebraMap K fgModuleCat_unit_end,
      trace_rightComp_of_bijective_algebraMap K fgModuleCat_unit_end]
    exact fgModuleCat_endScalar_quantumTrace_mul_of_finrank_eq_one K V
      (fgModuleCat_finrank_eq_one_of_simple V) ψ
  rw [multifusionSquaredNorm_eq_of_forall K (fgModuleCatDoubleDualIso K V)
    fun φ => (h1 φ).trans (h1 _).symm, h1]

/-- The plane `ℚ × ℚ`, which is not a simple object, has squared norm `0` by the convention
of the definition: the canonical isomorphism to the double dual gives the product `2 · 2`,
and its composite with the automorphism `(x, y) ↦ (x, 2 y)` gives `3 · (3 / 2)`. -/
theorem multifusionSquaredNorm_vec_plane :
    multifusionSquaredNorm ℚ (FGModuleCat.of ℚ (ℚ × ℚ)) = 0 := by
  refine multifusionSquaredNorm_of_ne ℚ
    ((LinearEquiv.refl ℚ (ℚ × ℚ)).toFGModuleCatIso ≪≫
      fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ (ℚ × ℚ)))
    (((LinearEquiv.refl ℚ ℚ).prodCongr
        (LinearEquiv.smulOfNeZero ℚ ℚ (2 : ℚ) two_ne_zero)).toFGModuleCatIso ≪≫
      fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ (ℚ × ℚ))) ?_
  rw [multifusionSquaredNormOf_vec, multifusionSquaredNormOf_vec]
  have h1 : LinearMap.trace ℚ (ℚ × ℚ) (LinearEquiv.refl ℚ (ℚ × ℚ)).toLinearMap = 2 := by
    change LinearMap.trace ℚ (ℚ × ℚ) LinearMap.id = 2
    rw [LinearMap.trace_id, Module.finrank_prod, Module.finrank_self]
    norm_num
  have h2 : LinearMap.trace ℚ (ℚ × ℚ) (LinearEquiv.refl ℚ (ℚ × ℚ)).symm.toLinearMap = 2 := h1
  have h3 : LinearMap.trace ℚ (ℚ × ℚ) ((LinearEquiv.refl ℚ ℚ).prodCongr
      (LinearEquiv.smulOfNeZero ℚ ℚ (2 : ℚ) two_ne_zero)).toLinearMap = 3 := by
    change LinearMap.trace ℚ (ℚ × ℚ) (LinearMap.prodMap LinearMap.id
      (LinearEquiv.smulOfNeZero ℚ ℚ (2 : ℚ) two_ne_zero).toLinearMap) = 3
    rw [LinearMap.trace_prodMap', trace_smulOfNeZero, LinearMap.trace_id, Module.finrank_self]
    norm_num
  have h4 : LinearMap.trace ℚ (ℚ × ℚ) ((LinearEquiv.refl ℚ ℚ).prodCongr
      (LinearEquiv.smulOfNeZero ℚ ℚ (2 : ℚ) two_ne_zero)).symm.toLinearMap = 3 / 2 := by
    change LinearMap.trace ℚ (ℚ × ℚ) (LinearMap.prodMap LinearMap.id
      (LinearEquiv.smulOfNeZero ℚ ℚ (2 : ℚ) two_ne_zero).symm.toLinearMap) = 3 / 2
    rw [LinearMap.trace_prodMap', trace_smulOfNeZero_symm, LinearMap.trace_id,
      Module.finrank_self]
    norm_num
  rw [h1, h2, h3, h4]
  norm_num

/-- The categorical dimension of the category of finite-dimensional vector spaces is `1`,
over any field. -/
theorem categoricalDim_vec : categoricalDim K (FGModuleCat.{u} K) = 1 := by
  let _ := fgModuleCatSimpleClassUnique K
  rw [categoricalDim_eq_finsum, finsum_unique]
  exact multifusionSquaredNorm_vec K _

variable [IsAlgClosed K]

/-- Every simple pair of finite-dimensional vector spaces over an algebraically closed field,
a pair of a line and a zero space, has squared norm `1`. -/
theorem multifusionSquaredNorm_pair_vec (X : Discrete WalkingPair ⥤ FGModuleCat.{u} K)
    [Simple X] : multifusionSquaredNorm K X = 1 := by
  obtain ⟨j, hs, hz⟩ := (pair_simple_iff_exists X).1 inferInstance
  rw [multifusionSquaredNorm_pair K X hz]
  exact multifusionSquaredNorm_vec K _

/-- The category of pairs of finite-dimensional vector spaces over an algebraically closed
field, a multifusion category whose unit object `(K, K)` is not simple, has categorical
dimension `2`: its simple objects `(K, 0)` and `(0, K)` have squared norm `1`. -/
theorem categoricalDim_pair_vec :
    categoricalDim K (Discrete WalkingPair ⥤ FGModuleCat.{u} K) = 2 := by
  rw [categoricalDim_pair K (FGModuleCat.{u} K), categoricalDim_vec, mul_one]

/-- The four component subcategories of the category of pairs of finite-dimensional vector
spaces: the two diagonal ones, the pairs `(V, 0)` and the pairs `(0, V)`, have dimension `1`
and the two others, which are zero, have dimension `0`. -/
theorem categoricalDim_pair_vec_componentSubcategory (j l : WalkingPair) :
    categoricalDim K (Discrete WalkingPair ⥤ FGModuleCat.{u} K) (pairUnitIdempotent j)
        (pairUnitIdempotent l) =
      if j = l then 1 else 0 := by
  rw [categoricalDim_pair_componentSubcategory K (FGModuleCat.{u} K), categoricalDim_vec]

/-- The line `ℚ` has squared norm `1`. -/
theorem multifusionSquaredNorm_rat_line :
    multifusionSquaredNorm ℚ (FGModuleCat.of ℚ ℚ) = 1 :=
  multifusionSquaredNorm_vec ℚ _

/-- The rational vector spaces have categorical dimension `1`. -/
theorem categoricalDim_vec_rat : categoricalDim ℚ (FGModuleCat.{0} ℚ) = 1 :=
  categoricalDim_vec ℚ

/-- The zero endomorphism of the unit object on the left, with the identity on the right, cuts
out no simple rational vector space: the dimension is `0`, not `1`. -/
theorem categoricalDim_vec_rat_zero_left :
    categoricalDim ℚ (FGModuleCat.{0} ℚ) 0 (𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) = 0 :=
  categoricalDim_zero_left ℚ _ _

/-- The identity of the unit object on the left, with the zero endomorphism on the right, cuts
out no simple rational vector space: the dimension is `0`, not `1`. -/
theorem categoricalDim_vec_rat_zero_right :
    categoricalDim ℚ (FGModuleCat.{0} ℚ) (𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) 0 = 0 :=
  categoricalDim_zero_right ℚ _ _

/-- The pairs of complex vector spaces have categorical dimension `2`. -/
theorem categoricalDim_pair_vec_complex :
    categoricalDim ℂ (Discrete WalkingPair ⥤ FGModuleCat.{0} ℂ) = 2 :=
  categoricalDim_pair_vec ℂ

/-- The pair `(ℂ, 0)` of complex vector spaces, a simple object of a multifusion category
whose unit object `(ℂ, ℂ)` is not simple, has squared norm `1`: the quantum traces of an
isomorphism with the double dual are `(c, 0)` and `(c⁻¹, 0)`, which are not scalar multiples
of the identity of the unit object. -/
theorem multifusionSquaredNorm_pair_complex_line :
    multifusionSquaredNorm ℂ (pairAt WalkingPair.left (FGModuleCat.of ℂ ℂ)) = 1 := by
  have hs : Simple (pairAt WalkingPair.left (FGModuleCat.of ℂ ℂ)) := pairAt_simple _ _
  rw [multifusionSquaredNorm_pair ℂ _ (pairAt_isZero_swap WalkingPair.left _)]
  exact multifusionSquaredNorm_vec ℂ (FGModuleCat.of ℂ ℂ)

/-- The component of the pairs `(V, 0)` of complex vector spaces has dimension `1`. -/
theorem categoricalDim_pair_vec_complex_left_left :
    categoricalDim ℂ (Discrete WalkingPair ⥤ FGModuleCat.{0} ℂ)
      (pairUnitIdempotent WalkingPair.left) (pairUnitIdempotent WalkingPair.left) = 1 := by
  rw [categoricalDim_pair_vec_componentSubcategory, if_pos rfl]

/-- The component `𝟙₁ ⊗ C ⊗ 𝟙₂` of the pairs of complex vector spaces, which is zero, has
dimension `0`. -/
theorem categoricalDim_pair_vec_complex_left_right :
    categoricalDim ℂ (Discrete WalkingPair ⥤ FGModuleCat.{0} ℂ)
      (pairUnitIdempotent WalkingPair.left) (pairUnitIdempotent WalkingPair.right) = 0 := by
  rw [categoricalDim_pair_vec_componentSubcategory, if_neg (by decide)]

end Vec

section Rep

attribute [local instance] fdRep_isFusion dihedralThreeRep_simple

/-- The plane representation of the dihedral group of order six, a simple object of dimension
`2`, has squared norm `4`. -/
theorem multifusionSquaredNorm_dihedralThree_plane :
    multifusionSquaredNorm ℂ (FDRep.of dihedralThreeRep) = 4 :=
  (multifusionSquaredNorm_eq_squaredNorm ℂ _).trans
    GlobalDimSanity.squaredNorm_dihedralThree_plane

/-- The categorical dimension of the category of complex representations of the dihedral
group of order six is `6`: its simple objects have squared norms `1`, `1` and `4`. -/
theorem categoricalDim_fdRep_dihedralThree :
    categoricalDim ℂ (FDRep ℂ (DihedralGroup 3)) = 6 :=
  (categoricalDim_eq_globalDim ℂ _).trans GlobalDimSanity.globalDim_fdRep_dihedralThree

end Rep

end CategoricalDimSanity

end TensorCat
