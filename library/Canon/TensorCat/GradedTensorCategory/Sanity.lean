/-
Tests for tensor categories graded by a group.
-/
import Canon.TensorCat.GradedTensorCategory
import Canon.TensorCat.Graded
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.GradedFamily
import Canon.Lemmas.TensorCat.GradedFamilyExamples
import Canon.Lemmas.TensorCat.GradingEpi
import Canon.Lemmas.TensorCat.GradingSerre
import Canon.Lemmas.TensorCat.RepParity
import Canon.Lemmas.TensorCat.RestrictScalars
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TambaraYamagami.ModelGrading
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Tests for graded tensor categories

* The link with `TensorCat.Grading`: on a tensor category the structures of graded tensor
  category are the gradings, the unit object being in the component of the unit element for
  free.
* Examples: the rational representations of the group with two elements, graded by parity; the
  same tensor category with everything in degree `1`, a grading with a zero component.  The two
  structures differ, and only the first is faithful.
* The graded vector spaces `Vec_Γ^ω` of a finite group `Γ`, graded along a homomorphism
  `π : Γ → G`: the line `δ_g` has degree `π g`, the lines of the component of the unit element
  are those of the kernel of `π`, and the grading is faithful exactly when `π` is surjective.
  For a normal subgroup `N` this is the grading by `Γ ⧸ N`, whose unit component has the lines
  of `N`.  Every structure of graded tensor category on `Vec_Γ^ω` is of this kind.
* The Tambara–Yamagami categories, graded by the group with two elements: the component of the
  unit element is pointed, the other component has one simple object up to isomorphism, and
  the grading is faithful.
* Properties: the component of the unit element contains the unit object and is closed under
  tensor products, it acts on every component from both sides, zero objects have all degrees, a
  non-zero object has at most one degree and receives a non-zero morphism from an object of
  some component, every simple object lies in a component, and every component is closed under
  direct summands, subobjects and quotients.
* Non-examples: a tensor category over the complex numbers is not a graded tensor category over
  the real numbers, in particular the complex vector spaces are not one, and no grading of the
  representations has the odd ones in degree `1`.
-/

namespace TensorCat.GradedTensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w' w v₁ u₁

section General

variable {k : Type w'} [Field k] {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The grading, in the sense of `TensorCat.Grading`, of a graded tensor category.  The tensor
product of a tensor category is additive; so the unit object lies in the component of the unit
element, and the summands are closed under isomorphisms, kernels and cokernels because the
category is their direct sum. -/
def grading (T : GradedTensorCategory k G C) : Grading G C where
  component := T.component
  tensor_mem := T.tensor_mem
  eq_zero_of_ne := T.eq_zero_of_ne
  unit_mem :=
    have := T.isTensor.monoidalPreadditiveB
    GradedFamily.unit_mem T.component T.tensor_mem T.biproduct_mem T.eq_zero_of_ne
      T.exists_decomposition
  exists_decomposition := T.exists_decomposition
  biproduct_mem := T.biproduct_mem
  isClosedUnderIsomorphisms := GradedFamily.isClosedUnderIsomorphisms _ T.biproduct_mem
  isClosedUnderKernels :=
    GradedFamily.isClosedUnderKernels _ T.biproduct_mem T.eq_zero_of_ne T.exists_decomposition
  isClosedUnderCokernels :=
    GradedFamily.isClosedUnderCokernels _ T.biproduct_mem T.eq_zero_of_ne T.exists_decomposition
  monoidalPreadditive := T.isTensor.monoidalPreadditiveB

/-- A grading of a tensor category makes it a graded tensor category. -/
def ofGrading [h : IsTensor k C] (γ : Grading G C) : GradedTensorCategory k G C where
  isTensor := h
  component := γ.component
  tensor_mem := γ.tensor_mem
  eq_zero_of_ne := γ.eq_zero_of_ne
  exists_decomposition := γ.exists_decomposition
  biproduct_mem := γ.biproduct_mem

/-- The grading of the graded tensor category made from a grading is that grading. -/
theorem grading_ofGrading [IsTensor k C] (γ : Grading G C) :
    (ofGrading (k := k) γ).grading = γ :=
  rfl

/-- A graded tensor category is the one made from its grading.  So on a tensor category the
structures of graded tensor category are the gradings in the sense of `TensorCat.Grading`. -/
theorem ofGrading_grading (T : GradedTensorCategory k G C) :
    @ofGrading k _ G _ C _ _ _ _ T.isTensor T.grading = T :=
  rfl

/-- Two graded tensor category structures with the same grading are equal. -/
theorem eq_of_grading_eq (T T' : GradedTensorCategory k G C) (h : T.grading = T'.grading) :
    T = T' := by
  rw [← ofGrading_grading T, ← ofGrading_grading T']
  congr 1

/-- A linear monoidal category has a structure of graded tensor category exactly when it is a
tensor category and has a grading. -/
theorem nonempty_iff :
    Nonempty (GradedTensorCategory k G C) ↔ IsTensor k C ∧ Nonempty (Grading G C) :=
  ⟨fun ⟨T⟩ => ⟨T.isTensor, ⟨T.grading⟩⟩, fun ⟨h, ⟨γ⟩⟩ => ⟨@ofGrading k _ G _ C _ _ _ _ h γ⟩⟩

/-- The unit object lies in the component of the unit element. -/
theorem component_one_unit (T : GradedTensorCategory k G C) : T.component 1 (𝟙_ C) :=
  T.grading.unit_mem

/-- The component of the unit element is a tensor subcategory: it contains the unit object and
is closed under tensor products. -/
theorem isMonoidal_component_one (T : GradedTensorCategory k G C) :
    (T.component 1).IsMonoidal :=
  T.grading.isMonoidal_component_one

/-- The component of the unit element acts on every component from the left and from the
right. -/
theorem component_one_acts (T : GradedTensorCategory k G C) {g : G} {X Y : C}
    (hX : T.component 1 X) (hY : T.component g Y) :
    T.component g (X ⊗ Y) ∧ T.component g (Y ⊗ X) := by
  have h1 := T.tensor_mem hX hY
  have h2 := T.tensor_mem hY hX
  rw [one_mul] at h1
  rw [mul_one] at h2
  exact ⟨h1, h2⟩

/-- A zero object lies in every component. -/
theorem component_of_isZero (T : GradedTensorCategory k G C) (g : G) {X : C} (hX : IsZero X) :
    T.component g X :=
  GradedFamily.of_isZero T.component T.biproduct_mem g hX

/-- A non-zero object lies in at most one component. -/
theorem degree_unique (T : GradedTensorCategory k G C) {g h : G} {X : C} (hX : ¬ IsZero X)
    (hg : T.component g X) (hh : T.component h X) : g = h := by
  by_contra hgh
  exact hX (GradedFamily.isZero_of_mem_of_mem T.component T.eq_zero_of_ne hgh hg hh)

/-- A non-zero object receives a non-zero morphism from an object of some component. -/
theorem exists_hom_ne_zero (T : GradedTensorCategory k G C) {X : C} (hX : ¬ IsZero X) :
    ∃ (g : G) (Y : C), T.component g Y ∧ ∃ f : Y ⟶ X, f ≠ 0 := by
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := T.exists_decomposition X
  by_contra hcon
  push Not at hcon
  refine hX ((IsZero.iff_id_eq_zero X).2 ?_)
  have h1 : 𝟙 X = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
    rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]
  rw [h1, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Category.assoc, hcon (d i) (Y i) (hY i) (b.ι i ≫ e.inv), comp_zero, comp_zero]

/-- A direct summand of an object of `C_g` lies in `C_g`. -/
theorem component_of_retract (T : GradedTensorCategory k G C) {g : G} {X A : C} (i : A ⟶ X)
    (r : X ⟶ A) (hir : i ≫ r = 𝟙 A) (hX : T.component g X) : T.component g A :=
  T.grading.of_retract i r hir hX

/-- A quotient of an object of `C_g` lies in `C_g`. -/
theorem component_of_epi (T : GradedTensorCategory k G C) {g : G} {X Y : C} (f : X ⟶ Y)
    [Epi f] (hX : T.component g X) : T.component g Y :=
  T.grading.of_epi f hX

/-- A subobject of an object of `C_g` lies in `C_g`. -/
theorem component_of_mono (T : GradedTensorCategory k G C) {g : G} {X Y : C} (i : X ⟶ Y)
    [Mono i] (hY : T.component g Y) : T.component g X :=
  T.grading.of_mono i hY

/-- Every simple object lies in some component. -/
theorem exists_component_of_simple (T : GradedTensorCategory k G C) (X : C) [Simple X] :
    ∃ g : G, T.component g X := by
  obtain ⟨g, Y, hY, f, hf⟩ := T.exists_hom_ne_zero (Simple.not_isZero X)
  have := T.isTensor
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := epi_of_nonzero_to_simple hf
  exact ⟨g, T.component_of_epi f hY⟩

end General

section Examples

/-- The rational representations of the group with two elements form a tensor category. -/
theorem isTensor_rep : IsTensor ℚ (FDRep ℚ ℤˣ) := by
  have : NeZero ((Nat.card ℤˣ : ℕ) : ℚ) := by
    rw [Nat.card_eq_fintype_card]
    exact ⟨by norm_num [show Fintype.card ℤˣ = 2 from rfl]⟩
  have := fdRep_isFusion ℚ ℤˣ
  infer_instance

/-- The rational representations of the group with two elements, graded by parity: the
representations on which `-1` acts trivially in degree `1`, those on which it acts by `-1` in
degree `-1`. -/
noncomputable def repParity : GradedTensorCategory ℚ ℤˣ (FDRep ℚ ℤˣ) where
  isTensor := isTensor_rep
  component := RepParity.parity ℚ
  tensor_mem := RepParity.parity_tensor
  eq_zero_of_ne := RepParity.hom_eq_zero_of_parity_ne two_ne_zero
  exists_decomposition := RepParity.exists_parity_decomposition two_ne_zero
  biproduct_mem := fun _ _ _ b hb hY => RepParity.parity_of_bicone b hb hY

/-- The same tensor category with every object in degree `1` and only the zero objects in degree
`-1`. -/
noncomputable def repTrivial : GradedTensorCategory ℚ ℤˣ (FDRep ℚ ℤˣ) where
  isTensor := isTensor_rep
  component := GradedFamily.trivialFamily ℤˣ (FDRep ℚ ℤˣ)
  tensor_mem := GradedFamily.trivialFamily_tensor_mem
  eq_zero_of_ne := GradedFamily.trivialFamily_eq_zero_of_ne
  exists_decomposition := GradedFamily.trivialFamily_exists_decomposition
  biproduct_mem := GradedFamily.trivialFamily_biproduct_mem

/-- A representation has degree `u` for the parity grading exactly when `-1` acts on it as the
scalar `u`. -/
theorem repParity_component_iff (u : ℤˣ) (V : FDRep ℚ ℤˣ) :
    repParity.component u V ↔ ∀ v : V, V.ρ (-1) v = (((u : ℤ) : ℚ)) • v :=
  Iff.rfl

/-- The parity grading is faithful: both components have a non-zero object. -/
theorem repParity_isFaithful : repParity.grading.IsFaithful :=
  fun u => RepParity.exists_parity_not_isZero ℚ u

/-- In the grading concentrated in degree `1` the component of `-1` is zero: a component of a
graded tensor category may be zero. -/
theorem repTrivial_component_neg_one (X : FDRep ℚ ℤˣ) :
    repTrivial.component (-1) X ↔ IsZero X :=
  ⟨fun h => h.resolve_left (by decide), Or.inr⟩

/-- Some graded tensor category has a zero component. -/
theorem exists_component_zero :
    ∃ (T : GradedTensorCategory ℚ ℤˣ (FDRep ℚ ℤˣ)) (g : ℤˣ),
      ∀ X : FDRep ℚ ℤˣ, T.component g X → IsZero X :=
  ⟨repTrivial, -1, fun X h => (repTrivial_component_neg_one X).1 h⟩

/-- The grading concentrated in degree `1` is a graded tensor category that is not faithful:
faithfulness is not part of the definition. -/
theorem repTrivial_not_isFaithful : ¬ repTrivial.grading.IsFaithful := by
  intro h
  obtain ⟨X, hX, hX0⟩ := h (-1)
  exact hX0 ((repTrivial_component_neg_one X).1 hX)

/-- Some graded tensor category is not faithful. -/
theorem exists_not_isFaithful :
    ∃ T : GradedTensorCategory ℚ ℤˣ (FDRep ℚ ℤˣ), ¬ T.grading.IsFaithful :=
  ⟨repTrivial, repTrivial_not_isFaithful⟩

/-- The grading is extra structure: the same tensor category carries different gradings. -/
theorem repParity_ne_repTrivial : repParity ≠ repTrivial := by
  intro h
  exact repTrivial_not_isFaithful (h ▸ repParity_isFaithful)

/-- No graded tensor category structure on the representations of the group with two elements
has the odd representations in degree `1`: the unit object is even and not zero. -/
theorem not_component_one_eq_odd (T : GradedTensorCategory ℚ ℤˣ (FDRep ℚ ℤˣ)) :
    T.component 1 ≠ RepParity.parity ℚ (-1) := by
  intro h
  have h1 : RepParity.parity ℚ (-1) (𝟙_ (FDRep ℚ ℤˣ)) := h ▸ T.component_one_unit
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  exact RepParity.not_isZero_unit ℚ ((IsZero.iff_id_eq_zero _).2
    (RepParity.hom_eq_zero_of_parity_ne two_ne_zero hne RepParity.parity_unit h1 (𝟙 _)))

end Examples

section Vec

variable {k : Type w'} [Field k] {Γ : Type v₁} [Group Γ] [Finite Γ]
  (ω : groupCohomology.mulCocycles₃ Γ kˣ) {G : Type w} [Group G]

/-- The category `Vec_Γ^ω` of a finite group `Γ` and a 3-cocycle `ω`, graded by a group `G`
along a homomorphism `π : Γ → G`: the object `δ_g` has degree `π g`. -/
def vecOfHom (π : Γ →* G) : GradedTensorCategory k G (VecG k ω) :=
  ofGrading (VecG.gradingOfHom π)

/-- An object of `Vec_Γ^ω` has degree `q` exactly when `π` maps the degrees of all its basis
vectors to `q`. -/
theorem vecOfHom_component_iff (π : Γ →* G) (q : G) (X : VecG k ω) :
    (vecOfHom ω π).component q X ↔ ∀ i : X.ι, π (X.deg i) = q :=
  Iff.rfl

/-- The object `δ_g` has degree `π g` and no other degree. -/
theorem vecOfHom_component_single_iff (π : Γ →* G) (g : Γ) (q : G) :
    (vecOfHom ω π).component q (VecG.single k ω g) ↔ π g = q :=
  ⟨fun h => h PUnit.unit, fun h _ => h⟩

/-- The objects `δ_g` of the component of the unit element are those with `g` in the kernel of
`π`. -/
theorem vecOfHom_component_one_single_iff (π : Γ →* G) (g : Γ) :
    (vecOfHom ω π).component 1 (VecG.single k ω g) ↔ g ∈ π.ker :=
  vecOfHom_component_single_iff ω π g 1

omit [Finite Γ] in
/-- Every structure of graded tensor category on `Vec_Γ^ω` is a grading along a homomorphism:
for some homomorphism `π : Γ → G`, an object has degree `q` exactly when `π` maps the degrees
of all its basis vectors to `q`. -/
theorem exists_hom_component_iff (T : GradedTensorCategory k G (VecG k ω)) :
    ∃ π : Γ →* G, ∀ (q : G) (X : VecG k ω), T.component q X ↔ ∀ i : X.ι, π (X.deg i) = q :=
  ⟨VecG.degHom T.grading, VecG.component_iff_degHom T.grading⟩

/-- Every structure of graded tensor category on `Vec_Γ^ω` is the grading along a
homomorphism. -/
theorem exists_eq_vecOfHom (T : GradedTensorCategory k G (VecG k ω)) :
    ∃ π : Γ →* G, T = vecOfHom ω π := by
  obtain ⟨π, hπ⟩ := exists_hom_component_iff ω T
  refine ⟨π, eq_of_grading_eq _ _ ?_⟩
  have h : T.component = (vecOfHom ω π).component := by
    funext q
    ext X
    exact hπ q X
  cases T
  cases h
  rfl

/-- The grading along `π` is faithful exactly when `π` is surjective. -/
theorem vecOfHom_isFaithful_iff (π : Γ →* G) :
    (vecOfHom ω π).grading.IsFaithful ↔ Function.Surjective π :=
  VecG.gradingOfHom_isFaithful_iff π

/-- For a normal subgroup `N` of `Γ`, the grading of `Vec_Γ^ω` by the quotient `Γ ⧸ N` is
faithful. -/
theorem vecOfHom_mk'_isFaithful (N : Subgroup Γ) [N.Normal] :
    (vecOfHom ω (QuotientGroup.mk' N)).grading.IsFaithful :=
  (vecOfHom_isFaithful_iff ω _).2 (QuotientGroup.mk'_surjective N)

/-- For a normal subgroup `N` of `Γ` and the grading of `Vec_Γ^ω` by `Γ ⧸ N`, the objects
`δ_g` of the component of the unit element are those with `g` in `N`. -/
theorem vecOfHom_mk'_component_one_single_iff (N : Subgroup Γ) [N.Normal] (g : Γ) :
    (vecOfHom ω (QuotientGroup.mk' N)).component 1 (VecG.single k ω g) ↔ g ∈ N := by
  rw [vecOfHom_component_one_single_iff, QuotientGroup.ker_mk']

end Vec

section TambaraYamagami

variable {k : Type w'} [Field k] {A : Type u₁} [CommGroup A] [Fintype A] [DecidableEq A]

/-- The Tambara–Yamagami category `TY(A, χ, τ)`, graded by the group with two elements: the
invertible objects `a` have degree `1` and the object `m` has the other degree. -/
noncomputable def tambaraYamagami (d : TambaraYamagami.Datum k A) :
    GradedTensorCategory k (Multiplicative (ZMod 2)) (TambaraYamagami.TY d).1 :=
  @ofGrading k _ _ _ _ _ _ _ _ (TambaraYamagami.isFusion d).toIsTensor (TambaraYamagami.grading d)

/-- The component of the unit element of `TY(A, χ, τ)` is pointed. -/
theorem tambaraYamagami_isPointed (d : TambaraYamagami.Datum k A) :
    IsPointed ((tambaraYamagami d).grading.component 1).FullSubcategory :=
  TambaraYamagami.isPointed_grading_one d

/-- The other component of `TY(A, χ, τ)` has exactly one simple object up to isomorphism. -/
theorem tambaraYamagami_exists_unique_simple (d : TambaraYamagami.Datum k A) :
    ∃ M : (TambaraYamagami.TY d).1,
      (tambaraYamagami d).component (Multiplicative.ofAdd 1) M ∧ Simple M ∧
        ∀ N : (TambaraYamagami.TY d).1,
          (tambaraYamagami d).component (Multiplicative.ofAdd 1) N → Simple N →
            Nonempty (N ≅ M) := by
  obtain ⟨-, M, -, -, hM, -⟩ := TambaraYamagami.exists_simples_grading d
  exact ⟨M, hM⟩

/-- The grading of `TY(A, χ, τ)` is faithful. -/
theorem tambaraYamagami_isFaithful (d : TambaraYamagami.Datum k A) :
    (tambaraYamagami d).grading.IsFaithful := by
  intro g
  obtain ⟨s, rfl⟩ : ∃ s : Option A, TambaraYamagami.degree s = g := by
    by_cases h : g = 1
    · exact ⟨some 1, h.symm⟩
    · refine ⟨none, ?_⟩
      change Multiplicative.ofAdd (1 : ZMod 2) = g
      revert g
      decide
  have := TambaraYamagami.simple_X d s
  exact ⟨(TambaraYamagami.realization d).X s,
    (TambaraYamagami.grading_component_X_iff d s _).2 rfl, Simple.not_isZero _⟩

end TambaraYamagami

section RestrictScalars

/-- A tensor category over the complex numbers is not a graded tensor category over the real
numbers, whatever the group and the grading: over the real numbers it is not a tensor category,
because the imaginary unit is an endomorphism of the unit object that is not a real scalar. -/
theorem isEmpty_real_of_complex (G : Type w) [Group G] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsTensor ℂ C] :
    IsEmpty (@GradedTensorCategory ℝ _ G _ C _ _ (Linear.restrictScalars ℝ ℂ C) _) := by
  let : Linear ℝ C := Linear.restrictScalars ℝ ℂ C
  refine ⟨fun T => ?_⟩
  obtain ⟨r, hr⟩ := T.isTensor.unit_end.2 (algebraMap ℂ (End (𝟙_ C)) Complex.I)
  have h := (IsTensor.unit_end (k := ℂ) (C := C)).1
    ((Linear.algebraMap_end_restrictScalars ℝ ℂ C (𝟙_ C) r).symm.trans hr)
  simpa using congrArg Complex.im h

/-- The complex vector spaces of finite dimension, with the real numbers acting as scalars, are
not a graded tensor category over the real numbers for any grading by the group with two
elements: the imaginary unit is an endomorphism of the line that is not a real scalar. -/
theorem isEmpty_real_fgModuleCat_complex :
    IsEmpty (GradedTensorCategory ℝ ℤˣ (FGModuleCat.{0} ℂ)) :=
  have := fgModuleCat_isTensor (k := ℂ)
  isEmpty_real_of_complex ℤˣ (FGModuleCat.{0} ℂ)

end RestrictScalars

end TensorCat.GradedTensorCategory
