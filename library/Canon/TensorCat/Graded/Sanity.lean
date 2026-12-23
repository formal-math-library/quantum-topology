/-
Tests for gradings of tensor categories by groups.
-/
import Canon.TensorCat.Graded
import Canon.Lemmas.TensorCat.GradedFamily
import Canon.Lemmas.TensorCat.GradedFamilyExamples
import Canon.Lemmas.TensorCat.RepParity
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.TensorCat.TensorCategory
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Simple
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for gradings of tensor categories

* Real examples: the representations of the group with two elements, graded by parity
  (`parityGrading`, faithful, with the vector spaces as component of degree `1`); the
  skeletal pointed category of any group `G`, graded by `G` (`pointedGrading`); every
  category with additive tensor product, graded by any group in degree `1` alone
  (`trivialGrading`, not faithful when the group is not trivial).
* Failures: vector spaces have no faithful grading by a non-trivial group; no grading of the
  representations of the group with two elements has the odd ones in degree `1`; the objects
  of the pointed category of a non-commutative group cannot be given the inverse degrees.
* Properties: components contain the zero objects and are closed under direct summands,
  subobjects and quotients, and under the kernels and cokernels of `C`; in an abelian
  category each component is an abelian category whose inclusion is exact; an object of
  two degrees is zero; simple objects are homogeneous; the component of degree `1` is a
  monoidal subcategory and acts on every component; with an additive tensor product the
  laws on the unit object, on isomorphisms, on kernels and on cokernels follow from the
  others.
* Tensor categories: there the gradings are exactly the decompositions into abelian
  subcategories compatible with the tensor product (`exists_grading_iff_decomposition`); for a
  finite group the laws of a decomposition say that `∏ C_g ⥤ C` is an equivalence
  (`isEquivalence_sumFunctor_iff`); duals have inverse degrees; two gradings have a common
  refinement; the graded vector spaces of any group are graded by it, and their gradings are
  the homomorphisms out of it.
-/

-- inhabitant: Grading parityGradingRat

namespace TensorCat.GradedSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ZeroObject

universe w' w v₁ u₁ u

section Properties

variable {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C]

/-- The zero objects are homogeneous of every degree. -/
theorem component_of_isZero (γ : Grading G C) (g : G) {X : C} (hX : IsZero X) :
    γ.component g X :=
  GradedFamily.of_isZero γ.component γ.biproduct_mem g hX

/-- An object isomorphic to an object of degree `g` has degree `g`. -/
theorem component_of_iso (γ : Grading G C) {g : G} {X Y : C} (e : X ≅ Y)
    (hX : γ.component g X) : γ.component g Y :=
  GradedFamily.of_iso γ.component γ.biproduct_mem e hX

/-- An object that is homogeneous of two different degrees is a zero object. -/
theorem isZero_of_component_of_component (γ : Grading G C) {g h : G} (hgh : g ≠ h) {X : C}
    (hg : γ.component g X) (hh : γ.component h X) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (γ.eq_zero_of_ne hgh hg hh (𝟙 X))

/-- A non-zero homogeneous object has only one degree. -/
theorem degree_unique (γ : Grading G C) {g h : G} {X : C} (hX : ¬ IsZero X)
    (hg : γ.component g X) (hh : γ.component h X) : g = h := by
  by_contra hgh
  exact hX (isZero_of_component_of_component γ hgh hg hh)

/-- A direct summand of an object of degree `g` has degree `g`. -/
theorem component_of_retract (γ : Grading G C) {g : G} {X A : C} (i : A ⟶ X) (r : X ⟶ A)
    (hir : i ≫ r = 𝟙 A) (hX : γ.component g X) : γ.component g A :=
  GradedFamily.of_retract γ.component γ.biproduct_mem γ.eq_zero_of_ne γ.exists_decomposition
    i r hir hX

/-- A subobject of an object of degree `g` has degree `g`: each component is closed under
kernels. -/
theorem component_of_mono (γ : Grading G C) {g : G} {X A : C} (m : A ⟶ X) [Mono m]
    (hX : γ.component g X) : γ.component g A := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition A
  refine component_of_iso γ e.symm (γ.biproduct_mem g b hb fun i => ?_)
  by_cases hi : d i = g
  · exact hi ▸ hY i
  · refine component_of_isZero γ g ((IsZero.iff_id_eq_zero _).2 ?_)
    have h0 : (b.ι i ≫ e.inv) ≫ m = 0 := γ.eq_zero_of_ne hi (hY i) hX _
    have h1 : b.ι i ≫ e.inv = 0 := by rw [← cancel_mono m, h0, zero_comp]
    have h2 : b.ι i = 0 := by rw [← cancel_mono e.inv, h1, zero_comp]
    rw [← bicone_ι_π_self b i, h2, zero_comp]

/-- A quotient of an object of degree `g` has degree `g`: each component is closed under
cokernels. -/
theorem component_of_epi (γ : Grading G C) {g : G} {X B : C} (p : X ⟶ B) [Epi p]
    (hX : γ.component g X) : γ.component g B := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition B
  refine component_of_iso γ e.symm (γ.biproduct_mem g b hb fun i => ?_)
  by_cases hi : d i = g
  · exact hi ▸ hY i
  · refine component_of_isZero γ g ((IsZero.iff_id_eq_zero _).2 ?_)
    have h0 : p ≫ e.hom ≫ b.π i = 0 := γ.eq_zero_of_ne (Ne.symm hi) hX (hY i) _
    have h1 : e.hom ≫ b.π i = 0 := by rw [← cancel_epi p, h0, comp_zero]
    have h2 : b.π i = 0 := by rw [← cancel_epi e.hom, h1, comp_zero]
    rw [← bicone_ι_π_self b i, h2, comp_zero]

/-- The kernel of a morphism between objects of degree `g` has degree `g`. -/
theorem component_kernel (γ : Grading G C) {g : G} {X Y : C} (f : X ⟶ Y) [HasKernel f]
    (hX : γ.component g X) : γ.component g (kernel f) :=
  component_of_mono γ (kernel.ι f) hX

/-- The cokernel of a morphism between objects of degree `g` has degree `g`. -/
theorem component_cokernel (γ : Grading G C) {g : G} {X Y : C} (f : X ⟶ Y) [HasCokernel f]
    (hY : γ.component g Y) : γ.component g (cokernel f) :=
  component_of_epi γ (cokernel.π f) hY

/-- The point of any limit cone of a kernel diagram between objects of degree `g` has degree
`g`, and likewise for cokernels: the closure laws in the form of Mathlib. -/
theorem component_of_isLimit_kernelFork (γ : Grading G C) {g : G} {X Y : C} {f : X ⟶ Y}
    (c : KernelFork f) (hc : IsLimit c) (hX : γ.component g X) (hY : γ.component g Y) :
    γ.component g c.pt :=
  haveI := γ.isClosedUnderKernels g
  (γ.component g).prop_of_isLimit_kernelFork hc hX hY

/-- In a graded category the tensor product with an object is additive on morphisms. -/
theorem whiskerLeft_add (γ : Grading G C) (X : C) {Y Z : C} (f g : Y ⟶ Z) :
    X ◁ (f + g) = X ◁ f + X ◁ g :=
  haveI := γ.monoidalPreadditive
  MonoidalPreadditive.whiskerLeft_add f g

/-- The component of degree `1` contains the unit object and is closed under tensor
products. -/
theorem isMonoidal_component_one (γ : Grading G C) : (γ.component 1).IsMonoidal :=
  inferInstance

/-- When the tensor product is additive, the laws on the unit object, on isomorphisms, on
kernels and on cokernels are no restriction: a family of classes of objects with the four
other laws is the family of components of a grading. -/
theorem exists_grading_of_family [MonoidalPreadditive C] (P : G → ObjectProperty C)
    (htensor : ∀ {g h : G} {X Y : C}, P g X → P h Y → P (g * h) (X ⊗ Y))
    (horth : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    (hdec : ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
      (∀ i, P (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt) :
    ∃ γ : Grading G C, γ.component = P :=
  ⟨{ component := P
     tensor_mem := htensor
     eq_zero_of_ne := horth
     unit_mem := GradedFamily.unit_mem P htensor hsum horth hdec
     exists_decomposition := hdec
     biproduct_mem := hsum
     isClosedUnderIsomorphisms := GradedFamily.isClosedUnderIsomorphisms P hsum
     isClosedUnderKernels := GradedFamily.isClosedUnderKernels P hsum horth hdec
     isClosedUnderCokernels := GradedFamily.isClosedUnderCokernels P hsum horth hdec
     monoidalPreadditive := inferInstance }, rfl⟩

/-- The component of degree `1` acts on every component from the left. -/
theorem component_one_tensor (γ : Grading G C) {g : G} {X Y : C} (hX : γ.component 1 X)
    (hY : γ.component g Y) : γ.component g (X ⊗ Y) := by
  have h := γ.tensor_mem hX hY
  rwa [one_mul] at h

/-- The component of degree `1` acts on every component from the right. -/
theorem component_tensor_one (γ : Grading G C) {g : G} {X Y : C} (hX : γ.component g X)
    (hY : γ.component 1 Y) : γ.component g (X ⊗ Y) := by
  have h := γ.tensor_mem hX hY
  rwa [mul_one] at h

/-- The tensor product of an object of degree `g` with one of degree `g⁻¹` has degree `1`. -/
theorem component_tensor_inv (γ : Grading G C) {g : G} {X Y : C} (hX : γ.component g X)
    (hY : γ.component g⁻¹ Y) : γ.component 1 (X ⊗ Y) := by
  have h := γ.tensor_mem hX hY
  rwa [mul_inv_cancel] at h

/-- Every non-zero object receives a non-zero morphism from a non-zero homogeneous object. -/
theorem exists_component_hom_ne_zero (γ : Grading G C) {X : C} (hX : ¬ IsZero X) :
    ∃ (g : G) (Y : C) (f : Y ⟶ X), γ.component g Y ∧ f ≠ 0 := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  by_contra hcon
  push Not at hcon
  apply hX
  rw [IsZero.iff_id_eq_zero, ← cancel_epi e.inv, ← cancel_mono e.hom]
  have hι : ∀ i, b.ι i = 0 := by
    intro i
    have h := hcon (d i) (Y i) (b.ι i ≫ e.inv) (hY i)
    rw [← cancel_mono e.inv, h, zero_comp]
  have htot := IsBilimit.total hb
  simp only [hι, comp_zero, Finset.sum_const_zero] at htot
  simp [← htot]

/-- A simple object is homogeneous. -/
theorem exists_component_of_simple (γ : Grading G C) (X : C) [Simple X] :
    ∃ g : G, γ.component g X := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  by_contra hcon
  push Not at hcon
  have hι : ∀ i, b.ι i = 0 := by
    intro i
    by_contra hi
    have hmono : Mono (b.ι i ≫ e.inv) := by
      have : Mono (b.ι i) := mono_of_mono_fac (bicone_ι_π_self b i)
      exact mono_comp _ _
    have hne : b.ι i ≫ e.inv ≠ 0 := by
      intro h
      apply hi
      rw [← cancel_mono e.inv, h, zero_comp]
    have hiso : IsIso (b.ι i ≫ e.inv) := (Simple.mono_isIso_iff_nonzero _).2 hne
    exact hcon (d i) (component_of_iso γ (asIso (b.ι i ≫ e.inv)) (hY i))
  have htot := IsBilimit.total hb
  simp only [hι, comp_zero, Finset.sum_const_zero] at htot
  apply id_nonzero X
  rw [← cancel_epi e.inv, ← cancel_mono e.hom]
  simp [← htot]

end Properties

section Abelian

variable {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C] [Abelian C] [MonoidalCategory C]

/-- In an abelian category each component of a grading is an abelian subcategory: the full
subcategory on the objects of degree `g` is an abelian category, and its inclusion is exact,
that is it preserves finite limits and finite colimits. -/
theorem exists_abelian_component (γ : Grading G C) (g : G) :
    ∃ _ : Abelian (γ.component g).FullSubcategory,
      PreservesFiniteLimits (γ.component g).ι ∧
        PreservesFiniteColimits (γ.component g).ι := by
  have := γ.isClosedUnderIsomorphisms g
  have := γ.isClosedUnderKernels g
  have := γ.isClosedUnderCokernels g
  have : (γ.component g).ContainsZero := GradedFamily.containsZero _ γ.biproduct_mem g
  have : (γ.component g).IsClosedUnderFiniteProducts :=
    GradedFamily.isClosedUnderFiniteProducts _ γ.biproduct_mem g
  have hk := (γ.component g).preservesKernels_ι
  have hc := (γ.component g).preservesCokernels_ι
  exact ⟨inferInstance, Functor.preservesFiniteLimits_of_preservesKernels _,
    Functor.preservesFiniteColimits_of_preservesCokernels _⟩

end Abelian

section Trivial

variable (G : Type w) [Group G] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- Every monoidal preadditive category with additive tensor product is graded by any
group: all objects in degree `1`, only the zero objects in the other degrees. -/
def trivialGrading : Grading G C where
  component := GradedFamily.trivialFamily G C
  tensor_mem := GradedFamily.trivialFamily_tensor_mem
  eq_zero_of_ne := GradedFamily.trivialFamily_eq_zero_of_ne
  unit_mem := GradedFamily.trivialFamily_unit_mem
  exists_decomposition := GradedFamily.trivialFamily_exists_decomposition
  biproduct_mem := GradedFamily.trivialFamily_biproduct_mem
  isClosedUnderIsomorphisms :=
    GradedFamily.isClosedUnderIsomorphisms _ GradedFamily.trivialFamily_biproduct_mem
  isClosedUnderKernels :=
    GradedFamily.isClosedUnderKernels _ GradedFamily.trivialFamily_biproduct_mem
      GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
  isClosedUnderCokernels :=
    GradedFamily.isClosedUnderCokernels _ GradedFamily.trivialFamily_biproduct_mem
      GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
  monoidalPreadditive := inferInstance

/-- In the grading concentrated in degree `1`, every object has degree `1`. -/
theorem trivialGrading_component_one (X : C) : (trivialGrading G C).component 1 X :=
  Or.inl rfl

/-- In the grading concentrated in degree `1`, only the zero objects have another degree. -/
theorem trivialGrading_component_iff {g : G} (hg : g ≠ 1) (X : C) :
    (trivialGrading G C).component g X ↔ IsZero X :=
  ⟨fun h => h.resolve_left hg, Or.inr⟩

/-- The grading concentrated in degree `1` is not faithful when the group is not trivial. -/
theorem trivialGrading_not_isFaithful [Nontrivial G] : ¬ (trivialGrading G C).IsFaithful := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨X, hX, hX0⟩ := h g
  exact hX0 (hX.resolve_left hg)

/-- The grading concentrated in degree `1` is faithful for the trivial group, as soon as the
category has a non-zero object. -/
theorem trivialGrading_isFaithful_of_subsingleton [Subsingleton G] {X : C} (hX : ¬ IsZero X) :
    (trivialGrading G C).IsFaithful :=
  fun g => ⟨X, Or.inl (Subsingleton.elim g 1), hX⟩

end Trivial

section Parity

variable (k : Type u) [Field k]

/-- When `2 ≠ 0` in `k`, the representations of the group with two elements are graded by
that group: the even representations in degree `1`, the odd ones in degree `-1`. -/
def parityGrading (h2 : (2 : k) ≠ 0) : Grading ℤˣ (FDRep k ℤˣ) where
  component := RepParity.parity k
  tensor_mem := RepParity.parity_tensor
  eq_zero_of_ne := RepParity.hom_eq_zero_of_parity_ne h2
  unit_mem := RepParity.parity_unit
  exists_decomposition := RepParity.exists_parity_decomposition h2
  biproduct_mem := fun _ _ _ b hb hY => RepParity.parity_of_bicone b hb hY
  isClosedUnderIsomorphisms :=
    GradedFamily.isClosedUnderIsomorphisms _ fun _ _ _ b hb hY => RepParity.parity_of_bicone b hb hY
  isClosedUnderKernels :=
    GradedFamily.isClosedUnderKernels _ (fun _ _ _ b hb hY => RepParity.parity_of_bicone b hb hY)
      (RepParity.hom_eq_zero_of_parity_ne h2) (RepParity.exists_parity_decomposition h2)
  isClosedUnderCokernels :=
    GradedFamily.isClosedUnderCokernels _ (fun _ _ _ b hb hY => RepParity.parity_of_bicone b hb hY)
      (RepParity.hom_eq_zero_of_parity_ne h2) (RepParity.exists_parity_decomposition h2)
  monoidalPreadditive := inferInstance

/-- A representation has degree `u` for the parity grading exactly when the non-trivial
element `-1` of the group acts on it as the scalar `u`. -/
theorem parityGrading_component_iff (h2 : (2 : k) ≠ 0) (u : ℤˣ) (V : FDRep k ℤˣ) :
    (parityGrading k h2).component u V ↔ ∀ v : V, V.ρ (-1) v = (((u : ℤ) : k)) • v :=
  Iff.rfl

/-- The parity grading of the rational representations of the group with two elements. -/
def parityGradingRat : Grading ℤˣ (FDRep ℚ ℤˣ) := parityGrading ℚ two_ne_zero

/-- The parity grading is faithful: the unit and the sign representation are non-zero. -/
theorem parityGrading_isFaithful (h2 : (2 : k) ≠ 0) : (parityGrading k h2).IsFaithful :=
  fun u => RepParity.exists_parity_not_isZero k u

/-- The unit representation is not odd. -/
theorem not_parityGrading_component_neg_one_unit (h2 : (2 : k) ≠ 0) :
    ¬ (parityGrading k h2).component (-1) (𝟙_ (FDRep k ℤˣ)) := by
  intro h
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  exact RepParity.not_isZero_unit k
    (isZero_of_component_of_component (parityGrading k h2) hne RepParity.parity_unit h)

/-- The tensor square of an odd representation is even. -/
theorem parityGrading_tensor_self (h2 : (2 : k) ≠ 0) {X : FDRep k ℤˣ}
    (hX : (parityGrading k h2).component (-1) X) :
    (parityGrading k h2).component 1 (X ⊗ X) :=
  component_tensor_inv (parityGrading k h2) hX hX

/-- The component of degree `1` of the parity grading, the even representations, is tensor
equivalent to the vector spaces. -/
theorem isTensorEquivalent_vec_parityGrading_component_one (h2 : (2 : k) ≠ 0) :
    IsTensorEquivalent k (FGModuleCat.{u} k) ((parityGrading k h2).component 1).FullSubcategory :=
  RepParity.isTensorEquivalent_vec_even k

/-- No grading of the representations of the group with two elements has the odd
representations in degree `1`: the unit representation is even and not zero. -/
theorem not_component_one_eq_odd (h2 : (2 : k) ≠ 0) (γ : Grading ℤˣ (FDRep k ℤˣ)) :
    γ.component 1 ≠ RepParity.parity k (-1) := by
  intro h
  have h1 : RepParity.parity k (-1) (𝟙_ (FDRep k ℤˣ)) := h ▸ γ.unit_mem
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  exact RepParity.not_isZero_unit k ((IsZero.iff_id_eq_zero _).2
    (RepParity.hom_eq_zero_of_parity_ne h2 hne RepParity.parity_unit h1 (𝟙 _)))

end Parity

section Vec

variable (k : Type u) [Field k]

/-- The vector spaces have no faithful grading by a non-trivial group: every non-zero space
maps non-trivially to the unit object, which has degree `1`. -/
theorem not_isFaithful_fgModuleCat (G : Type w) [Group G] [Nontrivial G]
    (γ : Grading G (FGModuleCat.{u} k)) : ¬ γ.IsFaithful := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨X, hX, hX0⟩ := h g
  have h1 : ¬ IsZero (𝟙_ (FGModuleCat.{u} k)) := by
    rw [fgModuleCat_isZero_iff_finrank]
    exact (Module.finrank_self k).trans_ne one_ne_zero
  obtain ⟨f, hf⟩ := RepParity.exists_hom_ne_zero_of_not_isZero hX0 h1
  exact hf (γ.eq_zero_of_ne hg hX γ.unit_mem f)

end Vec

section Pointed

variable (k : Type w) [CommRing k] [Nontrivial k] (G : Type u) [Group G]

/-- The skeletal pointed category of a group `G` is graded by `G`: the object of label `g`
has degree `g`. -/
def pointedGrading : Grading G (PointedSkel k G) where
  component := GradedFamily.pointedFamily k G
  tensor_mem := GradedFamily.pointedFamily_tensor_mem
  eq_zero_of_ne := GradedFamily.pointedFamily_eq_zero_of_ne
  unit_mem := GradedFamily.pointedFamily_unit_mem
  exists_decomposition := GradedFamily.pointedFamily_exists_decomposition
  biproduct_mem := GradedFamily.pointedFamily_biproduct_mem
  isClosedUnderIsomorphisms :=
    GradedFamily.isClosedUnderIsomorphisms _ GradedFamily.pointedFamily_biproduct_mem
  isClosedUnderKernels :=
    GradedFamily.isClosedUnderKernels _ GradedFamily.pointedFamily_biproduct_mem
      GradedFamily.pointedFamily_eq_zero_of_ne GradedFamily.pointedFamily_exists_decomposition
  isClosedUnderCokernels :=
    GradedFamily.isClosedUnderCokernels _ GradedFamily.pointedFamily_biproduct_mem
      GradedFamily.pointedFamily_eq_zero_of_ne GradedFamily.pointedFamily_exists_decomposition
  monoidalPreadditive := inferInstance

/-- An object of the pointed category has degree `g` exactly when its label is `g`. -/
theorem pointedGrading_component_iff (g : G) (X : PointedSkel k G) :
    (pointedGrading k G).component g X ↔ X.as = g :=
  Iff.rfl

/-- The grading of the pointed category of `G` by `G` is faithful. -/
theorem pointedGrading_isFaithful : (pointedGrading k G).IsFaithful :=
  fun g => ⟨⟨g⟩, rfl, PointedSkel.not_isZero _⟩

/-- In a grading of the pointed category of the permutations of three letters, the objects
cannot have the inverses of their labels as degrees: degrees multiply in the order of the
tensor product, and the group is not commutative. -/
theorem not_component_inv_perm (γ : Grading (Equiv.Perm (Fin 3))
    (PointedSkel ℚ (Equiv.Perm (Fin 3)))) :
    ¬ ∀ g : Equiv.Perm (Fin 3), γ.component g⁻¹ ⟨g⟩ := by
  intro h
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h1 : γ.component (a⁻¹ * b⁻¹) (⟨a⟩ ⊗ ⟨b⟩ : PointedSkel ℚ (Equiv.Perm (Fin 3))) :=
    γ.tensor_mem (h a) (h b)
  have h2 : γ.component (a * b)⁻¹ (⟨a⟩ ⊗ ⟨b⟩ : PointedSkel ℚ (Equiv.Perm (Fin 3))) := h (a * b)
  have hne : a⁻¹ * b⁻¹ ≠ (a * b)⁻¹ := by decide
  exact PointedSkel.not_isZero _ (isZero_of_component_of_component γ hne h1 h2)

end Pointed

section Faithful

variable {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C]

/-- Every grading by the trivial group is faithful as soon as the category has a non-zero
object: that object has degree `1`, the only degree. -/
theorem isFaithful_of_subsingleton [Subsingleton G] (γ : Grading G C) {X : C}
    (hX : ¬ IsZero X) : γ.IsFaithful := by
  intro g
  obtain ⟨n, g', Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  exact ⟨b.pt, γ.biproduct_mem g b hb fun i => by rw [Subsingleton.elim g (g' i)]; exact hY i,
    fun h0 => hX (h0.of_iso e)⟩

/-- A faithful grading separates the degrees: for `g ≠ h` there are non-zero objects of
degrees `g` and `h`, without non-zero morphisms from the first to the second and not
isomorphic. So a category with a faithful grading by `G` has at least as many isomorphism
classes of non-zero objects as `G` has elements. -/
theorem exists_not_iso_of_isFaithful (γ : Grading G C) (hγ : γ.IsFaithful) {g h : G}
    (hgh : g ≠ h) :
    ∃ X Y : C, γ.component g X ∧ γ.component h Y ∧ ¬ IsZero X ∧ ¬ IsZero Y ∧
      (∀ f : X ⟶ Y, f = 0) ∧ IsEmpty (X ≅ Y) := by
  obtain ⟨X, hX, hX0⟩ := hγ g
  obtain ⟨Y, hY, hY0⟩ := hγ h
  refine ⟨X, Y, hX, hY, hX0, hY0, γ.eq_zero_of_ne hgh hX hY, ⟨fun e => hX0 ?_⟩⟩
  rw [IsZero.iff_id_eq_zero, ← e.hom_inv_id, γ.eq_zero_of_ne hgh hX hY e.hom, zero_comp]

/-- In a faithful grading different degrees have different components: a non-zero object of
degree `g` has no other degree. -/
theorem component_injective_of_isFaithful (γ : Grading G C) (hγ : γ.IsFaithful) :
    Function.Injective γ.component := by
  intro g h hgh
  by_contra hne
  obtain ⟨X, hX, hX0⟩ := hγ g
  exact hX0 (isZero_of_component_of_component γ hne hX (hgh ▸ hX))

end Faithful

section DirectSum

variable {G : Type w} {C : Type u₁} [Category.{v₁} C] [Preadditive C]

/-- The direct sum functor `∏ C_g ⥤ C` of a family of full subcategories indexed by a finite
set. -/
noncomputable def sumFunctor [Finite G] [HasFiniteBiproducts C] (P : G → ObjectProperty C) :
    (∀ g, (P g).FullSubcategory) ⥤ C where
  obj X := ⨁ fun g => (X g).obj
  map f := biproduct.map fun g => (f g).hom
  map_id X := by
    refine biproduct.hom_ext _ _ fun g => ?_
    simp
  map_comp f f' := by
    refine biproduct.hom_ext _ _ fun g => ?_
    simp

/-- For a finite set of degrees, the two laws of a decomposition, no morphisms between different
degrees and finite homogeneous decompositions, say exactly that `C` is the direct sum of the
components: the direct sum functor `∏ C_g ⥤ C` is an equivalence of categories. -/
theorem isEquivalence_sumFunctor_iff [Finite G] [HasFiniteBiproducts C]
    (P : G → ObjectProperty C)
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt) :
    (sumFunctor P).IsEquivalence ↔
      (∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0) ∧
      ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
        (∀ i, P (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  classical
  have hz : ∀ g, P g (0 : C) := fun g => GradedFamily.of_isZero P hsum g (isZero_zero C)
  constructor
  · intro hF
    refine ⟨fun {g h} hgh {X Y} hX hY f => ?_, fun X => ?_⟩
    · let X' : ∀ a, (P a).FullSubcategory := fun a =>
        if e : a = g then ⟨X, e ▸ hX⟩ else ⟨0, hz a⟩
      let Y' : ∀ a, (P a).FullSubcategory := fun a =>
        if e : a = h then ⟨Y, e ▸ hY⟩ else ⟨0, hz a⟩
      have eX : (X' g).obj = X := by simp [X']
      have eY : (Y' h).obj = Y := by simp [Y']
      obtain ⟨m, hm⟩ := (sumFunctor P).map_surjective (X := X') (Y := Y')
        (biproduct.π (fun a => (X' a).obj) g ≫ eqToHom eX ≫ f ≫ eqToHom eY.symm ≫
          biproduct.ι (fun a => (Y' a).obj) h)
      have h0 := congrArg (fun F => biproduct.ι (fun a => (X' a).obj) g ≫ F ≫
        biproduct.π (fun a => (Y' a).obj) h) hm
      simp [sumFunctor, biproduct.ι_π_ne_assoc _ hgh] at h0
      simpa using congrArg (fun q => eqToHom eX.symm ≫ q ≫ eqToHom eY) h0.symm
    · let n := Nat.card G
      let e : Fin n ≃ G := (Finite.equivFin G).symm
      let A := (sumFunctor P).objPreimage X
      exact ⟨n, e, fun i => (A (e i)).obj, biproduct.bicone _, fun i => (A (e i)).property,
        ⟨biproduct.isBilimit _⟩, ⟨((sumFunctor P).objObjPreimageIso X).symm ≪≫
          (biproduct.whiskerEquiv e fun _ => Iso.refl _).symm⟩⟩
  · rintro ⟨horth, hdec⟩
    have hfaith : (sumFunctor P).Faithful :=
      { map_injective := fun {A B} f f' hff' => by
          funext g
          refine ObjectProperty.hom_ext _ ?_
          have h0 := congrArg (fun F => biproduct.ι (fun a => (A a).obj) g ≫ F ≫
            biproduct.π (fun a => (B a).obj) g) hff'
          simpa [sumFunctor] using h0 }
    have hfull : (sumFunctor P).Full :=
      { map_surjective := fun {A B} F => by
          refine ⟨fun g => ObjectProperty.homMk
            (biproduct.ι (fun a => (A a).obj) g ≫ F ≫ biproduct.π (fun a => (B a).obj) g), ?_⟩
          refine biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun b => ?_
          simp only [sumFunctor, biproduct.ι_map, ObjectProperty.homMk_hom, Category.assoc]
          by_cases hab : a = b
          · subst hab
            simp only [biproduct.ι_π_self, Category.comp_id]
            exact (Category.assoc _ _ _).symm
          · rw [biproduct.ι_π_ne _ hab, comp_zero, comp_zero]
            exact (horth hab (A a).property (B b).property _).symm }
    have hsurj : (sumFunctor P).EssSurj :=
      { mem_essImage := fun X => by
          obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := hdec X
          refine ⟨fun g => ⟨⨁ fun i : {i // d i = g} => Y i, ?_⟩, ⟨?_⟩⟩
          · refine GradedFamily.of_iso P hsum (biproduct.whiskerEquiv
              (Fintype.equivFin {i // d i = g}).symm fun _ => Iso.refl _) ?_
            refine hsum g (biproduct.bicone _) (biproduct.isBilimit _) fun i => ?_
            have hi := hY ((Fintype.equivFin {i // d i = g}).symm i).1
            rwa [((Fintype.equivFin {i // d i = g}).symm i).2] at hi
          · exact biproductBiproductIso (fun g => {i // d i = g}) (fun _ i => Y i) ≪≫
              biproduct.whiskerEquiv (Equiv.sigmaFiberEquiv d) (fun _ => Iso.refl _) ≪≫
              (biproduct.uniqueUpToIso Y hb).symm ≪≫ e.symm }
    exact { faithful := hfaith, full := hfull, essSurj := hsurj }

end DirectSum

section TensorCategory

variable (k : Type w') [Field k] {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- On a tensor category the gradings are exactly the decompositions of the source: a family
of full subcategories is the family of components of a grading as soon as each is an abelian
subcategory (abelian, replete, with exact inclusion), the tensor product maps degrees `g`,
`h` to `g * h`, and the category is the direct sum of the family. -/
theorem exists_grading_iff_decomposition [hT : IsTensor k C] (P : G → ObjectProperty C) :
    (∃ γ : Grading G C, γ.component = P) ↔
      (∀ g, (P g).IsClosedUnderIsomorphisms ∧ ∃ _ : Abelian (P g).FullSubcategory,
        PreservesFiniteLimits (P g).ι ∧ PreservesFiniteColimits (P g).ι) ∧
      (∀ {g h : G} {X Y : C}, P g X → P h Y → P (g * h) (X ⊗ Y)) ∧
      (∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0) ∧
      (∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
        (∀ i, P (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) := by
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨fun g => ⟨γ.isClosedUnderIsomorphisms g, ?_⟩, γ.tensor_mem, γ.eq_zero_of_ne,
      γ.exists_decomposition⟩
    obtain ⟨a, ha⟩ := hT.abelian
    subst ha
    exact exists_abelian_component γ g
  · rintro ⟨hP, htensor, horth, hdec⟩
    have := hT.monoidalPreadditiveB
    refine exists_grading_of_family P htensor horth hdec fun g n Y b hb hY => ?_
    obtain ⟨hiso, _, hlim, -⟩ := hP g
    let Y' : Fin n → (P g).FullSubcategory := fun i => ⟨Y i, hY i⟩
    have : HasProduct Y := ⟨⟨⟨b.toCone, hb.isLimit⟩⟩⟩
    have : HasProduct fun i => (P g).ι.obj (Y' i) := this
    exact (P g).prop_of_iso
      (PreservesProduct.iso (P g).ι Y' ≪≫
        (hb.isLimit.conePointUniqueUpToIso (limit.isLimit (Discrete.functor Y))).symm)
      (∏ᶜ Y').property

/-- A tensor category in the sense of `IsTensorCategory` has an additive tensor product, so
that every group grades it trivially: the setting of a grading contains all tensor categories. -/
theorem exists_grading_of_isTensorCategory (hC : IsTensorCategory k C) :
    ∃ γ : Grading G C, γ.component 1 = ⊤ := by
  have := hC.1.monoidalPreadditiveB
  exact ⟨trivialGrading G C, funext fun X => eq_true (trivialGrading_component_one G C X)⟩

end TensorCategory

section Rigid

variable {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C]

/-- A right dual of an object of degree `g` has degree `g⁻¹`; in particular the component of
degree `1` is closed under right duals. -/
theorem component_right_dual (γ : Grading G C) {g : G} {X Y : C} [ExactPairing X Y]
    (hX : γ.component g X) : γ.component g⁻¹ Y := by
  classical
  obtain ⟨n, d, W, b, hW, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition Y
  refine component_of_iso γ e.symm (γ.biproduct_mem _ b hb fun i => ?_)
  by_cases hi : d i = g⁻¹
  · exact hi ▸ hW i
  · refine component_of_isZero γ _ ((IsZero.iff_id_eq_zero _).2 ?_)
    have hne : d i * g ≠ 1 := fun h => hi (eq_inv_of_mul_eq_one_left h)
    have hs : Subsingleton (W i ⊗ X ⟶ 𝟙_ C) := ⟨fun f f' =>
      (γ.eq_zero_of_ne hne (γ.tensor_mem (hW i) hX) γ.unit_mem f).trans
        (γ.eq_zero_of_ne hne (γ.tensor_mem (hW i) hX) γ.unit_mem f').symm⟩
    have := (tensorRightHomEquiv (W i) X Y (𝟙_ C)).symm.subsingleton
    have h1 : b.ι i ≫ e.inv ≫ (λ_ Y).inv = 0 := Subsingleton.elim _ _
    have h2 : b.ι i = 0 := by
      rw [← cancel_mono (e.inv ≫ (λ_ Y).inv), h1, zero_comp]
    rw [← bicone_ι_π_self b i, h2, zero_comp]

/-- A left dual of an object of degree `g` has degree `g⁻¹`. -/
theorem component_left_dual (γ : Grading G C) {g : G} {X Y : C} [ExactPairing X Y]
    (hY : γ.component g Y) : γ.component g⁻¹ X := by
  classical
  obtain ⟨n, d, W, b, hW, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  refine component_of_iso γ e.symm (γ.biproduct_mem _ b hb fun i => ?_)
  by_cases hi : d i = g⁻¹
  · exact hi ▸ hW i
  · refine component_of_isZero γ _ ((IsZero.iff_id_eq_zero _).2 ?_)
    have hne : g * d i ≠ 1 := fun h => hi (eq_inv_of_mul_eq_one_right h)
    have hs : Subsingleton (Y ⊗ W i ⟶ 𝟙_ C) := ⟨fun f f' =>
      (γ.eq_zero_of_ne hne (γ.tensor_mem hY (hW i)) γ.unit_mem f).trans
        (γ.eq_zero_of_ne hne (γ.tensor_mem hY (hW i)) γ.unit_mem f').symm⟩
    have := (tensorLeftHomEquiv (W i) X Y (𝟙_ C)).symm.subsingleton
    have h1 : b.ι i ≫ e.inv ≫ (ρ_ X).inv = 0 := Subsingleton.elim _ _
    have h2 : b.ι i = 0 := by
      rw [← cancel_mono (e.inv ≫ (ρ_ X).inv), h1, zero_comp]
    rw [← bicone_ι_π_self b i, h2, zero_comp]

/-- A grading is trivial, that is the component of degree `1` is the whole category, exactly
when the other components contain zero objects only. -/
theorem component_one_eq_top_iff (γ : Grading G C) :
    γ.component 1 = ⊤ ↔ ∀ g ≠ 1, ∀ X, γ.component g X → IsZero X := by
  classical
  constructor
  · intro h g hg X hX
    exact isZero_of_component_of_component γ hg hX (by rw [h]; trivial)
  · intro h
    refine funext fun X => eq_true ?_
    obtain ⟨n, d, W, b, hW, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
    refine component_of_iso γ e.symm (γ.biproduct_mem _ b hb fun i => ?_)
    by_cases hi : d i = 1
    · exact hi ▸ hW i
    · exact component_of_isZero γ 1 (h _ hi _ (hW i))

/-- Two gradings have a common refinement: the objects homogeneous for both form a grading by
the product of the two groups. -/
theorem exists_common_refinement {H : Type w'} [Group H] [HasFiniteBiproducts C]
    (γ : Grading G C) (δ : Grading H C) :
    ∃ ε : Grading (G × H) C, ∀ (g : G) (h : H) (X : C),
      ε.component (g, h) X ↔ γ.component g X ∧ δ.component h X := by
  classical
  have := γ.monoidalPreadditive
  let P : G × H → ObjectProperty C := fun p X => γ.component p.1 X ∧ δ.component p.2 X
  obtain ⟨ε, hε⟩ := exists_grading_of_family P
    (fun hX hY => ⟨γ.tensor_mem hX.1 hY.1, δ.tensor_mem hX.2 hY.2⟩)
    (fun {p q} hpq {X Y} hX hY f => by
      by_cases h1 : p.1 = q.1
      · exact δ.eq_zero_of_ne (fun h2 => hpq (Prod.ext h1 h2)) hX.2 hY.2 f
      · exact γ.eq_zero_of_ne h1 hX.1 hY.1 f)
    (fun X => by
      obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
      choose m c Z b' hZ hb' e' using fun i => δ.exists_decomposition (Y i)
      let iY : ∀ i, Y i ≅ ⨁ Z i := fun i =>
        (e' i).some ≪≫ biproduct.uniqueUpToIso (Z i) (hb' i).some
      let s : Fin (Fintype.card (Σ i, Fin (m i))) ≃ Σ i, Fin (m i) := (Fintype.equivFin _).symm
      refine ⟨_, fun a => (d (s a).1, c (s a).1 (s a).2), fun a => Z (s a).1 (s a).2,
        biproduct.bicone _, fun a => ⟨?_, hZ _ _⟩, ⟨biproduct.isBilimit _⟩, ⟨?_⟩⟩
      · exact component_of_retract γ (biproduct.ι (Z (s a).1) (s a).2 ≫ (iY (s a).1).inv)
          ((iY (s a).1).hom ≫ biproduct.π (Z (s a).1) (s a).2) (by simp) (hY _)
      · exact e ≪≫ biproduct.uniqueUpToIso Y hb ≪≫ biproduct.mapIso iY ≪≫
          biproductBiproductIso (fun i => Fin (m i)) Z ≪≫
          (biproduct.whiskerEquiv s fun _ => Iso.refl _).symm)
    (fun p _ _ b hb hY => ⟨γ.biproduct_mem p.1 b hb fun i => (hY i).1,
      δ.biproduct_mem p.2 b hb fun i => (hY i).2⟩)
  exact ⟨ε, fun g h X => by rw [hε]⟩

end Rigid

section GradedVectorSpaces

variable (k : Type u) [Field k] (G : Type w) [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ) (Z : Type w') [Group Z]

/-- The source's kind of example, for every group `G`, commutative or not: the graded vector
spaces `Vec_G^ω` are a tensor category with a faithful grading by `G`, the degree. -/
theorem exists_faithful_grading_vecG :
    IsTensor k (VecG k ω) ∧ ∃ γ : Grading G (VecG k ω), γ.IsFaithful ∧
      ∀ g : G, γ.component g (VecG.single k ω g) :=
  ⟨VecG.isTensor, VecG.gradingOfHom (MonoidHom.id G),
    (VecG.gradingOfHom_isFaithful_iff _).2 fun g => ⟨g, rfl⟩,
    fun g => VecG.fibre_single (MonoidHom.id G) g⟩

/-- The gradings of `Vec_G^ω` by a group `Z` are those of the homomorphisms `φ : G →* Z`,
each from one `φ`: they are the gradings of its Grothendieck ring, the group ring of `G`, and
`G` is its universal grading group. -/
theorem existsUnique_hom_of_grading_vecG (γ : Grading Z (VecG k ω)) :
    ∃! φ : G →* Z, ∀ (z : Z) (X : VecG k ω), γ.component z X ↔ ∀ i : X.ι, φ (X.deg i) = z := by
  refine ⟨VecG.degHom γ, VecG.component_iff_degHom γ, fun φ hφ => ?_⟩
  ext g
  exact (VecG.degOfGrading_eq γ ((hφ (φ g) (VecG.single k ω g)).2 fun _ => rfl)).symm

/-- Every homomorphism from `G` to `Z` gives a grading of `Vec_G^ω`, which is faithful exactly
when the homomorphism is surjective. -/
theorem exists_grading_vecG_of_hom (φ : G →* Z) :
    ∃ γ : Grading Z (VecG k ω), (∀ (z : Z) (X : VecG k ω),
      γ.component z X ↔ ∀ i : X.ι, φ (X.deg i) = z) ∧ (γ.IsFaithful ↔ Function.Surjective φ) :=
  ⟨VecG.gradingOfHom φ, VecG.gradingOfHom_component φ, VecG.gradingOfHom_isFaithful_iff φ⟩

end GradedVectorSpaces

/-- The parity classes are the components of a grading, though not every representation is
homogeneous: the sum of the two degrees is in neither. -/
theorem exists_grading_parity (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ γ : Grading ℤˣ (FDRep k ℤˣ), γ.component = RepParity.parity k :=
  ⟨parityGrading k h2, rfl⟩

end TensorCat.GradedSanity
