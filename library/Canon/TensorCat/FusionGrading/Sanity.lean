/-
Tests for gradings of fusion categories by degrees of the simple objects.
-/
import Canon.TensorCat.FusionGrading
import Canon.TensorCat.Graded
import Canon.TensorCat.Subcategory
import Canon.CategoryTheory.Monoidal.Fusion.TensorFunctor
import Canon.Lemmas.TensorCat.FPdimComparison
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.GradingFPdim
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleClassSubcategory
import Canon.Lemmas.TensorCat.SubcategoryGrading
import Canon.Lemmas.TensorCat.WeaklyIntegralGrading
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TambaraYamagami.ModelGrading
import Canon.Lemmas.Grothendieck.PerronValues

/-!
# Tests for gradings of fusion categories

* Properties: the unit object has degree `1`; the degrees of a simple object and of a dual
  of it are inverse to each other.
* Link: a grading in the sense of degrees is the same as a grading in the sense of a
  decomposition, `TensorCat.Grading`: the component of degree `g` consists of the direct sums
  of simple objects of degree `g`, and the two passages are inverse to each other.
  The trivial component is a fusion subcategory; the grading is faithful in the sense of the
  decomposition exactly when the degree is onto, and trivial exactly when every degree is `1`.
* Link: the second description in the library,
  `CategoryTheory.MonoidalCategory.FusionGrading`, has the same gradings.
* Examples: the trivial grading; the grading of `Vec_G^ω` by `G`, in which the simple object
  of degree `g` has degree `g`; the grading of a Tambara–Yamagami category by a group with
  two elements.
* Non-examples: a constant function with a value other than `1` is not a grading; the
  vector spaces have only the trivial grading; for a group that is not commutative the
  inverse of the degree is not a grading of `Vec_G`.
-/

namespace TensorCat.FusionGradingSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w' v u

section General

variable (k : Type w) [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k in
/-- In a fusion category a simple object with a non-zero morphism to an object is a direct
summand of it. -/
theorem nonempty_retract_of_hom_ne_zero {Z W : C} [Simple Z] (f : Z ⟶ W) (hf : f ≠ 0) :
    Nonempty (Retract Z W) := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k W
  have hex : ∃ i, f ≫ e.hom ≫ b.π i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hf
    have h0 : f ≫ e.hom = 0 := by
      rw [← Category.comp_id (f ≫ e.hom), ← IsBilimit.total hb, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Category.assoc, Category.assoc f, hcon i, zero_comp]
    rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, h0, zero_comp]
  obtain ⟨i, hi⟩ := hex
  have := hS i
  have : IsIso (f ≫ e.hom ≫ b.π i) := isIso_of_hom_simple hi
  exact ⟨⟨f, e.hom ≫ b.π i ≫ inv (f ≫ e.hom ≫ b.π i), by
    rw [← Category.assoc, ← Category.assoc, Category.assoc f, IsIso.hom_inv_id]⟩⟩

variable {k}

/-- Property. The degree of a simple object with a non-zero morphism to `X ⊗ Y`, for simple
objects `X` and `Y`, is the product of the degrees of `X` and `Y`. -/
theorem deg_eq_mul_of_hom_ne_zero (γ : FusionGrading k G C) {X Y Z : C} [Simple X] [Simple Y]
    [Simple Z] (f : Z ⟶ X ⊗ Y) (hf : f ≠ 0) :
    γ.deg (SimpleClass.mk Z) = γ.deg (SimpleClass.mk X) * γ.deg (SimpleClass.mk Y) :=
  γ.deg_eq_mul X Y Z (nonempty_retract_of_hom_ne_zero k f hf)

/-- Property. The unit object has degree `1`. -/
theorem deg_unit (γ : FusionGrading k G C) : γ.deg (SimpleClass.unit k C) = 1 := by
  have := IsFusion.simple_unit k C
  have h := γ.deg_eq_mul (𝟙_ C) (𝟙_ C) (𝟙_ C) ⟨⟨(λ_ (𝟙_ C)).inv, (λ_ (𝟙_ C)).hom, by simp⟩⟩
  exact (mul_eq_left.mp h.symm)

/-- Property. The degrees of a simple object `X` and of a dual `Y` of `X` are inverse to
each other: the unit object is a direct summand of `X ⊗ Y`. -/
theorem deg_mul_deg_of_exactPairing (γ : FusionGrading k G C) (X Y : C) [Simple X] [Simple Y]
    [ExactPairing X Y] : γ.deg (SimpleClass.mk X) * γ.deg (SimpleClass.mk Y) = 1 := by
  have := IsFusion.simple_unit k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hη : η_ X Y ≠ 0 := by
    intro h0
    apply id_nonzero X
    have hz := ExactPairing.evaluation_coevaluation X Y
    rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hz
    have h1 : (λ_ X).hom ≫ (ρ_ X).inv = 0 := hz.symm
    have h2 : 𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
    rw [h2, h1, zero_comp, comp_zero]
  have h := deg_eq_mul_of_hom_ne_zero γ (η_ X Y) hη
  rw [← h]
  exact deg_unit γ

/-- The decomposition defined by a grading in the sense of degrees: the objects of degree `g`
are those all of whose simple summands have degree `g`. -/
noncomputable def toGrading (γ : FusionGrading k G C) : Grading G C :=
  Grading.ofSimpleClassDegree k γ.deg fun x y z h => by
    have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h)
    obtain ⟨f, hf⟩ := exists_ne (0 : z.out ⟶ x.out ⊗ y.out)
    have h' := deg_eq_mul_of_hom_ne_zero γ f hf
    rwa [SimpleClass.mk_out, SimpleClass.mk_out, SimpleClass.mk_out] at h'

/-- Link. In the decomposition defined by a grading in the sense of degrees, a simple object
is homogeneous of degree `g` exactly when its degree is `g`. -/
theorem toGrading_component_iff (γ : FusionGrading k G C) (g : G) (X : C) [Simple X] :
    (toGrading γ).component g X ↔ γ.deg (SimpleClass.mk X) = g := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  have h1 : (toGrading γ).component g (SimpleClass.mk X).out ↔
      γ.deg (SimpleClass.mk X) = g :=
    ofSimpleClasses_out_iff k {a | γ.deg a = g} (SimpleClass.mk X)
  exact ⟨fun h => h1.1 ((toGrading γ).of_iso e.symm h), fun h => (toGrading γ).of_iso e (h1.2 h)⟩

/-- Link. In the decomposition defined by a grading in the sense of degrees, an object is
homogeneous of degree `g` exactly when every simple object with a non-zero morphism to it has
degree `g`. -/
theorem toGrading_component_iff_forall (γ : FusionGrading k G C) (g : G) (W : C) :
    (toGrading γ).component g W ↔
      ∀ (Z : C) [Simple Z] (f : Z ⟶ W), f ≠ 0 → γ.deg (SimpleClass.mk Z) = g := by
  constructor
  · intro h Z _ f hf
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso Z
    refine h (SimpleClass.mk Z) ⟨e.hom ≫ f, fun h0 => hf ?_⟩
    rw [← Category.id_comp f, ← e.inv_hom_id, Category.assoc, h0, comp_zero]
  · rintro h a ⟨f, hf⟩
    have := h a.out f hf
    rwa [SimpleClass.mk_out] at this

/-- Link. The component of degree `g` is the full additive subcategory generated by the simple
objects of degree `g`: an object is homogeneous of degree `g` exactly when it is a direct sum
of finitely many simple objects of degree `g`. -/
theorem toGrading_component_iff_exists_bicone (γ : FusionGrading k G C) (g : G) (W : C) :
    (toGrading γ).component g W ↔
      ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
        (∀ i, ∃ _ : Simple (S i), γ.deg (SimpleClass.mk (S i)) = g) ∧
          Nonempty b.IsBilimit ∧ Nonempty (W ≅ b.pt) := by
  constructor
  · intro h
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k W
    refine ⟨n, S, b, fun i => ⟨hS i, ?_⟩, ⟨hb⟩, ⟨e⟩⟩
    have := hS i
    refine (toGrading_component_iff_forall γ g W).1 h (S i) (b.ι i ≫ e.inv) fun h0 =>
      id_nonzero (S i) ?_
    have h1 : (b.ι i ≫ e.inv) ≫ e.hom ≫ b.π i = 𝟙 (S i) := by simp
    rw [← h1, h0, zero_comp]
  · rintro ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩
    refine (toGrading γ).of_iso e.symm ((toGrading γ).biproduct_mem g b hb fun i => ?_)
    obtain ⟨_, hi⟩ := hS i
    exact (toGrading_component_iff γ g (S i)).2 hi

variable (k)

/-- The grading in the sense of degrees defined by a decomposition: the degree of a simple
object is the degree of which it is homogeneous. -/
noncomputable def ofGrading (δ : Grading G C) : FusionGrading k G C :=
  have := IsLocallyFinite.hasKernels k C
  { deg := fun a => (δ.exists_component_of_simple a.out).choose
    deg_eq_mul := fun X Y Z _ _ _ ⟨r⟩ => by
      obtain ⟨eX⟩ := SimpleClass.nonempty_out_mk_iso X
      obtain ⟨eY⟩ := SimpleClass.nonempty_out_mk_iso Y
      obtain ⟨eZ⟩ := SimpleClass.nonempty_out_mk_iso Z
      have hX := δ.of_iso eX (δ.exists_component_of_simple (SimpleClass.mk X).out).choose_spec
      have hY := δ.of_iso eY (δ.exists_component_of_simple (SimpleClass.mk Y).out).choose_spec
      have hZ := δ.of_iso eZ (δ.exists_component_of_simple (SimpleClass.mk Z).out).choose_spec
      refine δ.eq_of_hom_ne_zero hZ (δ.tensor_mem hX hY) (f := r.i) fun h0 => id_nonzero Z ?_
      rw [← r.retract, h0, zero_comp] }

/-- Link. In the grading in the sense of degrees defined by a decomposition, a simple object
has degree `g` exactly when it is homogeneous of degree `g`. -/
theorem ofGrading_deg_iff (δ : Grading G C) (X : C) [Simple X] (g : G) :
    (ofGrading k δ).deg (SimpleClass.mk X) = g ↔ δ.component g X := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  have hX : δ.component ((ofGrading k δ).deg (SimpleClass.mk X)) X :=
    δ.of_iso e (δ.exists_component_of_simple (SimpleClass.mk X).out).choose_spec
  constructor
  · rintro rfl
    exact hX
  · intro h
    exact δ.eq_of_hom_ne_zero hX h (id_nonzero X)

variable {k}

/-- Link. Passing from a grading in the sense of degrees to its decomposition and back gives
the same degrees. -/
theorem ofGrading_toGrading (γ : FusionGrading k G C) :
    (ofGrading k (toGrading γ)).deg = γ.deg := by
  funext a
  have h := (ofGrading_deg_iff k (toGrading γ) a.out (γ.deg a)).2
    ((toGrading_component_iff γ (γ.deg a) a.out).2 (by rw [SimpleClass.mk_out]))
  rwa [SimpleClass.mk_out] at h

/-- Link. Passing from a decomposition to its grading in the sense of degrees and back gives
the same homogeneous objects: a grading of a fusion category in the sense of a decomposition
is determined by the degrees of the simple objects. -/
theorem toGrading_ofGrading (δ : Grading G C) (g : G) (W : C) :
    (toGrading (ofGrading k δ)).component g W ↔ δ.component g W := by
  have := IsLocallyFinite.hasKernels k C
  rw [toGrading_component_iff_forall]
  constructor
  · intro h
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k W
    refine δ.of_iso e.symm (δ.biproduct_mem g b hb fun i => ?_)
    have := hS i
    refine (ofGrading_deg_iff k δ (S i) g).1 (h (S i) (b.ι i ≫ e.inv) fun h0 => id_nonzero (S i) ?_)
    have h1 : (b.ι i ≫ e.inv) ≫ e.hom ≫ b.π i = 𝟙 (S i) := by simp
    rw [← h1, h0, zero_comp]
  · intro h Z _ f hf
    rw [ofGrading_deg_iff]
    obtain ⟨g', hg'⟩ := δ.exists_component_of_simple Z
    rwa [← δ.eq_of_hom_ne_zero hg' h hf]

/-- Property. The trivial component of a grading, which consists of the objects all of whose
simple summands are of degree `1`, is a fusion subcategory. -/
theorem isFusionSubcategory_toGrading_component_one (γ : FusionGrading k G C) :
    IsFusionSubcategory k ((toGrading γ).component 1) :=
  { of_retract := fun r h => (toGrading γ).of_retract r.i r.r r.retract h
    prop_biprod := fun b hb hX hY => (toGrading γ).binaryBicone_mem 1 b hb hX hY }

/-- Link. The degree is onto the group exactly when the decomposition is faithful, that is
when every component has a non-zero object. -/
theorem deg_surjective_iff_isFaithful (γ : FusionGrading k G C) :
    Function.Surjective γ.deg ↔ (toGrading γ).IsFaithful := by
  have hdeg : ∀ a, (toGrading γ).component (γ.deg a) a.out := fun a =>
    (toGrading_component_iff γ (γ.deg a) a.out).2 (by rw [SimpleClass.mk_out])
  constructor
  · intro h g
    obtain ⟨a, rfl⟩ := h g
    exact ⟨a.out, hdeg a, Simple.not_isZero _⟩
  · intro h g
    exact (toGrading γ).exists_simpleClass_of_isFaithful k h hdeg g

/-- Link. Every simple object has degree `1` exactly when the trivial component is the whole
category. -/
theorem deg_eq_one_iff_component_one (γ : FusionGrading k G C) :
    (∀ a, γ.deg a = 1) ↔ ∀ X : C, (toGrading γ).component 1 X := by
  constructor
  · intro h X
    rw [toGrading_component_iff_forall]
    intro Z _ f _
    exact h _
  · intro h a
    have := (toGrading_component_iff γ 1 a.out).1 (h a.out)
    rwa [SimpleClass.mk_out] at this

end General

section Trivial

variable (k : Type w) [Field k] (G : Type w') [Group G] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- Example. The trivial grading of a fusion category by a group: every simple object has
degree `1`. -/
def trivial : FusionGrading k G C where
  deg _ := 1
  deg_eq_mul _ _ _ _ _ _ _ := (mul_one 1).symm

/-- The trivial grading has trivial component the whole category. -/
theorem trivial_component_one (X : C) : (toGrading (trivial k G C)).component 1 X :=
  (deg_eq_one_iff_component_one (trivial k G C)).1 (fun _ => rfl) X

/-- The trivial grading by a group with more than one element is not faithful: its degree is
not onto. -/
theorem trivial_not_surjective [Nontrivial G] : ¬ Function.Surjective (trivial k G C).deg := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  intro h
  obtain ⟨a, ha⟩ := h g
  exact hg ha.symm

variable {k G C}

/-- Non-example. A constant function on the classes of simple objects with a value other
than `1` is not the degree of a grading. -/
theorem deg_ne_const (γ : FusionGrading k G C) {g : G} (hg : g ≠ 1) : γ.deg ≠ fun _ => g :=
  fun h => hg (by rw [← deg_unit γ, h])

end Trivial

section Vec

attribute [local instance] fgModuleCat_isFusion in
/-- Non-example. The category of finite-dimensional vector spaces has only the trivial
grading: in every grading by every group its simple objects have degree `1`. -/
theorem deg_eq_one_fgModuleCat (k : Type u) [Field k] {G : Type w'} [Group G]
    (γ : FusionGrading k G (FGModuleCat.{u} k)) (a : SimpleClass (FGModuleCat.{u} k)) :
    γ.deg a = 1 := by
  have := GrothendieckRing.subsingleton_simpleClass_fgModuleCat k
  rw [Subsingleton.elim a (SimpleClass.unit k (FGModuleCat.{u} k))]
  exact deg_unit γ

end Vec

section VecG

variable (k : Type u) [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- Example. The category `Vec_G^ω` of finite-dimensional `G`-graded vector spaces with
associativity constraint twisted by a 3-cocycle `ω` is graded by `G`: the simple object `δ_g`
of degree `g` has degree `g`. -/
theorem exists_fusionGrading_vecG :
    ∃ γ : FusionGrading k G (VecG k ω),
      ∀ g : G, γ.deg (SimpleClass.mk (VecG.single k ω g)) = g :=
  ⟨ofGrading k (VecG.gradingOfHom (MonoidHom.id G)), fun g =>
    (ofGrading_deg_iff k (VecG.gradingOfHom (MonoidHom.id G)) (VecG.single k ω g) g).2
      (VecG.fibre_single (MonoidHom.id G) g)⟩

variable {k ω}

/-- Property. A grading of `Vec_G^ω` in which `δ_g` has degree `g` is faithful: its degree is
a bijection from the classes of simple objects to `G`. -/
theorem deg_bijective_vecG (γ : FusionGrading k G (VecG k ω))
    (h : ∀ g : G, γ.deg (SimpleClass.mk (VecG.single k ω g)) = g) :
    Function.Bijective γ.deg := by
  have hγ : γ.deg = (VecG.simpleClassEquiv k ω).symm := by
    funext a
    obtain ⟨g, rfl⟩ := (VecG.simpleClassEquiv k ω).surjective a
    rw [Equiv.symm_apply_apply, VecG.simpleClassEquiv_apply, h]
  rw [hγ]
  exact (VecG.simpleClassEquiv k ω).symm.bijective

/-- Property. In every grading of `Vec_G^ω` by a group the degree is multiplicative on the
simple objects: the degree of `δ_{gh}` is the product of the degrees of `δ_g` and `δ_h`. -/
theorem deg_single_mul {Z : Type w'} [Group Z] (γ : FusionGrading k Z (VecG k ω)) (g h : G) :
    γ.deg (SimpleClass.mk (VecG.single k ω (g * h))) =
      γ.deg (SimpleClass.mk (VecG.single k ω g)) * γ.deg (SimpleClass.mk (VecG.single k ω h)) := by
  obtain ⟨e⟩ := VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) g h
  exact γ.deg_eq_mul _ _ _ ⟨⟨e.inv, e.hom, e.inv_hom_id⟩⟩

/-- Non-example. For a group that is not commutative, the inverse of the degree is not a
grading of `Vec_G^ω`: no grading gives every `δ_g` the degree `g⁻¹`. -/
theorem not_deg_single_inv (γ : FusionGrading k G (VecG k ω)) {g h : G} (hgh : g * h ≠ h * g) :
    ¬ ∀ x : G, γ.deg (SimpleClass.mk (VecG.single k ω x)) = x⁻¹ := by
  intro hγ
  have h1 := deg_single_mul γ g h
  rw [hγ, hγ, hγ, mul_inv_rev] at h1
  exact hgh (inv_injective (by rw [mul_inv_rev, mul_inv_rev, h1]))

end VecG

section TY

open TambaraYamagami

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

attribute [local instance] TambaraYamagami.isFusion in
/-- Example. A Tambara–Yamagami category, with simple objects `a` for the elements of a
finite commutative group and one more simple object `m`, is graded by a group with two
elements: the objects `a` have degree `1` and `m` has the other degree; the degree is onto. -/
theorem exists_fusionGrading_TY (d : Datum k A) :
    ∃ γ : FusionGrading k (Multiplicative (ZMod 2)) (TY d).1,
      (∀ a : A, γ.deg (@SimpleClass.mk _ _ _ ((realization d).X (some a))
        (simple_X d (some a))) = 1) ∧
      γ.deg (@SimpleClass.mk _ _ _ ((realization d).X none) (simple_X d none)) =
        Multiplicative.ofAdd 1 ∧
      Function.Surjective γ.deg := by
  have h1 : ∀ a : A, (ofGrading k (grading d)).deg (@SimpleClass.mk _ _ _
      ((realization d).X (some a)) (simple_X d (some a))) = 1 := fun a =>
    (@ofGrading_deg_iff k _ _ _ _ _ _ _ _ _ (grading d) _ (simple_X d (some a)) 1).2
      (grading_component_one_X d a)
  have h2 : (ofGrading k (grading d)).deg (@SimpleClass.mk _ _ _
      ((realization d).X none) (simple_X d none)) = Multiplicative.ofAdd 1 :=
    (@ofGrading_deg_iff k _ _ _ _ _ _ _ _ _ (grading d) _ (simple_X d none) _).2
      (grading_component_X_none d)
  refine ⟨ofGrading k (grading d), h1, h2, fun g => ?_⟩
  induction g using Multiplicative.rec with
  | _ x =>
    fin_cases x
    · exact ⟨_, h1 1⟩
    · exact ⟨_, h2⟩

end TY

section Older

variable (k : Type w) [Field k] (G : Type w') [Group G] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- Link to the second description in the library. There is a bijection between the two
types of isomorphism classes of simple objects, with isomorphic representatives, under which
the degrees of the gradings `CategoryTheory.MonoidalCategory.FusionGrading` of a fusion
category are exactly the degrees of its gradings `TensorCat.FusionGrading`. -/
theorem exists_equiv_simpleClass_fusionGrading :
    ∃ e : CategoryTheory.SimpleClass C ≃ SimpleClass C,
      (∀ i : CategoryTheory.SimpleClass C, Nonempty ((e i).out ≅ i.1.out)) ∧
      (∀ γ : CategoryTheory.MonoidalCategory.FusionGrading G C,
        ∃ γ' : FusionGrading k G C, ∀ i, γ'.deg (e i) = γ.deg i) ∧
      (∀ γ' : FusionGrading k G C,
        ∃ γ : CategoryTheory.MonoidalCategory.FusionGrading G C, ∀ i, γ.deg i = γ'.deg (e i)) := by
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_simpleClass (C := C)
  have hiso : ∀ (X : C) [Simple X], Nonempty ((e.symm (SimpleClass.mk X)).1.out ≅ X) := by
    intro X _
    obtain ⟨φ⟩ := he (e.symm (SimpleClass.mk X))
    rw [Equiv.apply_symm_apply] at φ
    obtain ⟨ψ⟩ := SimpleClass.nonempty_out_mk_iso X
    exact ⟨φ.symm ≪≫ ψ⟩
  refine ⟨e, he, fun γ => ?_, fun γ' => ?_⟩
  · refine ⟨⟨fun a => γ.deg (e.symm a), fun X Y Z _ _ _ ⟨r⟩ => ?_⟩, fun i =>
      congrArg γ.deg (e.symm_apply_apply i)⟩
    obtain ⟨φX⟩ := hiso X
    obtain ⟨φY⟩ := hiso Y
    obtain ⟨φZ⟩ := hiso Z
    refine γ.deg_mul _ _ _ ⟨⟨φZ.hom ≫ r.i ≫ (φX.inv ⊗ₘ φY.inv),
      (φX.hom ⊗ₘ φY.hom) ≫ r.r ≫ φZ.inv, ?_⟩⟩
    rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc, φX.inv_hom_id,
      φY.inv_hom_id, tensorHom_id, id_whiskerRight, Category.id_comp, r.retract_assoc,
      φZ.hom_inv_id]
  · refine ⟨⟨fun i => γ'.deg (e i), fun X Y Z ⟨r⟩ => ?_⟩, fun i => rfl⟩
    have hX := X.2
    have hY := Y.2
    have hZ := Z.2
    have hmk : ∀ i : CategoryTheory.SimpleClass C,
        @SimpleClass.mk C _ _ i.1.out i.2 = e i := fun i => by
      have := i.2
      rw [← SimpleClass.mk_out (e i)]
      exact ((SimpleClass.mk_eq_mk_iff _ _).2 (he i)).symm
    have h := γ'.deg_eq_mul X.1.out Y.1.out Z.1.out ⟨r⟩
    rwa [hmk, hmk, hmk] at h

end Older

end TensorCat.FusionGradingSanity
