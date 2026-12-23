/-
Tests of `TensorCat.IsFaithfulExtension`.
-/
import Canon.TensorCat.FaithfulExtension
import Canon.TensorCat.Graded.Sanity
import Canon.Lemmas.FusionMat.InvertibleLabels
import Canon.Lemmas.TambaraYamagami.ModelGrading
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.GradingFPdim
import Canon.Lemmas.TensorCat.GradingSupport
import Canon.Lemmas.TensorCat.GradingTransport
import Canon.Lemmas.TensorCat.PointedSkelProductExtension
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.VecG.Comap
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tests of extensions by a group with faithful grading

* The grading is part of the datum: two different gradings of the pointed category of a
  product of two groups with two elements each make it an extension, with the same trivial
  component up to tensor equivalence. Of two faithful gradings of one category by the same
  group only one need make it an extension of a given category.
* The representations of the group with two elements are an extension of the vector spaces
  by that group, through the parity grading; the pointed category of a group `G` is a
  `G`-extension of its trivial component.
* The vector spaces are not an extension of anything by a non-trivial group, although their
  grading concentrated in degree `1`, which is not faithful, has the vector spaces themselves
  as its trivial component.
* An extension by the trivial group is a category tensor equivalent to the category that is
  extended.
* An extension is transported along tensor equivalences of both categories, and it has
  at least as many non-zero objects, pairwise not isomorphic, as the group has elements.
* The grading of an extension is compatible with duals: a dual of an object of degree `g`
  has degree `g⁻¹`.
* An extension of a category other than the vector spaces: the pointed category of a product
  `G × N` of groups is an extension by `G` of the pointed category of `N`.
* An extension that is not pointed: the Tambara-Yamagami category of a finite abelian group
  `A` is an extension by the group with two elements of its part of degree `1`, which is
  pointed with the elements of `A` as its simple objects.
* An extension from every exact sequence of groups `1 → N → Γ → G → 1`: the pointed category
  of `Γ` is an extension by `G` of the pointed category of `N`; the sequence need not split,
  as for `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`.
* The same with an associator: the `Γ`-graded vector spaces twisted by a 3-cocycle `ω` are an
  extension by `G` of the `N`-graded vector spaces twisted by the restriction of `ω`, and
  they are an extension by a group in no other way.
* Dimensions: an extension of a fusion category `D` by a finite group `G` has
  Frobenius–Perron dimension `|G| * FPdim D`; so the two categories determine the order of
  the group, and a fusion category is not an extension of itself by a non-trivial group.
* Gradings that are not faithful: a fusion category graded by a finite group is an extension
  of the trivial component by the subgroup of the degrees that occur.
-/

namespace TensorCat.FaithfulExtensionSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w' w v₁ v₂ u₁ u₂ u

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {C' : Type u₁} [Category.{v₁} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {D' : Type u₂} [Category.{v₂} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']

/-- A category with a faithful grading by `G` is a `G`-extension of its trivial component. -/
theorem isFaithfulExtension_component_one (γ : Grading G C) (hγ : γ.IsFaithful) :
    IsFaithfulExtension k γ (γ.component 1).FullSubcategory :=
  ⟨hγ, IsTensorEquivalent.refl k _⟩

/-- Being a `G`-extension of `D` depends on `D` only up to tensor equivalence. -/
theorem isFaithfulExtension_of_isTensorEquivalent_right {γ : Grading G C}
    (h : IsFaithfulExtension k γ D) (e : IsTensorEquivalent k D' D) :
    IsFaithfulExtension k γ D' :=
  ⟨h.1, e.trans_left h.2⟩

/-- An extension of `D` is carried by a tensor equivalence to an extension of `D`, the grading
being the transported one. -/
theorem isFaithfulExtension_of_isTensorEquivalent_left {γ : Grading G C}
    (h : IsFaithfulExtension k γ D) (e : IsTensorEquivalent k C C') :
    ∃ γ' : Grading G C', IsFaithfulExtension k γ' D := by
  obtain ⟨hf, hγ⟩ := h
  obtain ⟨F, hM, hF, hE⟩ := e
  have := hF.additive
  have := hF.linear
  exact ⟨γ.map F, (γ.map_isFaithful_iff F).mpr hf,
    hγ.trans_right (γ.isTensorEquivalent_component_one_map (k := k) F)⟩

/-- An extension by the trivial group of a category with a non-zero object is a category
tensor equivalent to the category that is extended. -/
theorem isFaithfulExtension_iff_of_subsingleton [Subsingleton G] [MonoidalPreadditive C]
    {X : C} (hX : ¬ IsZero X) :
    (∃ γ : Grading G C, IsFaithfulExtension k γ D) ↔ IsTensorEquivalent k D C := by
  constructor
  · rintro ⟨γ, -, hγ⟩
    have hall : ∀ Y : C, γ.component 1 Y := fun Y => by
      obtain ⟨n, g, Z, b, hZ, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition Y
      exact GradedSanity.component_of_iso γ e.symm
        (γ.biproduct_mem 1 b hb fun i => by rw [Subsingleton.elim 1 (g i)]; exact hZ i)
    exact hγ.trans (SubcategoryLift.isTensorEquivalent (γ.component 1) (𝟭 C) hall
      fun Y _ => ⟨Y, ⟨Iso.refl _⟩⟩).symm
  · intro h
    exact ⟨GradedSanity.trivialGrading G C,
      GradedSanity.trivialGrading_isFaithful_of_subsingleton G C hX,
      h.trans_right (SubcategoryLift.isTensorEquivalent
        ((GradedSanity.trivialGrading G C).component 1) (𝟭 C) (fun _ => Or.inl rfl)
        fun Y _ => ⟨Y, ⟨Iso.refl _⟩⟩)⟩

/-- An extension by `G` has a non-zero object for each element of `G`, and these objects are
pairwise not isomorphic. -/
theorem exists_family_of_isFaithfulExtension {γ : Grading G C}
    (h : IsFaithfulExtension k γ D) :
    ∃ X : G → C, (∀ g, ¬ IsZero (X g)) ∧ ∀ g g', g ≠ g' → IsEmpty (X g ≅ X g') := by
  obtain ⟨hf, -⟩ := h
  choose X hX hX0 using hf
  exact ⟨X, hX0, fun g g' hgg' => ⟨fun e => hX0 g
    (GradedSanity.isZero_of_component_of_component γ hgg' (hX g)
      (GradedSanity.component_of_iso γ e.symm (hX g')))⟩⟩

/-- In a grading of a category with additive tensor product, a dual of an object of degree
`g` has degree `g⁻¹`. -/
theorem component_inv_of_exactPairing [MonoidalPreadditive C] (γ : Grading G C) {g : G}
    {X X' : C} [ExactPairing X X'] (hX : γ.component g X) : γ.component g⁻¹ X' := by
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X'
  refine GradedSanity.component_of_iso γ e.symm (γ.biproduct_mem g⁻¹ b hb fun i => ?_)
  by_cases hi : d i = g⁻¹
  · exact hi ▸ hY i
  · refine GradedSanity.component_of_isZero γ _ ?_
    have hdeg : d i * g ≠ 1 := fun h1 => hi (eq_inv_of_mul_eq_one_left h1)
    have h0 : ∀ f : Y i ⊗ X ⟶ 𝟙_ C, f = 0 :=
      γ.eq_zero_of_ne hdeg (γ.tensor_mem (hY i) hX) γ.unit_mem
    have hφ : ∀ φ : Y i ⟶ 𝟙_ C ⊗ X', φ = 0 := fun φ => by
      rw [← (tensorRightHomEquiv (Y i) X X' (𝟙_ C)).apply_symm_apply φ,
        h0 ((tensorRightHomEquiv (Y i) X X' (𝟙_ C)).symm φ)]
      simp [tensorRightHomEquiv]
    have hj : b.ι i ≫ e.inv = 0 := by
      have h2 := congrArg (fun ψ => ψ ≫ (λ_ X').hom) (hφ (b.ι i ≫ e.inv ≫ (λ_ X').inv))
      simpa using h2
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 (Y i) = (b.ι i ≫ e.inv) ≫ e.hom ≫ b.π i := by simp
      _ = 0 := by rw [hj, zero_comp]

/-- The grading of an extension is compatible with duals, and the trivial component contains
the unit object and the duals of its objects. -/
theorem component_dual_of_isFaithfulExtension [MonoidalPreadditive C] {γ : Grading G C}
    (_h : IsFaithfulExtension k γ D) :
    γ.component 1 (𝟙_ C) ∧
      (∀ (g : G) (X X' : C) [ExactPairing X X'], γ.component g X → γ.component g⁻¹ X') ∧
      ∀ (X X' : C) [ExactPairing X X'], γ.component 1 X → γ.component 1 X' :=
  ⟨γ.unit_mem, fun _ _ _ _ hX => component_inv_of_exactPairing γ hX,
    fun _ _ _ hX => by simpa using component_inv_of_exactPairing γ hX⟩

end General

section Examples

variable (k : Type u) [Field k]

/-- When `2 ≠ 0` in `k`, the representations of the group with two elements are an extension
of the vector spaces by that group: the parity grading is faithful and its trivial component
consists of the representations with trivial action. -/
theorem isFaithfulExtension_rep_vec (h2 : (2 : k) ≠ 0) :
    IsFaithfulExtension k (GradedSanity.parityGrading k h2) (FGModuleCat.{u} k) :=
  ⟨GradedSanity.parityGrading_isFaithful k h2,
    RepParity.isTensorEquivalent_vec_even k⟩

/-- The vector spaces are not an extension of any category by a non-trivial group. -/
theorem not_isFaithfulExtension_fgModuleCat (G : Type w) [Group G] [Nontrivial G]
    (γ : Grading G (FGModuleCat.{u} k))
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] :
    ¬ IsFaithfulExtension k γ D := by
  rintro ⟨hf, -⟩
  exact GradedSanity.not_isFaithful_fgModuleCat k G γ hf

/-- Faithfulness matters: the grading of the vector spaces by any group that is concentrated in
degree `1` has the vector spaces themselves as its trivial component, and yet the vector spaces
are not an extension of themselves by a non-trivial group. -/
theorem exists_grading_and_not_isFaithfulExtension (G : Type u) [Group G] [Nontrivial G] :
    (∃ γ : Grading G (FGModuleCat.{u} k),
        IsTensorEquivalent k (FGModuleCat.{u} k) (γ.component 1).FullSubcategory) ∧
      ∀ γ : Grading G (FGModuleCat.{u} k),
        ¬ IsFaithfulExtension k γ (FGModuleCat.{u} k) :=
  ⟨⟨GradedSanity.trivialGrading G (FGModuleCat.{u} k),
      SubcategoryLift.isTensorEquivalent
        ((GradedSanity.trivialGrading G (FGModuleCat.{u} k)).component 1) (𝟭 _)
        (fun _ => Or.inl rfl) fun Y _ => ⟨Y, ⟨Iso.refl _⟩⟩⟩,
    fun γ => not_isFaithfulExtension_fgModuleCat k G γ (FGModuleCat.{u} k)⟩

end Examples

/-- The rational representations of the group with two elements are an extension of the
rational vector spaces by that group. -/
theorem isFaithfulExtension_rep_vec_rat :
    ∃ γ : Grading ℤˣ (FDRep ℚ ℤˣ), IsFaithfulExtension ℚ γ (FGModuleCat.{0} ℚ) :=
  ⟨_, isFaithfulExtension_rep_vec ℚ two_ne_zero⟩

/-- No grading by the group with two elements, that with everything in degree `1` included,
makes the rational vector spaces an extension of themselves. -/
theorem not_isFaithfulExtension_vec_vec :
    ∀ γ : Grading ℤˣ (FGModuleCat.{0} ℚ), ¬ IsFaithfulExtension ℚ γ (FGModuleCat.{0} ℚ) :=
  have : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  fun γ => not_isFaithfulExtension_fgModuleCat ℚ ℤˣ γ (FGModuleCat.{0} ℚ)

/-- The pointed category of a group `G` over a field is a `G`-extension of its trivial
component, the full subcategory of the objects with label `1`. -/
theorem isFaithfulExtension_pointedSkel (k : Type w) [Field k] (G : Type u) [Group G] :
    IsFaithfulExtension k (GradedSanity.pointedGrading k G)
      ((GradedSanity.pointedGrading k G).component 1).FullSubcategory :=
  isFaithfulExtension_component_one _ (GradedSanity.pointedGrading_isFaithful k G)

section Product

/-- The pointed category of a product `G × N` of groups is an extension by `G` of the pointed
category of `N`, through the grading by the first factor of the label: the category of
`Γ`-graded vector spaces as an extension of the `N`-graded ones by `Γ / N`, for `Γ = G × N`. -/
theorem isFaithfulExtension_pointedSkel_prod (k : Type w) [Field k] (G N : Type u) [Group G]
    [Group N] : IsFaithfulExtension k (PointedSkel.productGrading k G N) (PointedSkel k N) :=
  ⟨PointedSkel.productGrading_isFaithful k G N,
    PointedSkel.isTensorEquivalent_productGrading_component_one k G N⟩

/-- The rational pointed category of the group `ℤˣ × ℤˣ` with four elements is an extension,
by the group `ℤˣ` with two elements, of the pointed category of `ℤˣ`. -/
theorem isFaithfulExtension_pointedSkel_four :
    IsFaithfulExtension ℚ (PointedSkel.productGrading ℚ ℤˣ ℤˣ) (PointedSkel ℚ ℤˣ) :=
  isFaithfulExtension_pointedSkel_prod ℚ ℤˣ ℤˣ

end Product

section TambaraYamagami

open TambaraYamagami

variable {k : Type w} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

/-- An extension that is not pointed. The Tambara-Yamagami category `TY(A, χ, τ)`, with the
simple objects `a` of the finite abelian group `A` and one more simple object `m`, is an
extension by the group with two elements of its part of degree `1`.  That part is pointed and
its simple objects are the objects `a`, each exactly once up to isomorphism, while `m` is a
simple object that is not of degree `1`, every simple object that is not of degree `1` is
isomorphic to `m`, and, when `A` has more than one element, `m` is not invertible. -/
theorem isFaithfulExtension_tambaraYamagami (d : Datum k A) :
    IsFaithfulExtension k (grading d) ((grading d).component 1).FullSubcategory ∧
      IsPointed ((grading d).component 1).FullSubcategory ∧
      (∀ X : (TY d).1, Simple X →
        ((grading d).component 1 X ↔ ∃ a, Nonempty (X ≅ (realization d).X (some a)))) ∧
      (∀ a b, Nonempty ((realization d).X (some a) ≅ (realization d).X (some b)) → a = b) ∧
      Simple ((realization d).X none) ∧ ¬ (grading d).component 1 ((realization d).X none) ∧
      (∀ N : (TY d).1, Simple N → ¬ (grading d).component 1 N →
        Nonempty (N ≅ (realization d).X none)) ∧
      (1 < Fintype.card A → ¬ IsInvertible ((realization d).X none)) := by
  refine ⟨⟨fun g => ?_, IsTensorEquivalent.refl k _⟩, isPointed_grading_one d,
    fun X hX => ⟨fun h => ?_, ?_⟩, fun a b h => ?_, simple_X d none, fun h => ?_,
    fun N hN h => ?_, not_isInvertible_X_none d⟩
  · obtain ⟨s, rfl⟩ : ∃ s : Option A, degree s = g := by
      by_cases h : g = 1
      · exact ⟨some 1, h.symm⟩
      · refine ⟨none, ?_⟩
        change Multiplicative.ofAdd (1 : ZMod 2) = g
        revert g
        decide
    have := simple_X d s
    exact ⟨(realization d).X s, (grading_component_X_iff d s _).2 rfl, Simple.not_isZero _⟩
  · obtain ⟨s, hdeg, ⟨φ⟩⟩ := exists_iso_X_of_simple_of_component d X h
    rcases s with _ | a
    · exact absurd hdeg ofAdd_one_ne_one
    · exact ⟨a, ⟨φ.symm⟩⟩
  · rintro ⟨a, ⟨φ⟩⟩
    exact (grading d).of_iso φ.symm (grading_component_one_X d a)
  · exact Option.some.inj ((realization d).eq_of_iso (some a) (some b) h)
  · exact ofAdd_one_ne_one ((grading_component_X_iff d none 1).1 h)
  · obtain ⟨s, ⟨φ⟩⟩ := exists_iso_X_of_simple d N
    rcases s with _ | a
    · exact ⟨φ.symm⟩
    · exact absurd ((grading d).of_iso φ (grading_component_one_X d a)) h

end TambaraYamagami

section ExactSequence

/-- For an exact sequence of groups `1 → N → Γ → G → 1`, given by an injective homomorphism
`ι`, a surjective homomorphism `π` and the equality of the image of `ι` with the kernel of
`π`, the pointed category of `Γ` is an extension by `G` of the pointed category of `N`: the
`Γ`-graded vector spaces as an extension of the `N`-graded ones by `G = Γ / N`.  The sequence
need not split. -/
theorem isFaithfulExtension_pointedSkel_of_exact (k : Type w) [Field k] {N Γ G : Type u}
    [Group N] [Group Γ] [Group G] (ι : N →* Γ) (π : Γ →* G) (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (hex : ι.range = π.ker) :
    IsFaithfulExtension k (PointedSkel.grading k π) (PointedSkel k N) := by
  have hfaithful : (PointedSkel.mapFunctor k ι).Faithful :=
    ⟨fun {X Y} {f g} h => PointedSkel.hom_ext
      (show ((PointedSkel.mapFunctor k ι).map f).1 = ((PointedSkel.mapFunctor k ι).map g).1 from
        congrArg Subtype.val h)⟩
  have hfull : (PointedSkel.mapFunctor k ι).Full :=
    ⟨fun {X Y} f => ⟨⟨f.1, fun h => f.2 (fun e => h (hι e))⟩, rfl⟩⟩
  refine ⟨fun g => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hπ g
    exact ⟨⟨x⟩, rfl, PointedSkel.not_isZero _⟩
  · refine SubcategoryLift.isTensorEquivalent ((PointedSkel.grading k π).component 1)
      (PointedSkel.mapFunctor k ι) (fun X => ?_) (fun Y hY => ?_)
    · exact MonoidHom.mem_ker.1 (hex ▸ MonoidHom.mem_range.2 ⟨X.as, rfl⟩)
    · obtain ⟨n, hn⟩ := MonoidHom.mem_range.1 (hex ▸ MonoidHom.mem_ker.2 hY : Y.as ∈ ι.range)
      exact ⟨⟨n⟩, ⟨PointedSkel.scalarIso hn 1⟩⟩

/-- An extension that does not split: the rational pointed category of the cyclic group of
order four is an extension, by the group with two elements, of the pointed category of the
group with two elements, through the sequence `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` of the doubling map
and the reduction modulo `2`. -/
theorem isFaithfulExtension_pointedSkel_cyclicFour :
    ∃ γ : Grading (Multiplicative (ZMod 2)) (PointedSkel ℚ (Multiplicative (ZMod 4))),
      IsFaithfulExtension ℚ γ (PointedSkel ℚ (Multiplicative (ZMod 2))) := by
  refine ⟨_, isFaithfulExtension_pointedSkel_of_exact ℚ
    (AddMonoidHom.toMultiplicative
      { toFun := fun x : ZMod 2 => (if x = 0 then 0 else 2 : ZMod 4)
        map_zero' := by decide
        map_add' := by decide })
    (AddMonoidHom.toMultiplicative
      { toFun := fun x : ZMod 4 => (if x = 0 ∨ x = 2 then 0 else 1 : ZMod 2)
        map_zero' := by decide
        map_add' := by decide }) ?_ ?_ ?_⟩
  · change Function.Injective fun x : ZMod 2 => (if x = 0 then 0 else 2 : ZMod 4)
    decide
  · change Function.Surjective fun x : ZMod 4 => (if x = 0 ∨ x = 2 then 0 else 1 : ZMod 2)
    decide
  · ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    revert x
    change ∀ x : ZMod 4, (∃ y : ZMod 2, (if y = 0 then 0 else 2 : ZMod 4) = x) ↔
      (if x = 0 ∨ x = 2 then 0 else 1 : ZMod 2) = 0
    decide

/-- The grading is part of the datum: the pointed category of `ℤˣ × ℤˣ` is an extension by
`ℤˣ` of the pointed category of `ℤˣ` in two different ways, through the two projections. -/
theorem exists_two_isFaithfulExtension :
    ∃ γ γ' : Grading ℤˣ (PointedSkel ℚ (ℤˣ × ℤˣ)),
      IsFaithfulExtension ℚ γ (PointedSkel ℚ ℤˣ) ∧ IsFaithfulExtension ℚ γ' (PointedSkel ℚ ℤˣ) ∧
      γ.component 1 ⟨((1 : ℤˣ), (-1 : ℤˣ))⟩ ∧ ¬ γ'.component 1 ⟨((1 : ℤˣ), (-1 : ℤˣ))⟩ := by
  refine ⟨PointedSkel.grading ℚ (MonoidHom.fst ℤˣ ℤˣ), PointedSkel.grading ℚ (MonoidHom.snd ℤˣ ℤˣ),
    isFaithfulExtension_pointedSkel_of_exact ℚ (MonoidHom.inr ℤˣ ℤˣ) _ (fun a b h => ?_)
      Prod.fst_surjective ?_,
    isFaithfulExtension_pointedSkel_of_exact ℚ (MonoidHom.inl ℤˣ ℤˣ) _ (fun a b h => ?_)
      Prod.snd_surjective ?_, rfl, fun h => (show ¬ ((-1 : ℤˣ) = 1) by decide) h⟩
  · exact congrArg Prod.snd h
  · ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    revert x
    decide
  · exact congrArg Prod.fst h
  · ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    revert x
    decide

/-- It is the trivial component of the given grading that counts, not that of any other: the
rational pointed category of `ℤ/2 × ℤ/4` has two faithful gradings by `ℤ/2`, through the first
factor and through the second factor modulo `2`, and only the first of them makes it an
extension of the pointed category of `ℤ/4`.  The trivial component of the second is the pointed
category of `ℤ/2 × ℤ/2`, where the square of every object is isomorphic to the unit. -/
theorem exists_isFaithful_and_not_isFaithfulExtension :
    ∃ γ γ' : Grading (Multiplicative (ZMod 2))
        (PointedSkel ℚ (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))),
      γ'.IsFaithful ∧ IsFaithfulExtension ℚ γ (PointedSkel ℚ (Multiplicative (ZMod 4))) ∧
        ¬ IsFaithfulExtension ℚ γ' (PointedSkel ℚ (Multiplicative (ZMod 4))) := by
  let π : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) := AddMonoidHom.toMultiplicative
    { toFun := fun x : ZMod 4 => (if x = 0 ∨ x = 2 then 0 else 1 : ZMod 2)
      map_zero' := by decide
      map_add' := by decide }
  refine ⟨_, PointedSkel.grading ℚ (π.comp (MonoidHom.snd _ _)), fun g => ?_,
    isFaithfulExtension_pointedSkel_prod ℚ _ _, fun h => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, π x = g := by
      revert g
      change ∀ g : ZMod 2, ∃ x : ZMod 4, (if x = 0 ∨ x = 2 then 0 else 1 : ZMod 2) = g
      decide
    exact ⟨⟨(1, x)⟩, rfl, PointedSkel.not_isZero _⟩
  · obtain ⟨F, hM, -, hE⟩ := h.2
    let X : PointedSkel ℚ (Multiplicative (ZMod 4)) := ⟨Multiplicative.ofAdd 1⟩
    have hsq : ∀ y : Multiplicative (ZMod 2) × Multiplicative (ZMod 4), π y.2 = 1 → y * y = 1 := by
      change ∀ y : ZMod 2 × ZMod 4, (if y.2 = 0 ∨ y.2 = 2 then 0 else 1 : ZMod 2) = 0 → y + y = 0
      decide
    have e : F.obj X ⊗ F.obj X ≅ 𝟙_ _ := ObjectProperty.isoMk _
      (PointedSkel.scalarIso (hsq _ (F.obj X).property) 1)
    have e' := F.preimageIso ((Functor.Monoidal.μIso F X X).symm ≪≫ e ≪≫ Functor.Monoidal.εIso F)
    exact (show ¬ (1 + 1 : ZMod 4) = 0 by decide) (PointedSkel.nonempty_iso_iff.1 ⟨e'⟩)

end ExactSequence

section Twisted

open groupCohomology

variable {k : Type u} [Field k] {Γ : Type v₁} [Group Γ] {G : Type w} [Group G]
  (ω : mulCocycles₃ Γ kˣ)

/-- The vector spaces graded by a group `Γ`, with associator twisted by a 3-cocycle `ω`, are
for every surjective homomorphism `φ` from `Γ` onto a group `G` an extension by `G` of the
vector spaces graded by the kernel of `φ`, with the restricted cocycle. -/
theorem isFaithfulExtension_vecG (φ : Γ →* G) (hφ : Function.Surjective φ) :
    IsFaithfulExtension k (VecG.gradingOfHom (ω := ω) φ)
      (VecG k (mulCocycles₃.comap φ.ker.subtype ω)) :=
  ⟨(VecG.gradingOfHom_isFaithful_iff φ).2 hφ,
    VecG.isTensorEquivalent_comap_ker φ ω⟩

/-- There is no other way: if the `Γ`-graded vector spaces with twisted associator are an
extension of a category `D` by a group `G`, then `G` is a quotient of `Γ` and `D` is tensor
equivalent to the vector spaces graded by the kernel, with the restricted cocycle. -/
theorem exists_hom_of_isFaithfulExtension_vecG
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {γ : Grading G (VecG k ω)} (h : IsFaithfulExtension k γ D) :
    ∃ ψ : Γ →* G, Function.Surjective ψ ∧
      IsTensorEquivalent k D (VecG k (mulCocycles₃.comap ψ.ker.subtype ω)) := by
  obtain ⟨hγ, e⟩ := h
  obtain ⟨ψ, hψ, e'⟩ := VecG.exists_hom_isTensorEquivalent_comap_ker ω γ
    (IsTensorEquivalent.refl k _)
  exact ⟨ψ, hψ hγ, e.trans e'⟩

/-- The twisted `Γ`-graded vector spaces are not an extension of any category by a finite
group with more elements than `Γ`. -/
theorem not_isFaithfulExtension_vecG_of_card_lt [Finite Γ] [Finite G]
    (hlt : Nat.card Γ < Nat.card G) (γ : Grading G (VecG k ω))
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] :
    ¬ IsFaithfulExtension k γ D := by
  intro h
  obtain ⟨ψ, hψ, -⟩ := exists_hom_of_isFaithfulExtension_vecG ω h
  exact absurd (Nat.card_le_card_of_surjective ψ hψ) (not_le.2 hlt)

end Twisted

section Dimension

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]

/-- The components of a faithful grading have the same dimension: an extension `C` of a
fusion category `D` by a finite group `G` has Frobenius–Perron dimension `|G| * FPdim D`. -/
theorem card_mul_FPdimCat_of_isFaithfulExtension {G : Type} [Group G] [Finite G]
    {γ : Grading G C} (h : IsFaithfulExtension k γ D) :
    (Nat.card G : ℝ) * FPdimCat k D = FPdimCat k C := by
  obtain ⟨hγ, e⟩ := h
  have : IsFusion k (γ.component 1).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
  rw [FPdimCat_eq_of_isTensorEquivalent k e]
  exact Grading.card_mul_FPdimCat_component_one k γ hγ

/-- The two categories determine the order of the group: two finite groups by which `C` is
an extension of `D` have the same number of elements. -/
theorem card_eq_of_isFaithfulExtension {G G' : Type} [Group G] [Finite G] [Group G']
    [Finite G'] {γ : Grading G C} {γ' : Grading G' C} (h : IsFaithfulExtension k γ D)
    (h' : IsFaithfulExtension k γ' D) :
    Nat.card G = Nat.card G' := by
  have hD : (0 : ℝ) < FPdimCat k D := lt_of_lt_of_le one_pos (one_le_FPdimCat_of_isFusion k D)
  exact_mod_cast mul_right_cancel₀ hD.ne' ((card_mul_FPdimCat_of_isFaithfulExtension k h).trans
    (card_mul_FPdimCat_of_isFaithfulExtension k h').symm)

/-- A fusion category is not an extension of itself by a non-trivial finite group. -/
theorem not_isFaithfulExtension_self {G : Type} [Group G] [Finite G] [Nontrivial G]
    (γ : Grading G C) : ¬ IsFaithfulExtension k γ C := by
  intro h
  have hC : (0 : ℝ) < FPdimCat k C := lt_of_lt_of_le one_pos (one_le_FPdimCat_of_isFusion k C)
  have h1 : (Nat.card G : ℝ) = 1 :=
    mul_right_cancel₀ hC.ne' ((card_mul_FPdimCat_of_isFaithfulExtension k h).trans
      (one_mul _).symm)
  have h2 : 1 < Nat.card G := Finite.one_lt_card
  exact h2.ne' (by exact_mod_cast h1)

end Dimension

section Support

variable (k : Type w) [Field k] {G : Type w'} [Group G] [Finite G]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- Gradings that need not be faithful: a fusion category graded by a finite group `G` is an
extension of the trivial component of the grading by the subgroup of `G` of the degrees of
the non-zero homogeneous objects. -/
theorem isFaithfulExtension_degreeSubgroup (γ : Grading G C) :
    IsFaithfulExtension k (γ.toDegreeSubgroup k) (γ.component 1).FullSubcategory :=
  ⟨γ.toDegreeSubgroup_isFaithful k, IsTensorEquivalent.refl k _⟩

/-- A grading of a fusion category by a finite group `G`, faithful or not, whose trivial
component is tensor equivalent to `D` makes the category an extension of `D` by a subgroup
of `G`. -/
theorem exists_subgroup_isFaithfulExtension (γ : Grading G C)
    (e : IsTensorEquivalent k D (γ.component 1).FullSubcategory) :
    ∃ (H : Subgroup G) (γ' : Grading H C), IsFaithfulExtension k γ' D :=
  ⟨γ.degreeSubgroup k, γ.toDegreeSubgroup k, γ.toDegreeSubgroup_isFaithful k, e⟩

end Support

end TensorCat.FaithfulExtensionSanity
