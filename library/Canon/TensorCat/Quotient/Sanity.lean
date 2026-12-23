import Canon.TensorCat.Quotient
import Canon.Lemmas.TensorCat.LeftZeroMonoidRep
import Canon.Lemmas.TensorCat.SignSubquotient
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.PointedMapDeg
import Canon.Lemmas.TensorCat.TrivialActionFunctor
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.SurjectiveFunctorFPdim
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.Lemmas.TensorCat.ZeroMonoidal
import Canon.Lemmas.FurtherNotions.NilpotentTensor.Quotient
import Canon.TensorCat.Basic.Sanity
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.RepresentationTheory.FDRep

/-!
# Tests for surjective functors and quotients

Essentially surjective functors are surjective; in an abelian category the two ways of
forming a subquotient give the same notion; a functor from vector spaces to the
representations of a monoid with two idempotents shows that a subquotient is neither a
subobject nor a quotient, and that a surjective functor need not be essentially surjective;
vector spaces are a quotient of the representations of a finite group, through the
forgetful functor, and the representations of a subgroup of a finite group are a quotient of
those of the group, through restriction, while the representations of the group with two
elements are not a quotient of vector spaces; every fusion category is a quotient of itself, being
a quotient depends only on the two categories up to tensor equivalence, and over a fusion
category it means that the values of some tensor functor generate it.

Examples between locally finite categories: forgetting the action, restriction to a subgroup
in any characteristic and the forgetful functor of the centre of a braided category are
surjective, and letting a group of order two act trivially is surjective in characteristic two,
where not every object is a subquotient of a value, and not over the rationals. Between a fusion
and a multifusion category a quotient is given by a tensor functor whose values have every simple
object as a direct summand; pairs of vector spaces are a quotient of vector spaces which is
multifusion and not fusion.

For vector spaces graded by a group, changing the group along a homomorphism is surjective
exactly when the homomorphism is. A fusion category that is a quotient of a pointed one is
pointed, and a surjective tensor functor between fusion categories sends the regular element to
a multiple of the regular element, the quotient of the Frobenius–Perron dimensions.
-/

namespace TensorCat

namespace QuotientSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section General

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]

/-- An essentially surjective functor is surjective. -/
theorem isSurjective_of_essSurj (F : C ⥤ D) [F.Additive] [F.EssSurj] : IsSurjective k F :=
  fun S _ => ⟨F.objPreimage S, F.obj (F.objPreimage S), 𝟙 _, (F.objObjPreimageIso S).hom,
    inferInstance, inferInstance⟩

/-- The identity functor is surjective. -/
theorem isSurjective_id : IsSurjective k (𝟭 D) := isSurjective_of_essSurj _

/-- A functor all of whose values are zero objects is not surjective, as soon as the target
has a simple object. -/
theorem not_isSurjective_of_isZero (F : C ⥤ D) [F.Additive] (hF : ∀ X, IsZero (F.obj X))
    (S : D) [Simple S] :
    ¬ IsSurjective k F := by
  intro h
  obtain ⟨X, B, i, q, hi, hq⟩ := h S inferInstance
  have hB : IsZero B := IsZero.of_mono i (hF X)
  exact Simple.not_isZero S (IsZero.of_epi q hB)

end General

section Finite

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
  [HasFiniteBiproducts C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]

/-- When the target has only finitely many simple objects up to isomorphism and the source has
finite direct sums, a functor is surjective exactly when a single value `F X` has every simple
object as a subquotient. -/
theorem isSurjective_iff_exists_obj (F : C ⥤ D) [F.Additive] {n : ℕ} (S : Fin n → D)
    (hS : ∀ T : D, Simple T → ∃ j, Nonempty (T ≅ S j)) (hS' : ∀ j, Simple (S j)) :
    IsSurjective k F ↔
      ∃ X : C, ∀ T : D, Simple T → ∃ (B : D) (i : B ⟶ F.obj X) (q : B ⟶ T), Mono i ∧ Epi q := by
  constructor
  · intro h
    choose X B i q hi hq using fun j => h (S j) (hS' j)
    refine ⟨⨁ X, fun T hT => ?_⟩
    obtain ⟨j, ⟨e⟩⟩ := hS T hT
    have := hi j
    have := hq j
    have : IsSplitMono (F.map (biproduct.ι X j)) :=
      ⟨⟨⟨F.map (biproduct.π X j), by rw [← F.map_comp, biproduct.ι_π_self, F.map_id]⟩⟩⟩
    exact ⟨B j, i j ≫ F.map (biproduct.ι X j), q j ≫ e.inv, mono_comp _ _, epi_comp _ _⟩
  · rintro ⟨X, h⟩ T hT
    exact ⟨X, h T hT⟩

end Finite

section Abelian

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [IsLocallyFinite k D]

/-- In an abelian category a quotient of a subobject is a subobject of a quotient, and
conversely: a functor is surjective exactly when every simple object embeds into a quotient
of some `F X`. -/
theorem isSurjective_iff_exists_mono_to_quotient (F : C ⥤ D) [F.Additive] :
    IsSurjective k F ↔
      ∀ S : D, Simple S → ∃ (X : C) (Q : D) (p : F.obj X ⟶ Q) (j : S ⟶ Q), Epi p ∧ Mono j := by
  constructor
  · intro h S hS
    obtain ⟨X, B, i, q, hi, hq⟩ := h S hS
    exact ⟨X, pushout i q, pushout.inl i q, pushout.inr i q, inferInstance, inferInstance⟩
  · intro h S hS
    obtain ⟨X, Q, p, j, hp, hj⟩ := h S hS
    exact ⟨X, pullback p j, pullback.fst p j, pullback.snd p j, inferInstance, inferInstance⟩

/-- When every epimorphism of the target splits, as in a semisimple category, a functor is
surjective exactly when every simple object is a subobject of some `F X`. -/
theorem isSurjective_iff_exists_mono (F : C ⥤ D) [F.Additive]
    (hD : ∀ {A B : D} (f : A ⟶ B), Epi f → IsSplitEpi f) :
    IsSurjective k F ↔ ∀ S : D, Simple S → ∃ (X : C) (j : S ⟶ F.obj X), Mono j := by
  constructor
  · intro h S hS
    obtain ⟨X, B, i, q, hi, hq⟩ := h S hS
    have := hD q hq
    exact ⟨X, section_ q ≫ i, mono_comp _ _⟩
  · intro h S hS
    obtain ⟨X, j, hj⟩ := h S hS
    exact ⟨X, S, j, 𝟙 S, hj, inferInstance⟩

/-- For an additive monoidal functor to a fusion category, surjectivity is the other usual
definition of a surjective tensor functor: the values of the functor generate the target as a
fusion subcategory. -/
theorem isSurjective_iff_fusionClosure_eq_top (k : Type) [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsLocallyFinite k C] [HasBinaryBiproducts C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsFusion k D] (F : C ⥤ D) [F.Additive] [F.Monoidal] :
    IsSurjective k F ↔ fusionClosure k (fun Y : D => ∃ X : C, Y = F.obj X) = ⊤ := by
  rw [fusionClosure_eq_thickClosure]
  exact (thickClosure_obj_eq_top_iff_isSurjective k F).symm

end Abelian

section Subquotient

/-- The functor `V ↦ V × V` to the representations of the monoid `{1, p, q}`, with
`p (x, y) = (x, 0)` and `q (x, y) = (x, x)`, is an additive functor between locally finite
categories and is surjective, although one simple object is a subobject of no value and
another is a quotient of none: surjectivity is about subquotients. -/
theorem isSurjective_plane_not_mono_not_epi (k : Type) [Field k] :
    ∃ (_ : IsLocallyFinite k (FGModuleCat.{0} k))
      (_ : IsLocallyFinite k (FDRep k LeftZeroPair)),
      IsSurjective k (LeftZeroPair.plane k) ∧ ∃ T S : FDRep k LeftZeroPair,
        Simple T ∧ Simple S ∧ ∀ X : FGModuleCat.{0} k,
          (∀ f : T ⟶ (LeftZeroPair.plane k).obj X, ¬ Mono f) ∧
            ∀ g : (LeftZeroPair.plane k).obj X ⟶ S, ¬ Epi g :=
  ⟨fgModuleCat_isLocallyFinite, LeftZeroPair.isLocallyFinite k,
    fun S _ => ⟨_, LeftZeroPair.exists_subquotient (k := k) S⟩,
    𝟙_ _, LeftZeroPair.killed k, fdRep_simple_unit k _, LeftZeroPair.simple_killed k,
    fun X => ⟨LeftZeroPair.not_mono_unit X, LeftZeroPair.not_epi_killed X⟩⟩

/-- The same functor is surjective but not essentially surjective: the trivial representation
is no value of it. Surjectivity is weaker than essential surjectivity (footnote to Definition
1.8.3). -/
theorem isSurjective_plane_not_essSurj (k : Type) [Field k] :
    ∃ (_ : IsLocallyFinite k (FGModuleCat.{0} k))
      (_ : IsLocallyFinite k (FDRep k LeftZeroPair)),
      IsSurjective k (LeftZeroPair.plane k) ∧ ¬ (LeftZeroPair.plane k).EssSurj := by
  refine ⟨fgModuleCat_isLocallyFinite, LeftZeroPair.isLocallyFinite k,
    fun S hS => ⟨_, LeftZeroPair.exists_subquotient (k := k) S⟩, fun h => ?_⟩
  obtain ⟨X, ⟨e⟩⟩ := h.mem_essImage (𝟙_ (FDRep k LeftZeroPair))
  exact LeftZeroPair.not_mono_unit X e.inv inferInstance

end Subquotient

section Quotient

/-- A multifusion category is a quotient of every fusion category tensor equivalent to it: an
equivalence is surjective. -/
theorem isQuotient_of_isTensorEquivalent {k : Type} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsMultifusion k D] (h : IsTensorEquivalent k C D) : IsQuotient k C D := by
  obtain ⟨F, hM, hF, hE⟩ := h
  have := hF.1
  exact ⟨F, hM, hF.1, hF, isSurjective_of_essSurj F⟩

/-- Vector spaces are a quotient of the finite dimensional representations of a finite group
whose order is not zero in the field: the forgetful functor is a tensor functor, and every
vector space underlies a representation. -/
theorem isQuotient_forget (k : Type) [Field k] (G : Type) [Group G] [Finite G]
    [NeZero (Nat.card G : k)] :
    ∃ (_ : IsFusion k (FDRep k G)) (_ : IsMultifusion k (FGModuleCat k)),
      IsQuotient k (FDRep k G) (FGModuleCat k) := by
  have hC := BasicSanity.isFusion_fdRep_of_finite k G
  have hD : IsMultifusion k (FGModuleCat k) := fgModuleCat_isMultifusion
  refine ⟨hC, hD,
    Action.forget (FGModuleCat k) G, inferInstance, inferInstance,
    IsTensorFunctor.of_instances _, ?_⟩
  have : (Action.forget (FGModuleCat k) G).EssSurj :=
    ⟨fun V => ⟨Action.trivial G V, ⟨Iso.refl _⟩⟩⟩
  exact isSurjective_of_essSurj _

/-- The representations of a subgroup `H` of a finite group `G` are a quotient of the
representations of `G`: restriction to `H` is a tensor functor, and every representation of
`H` is a quotient of the restriction of the representation of `G` coinduced from it. -/
theorem isQuotient_res (k : Type) [Field k] (G : Type) [Group G] [Finite G]
    [NeZero (Nat.card G : k)] (H : Subgroup G) [NeZero (Nat.card H : k)] :
    ∃ (_ : IsFusion k (FDRep k G)) (_ : IsMultifusion k (FDRep k H)),
      IsQuotient k (FDRep k G) (FDRep k H) := by
  let _ : (Action.res (FGModuleCat k) H.subtype).Monoidal :=
    FunctorExamples.resMonoidal (FGModuleCat k) H.subtype
  have hC := BasicSanity.isFusion_fdRep_of_finite k G
  have hD := (BasicSanity.isFusion_fdRep_of_finite k H).toIsMultifusion
  refine ⟨hC, hD,
    Action.res (FGModuleCat k) H.subtype, inferInstance, inferInstance,
    ⟨inferInstance, inferInstance, inferInstance,
      FunctorExamples.res_preservesFiniteLimits _ _,
      FunctorExamples.res_preservesFiniteColimits _ _⟩, ?_⟩
  intro S _
  obtain ⟨X, q, hq⟩ := RestrictionSubquotient.exists_epi_res k H S
  exact ⟨X, _, 𝟙 _, q, inferInstance, hq⟩

/-- The representations of the group with two elements, over the rational numbers, are not a
quotient of vector spaces: a tensor functor sends every vector space to a sum of copies of
the trivial representation, and the sign character is not a subquotient of such a sum. -/
theorem not_isQuotient_vec_rep_units :
    ∃ (_ : IsFusion ℚ (FGModuleCat.{0} ℚ)) (_ : IsMultifusion ℚ (FDRep ℚ ℤˣ)),
      ¬ IsQuotient ℚ (FGModuleCat ℚ) (FDRep ℚ ℤˣ) := by
  have : NeZero (Nat.card ℤˣ : ℚ) := ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_units_int]; norm_num⟩
  refine ⟨fgModuleCat_isFusion, (BasicSanity.isFusion_fdRep_of_finite ℚ ℤˣ).toIsMultifusion, ?_⟩
  rintro ⟨F, hM, hA, hF, hS⟩
  obtain ⟨X, B, i, q, hi, hq⟩ := hS _ (SignSubquotient.simple_sign ℚ)
  exact SignSubquotient.not_subquotient_vec (by norm_num) F (Functor.Monoidal.εIso F).symm i q

/-- The representations of the group with two elements are not a quotient of the
representations of the trivial group, although restriction along the homomorphism to the
trivial group is a tensor functor between them. -/
theorem not_isQuotient_rep_punit_rep_units :
    ∃ (_ : IsFusion ℚ (FDRep ℚ PUnit.{1})) (_ : IsMultifusion ℚ (FDRep ℚ ℤˣ)),
      ¬ IsQuotient ℚ (FDRep ℚ PUnit.{1}) (FDRep ℚ ℤˣ) := by
  have : NeZero (Nat.card PUnit.{1} : ℚ) := ⟨by simp⟩
  have : NeZero (Nat.card ℤˣ : ℚ) := ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_units_int]; norm_num⟩
  refine ⟨BasicSanity.isFusion_fdRep_of_finite ℚ PUnit.{1},
    (BasicSanity.isFusion_fdRep_of_finite ℚ ℤˣ).toIsMultifusion, ?_⟩
  rintro ⟨F, hM, hA, hF, hS⟩
  obtain ⟨X, B, i, q, hi, hq⟩ := hS _ (SignSubquotient.simple_sign ℚ)
  exact SignSubquotient.not_subquotient_rep_punit (by norm_num) F
    (Functor.Monoidal.εIso F).symm i q

/-- The zero category, which is multifusion, is a quotient of no fusion category: a tensor functor is
faithful. -/
theorem not_isQuotient_zeroCat (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] :
    ∃ _ : IsMultifusion k ZeroCat.{v₂, u₂}, ¬ IsQuotient k C ZeroCat.{v₂, u₂} := by
  refine ⟨ZeroCat.isMultifusion k, ?_⟩
  rintro ⟨F, _, _, hF, -⟩
  have := hF.2.2.1
  have h : 𝟙 (𝟙_ C) = 0 := F.map_injective (Subsingleton.elim _ _)
  refine one_ne_zero (α := k) ((IsFusion.unit_end (k := k) (C := C)).1 ?_)
  rw [map_one, map_zero]
  exact h

/-- Every fusion category is a quotient of itself: it is tensor equivalent to itself. -/
theorem isQuotient_refl (k : Type) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] : IsQuotient k C C :=
  isQuotient_of_isTensorEquivalent (IsTensorEquivalent.refl k C)

/-- Being a quotient depends only on the two categories up to tensor equivalence: if `C'` is
tensor equivalent to `C`, `D` is tensor equivalent to `D'` and `D` is a quotient of `C`, then
`D'` is a quotient of `C'`. -/
theorem IsQuotient.of_isTensorEquivalent {k : Type} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsMultifusion k D]
    {C' : Type u₃} [Category.{v₃} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
    {D' : Type u₄} [Category.{v₄} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
    [IsFusion k C'] [IsMultifusion k D']
    (hC : IsTensorEquivalent k C' C) (hD : IsTensorEquivalent k D D') (h : IsQuotient k C D) :
    IsQuotient k C' D' := by
  obtain ⟨A, hAM, hA, hAE⟩ := hC
  obtain ⟨F, hFM, hFA, hF, hFS⟩ := h
  obtain ⟨G, hGM, hG, hGE⟩ := hD
  have := hA.1
  have := hG.1
  refine ⟨A ⋙ F ⋙ G, inferInstance, inferInstance, hA.comp (hF.comp hG), fun S hS => ?_⟩
  have hS' : Simple (G.inv.obj S) := simple_obj G.inv S
  obtain ⟨X, B, i, q, hi, hq⟩ := hFS (G.inv.obj S) hS'
  have := hG.preservesFiniteLimits
  have := hG.preservesFiniteColimits
  have hm : Mono (G.map (i ≫ F.map (A.asEquivalence.counitIso.app X).inv)) := by
    have : Mono (i ≫ F.map (A.asEquivalence.counitIso.app X).inv) := mono_comp _ _
    infer_instance
  have he : Epi (G.map q ≫ (G.asEquivalence.counitIso.app S).hom) := by
    have h1 : Epi (G.map q) := inferInstance
    have h2 : Epi (G.asEquivalence.counitIso.app S).hom := IsIso.epi_of_iso _
    exact epi_comp' h1 h2
  exact ⟨A.inv.obj X, G.obj B, G.map (i ≫ F.map (A.asEquivalence.counitIso.app X).inv),
    G.map q ≫ (G.asEquivalence.counitIso.app S).hom, hm, he⟩

/-- Over a fusion category `D`, being a quotient is the other usual definition: `D` is a
quotient of `C` exactly when some tensor functor from `C` to `D` has values that generate
`D` as a fusion subcategory. -/
theorem isQuotient_iff_exists_fusionClosure_eq_top (k : Type) [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] [HasBinaryBiproducts C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsFusion k D] :
    IsQuotient k C D ↔ ∃ (F : C ⥤ D) (_ : F.Monoidal),
      IsTensorFunctor k F ∧ fusionClosure k (fun Y : D => ∃ X : C, Y = F.obj X) = ⊤ := by
  constructor
  · rintro ⟨F, hM, hA, hF, hS⟩
    exact ⟨F, hM, hF, (isSurjective_iff_fusionClosure_eq_top k F).1 hS⟩
  · rintro ⟨F, hM, hF, hS⟩
    have := hF.additive
    exact ⟨F, hM, hF.additive, hF, (isSurjective_iff_fusionClosure_eq_top k F).2 hS⟩

end Quotient

section LocallyFinite

/-- Example. For a group `G`, forgetting the action is a surjective functor between tensor
categories, from the finite-dimensional representations to the finite-dimensional vector
spaces; so in particular both are locally finite. -/
theorem isSurjective_forget_fdRep (k : Type w) [Field k] (G : Type u₁) [Group G] :
    ∃ (_ : IsTensor k (FDRep k G)) (_ : IsTensor k (FGModuleCat.{w} k)),
      IsSurjective k (Action.forget (FGModuleCat.{w} k) G) :=
  ⟨BasicSanity.isTensor_fdRep k G, fgModuleCat_isTensor,
    fun S _ => ⟨Action.trivial G S, S, 𝟙 S, 𝟙 S, (inferInstance : Mono (𝟙 S)),
      (inferInstance : Epi (𝟙 S))⟩⟩

/-- Example. For a subgroup `H` of a finite group `G`, restriction is a surjective functor
between tensor categories of representations, over a field of any characteristic; in
particular the categories need not be semisimple. -/
theorem isSurjective_res_fdRep (k : Type) [Field k] (G : Type) [Group G] [Finite G]
    (H : Subgroup G) :
    ∃ (_ : IsTensor k (FDRep k G)) (_ : IsTensor k (FDRep k H)),
      IsSurjective k (Action.res (FGModuleCat.{0} k) H.subtype) :=
  ⟨BasicSanity.isTensor_fdRep k G, BasicSanity.isTensor_fdRep k H, fun S _ =>
    let ⟨X, q, hq⟩ := RestrictionSubquotient.exists_epi_res k H S
    ⟨X, _, 𝟙 _, q, inferInstance, hq⟩⟩

/-- Example outside the semisimple setting. In characteristic two the representations of the
group with two elements are a tensor category that is not semisimple, and restriction from
them to the representations of the trivial subgroup is surjective. -/
theorem isSurjective_res_cyclicTwo (k : Type) [Field k] [CharP k 2] :
    ∃ (_ : IsTensor k (FDRep k (Multiplicative (ZMod 2))))
      (_ : IsTensor k (FDRep k (⊥ : Subgroup (Multiplicative (ZMod 2))))),
      ¬ IsMultifusion k (FDRep k (Multiplicative (ZMod 2))) ∧
        IsSurjective k (Action.res (FGModuleCat.{0} k)
          (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype) := by
  obtain ⟨h, h', hs⟩ := isSurjective_res_fdRep k (Multiplicative (ZMod 2)) ⊥
  exact ⟨h, h', BasicSanity.not_isMultifusion_fdRep_cyclicTwo k, hs⟩

/-- Example (Corollary 7.13.11 for a braided category). The forgetful functor from the centre
of a braided category is surjective: the braiding makes every object an object of the
centre. -/
theorem isSurjective_center_forget {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
    [Linear k C] [IsLocallyFinite k C] [Preadditive (Center C)] [Linear k (Center C)]
    [IsLocallyFinite k (Center C)] [(Center.forget C).Additive] :
    IsSurjective k (Center.forget C) := fun S _ =>
  ⟨(Center.ofBraided C).obj S, S, 𝟙 S, 𝟙 S, (inferInstance : Mono (𝟙 S)),
    (inferInstance : Epi (𝟙 S))⟩

/-- Non-example. Letting the group with two elements act trivially is a monoidal functor from
the rational vector spaces to its representations, two tensor categories, and it is not
surjective: the sign character is a subquotient of no value. -/
theorem not_isSurjective_trivialActionFunctor :
    ∃ (_ : IsTensor ℚ (FDRep ℚ ℤˣ)) (_ : IsTensor ℚ (FGModuleCat.{0} ℚ))
      (_ : (RepParity.trivialActionFunctor ℚ ℤˣ).Additive),
      Nonempty (RepParity.trivialActionFunctor ℚ ℤˣ).Monoidal ∧
        ¬ IsSurjective ℚ (RepParity.trivialActionFunctor ℚ ℤˣ) := by
  refine ⟨BasicSanity.isTensor_fdRep ℚ _, fgModuleCat_isTensor, ⟨fun {_ _ _ _} => rfl⟩,
    ⟨RepParity.trivialActionFunctorMonoidal ℚ ℤˣ⟩, fun h => ?_⟩
  obtain ⟨X, B, i, q, hi, hq⟩ := h _ (SignSubquotient.simple_sign ℚ)
  exact SignSubquotient.not_subquotient_of_ρ_neg_one (by norm_num) rfl i q

/-- Example. In characteristic two, letting the group with two elements act trivially is a
surjective functor between tensor categories, because the trivial representation is the only
simple object. The regular representation is a subquotient of no value: only the simple objects
have to be subquotients of values. -/
theorem isSurjective_trivialActionFunctor_cyclicTwo (k : Type) [Field k] [CharP k 2] :
    ∃ (_ : IsTensor k (FDRep k (Multiplicative (ZMod 2)))) (_ : IsTensor k (FGModuleCat.{0} k))
      (_ : (RepParity.trivialActionFunctor k (Multiplicative (ZMod 2))).Additive),
      IsSurjective k (RepParity.trivialActionFunctor k (Multiplicative (ZMod 2))) ∧
        ∃ S : FDRep k (Multiplicative (ZMod 2)), ∀ (X : FGModuleCat.{0} k)
          (B : FDRep k (Multiplicative (ZMod 2)))
          (i : B ⟶ (RepParity.trivialActionFunctor k (Multiplicative (ZMod 2))).obj X)
          (q : B ⟶ S), ¬ (Mono i ∧ Epi q) := by
  refine ⟨BasicSanity.isTensor_fdRep k _, fgModuleCat_isTensor, ⟨fun {_ _ _ _} => rfl⟩,
    fun S _ => ?_, swapPlane k, fun X B i q ⟨hi, hq⟩ => swapPlane_ρ_generator_ne_id k ?_⟩
  · let _ := RepParity.trivialActionFunctorMonoidal k (Multiplicative (ZMod 2))
    obtain ⟨e⟩ := fdRep_cyclicTwo_simple_iso_unit S
    exact ⟨𝟙_ _, 𝟙_ _, (Functor.Monoidal.εIso (RepParity.trivialActionFunctor k _)).hom, e.inv,
      inferInstance, inferInstance⟩
  · have hi' : Mono i.hom := (Action.forget (FGModuleCat.{0} k) _).map_mono i
    have hq' : Epi q.hom := (Action.forget (FGModuleCat.{0} k) _).map_epi q
    have hB : Action.ρ B (Multiplicative.ofAdd 1) = 𝟙 B.V := by
      rw [← cancel_mono i.hom, i.comm, Category.id_comp]
      exact Category.comp_id _
    rw [← cancel_epi q.hom, ← q.comm, hB, Category.comp_id, Category.id_comp]

end LocallyFinite

section Multifusion

/-- The definition in the setting of the source. For a fusion category `C` and a multifusion
category `D`, `D` is a quotient of `C` exactly when some tensor functor from `C` to `D` has
every simple object of `D` as a direct summand of a value. -/
theorem isQuotient_iff_exists_retract (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsMultifusion k D] :
    IsQuotient k C D ↔ ∃ (F : C ⥤ D) (_ : F.Monoidal),
      IsTensorFunctor k F ∧ ∀ S : D, Simple S → ∃ X : C, Nonempty (Retract S (F.obj X)) := by
  constructor
  · rintro ⟨F, hM, hA, hF, hS⟩
    refine ⟨F, hM, hF, fun S hS' => ?_⟩
    have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
    have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
    have h := (thickClosure_obj_eq_top_iff_isSurjective k F).2 hS
    rw [thickClosure_obj_eq] at h
    show (fun Y : D => ∃ X : C, Nonempty (Retract Y (F.obj X))) S
    rw [h]; trivial
  · rintro ⟨F, hM, hF, hS⟩
    refine ⟨F, hM, hF.additive, hF, fun S hS' => ?_⟩
    obtain ⟨X, ⟨r⟩⟩ := hS S hS'
    have : IsSplitMono r.i := ⟨⟨⟨r.r, r.retract⟩⟩⟩
    exact ⟨X, S, r.i, 𝟙 S, inferInstance, inferInstance⟩

/-- The diagonal functor from vector spaces to pairs of vector spaces is monoidal, with
identity structure morphisms. -/
@[instance_reducible]
def diagonalMonoidal (k : Type w) [Field k] :
    (Functor.const (Discrete WalkingPair) :
      FGModuleCat.{w} k ⥤ Discrete WalkingPair ⥤ FGModuleCat.{w} k).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := NatIso.ofComponents (fun _ => Iso.refl _)
      μIso := fun X Y => NatIso.ofComponents (fun _ => Iso.refl _)
      μIso_hom_natural_left := fun f Z => by
        ext j : 2
        change (f ▷ Z) ≫ 𝟙 _ = 𝟙 _ ≫ (f ▷ Z)
        simp
      μIso_hom_natural_right := fun Z f => by
        ext j : 2
        change (Z ◁ f) ≫ 𝟙 _ = 𝟙 _ ≫ (Z ◁ f)
        simp
      associativity := fun X Y Z => by
        ext j : 2
        change (𝟙 (X ⊗ Y) ▷ Z) ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ (X ◁ 𝟙 (Y ⊗ Z)) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        ext j : 2
        change (λ_ X).hom = (𝟙 (𝟙_ _) ▷ X) ≫ 𝟙 _ ≫ (λ_ X).hom
        simp
      right_unitality := fun X => by
        ext j : 2
        change (ρ_ X).hom = (X ◁ 𝟙 (𝟙_ _)) ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp }

/-- Example with a multifusion target. Pairs of vector spaces, which are multifusion and not
fusion, are a quotient of vector spaces, which are fusion, by the diagonal functor: a pair
embeds in the diagonal pair of the sum of its two members. -/
theorem isQuotient_pair (k : Type w) [Field k] :
    ∃ (_ : IsMultifusion k (Discrete WalkingPair ⥤ FGModuleCat.{w} k))
      (_ : IsFusion k (FGModuleCat.{w} k)),
      ¬ IsFusion k (Discrete WalkingPair ⥤ FGModuleCat.{w} k) ∧
        IsQuotient k (FGModuleCat.{w} k) (Discrete WalkingPair ⥤ FGModuleCat.{w} k) := by
  refine ⟨BasicSanity.isMultifusion_pairFGModuleCat k, BasicSanity.isFusion_fgModuleCat,
    BasicSanity.not_isFusion_pairFGModuleCat k, ?_⟩
  let _ := diagonalMonoidal k
  let F : FGModuleCat.{w} k ⥤ Discrete WalkingPair ⥤ FGModuleCat.{w} k :=
    Functor.const (Discrete WalkingPair)
  refine ⟨F, inferInstance, ⟨fun {_ _ _ _} => rfl⟩,
    ⟨⟨fun {_ _ _ _} => rfl⟩, ⟨fun _ _ => rfl⟩, ⟨fun h => ?_⟩, ?_, ?_⟩,
    fun S _ => ?_⟩
  · exact NatTrans.congr_app h ⟨.left⟩
  · infer_instance
  · infer_instance
  let V := S.obj ⟨.left⟩ ⊞ S.obj ⟨.right⟩
  let i : S ⟶ F.obj V := Discrete.natTrans fun
    | ⟨.left⟩ => biprod.inl
    | ⟨.right⟩ => biprod.inr
  have : ∀ j, Mono (i.app j) := by
    rintro ⟨_ | _⟩
    · exact (inferInstance : Mono (biprod.inl : S.obj ⟨.left⟩ ⟶ V))
    · exact (inferInstance : Mono (biprod.inr : S.obj ⟨.right⟩ ⟶ V))
  exact ⟨V, S, i, 𝟙 S, NatTrans.mono_of_mono_app i, inferInstance⟩

end Multifusion

section Graded

variable {k : Type w} [Field k] {H : Type v₁} [Group H] {G : Type v₂} [Group G]
  {ωH : groupCohomology.mulCocycles₃ H kˣ} {ωG : groupCohomology.mulCocycles₃ G kˣ}

/-- Example. Changing the grading group of graded vector spaces along a homomorphism compatible
with the cocycles is surjective exactly when the homomorphism is surjective. -/
theorem isSurjective_pushforward_iff (φ : VecG.CocycleHom ωH ωG) :
    ∃ (_ : IsTensor k (VecG k ωH)) (_ : IsTensor k (VecG k ωG)),
      (IsSurjective k (VecG.pushforward φ) ↔ Function.Surjective φ.toMonoidHom) := by
  refine ⟨VecG.isTensor, VecG.isTensor, fun h g => ?_, fun h S _ => ?_⟩
  · obtain ⟨X, B, i, q, hi, hq⟩ := h (VecG.single k ωG g) inferInstance
    have hq0 : q ≠ 0 := fun h0 => Simple.not_isZero (VecG.single k ωG g)
      (IsZero.of_epi_eq_zero q h0)
    obtain ⟨b, u, hb⟩ : ∃ b u, VecG.mat q b u ≠ 0 := by
      by_contra! h0
      exact hq0 (VecG.hom_ext fun b u => h0 b u)
    have hi0 : VecG.incl B b ≫ i ≠ 0 := fun h0 => by
      have h1 : VecG.incl B b = 0 := zero_of_comp_mono i h0
      have h2 := VecG.incl_proj B b
      rw [h1, zero_comp] at h2
      exact VecG.id_single_ne_zero _ h2.symm
    obtain ⟨v, j, hj⟩ : ∃ v j, VecG.mat (VecG.incl B b ≫ i) v j ≠ 0 := by
      by_contra! h0
      exact hi0 (VecG.hom_ext fun b u => h0 b u)
    rw [VecG.mat_incl_comp] at hj
    exact ⟨X.deg j, (VecG.deg_eq_of_mat_ne_zero i hj).symm.trans (VecG.deg_eq_of_mat_ne_zero q hb)⟩
  · obtain ⟨X, ⟨e⟩⟩ := (VecG.essImage_pushforward_iff φ S).2 fun _ => h _
    exact ⟨X, S, e.inv, 𝟙 S, inferInstance, inferInstance⟩

/-- Example. For a surjective homomorphism of finite groups compatible with the cocycles, the
vector spaces graded by the target are a quotient of those graded by the source. -/
theorem isQuotient_vecG [Finite H] [Finite G] (φ : VecG.CocycleHom ωH ωG)
    (hφ : Function.Surjective φ.toMonoidHom) : IsQuotient k (VecG k ωH) (VecG k ωG) := by
  let := IsLocallyFinite.toAbelian k (VecG k ωG)
  have := IsLocallyFinite.hasKernels k (VecG k ωH)
  have := preservesFiniteLimits_of_isSemisimple k (VecG.pushforward φ)
  have := preservesFiniteColimits_of_isSemisimple k (VecG.pushforward φ)
  obtain ⟨_, _, h⟩ := isSurjective_pushforward_iff φ
  exact ⟨VecG.pushforward φ, inferInstance, inferInstance, IsTensorFunctor.of_instances _, h.2 hφ⟩

end Graded

section Fusion

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]

/-- A fusion category that is a quotient of a pointed fusion category is pointed: its simple
objects are values of invertible objects. -/
theorem isPointed_of_isQuotient (h : IsQuotient k C D) (hC : IsPointed C) : IsPointed D := by
  obtain ⟨F, hM, hF, hS⟩ := (isQuotient_iff_exists_retract k C D).1 h
  have := hF.additive
  intro S hS'
  obtain ⟨X, ⟨r⟩⟩ := hS S hS'
  obtain ⟨Y, hY, -, ⟨t⟩⟩ := FurtherNotions.exists_simple_retract k F r
  have h1 := (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k _).1 (IsInvertible.map F (hC Y hY))
  let := IsLocallyFinite.toAbelian k D
  have : IsSplitEpi t.r := ⟨⟨⟨t.i, t.retract⟩⟩⟩
  have h2 := FrobeniusPerron.FPdim_shortExact k (T := ShortComplex.mk (kernel.ι t.r) t.r (by simp))
    { exact := ShortComplex.exact_kernel t.r
      mono_f := inferInstance
      epi_g := inferInstance }
  have h3 := FrobeniusPerron.one_le_FPdim k S (Simple.not_isZero S)
  have h4 := FrobeniusPerron.FPdim_nonneg (kernel t.r)
  refine (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k S).2 (le_antisymm ?_ h3)
  change FPdim (F.obj Y) = FPdim (kernel t.r) + FPdim S at h2
  linarith

/-- Theorem 6.2.1 for fusion categories: a surjective tensor functor `F : C ⥤ D` sends the
regular element `∑ FPdim a • a` of `C` to `FPdim C / FPdim D` times the regular element of `D`,
compared here at each class `z` of simple objects of `D`. -/
theorem FPdimCat_mul_sum_of_isSurjective [IsAlgClosed k] [Fintype (SimpleClass C)] (F : C ⥤ D)
    [F.Monoidal] [F.Additive] (hF : IsSurjective k F) (z : SimpleClass D) :
    FPdimCat k D *
        ∑ a : SimpleClass C, FPdim a.out * (Module.finrank k (z.out ⟶ F.obj a.out) : ℝ) =
      FPdimCat k C * FPdim z.out := by
  refine FPdimCat_mul_sum_FPdim_mul_finrank_of_surjective k F (fun S hS => ?_) z
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  have h := (thickClosure_obj_eq_top_iff_isSurjective k F).2 hF
  rw [thickClosure_obj_eq] at h
  obtain ⟨X, ⟨r⟩⟩ : (fun Y : D => ∃ X : C, Nonempty (Retract Y (F.obj X))) S := by rw [h]; trivial
  refine ⟨X, r.r, fun h0 => id_nonzero S ?_⟩
  rw [← r.retract, h0, comp_zero]

end Fusion

end QuotientSanity

end TensorCat
