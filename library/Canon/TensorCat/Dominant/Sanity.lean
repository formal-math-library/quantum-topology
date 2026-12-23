/-
Tests of `TensorCat.IsDominant`.
-/
import Canon.TensorCat.Dominant
import Canon.TensorCat.Quotient
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.TensorCat.PointedMapDeg
import Canon.Lemmas.TensorCat.RatSubquotient
import Canon.Lemmas.TensorCat.TrivialActionFunctor
import Canon.Lemmas.TensorCat.VectorSimple

/-!
# Tests of dominant functors

* Essentially surjective functors, in particular identity functors and equivalences, are
  dominant; a functor whose values are zero objects is not, when the target has a simple
  object; the notion is invariant under isomorphism of functors.
* For the functor between pointed categories of a homomorphism `f` of the groups of degrees,
  dominant means that `f` is surjective: the functor of `ℤ/4 → ℤ/2` is dominant, the inclusion
  of the unit object into the pointed category of `ℤ/3` is not.
* The line in vector spaces contains every simple object, and not every object: only the
  simple objects are asked to be contained in a value.
* The rational numbers contain no simple abelian group, though each is a subquotient of
  them, and the integers have each as a quotient and contain none: subobjects are meant, not
  subquotients or quotients.
* A dominant functor is surjective in the sense of `TensorCat.IsSurjective`, and the two
  notions agree when the epimorphisms of the target split, as in a multi-fusion category.
* The notion is the one of `CategoryTheory.Functor.IsDominant`.
* Tensor functors between representation categories: the fibre functor of `Rep(G)`, which
  forgets the action, is dominant; the inclusion of the vector spaces in the representations
  of the group with two elements is not, since the sign representation is contained in no
  representation with trivial action.
-/

namespace TensorCat.DominantSanity

open CategoryTheory CategoryTheory.Limits

universe w v₁ v₂ v₃ u₁ u₂ u₃

section General

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]

/-- An essentially surjective functor is dominant. -/
theorem isDominant_of_essSurj (F : C ⥤ D) [F.EssSurj] : IsDominant F := fun X _ =>
  ⟨F.objPreimage X, (F.objObjPreimageIso X).inv, inferInstance⟩

/-- The identity functor is dominant. -/
theorem isDominant_id : IsDominant (𝟭 D) := isDominant_of_essSurj _

/-- A functor all of whose values are zero objects is not dominant, as soon as the target has
a simple object. -/
theorem not_isDominant_of_isZero (F : C ⥤ D) (hF : ∀ T, IsZero (F.obj T)) (X : D) [Simple X] :
    ¬ IsDominant F := by
  intro h
  obtain ⟨T, i, hi⟩ := h X inferInstance
  exact Simple.not_isZero X (IsZero.of_mono i (hF T))

/-- Dominant functors are closed under isomorphism of functors. -/
theorem isDominant_of_iso {F G : C ⥤ D} (e : F ≅ G) (h : IsDominant F) : IsDominant G := by
  intro X hX
  obtain ⟨T, i, hi⟩ := h X hX
  exact ⟨T, i ≫ e.hom.app T, mono_comp _ _⟩

/-- A dominant functor after an essentially surjective functor is dominant. -/
theorem isDominant_comp {B : Type u₃} [Category.{v₃} B] (E : B ⥤ C) [E.EssSurj] (F : C ⥤ D)
    (h : IsDominant F) : IsDominant (E ⋙ F) := by
  intro X hX
  obtain ⟨T, i, hi⟩ := h X hX
  exact ⟨E.objPreimage T, i ≫ F.map (E.objObjPreimageIso T).inv, mono_comp _ _⟩

/-- A dominant additive functor between locally finite categories is surjective: a subobject
is a subquotient. -/
theorem isSurjective_of_isDominant (k : Type w) [Field k]
    {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A] [IsLocallyFinite k A]
    {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B] [IsLocallyFinite k B]
    (F : A ⥤ B) [F.Additive] (h : IsDominant F) : IsSurjective k F := by
  intro X hX
  obtain ⟨T, i, hi⟩ := h X hX
  exact ⟨T, X, i, 𝟙 X, hi, inferInstance⟩

/-- When every epimorphism onto a simple object of the target splits, as in a semisimple
category, dominant functors and surjective functors are the same. -/
theorem isDominant_iff_isSurjective (k : Type w) [Field k]
    {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A] [IsLocallyFinite k A]
    {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B] [IsLocallyFinite k B]
    (F : A ⥤ B) [F.Additive]
    (hD : ∀ {Y X : B} (q : Y ⟶ X), Simple X → Epi q → IsSplitEpi q) :
    IsDominant F ↔ IsSurjective k F := by
  refine ⟨isSurjective_of_isDominant k F, fun h X hX => ?_⟩
  obtain ⟨T, B', i, q, hi, hq⟩ := h X hX
  have := hD q hX hq
  exact ⟨T, section_ q ≫ i, mono_comp _ _⟩

/-- Link. A functor is dominant exactly when it is dominant in the sense of
`CategoryTheory.Functor.IsDominant`. -/
theorem isDominant_iff_functor_isDominant (F : C ⥤ D) : IsDominant F ↔ F.IsDominant :=
  Iff.rfl

end General

section Pointed

variable {G : Type u₁} {H : Type u₂} {k : Type v₁} [AddCommGroup G] [AddCommGroup H] [Field k]
  (b : Bicharacter G k) (b' : Bicharacter H k)

/-- The functor between pointed categories of a homomorphism `f` of the groups of degrees is
dominant exactly when `f` is surjective. -/
theorem isDominant_mapDeg_iff (f : G →+ H) :
    IsDominant (Pointed.mapDeg b b' f) ↔ Function.Surjective f := by
  constructor
  · intro h y
    obtain ⟨T, i, hi⟩ := h ⟨y⟩ (Pointed.simple _)
    exact ⟨T.deg, (Pointed.deg_eq_of_mono_mapDeg b b' f i).symm⟩
  · intro h X _
    obtain ⟨t, ht⟩ := h X.deg
    exact ⟨⟨t⟩, (Pointed.isoOfUnit 1 ht.symm : X ≅ (Pointed.mapDeg b b' f).obj ⟨t⟩).hom,
      inferInstance⟩

end Pointed

/-- The change of bicharacter on the pointed category of `ℤ/3`, a tensor equivalence that is
not braided, is dominant. -/
theorem isDominant_relabel :
    IsDominant (Pointed.relabel Pointed.bicharThree Pointed.bicharOne) :=
  isDominant_of_essSurj _

attribute [local instance] Pointed.fact_prime_seven

/-- The functor of the quotient map `ℤ/4 → ℤ/2` between pointed categories is dominant. -/
theorem isDominant_mapDeg_castHom (b : Bicharacter (ZMod 4) (ZMod 7)) :
    IsDominant (Pointed.mapDeg b Pointed.bicharTwo
      (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom) :=
  (isDominant_mapDeg_iff b Pointed.bicharTwo _).mpr
    (ZMod.castHom_surjective (by decide : 2 ∣ 4))

/-- The functor of the zero map to `ℤ/3`, whose values are the unit object of the pointed
category of `ℤ/3`, is not dominant: the object of degree `1` is not contained in the unit
object. -/
theorem not_isDominant_mapDeg_zero :
    ¬ IsDominant (Pointed.mapDeg Pointed.bicharTwo Pointed.bicharThree 0) := fun h =>
  absurd ((isDominant_mapDeg_iff Pointed.bicharTwo Pointed.bicharThree 0).mp h 1) (by decide)

/-- The functor to rational vector spaces with the single value `ℚ` is dominant: every simple
vector space is a line. -/
theorem isDominant_const_line :
    IsDominant ((Functor.const (Discrete PUnit.{1})).obj (ModuleCat.of ℚ ℚ)) := fun X hX =>
  haveI := hX
  ⟨⟨⟨⟩⟩, VectorSimple.exists_mono_of_simple ℚ X⟩

/-- The plane is not contained in the value `ℚ` of a dominant functor: only simple objects
are asked to be contained in a value. -/
theorem isDominant_const_line_not_mono
    (i : ModuleCat.of ℚ (ℚ × ℚ) ⟶
      ((Functor.const (Discrete PUnit.{1})).obj (ModuleCat.of ℚ ℚ)).obj ⟨⟨⟩⟩) : ¬ Mono i :=
  VectorSimple.not_mono_prod ℚ i

/-- The functor to abelian groups with the single value `ℚ` is not dominant: the group with
two elements is not a subgroup of the rational numbers. -/
theorem not_isDominant_const_rat :
    ¬ IsDominant ((Functor.const (Discrete PUnit.{1})).obj (ModuleCat.of ℤ ℚ)) := by
  intro h
  obtain ⟨T, i, hi⟩ := h (ModuleCat.of ℤ (ZMod 2)) RatSubquotient.simple_zmod_two
  exact RatSubquotient.not_mono_zmod_two_rat i hi

/-- The same value has every simple abelian group as a subquotient, namely as a quotient of
the subgroup of integers.  So subobjects are meant, not subquotients. -/
theorem exists_subquotient_const_rat (X : ModuleCat.{0} ℤ) [Simple X] :
    ∃ (B : ModuleCat.{0} ℤ) (i : B ⟶ ModuleCat.of ℤ ℚ) (q : B ⟶ X), Mono i ∧ Epi q :=
  ⟨ModuleCat.of ℤ ℤ, _, (RatSubquotient.exists_epi_int_simple X).choose,
    RatSubquotient.mono_int_rat, (RatSubquotient.exists_epi_int_simple X).choose_spec⟩

/-- The functor to abelian groups with the single value `ℤ` is not dominant, though every
simple abelian group is a quotient of `ℤ`: the group with two elements is not a subgroup of
the integers. -/
theorem not_isDominant_const_int :
    ¬ IsDominant ((Functor.const (Discrete PUnit.{1})).obj (ModuleCat.of ℤ ℤ)) := by
  intro h
  obtain ⟨T, i, hi⟩ := h (ModuleCat.of ℤ (ZMod 2)) RatSubquotient.simple_zmod_two
  have := RatSubquotient.mono_int_rat
  exact RatSubquotient.not_mono_zmod_two_rat
    (i ≫ ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap) (mono_comp i _)

/-- The functor to abelian groups with the single value `0` is not dominant. -/
theorem not_isDominant_const_zero :
    ¬ IsDominant ((Functor.const (Discrete PUnit.{1})).obj (ModuleCat.of ℤ PUnit.{1})) :=
  haveI := RatSubquotient.simple_zmod_two
  not_isDominant_of_isZero _
    (fun _ => ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit.{1}))
    (ModuleCat.of ℤ (ZMod 2))

section Representations

universe u

/-- An example of the source's kind.  For a monoid `G`, forgetting the action is a tensor
functor from the finite-dimensional representations of `G` to the finite-dimensional vector
spaces, the fibre functor of `Rep(G)`; for a finite group whose order is invertible in `k`
both are fusion categories.  It is dominant: a vector space carries the trivial action. -/
theorem isDominant_forget_fdRep (k : Type w) [Field k] (G : Type u) [Monoid G] :
    Nonempty (Action.forget (FGModuleCat.{w} k) G).Monoidal ∧
      IsDominant (Action.forget (FGModuleCat.{w} k) G) :=
  ⟨⟨inferInstance⟩, fun Y _ => ⟨⟨Y, 1⟩, 𝟙 Y, (inferInstance : Mono (𝟙 Y))⟩⟩

/-- A tensor functor between fusion categories that is not dominant: the inclusion of the
rational vector spaces in the representations of the group `ℤˣ = {1, -1}` with two elements,
which lets the group act trivially.  The sign representation is simple, and every morphism
from it to a representation with trivial action is zero, so it is contained in no value. -/
theorem not_isDominant_trivialActionFunctor :
    Nonempty (RepParity.trivialActionFunctor ℚ ℤˣ).Monoidal ∧
      ¬ IsDominant (RepParity.trivialActionFunctor ℚ ℤˣ) := by
  refine ⟨⟨RepParity.trivialActionFunctorMonoidal ℚ ℤˣ⟩, fun h => ?_⟩
  obtain ⟨X, f, hf⟩ := h _ (RepParity.simple_signRep ℚ)
  obtain rfl := RepParity.hom_signRep_trivialActionFunctor_eq_zero (by norm_num) X f
  exact RepParity.not_isZero_scalarRep ℚ (RepParity.charOf ℚ (-1)) ℚ
    (IsZero.of_mono_zero _ ((RepParity.trivialActionFunctor ℚ ℤˣ).obj X))

end Representations

end TensorCat.DominantSanity
