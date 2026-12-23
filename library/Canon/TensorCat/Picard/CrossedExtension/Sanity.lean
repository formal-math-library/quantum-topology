/-
Tests for braided G-crossed extensions.
-/
import Canon.TensorCat.Picard.CrossedExtension
import Canon.TensorCat.Gauging.CrossedFunctor.Sanity
import Canon.Lemmas.FurtherTheory.SkeletalExtension
import Canon.Lemmas.TensorCat.Gauging.EquivariantBraiding
import Canon.Lemmas.TensorCat.Picard.CrossedExtensionEquivalence
import Canon.Lemmas.TensorCat.Picard.ExtensionDimension
import Canon.Lemmas.TensorCat.Picard.ExtensionInvariants
import Canon.Lemmas.TensorCat.Picard.InequivalentExtensions
import Canon.Lemmas.TensorCat.Picard.InversionHom
import Canon.Lemmas.TensorCat.Picard.SoftIdentification
import Canon.Lemmas.TensorCat.Picard.VecGExtension

/-!
# Tests for braided G-crossed extensions

* A faithful braided `G`-crossed fusion category is an extension of its component of degree `1`;
  graded vector spaces of the permutations of three letters and the semion category are such.
* Nothing concentrated in degree `1` extends anything when the group is not trivial.
* An extension has the braiding of `C` on its trivial component, so a symmetric `C` has symmetric
  trivial component and the semion category does not extend itself with the braiding reversed.
* Only finite groups and fusion categories have extensions, a category with an extension has only
  scalars as endomorphisms of the unit, and an extension has `|G|` times the dimension of `C`. The
  semion category is an extension of vector spaces by `ℤ/2`.
* The equivariant objects of an extension are braided by the crossed braiding.
* An extension induces a symmetry of `C`: each translation, restricted to degree `1` and read
  through the identification, is a braided autoequivalence, and equivalent extensions induce
  isomorphic ones.
* Equivalence of extensions is an equivalence relation, and every extension is equivalent to one in
  whose category isomorphic objects are equal; the two categories need not be isomorphic.
* Equivalence of extensions fixes the objects coming from `C`; not every equivalence of the crossed
  categories does: inversion on the lines of `ℤ/3`. Graded lines of `ℤ/4` and of the Klein group are
  inequivalent extensions of those of `ℤ/2`. The isomorphism of identifications in an equivalence
  has to be monoidal: over `ℚ`, `Q₈` gives two inequivalent extensions of `ℤ/2`-graded spaces whose
  identifications are isomorphic as functors.
-/

noncomputable section

universe w w' v u

open CategoryTheory MonoidalCategory Limits


namespace TensorCat

open Functor.LaxMonoidal

namespace CrossedExtensionSanity

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G]

/-- A faithful braided `G`-crossed fusion category as an extension of its trivial component. -/
def ofFaithful (X : BraidedGCrossedFusion.{w, w', v, u} k G)
    (h : X.crossed.grading.IsFaithful) :
    letI := X.crossed.trivialComponentBraided
    BraidedGCrossedExtension k G (X.crossed.grading.component 1).FullSubcategory :=
  letI := X.crossed.trivialComponentBraided
  { total := X
    isFaithful := h
    emb := 𝟭 _
    isTensorFunctor :=
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
    isEquivalence := inferInstance
    map_braiding := fun A B => by simp }

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- Only finite groups have extensions. -/
theorem finite_group (E : BraidedGCrossedExtension k G C) : Finite G :=
  E.finite

/-- Only fusion categories have extensions. -/
theorem isFusion_extended (E : BraidedGCrossedExtension k G C) : IsFusion k C :=
  E.isFusion

/-- A category with an extension has only scalars as endomorphisms of the unit. -/
theorem bijective_algebraMap (E : BraidedGCrossedExtension k G C) :
    Function.Bijective (algebraMap k (End (𝟙_ C))) :=
  E.bijective_algebraMap_unit

/-- Every object of degree `1` comes from `C`. -/
theorem exists_preimage (E : BraidedGCrossedExtension k G C)
    (A : (E.total.crossed.grading.component 1).FullSubcategory) :
    ∃ X : C, Nonempty (E.emb.obj X ≅ A) :=
  have := E.isEquivalence
  ⟨E.emb.objPreimage A, ⟨E.emb.objObjPreimageIso A⟩⟩

/-- The braiding of the trivial component on objects coming from `C` is that of `C`. -/
theorem braiding_emb (E : BraidedGCrossedExtension k G C) (X : C) :
    letI := E.total.crossed.trivialComponentBraided
    (β_ (E.emb.obj X) (E.emb.obj X)).hom =
      μ E.emb X X ≫ E.emb.map (β_ X X).hom ≫ inv (μ E.emb X X) := by
  let _ := E.total.crossed.trivialComponentBraided
  rw [← Category.assoc, IsIso.eq_comp_inv]
  exact (E.map_braiding X X).symm

/-- If `C` is symmetric then so is the trivial component of each of its extensions. -/
theorem trivialComponent_symmetric (E : BraidedGCrossedExtension k G C)
    (h : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) (X Y : C) :
    letI := E.total.crossed.trivialComponentBraided
    (β_ (E.emb.obj X) (E.emb.obj Y)).hom ≫ (β_ (E.emb.obj Y) (E.emb.obj X)).hom = 𝟙 _ := by
  let _ := E.total.crossed.trivialComponentBraided
  rw [← cancel_mono (μ E.emb X Y), Category.assoc, ← E.map_braiding Y X, ← Category.assoc,
    ← E.map_braiding X Y, Category.assoc, ← Functor.map_comp, h, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.id_comp]

/-- Every extension is equivalent to itself. -/
theorem isEquivalent_refl (E : BraidedGCrossedExtension k G C) : E.IsEquivalent E := by
  refine ⟨BraidedGCrossed.Hom.id _, inferInstanceAs (𝟭 _).IsEquivalence,
    Functor.rightUnitor _, ?_⟩
  exact inferInstanceAs (NatTrans.IsMonoidal (Functor.rightUnitor _).hom)

/-- Equivalence of extensions is symmetric and transitive. -/
theorem isEquivalent_symm_trans :
    (∀ E E' : BraidedGCrossedExtension k G C, E.IsEquivalent E' → E'.IsEquivalent E) ∧
      ∀ E E' E'' : BraidedGCrossedExtension k G C, E.IsEquivalent E' → E'.IsEquivalent E'' →
        E.IsEquivalent E'' :=
  ⟨fun _ _ h => h.symm, fun _ _ _ h h' => h.trans h'⟩

/-- **Skeletons.** Every extension is equivalent to one in whose category isomorphic objects are
equal. -/
theorem exists_isEquivalent_skeletal (E : BraidedGCrossedExtension k G C) :
    ∃ E' : BraidedGCrossedExtension k G C, E.IsEquivalent E' ∧ Skeletal E'.total.carrier :=
  FurtherTheory.ExtensionTransport.exists_isEquivalent_skeletal E

/-- **The equivariantization is braided**, by the crossed braiding on each degree followed by
the equivariant structure. -/
theorem exists_equivariant_braiding (E : BraidedGCrossedExtension k G C) :
    ∃ b : BraidedCategory (Equivariant E.total.crossed.action),
      ∀ (X Y : Equivariant E.total.crossed.action) (g : G) (W : E.total.carrier)
        (hW : E.total.crossed.grading.component g W) (j : W ⟶ X.obj),
        j ▷ Y.obj ≫ (b.braiding X Y).hom.1 =
          (E.total.crossed.braiding g W hW Y.obj).hom ≫ (Y.u g).hom ▷ W ≫ Y.obj ◁ j :=
  ⟨E.total.crossed.equivariantBraidedCategory, fun X Y _ _ hW j =>
    E.total.crossed.whiskerRight_comp_equivariantBraiding X Y hW j⟩

/-- An equivalence of extensions fixes the objects coming from `C`, up to isomorphism. -/
theorem exists_obj_iso {E E' : BraidedGCrossedExtension k G C} (h : E.IsEquivalent E') :
    ∃ F : BraidedGCrossed.Hom E.total.crossed E'.total.crossed, F.functor.IsEquivalence ∧
      ∀ X : C, Nonempty (F.functor.obj (E.emb.obj X).obj ≅ (E'.emb.obj X).obj) := by
  obtain ⟨F, hF, θ, _⟩ := h
  exact ⟨F, hF, fun X => ⟨θ.app X⟩⟩

/-- **The induced symmetry.**  Through the identification each translation by `g` gives an
autoequivalence of `C`, and it carries the braiding of `C` to the braiding of the trivial
component. -/
theorem exists_inducedSymmetry (E : BraidedGCrossedExtension k G C) (g : G) :
    letI := E.total.crossed.trivialComponentBraided
    (∀ X Y : C,
      μ (E.emb ⋙ E.total.crossed.translateComponent g) X Y ≫
          (E.emb ⋙ E.total.crossed.translateComponent g).map (β_ X Y).hom =
        (β_ ((E.emb ⋙ E.total.crossed.translateComponent g).obj X)
            ((E.emb ⋙ E.total.crossed.translateComponent g).obj Y)).hom ≫
          μ (E.emb ⋙ E.total.crossed.translateComponent g) Y X) ∧
      ∃ T : C ⥤ C, T.IsEquivalence ∧
        Nonempty (T ⋙ E.emb ≅ E.emb ⋙ E.total.crossed.translateComponent g) := by
  let _ := E.total.crossed.trivialComponentBraided
  have := E.isEquivalence
  refine ⟨fun X Y => ?_, E.emb ⋙ E.total.crossed.translateComponent g ⋙ E.emb.inv,
    inferInstance, ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.emb
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ E.emb.asEquivalence.counitIso ≪≫
        Functor.rightUnitor _)⟩⟩
  change (μ (E.total.crossed.translateComponent g) (E.emb.obj X) (E.emb.obj Y) ≫
        (E.total.crossed.translateComponent g).map (μ E.emb X Y)) ≫
      (E.total.crossed.translateComponent g).map (E.emb.map (β_ X Y).hom) =
    (β_ _ _).hom ≫ μ (E.total.crossed.translateComponent g) (E.emb.obj Y) (E.emb.obj X) ≫
      (E.total.crossed.translateComponent g).map (μ E.emb Y X)
  rw [Category.assoc, ← Functor.map_comp, E.map_braiding X Y, Functor.map_comp, ← Category.assoc]
  exact (congrArg (· ≫ _) (E.total.crossed.trivialComponentAction.2 g (E.emb.obj X)
    (E.emb.obj Y))).trans (Category.assoc _ _ _)

/-- Equivalent extensions induce the same translations of the objects coming from `C`. -/
theorem nonempty_translate_iso {E E' : BraidedGCrossedExtension k G C} (h : E.IsEquivalent E') :
    ∃ F : BraidedGCrossed.Hom E.total.crossed E'.total.crossed, F.functor.IsEquivalence ∧
      ∀ (g : G) (X : C), Nonempty (F.functor.obj ((E.total.crossed.action.F g).obj (E.emb.obj X).obj)
        ≅ (E'.total.crossed.action.F g).obj (E'.emb.obj X).obj) := by
  obtain ⟨F, hF, θ, _⟩ := h
  exact ⟨F, hF, fun g X => ⟨(F.η g).app (E.emb.obj X).obj ≪≫
    (E'.total.crossed.action.F g).mapIso (θ.app X)⟩⟩

end General

section Examples

open BraidedGCrossedFusion

attribute [local instance] BraidedGCrossed.trivialComponentBraided

/-- Graded vector spaces of the permutations of three letters extend their component of degree
`1`, and every permutation is the degree of a non-zero object. -/
theorem exists_extension_symmetricGroup :
    ∃ (X : BraidedGCrossedFusion.{0, 0, 0, 1} ℂ (Equiv.Perm (Fin 3)))
      (E : BraidedGCrossedExtension ℂ (Equiv.Perm (Fin 3))
        (X.crossed.grading.component 1).FullSubcategory),
      E.total = X ∧ ∃ (g : Equiv.Perm (Fin 3)) (A : X.carrier),
        IsEmpty ((X.crossed.action.F g).obj A ≅ A) := by
  obtain ⟨X, hX, h⟩ := exists_obj_complex_symmetricGroup
  exact ⟨X, ofFaithful X hX, rfl, h⟩

/-- With a trivial group the semion category extends itself. -/
theorem semionObj_isFaithful : (semionObj PUnit.{1}).crossed.grading.IsFaithful := fun g => by
  obtain ⟨A, _, hA⟩ := semionObj_braiding PUnit.{1}
  refine ⟨A.obj, Or.inl rfl, fun hz => hA ?_⟩
  exact ObjectProperty.hom_ext _
    ((Functor.map_isZero (tensorLeft A.obj) hz).eq_of_src _ _)

/-- The semion category extends itself with its braiding, which is not symmetric. -/
theorem exists_extension_semion :
    ∃ (X : BraidedGCrossedFusion.{0, 0, 0, 1} ℂ PUnit.{1})
      (E : BraidedGCrossedExtension ℂ PUnit.{1}
        (X.crossed.grading.component 1).FullSubcategory),
      E.total = X ∧ ∃ A : (X.crossed.grading.component 1).FullSubcategory,
        (X.crossed.trivialComponentBraided.braiding A A).hom ≫
          (X.crossed.trivialComponentBraided.braiding A A).hom ≠ 𝟙 _ := by
  obtain ⟨A, _, hA⟩ := semionObj_braiding PUnit.{1}
  exact ⟨semionObj _, ofFaithful _ semionObj_isFaithful, rfl, A, hA⟩

/-- For a group with more than one element the semion category, all in degree `1`, is the
category of no extension. -/
theorem not_extension_semion {G : Type w'} [Group G] (g : G) (hg : g ≠ 1) {C : Type 1}
    [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
    (E : BraidedGCrossedExtension ℂ G C) : E.total ≠ semionObj G := fun h => by
  obtain ⟨X, hX, hX0⟩ := h ▸ E.isFaithful g
  rcases hX with hX | hX
  · exact hg hX
  · exact hX0 hX

/-- **`Vec_{ℤ/2}`.** The semion category, graded by `ℤ/2`, extends its component of degree `1`:
the other degree holds a line squaring to the unit, with self-braiding `i`. -/
theorem exists_extension_semion_vecZModTwo :
    ∃ (E : BraidedGCrossedExtension ℂ (Multiplicative (ZMod 2))
        ((VecG.selfCrossedFusion VecG.semion).crossed.grading.component 1).FullSubcategory)
      (L : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)),
      E.total = VecG.selfCrossedFusion VecG.semion ∧
        (VecG.selfCrossedFusion VecG.semion).crossed.grading.component VecG.genTwo L ∧
          (β_ L L).hom = Complex.I • 𝟙 (L ⊗ L) := by
  obtain ⟨L, h₁, -, -, -, h₅⟩ := VecG.exists_extension_vecZModTwo
  exact ⟨VecG.selfExtension VecG.semion, L, rfl, h₁, h₅⟩

/-- Two extensions of the lines of `ℤ/2` by `ℤ/2` are not equivalent. -/
theorem exists_not_isEquivalent :
    ∃ E E' : BraidedGCrossedExtension ℂ (Multiplicative (ZMod 2))
      (VecG.Lines (Multiplicative (ZMod 2))), ¬ E.IsEquivalent E' :=
  VecG.exists_not_isEquivalent_crossedExtension

/-- **Equivalent extensions need not be isomorphic.** The semion category, as an extension by
`ℤ/2`, is equivalent to one to which no functor of crossed categories is injective on objects. -/
theorem exists_isEquivalent_not_injective :
    ∃ (G : Type) (_ : Group G) (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C)
      (_ : Linear ℂ C) (_ : MonoidalCategory C) (_ : BraidedCategory C)
      (E E' : BraidedGCrossedExtension ℂ G C), E.IsEquivalent E' ∧
        ∀ F : BraidedGCrossed.Hom E.total.crossed E'.total.crossed,
          ¬ Function.Injective F.functor.obj := by
  obtain ⟨A, B, h, ⟨e⟩⟩ := FurtherTheory.ExtensionTransport.exists_iso_ne_vecG (k := ℂ)
    (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion) VecG.one_ne_genTwo.symm
  exact ⟨_, _, _, _, _, _, _, _, VecG.selfExtension VecG.semion,
    FurtherTheory.ExtensionTransport.exists_isEquivalent_not_injective _ e h⟩

/-- **A monoidal isomorphism of identifications is needed.** For the rational lines of the centre
of `Q₈` an equivalence of crossed categories carries one identification to another naturally,
though the extensions are not equivalent. -/
theorem exists_natural_not_isEquivalent :
    ∃ (G : Type) (_ : Group G) (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C)
      (_ : Linear ℚ C) (_ : MonoidalCategory C) (_ : BraidedCategory C)
      (E E' : BraidedGCrossedExtension ℚ G C),
      (∃ F : BraidedGCrossed.Hom E.total.crossed E'.total.crossed, F.functor.IsEquivalence ∧
        Nonempty ((E.emb ⋙ (E.total.crossed.grading.component 1).ι) ⋙ F.functor ≅
          E'.emb ⋙ (E'.total.crossed.grading.component 1).ι)) ∧ ¬ E.IsEquivalent E' :=
  ⟨SoftIdentification.Two × SoftIdentification.Two, inferInstance, SoftIdentification.Base,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _,
    SoftIdentification.exists_iso_not_isEquivalent⟩

/-- **Equivalence of crossed categories.** Equivalent extensions have equivalent braided
`G`-crossed categories; but extensions with equivalent ones need not be equivalent, since the
objects coming from `C` have to be fixed too. -/
theorem isEquivalent_crossed :
    (∀ {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
      [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
      (E E' : BraidedGCrossedExtension k G C), E.IsEquivalent E' →
        BraidedGCrossed.IsEquivalent E.total.crossed E'.total.crossed) ∧
      ∃ (G : Type) (_ : Group G) (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C)
        (_ : Linear ℚ C) (_ : MonoidalCategory C) (_ : BraidedCategory C)
        (E E' : BraidedGCrossedExtension ℚ G C),
        BraidedGCrossed.IsEquivalent E.total.crossed E'.total.crossed ∧ ¬ E.IsEquivalent E' := by
  refine ⟨fun E E' ⟨F, hF, _⟩ => (BraidedGCrossed.isEquivalent_iff_exists_hom _ _).2 ⟨F, hF⟩, ?_⟩
  obtain ⟨G, _, C, _, _, _, _, _, E, E', ⟨F, hF, _⟩, h⟩ := exists_natural_not_isEquivalent
  exact ⟨G, _, C, _, _, _, _, _, E, E',
    (BraidedGCrossed.isEquivalent_iff_exists_hom _ _).2 ⟨F, hF⟩, h⟩

/-- An extension of a fusion category has `|G|` times its dimension. -/
theorem card_mul_FPdimCat {k : Type w} [Field k] [IsAlgClosed k] {G : Type} [Group G] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [IsFusion k C] (E : BraidedGCrossedExtension k G C) :
    (Nat.card G : ℝ) * FPdimCat k C = FPdimCat k E.total.carrier :=
  E.card_mul_FPdimCat

end Examples

section Inversion

open InversionHom

/-- Inversion on the lines of `ℤ/3`, an equivalence of the extension of the lines by themselves,
does not fix them: the condition on the identifications in equivalence is not automatic. -/
theorem exists_equivalence_not_fixing :
    ∃ (E : BraidedGCrossedExtension ℂ PUnit.{1} Lines)
      (F : BraidedGCrossed.Hom E.total.crossed E.total.crossed), F.functor.IsEquivalence ∧
        IsEmpty ((E.emb ⋙ (E.total.crossed.grading.component 1).ι) ⋙ F.functor ≅
          E.emb ⋙ (E.total.crossed.grading.component 1).ι) :=
  ⟨{ total := linesTotal
     isFaithful := fun _ => ⟨𝟙_ Lines, Or.inl rfl, linesUnit_not_isZero⟩
     emb := BraidedGCrossed.overPUnitEmb ℂ Lines
     isTensorFunctor := BraidedGCrossed.overPUnitEmb_isTensorFunctor ℂ Lines
     isEquivalence := BraidedGCrossed.overPUnitEmb_isEquivalence ℂ Lines
     map_braiding := BraidedGCrossed.overPUnitEmb_map_braiding ℂ Lines },
    inversionHom, inversionHom_isEquivalence, isEmpty_inversionHom_fixes⟩

end Inversion

end CrossedExtensionSanity

end TensorCat

end
