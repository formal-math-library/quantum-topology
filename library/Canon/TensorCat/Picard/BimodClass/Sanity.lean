/-
Tests for 2-subgroups of the Brauer–Picard 2-group, their categorical groups and their nerves.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.Outer.CategoricalGroup
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.Outer.Lines
import Canon.Lemmas.TensorCat.GradedExtension.CompositeFamily
import Canon.Lemmas.TensorCat.Picard.InvertibleBimodule
import Canon.Lemmas.TensorCat.Picard.LabelClass
import Canon.Lemmas.TensorCat.Picard.Nerve.Homotopy
import Canon.Lemmas.TensorCat.Picard.Nerve.Kan
import Canon.Lemmas.TensorCat.Picard.PresentationUnique
import Canon.Lemmas.TensorCat.Picard.SupportTwist
import Canon.Lemmas.TensorCat.Picard.UnitCoherence
import Canon.TensorCat.BimoduleAssociator.Sanity
import Canon.TensorCat.Picard.BimodClass
import Canon.TensorCat.Picard.BrauerPicard
import Canon.TensorCat.Picard.Sanity
import Canon.TensorCat.TC.Composite.Sanity
import Canon.TensorCat.TC.Vect

/-!
# Tests for categorical 2-subgroups of the Brauer–Picard 2-group

* In every 2-subgroup the objects are invertible bimodule categories, two products of the same
  objects are joined by an equivalence of the 2-subgroup, and an idempotent object is the unit.
* In a presentation and in a simplex the equivalence of the unit with `C` is fixed by its
  equation, and an object that is its own square always has one.
* In a presentation the unit object acts on every object by the unit law, named by the left
  unitor; this needs the associator to name the associativity equivalence.
* For every group `G` the labels in `G`, all naming `C`, form a 2-subgroup which is not full and
  which the discrete categorical group of `G` presents.  The trivial one is presented by no
  discrete group of two elements, the one of `ℤ/2 × ℤ/2` not by that of `ℤ/4`.
* A 2-subgroup with all invertible bimodule categories and all equivalences is presented by what
  presents the Brauer–Picard categorical group; the module categories over the lines of `ℤ/3`
  form a proper one that is not trivial.
* The improper 2-subgroup consists of all invertible bimodule categories, all their equivalences
  and all composites.  Over lines a 2-simplex of it has two edges that are not `C`, with product
  `C` on the long edge.
* The 2-group `Out(C)` is a 2-subgroup: invertible bimodule categories that are `C` as left module
  categories. Its objects are the `M_F` of the tensor autoequivalences `F` of `C`, with
  `M_F ⊠ M_G = M_{F ∘ G}`, and `M_F` is `C` exactly when `F` is a conjugation. The homotopy groups of
  its nerve are the tensor autoequivalences modulo conjugations, the invertible objects of the
  Drinfeld centre and `k^×`. Over lines it is neither trivial nor all of `BrPic(C)`.
* The 2-group `Pic(C)` is a 2-subgroup, presented by the braided autoequivalences of `C`.
* An associativity isomorphism exists exactly when the identity is an associativity equivalence;
  for the unit laws of `C` one is determined on `(a, 1, 1)` and `(1, b, 1)` by its value at the
  units, and the associator of `C` is one; a sign that depends on which entries of a pair vanish
  makes it no longer natural, and two differ by a scalar when the target is invertible.
* In a simplex of labels the long edge is the product of the short ones in the order of the
  vertices, which for a non-commutative group fixes the orientation of the faces; the pentagon
  excludes the associator with its sign changed on one face of a 4-simplex.
* The nerve of all invertible bimodule categories is connected, with fundamental group the group
  of their classes, second group the automorphisms of the unit, third `k^×`, and trivial above.
-/

noncomputable section

namespace TensorCat.BimodClassSanity

open CategoryTheory MonoidalCategory BimodClass

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u t

variable {k : Type w} [Field k]

section General

variable {C : FinTensorCat.{w, w, w + 1} k} (S : BimodClass.{w, w, w + 1, t} k C)

/-- Every object of a 2-subgroup is an invertible bimodule category. -/
theorem isInvertible_toBimod (M : S.Obj) : (S.toBimod M).IsInvertible :=
  BimodClass.isInvertible S M

/-- Two products of the same objects are joined by an equivalence of the 2-subgroup. -/
theorem exists_isEquiv_of_products {M N L L' : S.Obj}
    (c : FinBimodCat.Composite (S.toBimod M) (S.toBimod N) (S.toBimod L))
    (c' : FinBimodCat.Composite (S.toBimod M) (S.toBimod N) (S.toBimod L'))
    (hc : S.IsComposite c) (hc' : S.IsComposite c') :
    ∃ H : S.toBimod L ⟶ S.toBimod L', S.IsEquiv H := by
  obtain ⟨H, hH, hHe⟩ := c.exists_isInduced_isEquivalence c' (𝟙 _) (𝟙 _)
    (inferInstanceAs (𝟭 (S.toBimod M).carrier).IsEquivalence)
    (inferInstanceAs (𝟭 (S.toBimod N).carrier).IsEquivalence)
  exact ⟨H, S.isHom_of_isInduced hc hc' (S.isHom_id M) (S.isHom_id N) hH, hHe⟩

/-- As in a group, an object that is its own square is the unit, up to an equivalence of the
2-subgroup. -/
theorem exists_isEquiv_unit_of_idempotent {M : S.Obj}
    (c : FinBimodCat.Composite (S.toBimod M) (S.toBimod M) (S.toBimod M)) (hc : S.IsComposite c) :
    ∃ F : S.toBimod M ⟶ S.toBimod S.unit, S.IsEquiv F := by
  obtain ⟨N, -, c', -, hc'⟩ := S.exists_inverse_obj M
  obtain ⟨u, hu⟩ := S.exists_leftUnit M
  obtain ⟨a, -, ha, -, -⟩ := FinBimodCat.Composite.exists_isAssociator c' u c c'
  have h := S.isHom_of_isAssociator hc' hu hc hc' ha
  exact ⟨a, h, S.isEquivalence_of_isHom h⟩

/-- The equivalences of a 2-subgroup compose and have inverses in it. -/
theorem isEquiv_comp_and_inverse {M N P : S.Obj} (F : S.toBimod M ⟶ S.toBimod N)
    (G : S.toBimod N ⟶ S.toBimod P) (hF : S.IsEquiv F) (hG : S.IsEquiv G) :
    S.IsEquiv (F ≫ G) ∧ ∃ J : S.toBimod N ⟶ S.toBimod M, S.IsEquiv J :=
  ⟨hF.comp hG, (BimodClass.exists_inverse S hF).imp fun _ h => h.1⟩

/-- Every functor of a 2-subgroup is invertible in it, so none of them is zero. -/
theorem exists_inverse_of_isHom {M N : S.Obj} {F : S.toBimod M ⟶ S.toBimod N} (hF : S.IsHom F) :
    ∃ J : S.toBimod N ⟶ S.toBimod M, S.IsHom J ∧ Nonempty (F ≫ J ≅ 𝟙 _) ∧
      Nonempty (J ≫ F ≅ 𝟙 _) := by
  obtain ⟨J, ⟨η⟩, ⟨θ⟩⟩ :=
    FinBimodCat.exists_inverse_of_isEquivalence F (S.isEquivalence_of_isHom hF)
  exact ⟨J, S.isHom_inverse hF η θ, ⟨η⟩, ⟨θ⟩⟩

/-- As in a group, one can divide: for all objects `M` and `N` some product of `M` with an object is
`N`. -/
theorem exists_isComposite_right (M N : S.Obj) :
    ∃ (L : S.Obj) (c : FinBimodCat.Composite (S.toBimod M) (S.toBimod L) (S.toBimod N)),
      S.IsComposite c := by
  obtain ⟨M', c, -, hc, -⟩ := S.exists_inverse_obj M
  obtain ⟨L, cL, hL⟩ := S.exists_isComposite M' N
  obtain ⟨X, cX, hX⟩ := S.exists_isComposite M L
  obtain ⟨u, hu⟩ := S.exists_leftUnit N
  obtain ⟨a, -, ha, -, -⟩ := FinBimodCat.Composite.exists_isAssociator c u cL cX
  obtain ⟨J, hJ, -, -⟩ := exists_inverse_of_isHom S (S.isHom_of_isAssociator hc hu hL hX ha)
  exact ⟨L, _, S.isComposite_postcomp hJ hX⟩

/-- The unit is its own square, so the nerve has a vertex at the unit. -/
theorem exists_unit_square :
    ∃ c : FinBimodCat.Composite (S.toBimod S.unit) (S.toBimod S.unit) (S.toBimod S.unit),
      S.IsComposite c :=
  S.exists_leftUnit S.unit

/-- The unit constraint of a presentation exists and is fixed by its equation: any two equivalences
of the unit object with `C` that carry the unitor at the unit to the multiplication are
isomorphic. -/
theorem exists_unique_unit_coherence {P : Type*} [Category P] [MonoidalCategory P]
    (d : S.GroupPresentation P) :
    ∃ U : S.toBimod (d.obj (𝟙_ P)) ⟶ FinBimodCat.regular C, U.toFunctor.IsEquivalence ∧
      (d.tensor (𝟙_ P) (𝟙_ P)).IsInduced (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
        U U (d.map (λ_ (𝟙_ P)).hom ≫ U) ∧
      ∀ U' : S.toBimod (d.obj (𝟙_ P)) ⟶ FinBimodCat.regular C, U'.toFunctor.IsEquivalence →
        (d.tensor (𝟙_ P) (𝟙_ P)).IsInduced
          (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
          U' U' (d.map (λ_ (𝟙_ P)).hom ≫ U') → Nonempty (U' ≅ U) := by
  obtain ⟨U, hU, h⟩ := d.exists_unitor
  exact ⟨U, hU, h, fun U' hU' h' =>
    (d.tensor (𝟙_ P) (𝟙_ P)).nonempty_iso_of_unitor _ (d.map_isEquiv _).2 hU hU' h h'⟩

/-- The unit constraint of a simplex exists at every vertex and is fixed by its equation. -/
theorem exists_unique_simplex_unit {ι : Type} [Preorder ι] (x : S.Simplex ι) (i : ι) :
    ∃ U : S.toBimod (x.edge i i le_rfl) ⟶ FinBimodCat.regular C, U.toFunctor.IsEquivalence ∧
      (x.triangle (le_refl i) (le_refl i)).IsInduced
        (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) U U U ∧
      ∀ U' : S.toBimod (x.edge i i le_rfl) ⟶ FinBimodCat.regular C,
        U'.toFunctor.IsEquivalence →
        (x.triangle (le_refl i) (le_refl i)).IsInduced
          (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) U' U' U' →
            Nonempty (U' ≅ U) := by
  obtain ⟨U, hU, h⟩ := x.exists_unit i
  refine ⟨U, hU, h, fun U' hU' h' =>
    (x.triangle (le_refl i) (le_refl i)).nonempty_iso_of_unitor (𝟙 _)
      (inferInstanceAs (𝟭 (S.toBimod (x.edge i i le_rfl)).carrier).IsEquivalence) hU hU' ?_ ?_⟩
  · exact IsInducedFunctor.of_iso (Bicategory.leftUnitor U).symm h
  · exact IsInducedFunctor.of_iso (Bicategory.leftUnitor U').symm h'

/-- The unit object of a presentation acts on every object by the unit law, named by the left
unitor: the associator of `(𝟙, 𝟙, Y)` and the triangle carry the unit constraint at the unit over
to `Y`. -/
theorem isInduced_tensor_unit_left {P : Type*} [Category P] [MonoidalCategory P]
    (d : S.GroupPresentation P) (U : S.toBimod (d.obj (𝟙_ P)) ⟶ FinBimodCat.regular C)
    (hU : U.toFunctor.IsEquivalence)
    (h : (d.tensor (𝟙_ P) (𝟙_ P)).IsInduced
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) U U (d.map (λ_ (𝟙_ P)).hom ≫ U))
    (Y : P) :
    (d.tensor (𝟙_ P) Y).IsInduced (FinBimodCat.Composite.leftUnit (S.toBimod (d.obj Y))) U (𝟙 _)
      (d.map (λ_ Y).hom) := by
  let M := S.toBimod (d.obj Y)
  obtain ⟨L, hL, hLe⟩ := (d.tensor (𝟙_ P) Y).exists_isInduced_isEquivalence
    (FinBimodCat.Composite.leftUnit M) U (𝟙 M) hU (inferInstanceAs (𝟭 M.carrier).IsEquivalence)
  have hl : (d.map (λ_ Y).hom).toFunctor.IsEquivalence := (d.map_isEquiv _).2
  obtain ⟨J, ⟨η⟩, ⟨ε⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence _ hl
  let E : M ⟶ M := J ≫ L
  have h₁ : (FinBimodCat.Composite.leftUnit M).IsInduced (FinBimodCat.Composite.leftUnit M)
      (𝟙 _) E E :=
    isInducedFunctor_ofLeftAction M.leftAction_bilinear M.leftAction_bilinear E
  have a₀ := isAssociator_id_of_assocIso (leftUnitAssocIso M)
  have hl' : L ≅ d.map (λ_ Y).hom ≫ E :=
    (Bicategory.leftUnitor L).symm ≪≫ Bicategory.whiskerRightIso η.symm L ≪≫
      Bicategory.associator _ _ _
  obtain ⟨i₁⟩ := d.map_id (𝟙_ P)
  obtain ⟨i₂⟩ := d.map_id Y
  have hX : (d.tensor (𝟙_ P ⊗ 𝟙_ P) Y).IsInduced (FinBimodCat.Composite.leftUnit M)
      (d.map (λ_ (𝟙_ P)).hom ≫ U) (𝟙 M) (d.map ((λ_ (𝟙_ P)).hom ⊗ₘ 𝟙 Y) ≫ L) :=
    IsInducedFunctor.congr (FinBimodCat.Composite.leftUnit M).isBimoduleBalanced (Iso.refl _)
      (Bicategory.rightUnitor (d.map (𝟙 Y)) ≪≫ i₂ : d.map (𝟙 Y) ≫ 𝟙 M ≅ 𝟙 M)
      (IsInducedFunctor.comp (d.map_tensor _ _) hL)
  have hY : (d.tensor (𝟙_ P) (𝟙_ P ⊗ Y)).IsInduced (FinBimodCat.Composite.leftUnit M)
      U L (d.map (𝟙 (𝟙_ P) ⊗ₘ (λ_ Y).hom) ≫ L ≫ E) :=
    IsInducedFunctor.congr (FinBimodCat.Composite.leftUnit M).isBimoduleBalanced
      (Bicategory.whiskerRightIso i₁ _ ≪≫ Bicategory.leftUnitor _ ≪≫ Bicategory.rightUnitor U)
      (Bicategory.whiskerLeftIso _ (Bicategory.leftUnitor E) ≪≫ hl'.symm)
      (IsInducedFunctor.comp (d.map_tensor _ _) (IsInducedFunctor.comp hL h₁))
  obtain ⟨e⟩ := FinBimodCat.Composite.IsAssociator.nonempty_iso_comp
    (d.map_associator (𝟙_ P) (𝟙_ P) Y) a₀ h hX hL hY
  obtain ⟨c⟩ := d.map_comp (α_ (𝟙_ P) (𝟙_ P) Y).hom (𝟙 (𝟙_ P) ⊗ₘ (λ_ Y).hom)
  have htri : (α_ (𝟙_ P) (𝟙_ P) Y).hom ≫ (𝟙 (𝟙_ P) ⊗ₘ (λ_ Y).hom) =
      (λ_ (𝟙_ P)).hom ⊗ₘ 𝟙 Y := by
    rw [id_tensorHom, tensorHom_id, MonoidalCategory.triangle, unitors_equal]
  rw [htri] at c
  let K := d.map ((λ_ (𝟙_ P)).hom ⊗ₘ 𝟙 Y)
  have hK : (K ≫ L).toFunctor.IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ K.toFunctor L.toFunctor (d.map_isEquiv _).2 hLe
  obtain ⟨J', -, ⟨ε'⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence (K ≫ L) hK
  have e' : (K ≫ L) ≫ E ≅ K ≫ L :=
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso c L) E ≪≫
      Bicategory.associator _ _ _ ≪≫ Bicategory.associator _ _ _ ≪≫ e.symm ≪≫
      Bicategory.rightUnitor _
  have hE : E ≅ 𝟙 M :=
    (Bicategory.leftUnitor E).symm ≪≫ Bicategory.whiskerRightIso ε'.symm E ≪≫
      Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso J' e' ≪≫ ε'
  exact IsInducedFunctor.of_iso
    (hl' ≪≫ Bicategory.whiskerLeftIso _ hE ≪≫ Bicategory.rightUnitor _) hL

end General

variable (C : FinTensorCat.{w, w, w + 1} k)

/-- An equivalence of the trivial 2-subgroup is the identity up to isomorphism. -/
theorem isEquiv_unitClass_iff {M N : (labelClass C PUnit.{1}).Obj}
    (F : (labelClass C PUnit.{1}).toBimod M ⟶ (labelClass C PUnit.{1}).toBimod N) :
    (labelClass C PUnit.{1}).IsEquiv F ↔ Nonempty (F ≅ 𝟙 (FinBimodCat.regular C)) :=
  ⟨fun h => h.1.2, fun h => ⟨⟨Subsingleton.elim _ _, h⟩,
    (labelClass C PUnit.{1}).isEquivalence_of_isHom ⟨Subsingleton.elim _ _, h⟩⟩⟩

/-- The labels do not form a full 2-subgroup: the identity of `C` joins no two different
labels. -/
theorem not_isHom_of_ne (G : Type) [Group G] (a b : G) (h : a ≠ b) :
    ¬ (labelClass C G).IsHom (M := a) (N := b) (𝟙 (FinBimodCat.regular C)) :=
  fun h' => h h'.1

/-- The trivial categorical group presents the trivial 2-subgroup. -/
def unitPresentation : (labelClass C PUnit.{1}).GroupPresentation (Discrete PUnit.{1}) :=
  discretePresentation C PUnit.{1}

/-- Every monoidal category that presents the trivial 2-subgroup has exactly one morphism
between any two objects. -/
theorem unique_hom_of_presentation {P : Type*} [Category P] [MonoidalCategory P]
    (d : (labelClass C PUnit.{1}).GroupPresentation P) (X Y : P) : ∃! _f : X ⟶ Y, True := by
  obtain ⟨f, -⟩ := d.map_surjective (X := X) (Y := Y) (𝟙 (FinBimodCat.regular C))
    ((isEquiv_unitClass_iff C _).2 ⟨Iso.refl _⟩)
  refine ⟨f, trivial, fun g _ => d.map_injective ?_⟩
  obtain ⟨a⟩ := (isEquiv_unitClass_iff C _).1 (d.map_isEquiv g)
  obtain ⟨b⟩ := (isEquiv_unitClass_iff C _).1 (d.map_isEquiv f)
  exact ⟨a ≪≫ b.symm⟩

/-- The discrete group with two elements does not present the trivial 2-subgroup: its two objects
are not isomorphic. -/
theorem isEmpty_presentation_discrete_two :
    IsEmpty ((labelClass C PUnit.{1}).GroupPresentation
      (Discrete (Multiplicative (ZMod 2)))) := by
  refine ⟨fun d => ?_⟩
  obtain ⟨f, -⟩ := unique_hom_of_presentation C d ⟨Multiplicative.ofAdd 0⟩
    ⟨Multiplicative.ofAdd 1⟩
  exact absurd (Discrete.eq_of_hom f) (by decide)

/-- The products of a presentation are those of the labels, and the unit names the unit. -/
theorem obj_tensor_of_presentation {G : Type} [Group G] {P : Type*} [Category P]
    [MonoidalCategory P] (d : (labelClass C G).GroupPresentation P) (X Y : P) :
    (show G from d.obj X) * (show G from d.obj Y) = (show G from d.obj (X ⊗ Y)) ∧
      (show G from d.obj (𝟙_ P)) = 1 := by
  obtain ⟨F, hF, -⟩ := d.exists_unit
  exact ⟨(d.tensor_isComposite X Y).1, hF.1⟩

/-- The discrete group `ℤ/4` does not present the labels in `ℤ/2 × ℤ/2`: the products of a
presentation are those of the 2-subgroup. -/
theorem isEmpty_presentation_cyclic_four :
    IsEmpty ((labelClass C (Multiplicative (ZMod 2 × ZMod 2))).GroupPresentation
      (Discrete (Multiplicative (ZMod 4)))) := by
  refine ⟨fun d => ?_⟩
  let x : Discrete (Multiplicative (ZMod 4)) := ⟨Multiplicative.ofAdd 1⟩
  obtain ⟨h, h1⟩ := obj_tensor_of_presentation C d x x
  have hsq : ∀ a : Multiplicative (ZMod 2 × ZMod 2), a * a = 1 := by decide
  obtain ⟨f, -⟩ := d.map_surjective (X := x ⊗ x) (Y := 𝟙_ _) (𝟙 (FinBimodCat.regular C))
    ⟨⟨(h.symm.trans (hsq _)).trans h1.symm, ⟨Iso.refl _⟩⟩,
      inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩
  exact absurd (show Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd 1 = 1 from
    Discrete.eq_of_hom f) (by decide)

/-- A single object does not present the labels in `ℤ/2`: both labels are named. -/
theorem isEmpty_presentation_point :
    IsEmpty ((labelClass C (Multiplicative (ZMod 2))).GroupPresentation (Discrete PUnit.{1})) := by
  refine ⟨fun d => ?_⟩
  obtain ⟨X, F, hF, -⟩ := d.exists_obj (show Multiplicative (ZMod 2) from Multiplicative.ofAdd 1)
  obtain ⟨X', F', hF', -⟩ := d.exists_obj (show Multiplicative (ZMod 2) from 1)
  have e : (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
    rw [← show (show Multiplicative (ZMod 2) from d.obj X) = Multiplicative.ofAdd 1 from hF.1,
      ← show (show Multiplicative (ZMod 2) from d.obj X') = 1 from hF'.1, Subsingleton.elim X X']
  exact absurd e (by decide)

/-- In a presentation every object is invertible for the tensor product and every morphism is
an isomorphism. -/
theorem isUnit_and_isIso_of_presentation {P : Type} [Category.{0} P] [MonoidalCategory P]
    (d : (labelClass C (Multiplicative (ZMod 2))).GroupPresentation P) (x : Skeleton P) :
    IsUnit x ∧ ∀ {X Y : P} (f : X ⟶ Y), IsIso f :=
  ⟨d.isCategoricalGroup.isUnit_skeleton x, fun f => d.isCategoricalGroup.all_isIso f⟩

/-- For every group `G`, the discrete categorical group of `G` presents a 2-subgroup, with an
element for each name. -/
theorem groupPresentation_discrete (G : Type) [Group G] :
    ∃ S : BimodClass.{w, w, w + 1, 0} k C, Nonempty (S.GroupPresentation (Discrete G)) :=
  ⟨labelClass C G, ⟨discretePresentation C G⟩⟩

/-- Neither the chosen composites nor the unitors matter: two presentations of a 2-subgroup are
monoidally equivalent. -/
theorem exists_monoidalEquivalence_of_presentations
    {S : BimodClass.{w, w, w + 1, w + 1} k C} {P P' : Type (w + 2)} [Category.{w + 2} P]
    [MonoidalCategory P] [Category.{w + 2} P'] [MonoidalCategory P'] (d : S.GroupPresentation P)
    (d' : S.GroupPresentation P') : ∃ e : P ≌ P', Nonempty e.functor.Monoidal :=
  GroupPresentation.exists_monoidalEquivalence d d'

/-- Four composites have an associativity isomorphism exactly when the identity is their
associativity equivalence. -/
theorem nonempty_assocIso_iff_isAssociator {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C}
    (cP : FinBimodCat.Composite M₁ M₂ M₁₂) (cX : FinBimodCat.Composite M₁₂ M₃ X)
    (cQ : FinBimodCat.Composite M₂ M₃ M₂₃) (cY : FinBimodCat.Composite M₁ M₂₃ X) :
    Nonempty (AssocIso cP cX cQ cY) ↔
      FinBimodCat.Composite.IsAssociator cP cX cQ cY (𝟙 X) :=
  ⟨fun ⟨a⟩ => isAssociator_id_of_assocIso a, fun h => nonempty_assocIso h (Iso.refl _)⟩

/-- The associator of `C` is an associativity isomorphism of its unit laws. -/
theorem assocIso_leftUnit_apply (a b c : C.carrier) :
    (leftUnitAssocIso (FinBimodCat.regular C)).iso a b c = α_ a b c :=
  rfl

/-- Two associativity isomorphisms of the unit laws of `C` that agree at the unit objects agree
at each `(a, 1, 1)`. -/
theorem assocIso_eq_of_unit
    (a b : AssocIso (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)))
    (h : a.iso (𝟙_ C.carrier) (𝟙_ C.carrier) (𝟙_ C.carrier) =
      b.iso (𝟙_ C.carrier) (𝟙_ C.carrier) (𝟙_ C.carrier)) (m : C.carrier) :
    a.iso m (𝟙_ C.carrier) (𝟙_ C.carrier) = b.iso m (𝟙_ C.carrier) (𝟙_ C.carrier) := by
  let I : C.carrier := 𝟙_ C.carrier
  have hl : (a.iso (m ⊗ I : C.carrier) I I).hom ≫ (α_ m I (I ⊗ I)).hom =
      (b.iso (m ⊗ I : C.carrier) I I).hom ≫ (α_ m I (I ⊗ I)).hom := by
    have h₁ := a.iso_left m I I I
    have h₂ := b.iso_left m I I I
    change (α_ m I I).hom ▷ I ≫ (α_ m (I ⊗ I) I).hom ≫ m ◁ (a.iso I I I).hom =
      (a.iso (m ⊗ I : C.carrier) I I).hom ≫ (α_ m I (I ⊗ I)).hom at h₁
    change (α_ m I I).hom ▷ I ≫ (α_ m (I ⊗ I) I).hom ≫ m ◁ (b.iso I I I).hom =
      (b.iso (m ⊗ I : C.carrier) I I).hom ≫ (α_ m I (I ⊗ I)).hom at h₂
    exact h₁.symm.trans ((congrArg (fun e : _ ≅ _ =>
      (α_ m I I).hom ▷ I ≫ (α_ m (I ⊗ I) I).hom ≫ m ◁ e.hom) h).trans h₂)
  have n₁ := a.iso_naturality (ρ_ m).hom (𝟙 I) (𝟙 I)
  have n₂ := b.iso_naturality (ρ_ m).hom (𝟙 I) (𝟙 I)
  change ((ρ_ m).hom ▷ I ≫ m ◁ 𝟙 I) ▷ I ≫ (m ⊗ I) ◁ 𝟙 I ≫ (a.iso m I I).hom =
    (a.iso (m ⊗ I : C.carrier) I I).hom ≫ (ρ_ m).hom ▷ (I ⊗ I) ≫
      m ◁ (𝟙 I ▷ I ≫ I ◁ 𝟙 I) at n₁
  change ((ρ_ m).hom ▷ I ≫ m ◁ 𝟙 I) ▷ I ≫ (m ⊗ I) ◁ 𝟙 I ≫ (b.iso m I I).hom =
    (b.iso (m ⊗ I : C.carrier) I I).hom ≫ (ρ_ m).hom ▷ (I ⊗ I) ≫
      m ◁ (𝟙 I ▷ I ≫ I ◁ 𝟙 I) at n₂
  rw [(Iso.cancel_iso_hom_right (C := C.carrier) _ _ (α_ m I (I ⊗ I))).1 hl] at n₁
  have key := n₁.trans n₂.symm
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id] at key
  have k' := ((whiskerRightIso (whiskerRightIso (ρ_ m) I) I).cancel_iso_hom_left _ _).1 key
  exact Iso.ext ((Category.id_comp _).symm.trans (k'.trans (Category.id_comp _)))

/-- Two associativity isomorphisms of the unit laws of `C` that agree at the unit objects agree
at each `(1, b, 1)`, as they carry the balancing. -/
theorem assocIso_middle_eq_of_unit
    (a a' : AssocIso (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)))
    (h : a.iso (𝟙_ C.carrier) (𝟙_ C.carrier) (𝟙_ C.carrier) =
      a'.iso (𝟙_ C.carrier) (𝟙_ C.carrier) (𝟙_ C.carrier)) (b : C.carrier) :
    a.iso (𝟙_ C.carrier) b (𝟙_ C.carrier) = a'.iso (𝟙_ C.carrier) b (𝟙_ C.carrier) := by
  let I : C.carrier := 𝟙_ C.carrier
  have h₁ := a.iso_balancing_left I b I I
  have h₂ := a'.iso_balancing_left I b I I
  change (α_ I b I).hom ▷ I ≫ (a.iso I (b ⊗ I : C.carrier) I).hom ≫ I ◁ (α_ b I I).hom =
    (a.iso (I ⊗ b : C.carrier) I I).hom ≫ (α_ I b (I ⊗ I)).hom at h₁
  change (α_ I b I).hom ▷ I ≫ (a'.iso I (b ⊗ I : C.carrier) I).hom ≫ I ◁ (α_ b I I).hom =
    (a'.iso (I ⊗ b : C.carrier) I I).hom ≫ (α_ I b (I ⊗ I)).hom at h₂
  have e : (a.iso I (b ⊗ I : C.carrier) I).hom = (a'.iso I (b ⊗ I : C.carrier) I).hom := by
    have k := h₁.trans ((congrArg (fun i : _ ≅ _ => i.hom ≫ (α_ I b (I ⊗ I)).hom)
      (assocIso_eq_of_unit C a a' h (I ⊗ b : C.carrier))).trans h₂.symm)
    exact ((whiskerLeftIso I (α_ b I I)).cancel_iso_hom_right _ _).1
      (((whiskerRightIso (α_ I b I) I).cancel_iso_hom_left _ _).1 k)
  have n₁ := a.iso_naturality (𝟙 I) (ρ_ b).hom (𝟙 I)
  have n₂ := a'.iso_naturality (𝟙 I) (ρ_ b).hom (𝟙 I)
  change (𝟙 I ▷ (b ⊗ I) ≫ I ◁ (ρ_ b).hom) ▷ I ≫ (I ⊗ b) ◁ 𝟙 I ≫ (a.iso I b I).hom =
    (a.iso I (b ⊗ I : C.carrier) I).hom ≫ 𝟙 I ▷ ((b ⊗ I) ⊗ I) ≫
      I ◁ ((ρ_ b).hom ▷ I ≫ b ◁ 𝟙 I) at n₁
  change (𝟙 I ▷ (b ⊗ I) ≫ I ◁ (ρ_ b).hom) ▷ I ≫ (I ⊗ b) ◁ 𝟙 I ≫ (a'.iso I b I).hom =
    (a'.iso I (b ⊗ I : C.carrier) I).hom ≫ 𝟙 I ▷ ((b ⊗ I) ⊗ I) ≫
      I ◁ ((ρ_ b).hom ▷ I ≫ b ◁ 𝟙 I) at n₂
  rw [e] at n₁
  have key := n₁.trans n₂.symm
  simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp] at key
  refine Iso.ext ((Category.id_comp _).symm.trans
    ((((whiskerRightIso (whiskerLeftIso I (ρ_ b)) I).cancel_iso_hom_left _ _).1 key).trans
      (Category.id_comp _)))

/-- Two associativity isomorphisms between the same composites with an invertible target differ
by one nonzero scalar, as the relative product is universal. -/
theorem assocIso_unique_up_to_scalar {k : Type w} [Field k] [IsAlgClosed k]
    {C : FinTensorCat.{w, w, w + 1} k} [Simple (𝟙_ C.carrier)]
    {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C}
    {cP : FinBimodCat.Composite M₁ M₂ M₁₂} {cX : FinBimodCat.Composite M₁₂ M₃ X}
    {cQ : FinBimodCat.Composite M₂ M₃ M₂₃} {cY : FinBimodCat.Composite M₁ M₂₃ X}
    (hX : X.IsInvertible) (a b : AssocIso cP cX cQ cY) :
    ∃ z : kˣ, ∀ m n x, (b.iso m n x).hom = (z : k) • (a.iso m n x).hom :=
  AssocIso.exists_eq_smul hX a b

open SupportTwist in
/-- On pairs of vector spaces the associator with its sign changed on the pairs whose first entry
vanishes is no associativity isomorphism. -/
theorem not_exists_assocIso_supportTwist :
    ¬ ∃ a : AssocIso (FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.vect ℚ)))
        (FinBimodCat.Composite.leftUnit pairs) (FinBimodCat.Composite.leftUnit pairs)
        (FinBimodCat.Composite.leftUnit pairs),
      ∀ (u v : (FinTensorCat.vect ℚ).carrier) (x : pairs.carrier),
        a.iso u v x = twist pairs scalar u v x := by
  rintro ⟨a, ha⟩
  refine not_natural fun u v {x x'} h => ?_
  have e := a.iso_naturality (m := u) (m' := u) (n := v) (n' := v) (𝟙 u) (𝟙 v) h
  rw [ha u v x', ha u v x] at e
  change (𝟙 u ▷ v ≫ u ◁ 𝟙 v) ⊵ₗ x ≫ (u ⊗ v) ⊴ₗ h ≫ (twist pairs scalar u v x').hom =
    (twist pairs scalar u v x).hom ≫ 𝟙 u ⊵ₗ (v ⊙ₗ x) ≫ u ⊴ₗ (𝟙 v ⊵ₗ x ≫ v ⊴ₗ h) at e
  simpa using e

/-- The simplex of labels with the ratios of a family of elements of `G` at its edges. -/
def labelSimplex (G : Type) [Group G] {ι : Type} [Preorder ι] (g : ι → G) :
    (labelClass C G).Simplex ι where
  edge i j _ := (g i)⁻¹ * g j
  triangle _ _ := FinBimodCat.Composite.leftUnit _
  triangle_isComposite _ _ := ⟨by group, isInduced_leftUnit C⟩
  exists_unit _ := ⟨𝟙 (FinBimodCat.regular C), inferInstanceAs (𝟭 C.carrier).IsEquivalence,
    isInduced_leftUnit C⟩
  tetrahedron _ _ _ := leftUnitAssocIso (FinBimodCat.regular C)
  pentagon _ _ _ _ (a : C.carrier) (b : C.carrier) (c : C.carrier) (d : C.carrier) :=
    (MonoidalCategory.pentagon a b c d).symm

/-- Pulling a simplex back along a monotone map of vertices reindexes it. -/
theorem sSet_map_labelSimplex (G : Type) [Group G] {m n : ℕ} (g : Fin (n + 1) → G)
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    (labelClass C G).sSet.map f.op (labelSimplex C G g) =
      labelSimplex C G (g ∘ f.toOrderHom) :=
  rfl

/-- In a simplex of labels the long edge of every triangle is the product of the short ones, in
the order of the vertices; in particular every edge from a vertex to itself is the unit. -/
theorem edge_mul (G : Type) [Group G] {ι : Type} [Preorder ι] (x : (labelClass C G).Simplex ι)
    {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
    (show G from x.edge i j p) * (show G from x.edge j l q) =
        (show G from x.edge i l (p.trans q)) ∧ (show G from x.edge i i le_rfl) = 1 := by
  refine ⟨(x.triangle_isComposite p q).1, ?_⟩
  let a : G := x.edge i i le_rfl
  have h : a * a = a := (x.triangle_isComposite (le_refl i) (le_refl i)).1
  exact mul_left_cancel (h.trans (mul_one _).symm)

/-- In the nerve of every 2-subgroup an edge from a vertex to itself is the unit up to an
equivalence of bimodule categories. -/
theorem isEquivalent_edge_self {S : BimodClass.{w, w, w + 1, 0} k C} {ι : Type} [Preorder ι]
    (x : S.Simplex ι) (i : ι) :
    (S.toBimod (x.edge i i le_rfl)).IsEquivalent (FinBimodCat.regular C) :=
  let ⟨U, hU, _⟩ := x.exists_unit i
  ⟨U, hU⟩

/-- The nerve is oriented: of some 2-simplex of permutations the first face is the product of the
last and the zeroth in this order, and not in the other. -/
theorem exists_simplex_orientation :
    ∃ x : (labelClass C (Equiv.Perm (Fin 3))).sSet.obj (Opposite.op (SimplexCategory.mk 2)),
      let e : Fin 3 → Equiv.Perm (Fin 3) := fun i => ((labelClass C (Equiv.Perm (Fin 3))).sSet.map
        (SimplexCategory.δ (n := 1) i).op x).edge (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)
      e 2 * e 0 = e 1 ∧ e 0 * e 2 ≠ e 1 := by
  refine ⟨labelSimplex C (Equiv.Perm (Fin 3))
    ![1, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2], ?_⟩
  change ((1 : Equiv.Perm (Fin 3))⁻¹ * Equiv.swap 0 1) *
      ((Equiv.swap 0 1)⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2)) =
        (1 : Equiv.Perm (Fin 3))⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) ∧
    ((Equiv.swap 0 1)⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2)) *
      ((1 : Equiv.Perm (Fin 3))⁻¹ * Equiv.swap 0 1) ≠
        (1 : Equiv.Perm (Fin 3))⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2)
  decide

/-- In every 2-subgroup over vector spaces the unit has an object other than zero, as `C` has. -/
theorem exists_not_isZero_unit (S : BimodClass.{0, 0, 1, 0} ℚ (FinTensorCat.vect ℚ)) :
    ∃ m : (S.toBimod S.unit).carrier, ¬ Limits.IsZero m := by
  obtain ⟨F, hF⟩ := S.unit_isEquivalent
  let G := F.toFunctor
  refine ⟨G.objPreimage (𝟙_ (FinTensorCat.vect ℚ).carrier), fun hm => ?_⟩
  exact FinBimodCat.not_isZero_tensorUnit_vect ℚ
    ((G.map_isZero hm).of_iso (G.objObjPreimageIso _).symm)

/-- An isomorphism of rational vector spaces, with the sign changed if `flipped`. -/
def signIso (flipped : Bool) {X Y : (FinTensorCat.vect ℚ).carrier} (e : X ≅ Y) : X ≅ Y where
  hom := bif flipped then -e.hom else e.hom
  inv := bif flipped then -e.inv else e.inv
  hom_inv_id := by cases flipped <;> simp
  inv_hom_id := by cases flipped <;> simp

/-- The associativity isomorphism of the unit laws of finite-dimensional rational vector spaces,
with the sign changed if `flipped`. -/
def signedAssociator (flipped : Bool) :
    AssocIso (FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.vect ℚ)))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.vect ℚ)))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.vect ℚ)))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.vect ℚ))) where
  iso (a : (FinTensorCat.vect ℚ).carrier) (b : (FinTensorCat.vect ℚ).carrier)
      (c : (FinTensorCat.vect ℚ).carrier) := signIso flipped (α_ a b c)
  iso_naturality {a a' : (FinTensorCat.vect ℚ).carrier} {b b' : (FinTensorCat.vect ℚ).carrier}
      {c c' : (FinTensorCat.vect ℚ).carrier} := by
    suffices ∀ (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
        (f ▷ b ≫ a' ◁ g) ▷ c ≫ (a' ⊗ b') ◁ h ≫ (signIso flipped (α_ a' b' c')).hom =
          (signIso flipped (α_ a b c)).hom ≫ f ▷ (b ⊗ c) ≫ a' ◁ (g ▷ c ≫ b' ◁ h) from this
    intro f g h
    simp only [← MonoidalCategory.tensorHom_def, ← MonoidalCategory.tensorHom_def_assoc]
    cases flipped <;> simp [signIso]
  iso_balancing_left (a : (FinTensorCat.vect ℚ).carrier) (β : (FinTensorCat.vect ℚ).carrier)
      (b : (FinTensorCat.vect ℚ).carrier) (c : (FinTensorCat.vect ℚ).carrier) := by
    change (α_ a β b).hom ▷ c ≫ (signIso flipped (α_ a (β ⊗ b) c)).hom ≫ a ◁ (α_ β b c).hom =
      (signIso flipped (α_ (a ⊗ β) b c)).hom ≫ (α_ a β (b ⊗ c)).hom
    cases flipped <;> simp [signIso, MonoidalCategory.pentagon]
  iso_balancing_right (a : (FinTensorCat.vect ℚ).carrier) (b : (FinTensorCat.vect ℚ).carrier)
      (γ : (FinTensorCat.vect ℚ).carrier) (c : (FinTensorCat.vect ℚ).carrier) := by
    change (α_ a b γ).inv ▷ c ≫ (α_ (a ⊗ b) γ c).hom ≫ (signIso flipped (α_ a b (γ ⊗ c))).hom =
      (signIso flipped (α_ a (b ⊗ γ) c)).hom ≫ a ◁ (α_ b γ c).hom
    cases flipped <;> simp [signIso, ← MonoidalCategory.pentagon]
  iso_left (β : (FinTensorCat.vect ℚ).carrier) (a : (FinTensorCat.vect ℚ).carrier)
      (b : (FinTensorCat.vect ℚ).carrier) (c : (FinTensorCat.vect ℚ).carrier) := by
    change (α_ β a b).hom ▷ c ≫ (α_ β (a ⊗ b) c).hom ≫ β ◁ (signIso flipped (α_ a b c)).hom =
      (signIso flipped (α_ (β ⊗ a) b c)).hom ≫ (α_ β a (b ⊗ c)).hom
    have hn : β ◁ (-(α_ a b c).hom) = -(β ◁ (α_ a b c).hom) :=
      (tensorLeft β).map_neg
    cases flipped <;> simp [signIso, MonoidalCategory.pentagon, hn]
  iso_right (a : (FinTensorCat.vect ℚ).carrier) (b : (FinTensorCat.vect ℚ).carrier)
      (c : (FinTensorCat.vect ℚ).carrier) (d : (FinTensorCat.vect ℚ).carrier) := by
    change (α_ (a ⊗ b) c d).inv ≫ (signIso flipped (α_ a b c)).hom ▷ d =
      (signIso flipped (α_ a b (c ⊗ d))).hom ≫ a ◁ (α_ b c d).inv ≫ (α_ a (b ⊗ c) d).inv
    have hn : (-(α_ a b c).hom) ▷ d = -((α_ a b c).hom ▷ d) := (tensorRight d).map_neg
    cases flipped <;> simp [signIso, hn]

/-- The pentagon excludes a 4-simplex whose associativity isomorphisms are the associator, except
on the face `0123`, where the sign is changed. -/
theorem no_simplex_flipped_face :
    ¬ ∃ x : (labelClass (FinTensorCat.vect ℚ) PUnit.{1}).Simplex (Fin 5),
      ∃ _ : ∀ (i j l : Fin 5) (p : i ≤ j) (q : j ≤ l),
        x.triangle p q = FinBimodCat.Composite.leftUnit _,
      ∀ (i j l m : Fin 5) (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
        HEq (x.tetrahedron p q r) (signedAssociator (decide ((i, j, l, m) = (0, 1, 2, 3)))) := by
  rintro ⟨⟨e, t, ti, tet, _eu, pen⟩, ht, htet⟩
  obtain rfl : @t = fun {i j l} _ _ => FinBimodCat.Composite.leftUnit _ := by
    funext i j l p q
    exact ht i j l p q
  dsimp only at htet
  let I : (FinTensorCat.vect ℚ).carrier := 𝟙_ _
  have h := pen (i := 0) (j := 1) (l := 2) (m := 3) (n := 4) (by decide) (by decide) (by decide)
    (by decide) I I I I
  rw [eq_of_heq (htet 0 2 3 4 _ _ _), eq_of_heq (htet 0 1 2 4 _ _ _),
    eq_of_heq (htet 0 1 2 3 _ _ _), eq_of_heq (htet 0 1 3 4 _ _ _),
    eq_of_heq (htet 1 2 3 4 _ _ _)] at h
  change (α_ (I ⊗ I) I I).hom ≫ (α_ I I (I ⊗ I)).hom =
    (-(α_ I I I).hom) ▷ I ≫ (α_ I (I ⊗ I) I).hom ≫ I ◁ (α_ I I I).hom at h
  have hn : (-(α_ I I I).hom) ▷ I = -((α_ I I I).hom ▷ I) := (tensorRight I).map_neg
  rw [hn, Preadditive.neg_comp, MonoidalCategory.pentagon] at h
  have h0 : (α_ (I ⊗ I) I I).hom ≫ (α_ I I (I ⊗ I)).hom = 0 := by
    have h2 := eq_neg_iff_add_eq_zero.1 h
    rw [← two_smul ℚ] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  refine FinBimodCat.not_isZero_tensorUnit_vect ℚ ?_
  have hz : Limits.IsZero (((I ⊗ I) ⊗ I) ⊗ I) := (Limits.IsZero.iff_id_eq_zero _).2 (by
    rw [← (α_ (I ⊗ I) I I ≪≫ α_ I I (I ⊗ I)).hom_inv_id, Iso.trans_hom, h0, Limits.zero_comp])
  exact hz.of_iso ((ρ_ _ ≪≫ ρ_ _ ≪≫ ρ_ _).symm)

/-- The nerve of the invertible bimodule categories models the classifying space of their
categorical group `P`: any two vertices are joined, and the homotopy groups are the group of
classes, the automorphisms of the unit, the units of the field and then nothing. -/
theorem nerve_homotopy_invertible {k : Type w} [Field k] [IsAlgClosed k]
    (C : FinTensorCat.{w, w, w + 1} k) [Simple (𝟙_ C.carrier)] :
    ∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P),
      Nonempty ((brauerPicardClass k C).GroupPresentation P) ∧
      (∀ v v' : (brauerPicardClass k C).sSet.obj (Opposite.op (SimplexCategory.mk 0)),
        ∃ e, (brauerPicardClass k C).sSet.δ 1 e = v ∧ (brauerPicardClass k C).sSet.δ 0 e = v') ∧
      ∀ v : (brauerPicardClass k C).sSet.obj (Opposite.op (SimplexCategory.mk 0)),
        (∃ φ : Skeleton P ≃ HomotopyGroup.Pi 1 (SSet.toTop.obj (brauerPicardClass k C).sSet)
            (SSet.realizationPoint v), ∀ a b, φ (a * b) = φ a * φ b) ∧
        Nonempty (HomotopyGroup.Pi 2 (SSet.toTop.obj (brauerPicardClass k C).sSet)
            (SSet.realizationPoint v) ≃* Aut (𝟙_ P)) ∧
        Nonempty (HomotopyGroup.Pi 3 (SSet.toTop.obj (brauerPicardClass k C).sSet)
            (SSet.realizationPoint v) ≃* kˣ) ∧
        ∀ n, 4 ≤ n → Subsingleton (HomotopyGroup.Pi n (SSet.toTop.obj
            (brauerPicardClass k C).sSet) (SSet.realizationPoint v)) := by
  let d := brauerPicardPresentation C
  have : SSet.KanComplex (brauerPicardClass k C).sSet := kanComplex_brauerPicardSSet C
  have : IsCategoricalGroup (EquivClassCat.invertible C).FullSubcategory := d.isCategoricalGroup
  exact ⟨(EquivClassCat.invertible C).FullSubcategory, inferInstance, inferInstance, ⟨d⟩,
    fun v v' => BimodClass.exists_δ_eq d v v', fun v =>
      ⟨BimodClass.exists_pi_one_equiv v d, BimodClass.nonempty_pi_two_mulEquiv v d,
        BimodClass.nonempty_pi_three_mulEquiv v,
        fun _ hn => BimodClass.subsingleton_pi_of_four_le v hn⟩⟩

/-- The improper 2-subgroup gives the Brauer–Picard 2-groupoid back: its
objects are exactly the invertible bimodule categories, its functors exactly their equivalences,
and every composite is allowed. -/
theorem brauerPicardClass_spec (C : FinTensorCat.{w, w, w + 1} k) :
    (∀ M : FinBimodCat k C C,
      (∃ x, (brauerPicardClass k C).toBimod x = M) ↔ M.IsInvertible) ∧
    (∀ {M N : (brauerPicardClass k C).Obj}
      (F : (brauerPicardClass k C).toBimod M ⟶ (brauerPicardClass k C).toBimod N),
      (brauerPicardClass k C).IsHom F ↔ F.toFunctor.IsEquivalence) ∧
    ∀ {M N P : (brauerPicardClass k C).Obj}
      (c : FinBimodCat.Composite ((brauerPicardClass k C).toBimod M)
        ((brauerPicardClass k C).toBimod N) ((brauerPicardClass k C).toBimod P)),
      (brauerPicardClass k C).IsComposite c :=
  ⟨fun _ => ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩, fun _ => Iff.rfl,
    fun _ => trivial⟩

section Outer

open FurtherTheory.OuterTwist

variable {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k)

/-- The 2-group `Out(C)` is a 2-subgroup: its objects are exactly the invertible bimodule categories
that are equivalent to `C` as left module categories, with all equivalences between them and all
composites. -/
theorem outClass_spec :
    (∀ M : FinBimodCat k C C, (∃ x, (outClass C).toBimod x = M) ↔
      M.IsInvertible ∧ IsModuleEquivalent k C.carrier M.carrier C.carrier) ∧
    (∀ {M N : (outClass C).Obj} (F : (outClass C).toBimod M ⟶ (outClass C).toBimod N),
      (outClass C).IsHom F ↔ F.toFunctor.IsEquivalence) ∧
    ∀ {M N P : (outClass C).Obj} (c : FinBimodCat.Composite ((outClass C).toBimod M)
      ((outClass C).toBimod N) ((outClass C).toBimod P)), (outClass C).IsComposite c :=
  ⟨fun _ => ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩, fun _ => Iff.rfl,
    fun _ => trivial⟩

variable {C}

/-- A tensor autoequivalence `F` gives the bimodule category `M_F`: it is `C` with
`X · m · Y = X ⊗ m ⊗ F(Y)`. -/
theorem autTwisted_action (F : TensorAutoequivalence k C.carrier) (X m Y : C.carrier) :
    ((X ⊙ₗ (m : (autTwisted F).carrier)) ⊙ᵣ Y : (autTwisted F).carrier) =
      ((X ⊗ m) ⊗ F.toFunctor.obj Y : C.carrier) :=
  rfl

/-- The objects of `Out(C)` are the `M_F`, up to equivalence. -/
theorem exists_outClass_iff (M : FinBimodCat k C C) :
    (∃ x, (outClass C).toBimod x = M) ↔
      ∃ F : TensorAutoequivalence k C.carrier, (autTwisted F).IsEquivalent M :=
  ((outClass_spec C).1 M).trans (outer_iff M)

/-- The product of `M_F` and `M_G` is `M_{F ∘ G}`, by `(m, n) ↦ m ⊗ F(n)`. -/
theorem exists_autTwisted_composite (F G : TensorAutoequivalence k C.carrier) :
    ∃ c : FinBimodCat.Composite (autTwisted F) (autTwisted G) (autTwisted (F ⊗ G)),
      ∀ m n : C.carrier, ((c.functor.functor.obj m).obj n : C.carrier) = m ⊗ F.toFunctor.obj n :=
  ⟨twistedComposite F.toFunctor (isRightExactLinear_aut F) G.toFunctor (isRightExactLinear_aut G),
    fun _ _ => rfl⟩

/-- The bimodule category `M_F` is `C` exactly when `F` is inner: the conjugation
`X ↦ (g ⊗ X) ⊗ g'` by an object `g` with inverse `g'`. -/
theorem autTwisted_isEquivalent_regular_iff (F : TensorAutoequivalence k C.carrier) :
    (autTwisted F).IsEquivalent (FinBimodCat.regular C) ↔
      ∃ (g g' : C.carrier) (_ : ExactPairing g g') (_ : IsIso (η_ g g')) (_ : IsIso (ε_ g g'))
        (i : F.toFunctor ≅ conjugation g g'), NatTrans.IsMonoidal i.hom :=
  twisted_isEquivalent_regular_iff (isRightExactLinear_aut F)

/-- The homotopy groups of the nerve of `Out(C)`: the tensor autoequivalences of `C` modulo the
conjugations by invertible objects, the invertible objects of the Drinfeld centre, the units of the
field and then nothing. -/
theorem nerve_homotopy_outer [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (v : (outClass C).sSet.obj (Opposite.op (SimplexCategory.mk 0))) :
    (∃ φ : Skeleton (TensorAutoequivalence k C.carrier) →
        HomotopyGroup.Pi 1 (SSet.toTop.obj (outClass C).sSet) (SSet.realizationPoint v),
      Function.Surjective φ ∧ (∀ a b, φ (a * b) = φ a * φ b) ∧
      ∀ F G, φ (toSkeleton F) = φ (toSkeleton G) ↔
        ∃ (g g' : C.carrier) (_ : ExactPairing g g') (_ : IsIso (η_ g g')) (_ : IsIso (ε_ g g'))
          (i : F.toFunctor ≅ G.toFunctor ⋙ conjugation g g'), NatTrans.IsMonoidal i.hom) ∧
    Nonempty (HomotopyGroup.Pi 2 (SSet.toTop.obj (outClass C).sSet) (SSet.realizationPoint v) ≃*
      (Skeleton (DrinfeldCenter C.carrier))ˣ) ∧
    Nonempty (HomotopyGroup.Pi 3 (SSet.toTop.obj (outClass C).sSet) (SSet.realizationPoint v) ≃*
      kˣ) ∧
    ∀ n, 4 ≤ n → Subsingleton
      (HomotopyGroup.Pi n (SSet.toTop.obj (outClass C).sSet) (SSet.realizationPoint v)) := by
  have : SSet.KanComplex (outClass C).sSet := BimodClass.kanComplex_sSet (outPresentation C)
  obtain ⟨ψ, hψ⟩ := BimodClass.exists_pi_one_equiv v (outPresentation C)
  obtain ⟨φ, hφ, hs⟩ := exists_outer_quotient (C := C)
  obtain ⟨e⟩ := BimodClass.nonempty_pi_two_mulEquiv v (outPresentation C)
  obtain ⟨e'⟩ := nonempty_aut_unit_mulEquiv C
  refine ⟨⟨fun a => ψ (φ a), ψ.surjective.comp hs, fun a b => ?_, fun F G => ?_⟩, ⟨e.trans e'⟩,
    BimodClass.nonempty_pi_three_mulEquiv v, fun _ hn => BimodClass.subsingleton_pi_of_four_le v hn⟩
  · exact (congrArg ψ (map_mul φ a b)).trans (hψ _ _)
  · exact ψ.apply_eq_iff_eq.trans (by rw [hφ, hφ]; exact toSkeleton_outer_eq_iff F G)

/-- The categorical group of `Out(C)`, over any field: its classes of objects are those of the
tensor autoequivalences up to conjugation, and its unit has the invertible objects of the Drinfeld
centre as automorphisms. -/
theorem exists_outClass_presentation :
    ∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P)
      (d : (outClass C).GroupPresentation P)
      (φ : Skeleton (TensorAutoequivalence k C.carrier) →* Skeleton P),
      Function.Surjective φ ∧
      (∀ F X, φ (toSkeleton F) = toSkeleton X ↔
        (autTwisted F).IsEquivalent ((outClass C).toBimod (d.obj X))) ∧
      Nonempty (Aut (𝟙_ P) ≃* (Skeleton (DrinfeldCenter C.carrier))ˣ) := by
  obtain ⟨φ, hφ, hs⟩ := exists_outer_quotient (C := C)
  refine ⟨OutGroup C, inferInstance, inferInstance, outPresentation C, φ, hs, fun F X => ?_,
    nonempty_aut_unit_mulEquiv C⟩
  rw [hφ]
  exact toSkeleton_eq_iff (outer F) X

end Outer

section Picard

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)

/-- The Picard 2-group is the 2-subgroup whose objects are the invertible module categories, made
bimodule categories through the braiding, with the equivalences and the products of module
categories. -/
theorem picardClass_spec :
    (∀ M : FinBimodCat k C C, (∃ x, (picardClass k C hC).toBimod x = M) ↔
      ∃ N : SemisimpleModuleCat k C, N.IsInvertible ∧ N.toBimod = M) ∧
    (∀ {M N : (picardClass k C hC).Obj}
      (F : (picardClass k C hC).toBimod M ⟶ (picardClass k C hC).toBimod N),
      (picardClass k C hC).IsHom F ↔
        SemisimpleModuleCat.IsModuleFunctor F ∧ F.toFunctor.IsEquivalence) ∧
    ∀ {M N P : (picardClass k C hC).Obj}
      (c : FinBimodCat.Composite ((picardClass k C hC).toBimod M)
        ((picardClass k C hC).toBimod N) ((picardClass k C hC).toBimod P)),
      (picardClass k C hC).IsComposite c ↔ SemisimpleModuleCat.IsModuleComposite c :=
  ⟨fun _ => ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2, hx⟩, fun ⟨N, hN, h⟩ => ⟨⟨N, hN⟩, h⟩⟩, fun _ => Iff.rfl,
    fun _ => Iff.rfl⟩

/-- The categorical group of the Picard 2-group is that of the braided autoequivalences of `C`. -/
theorem exists_monoidalEquivalence_braidedAut {P : Type (w + 2)} [Category.{w + 2} P]
    [MonoidalCategory P] (d : (picardClass k C hC).GroupPresentation P) :
    ∃ e : P ≌ BraidedAutGroupoid k C.carrier, Nonempty e.functor.Monoidal := by
  have := isEquivalence_picardComparison hC d
  exact ⟨(picardComparison hC d).asEquivalence, exists_picardComparison_monoidal hC d⟩

end Picard

section Full

/-- A 2-subgroup with every invertible bimodule category up to equivalence and with all
equivalences is the Brauer–Picard 2-group: what presents it is monoidally equivalent to every
presentation of the Brauer–Picard categorical group. -/
theorem exists_monoidalEquivalence_brauerPicard_of_full {C : FinTensorCat.{w, w, w + 1} k}
    (S : BimodClass.{w, w, w + 1, t} k C)
    (hobj : ∀ M : FinBimodCat k C C, M.IsInvertible → ∃ x, (S.toBimod x).IsEquivalent M)
    (hfull : ∀ {x y : S.Obj} (F : S.toBimod x ⟶ S.toBimod y),
      F.toFunctor.IsEquivalence → S.IsHom F)
    {P P' : Type (w + 2)} [Category.{w + 2} P] [MonoidalCategory P] [Category.{w + 2} P']
    [MonoidalCategory P'] (d : S.GroupPresentation P) (d' : BrauerPicardPresentation k C P') :
    ∃ e : P ≌ P', Nonempty e.functor.Monoidal := by
  refine BimodClass.GroupPresentation.exists_monoidalEquivalence
    (S := brauerPicardClass k C) (show (brauerPicardClass k C).GroupPresentation P from
      { isCategoricalGroup := d.isCategoricalGroup
        obj := fun X => ⟨S.toBimod (d.obj X), BimodClass.isInvertible S _⟩
        map := fun f => d.map f
        map_isEquiv := fun f => ⟨(d.map_isEquiv f).2, (d.map_isEquiv f).2⟩
        map_id := d.map_id
        map_comp := d.map_comp
        map_injective := d.map_injective
        map_surjective := fun F hF => d.map_surjective F ⟨hfull F hF.1, hF.1⟩
        exists_obj := ?_
        exists_unit := ?_
        tensor := d.tensor
        tensor_isComposite := fun _ _ => trivial
        map_tensor := d.map_tensor
        map_associator := d.map_associator
        exists_unitor := d.exists_unitor }) d'
  · intro M
    obtain ⟨x, G, hG⟩ := hobj M.1 M.2
    obtain ⟨X, F, hF⟩ := d.exists_obj x
    have h : (F ≫ G).toFunctor.IsEquivalence :=
      @Functor.isEquivalence_trans _ _ _ _ _ _ F.toFunctor G.toFunctor hF.2 hG
    exact ⟨X, F ≫ G, h, h⟩
  · obtain ⟨U, hU, -⟩ := d.exists_unitor
    exact ⟨U, hU, hU⟩

end Full

section Lines

open InversionExample

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- A 2-simplex of the nerve of invertible bimodule categories over lines has two edges that are
not equivalent to `C`, and their product `C` on the long edge. -/
theorem exists_simplex_edges_not_regular :
    ∃ x : (brauerPicardClass ℂ lines).Simplex (Fin 3),
      ¬ (x.edge 0 1 (by decide)).1.IsEquivalent (FinBimodCat.regular lines) ∧
      ¬ (x.edge 1 2 (by decide)).1.IsEquivalent (FinBimodCat.regular lines) ∧
      (x.edge 0 2 (by decide)).1 = FinBimodCat.regular lines := by
  obtain ⟨M, hM, hne⟩ := exists_isInvertible_not_isEquivalent_regular
  obtain ⟨N, ⟨c⟩, hc'⟩ := id hM
  have hN : N.IsInvertible := ⟨M, hc', ⟨c⟩⟩
  let S := brauerPicardClass ℂ lines
  let v : S.Simplex (Fin 1) := brauerPicardVertex lines
  let e : ∀ i j : Fin 3, i ≤ j → S.Obj := fun i j _ =>
    if i = 0 ∧ j = 1 then ⟨M, hM⟩ else if i = 1 ∧ j = 2 then ⟨N, hN⟩ else S.unit
  let Q := PartialSimplex.ofVertices (fun _ : Fin 3 => v)
  have he : Q.EdgesExtend e := fun f hf i j h => by
    have hi := hf i
    have hj := hf j
    exact ((if_neg (fun H => by omega)).trans ((if_neg (fun H => by omega)).trans rfl)).symm
  have : Simple (𝟙_ lines.carrier) := lines_isFusion.simple_unit
  have hp := brauerPicardPresentation lines
  obtain ⟨z, -, hze, -⟩ := Q.exists_extends_fin (by norm_num) (fun a s => rfl)
    hp e he
    (fun {i j l} p q _ => by
      obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 := by omega
      exact c)
    (fun _ _ _ => trivial) (fun _ _ _ {i j l m} p q r _ => by omega)
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [hze]
    exact hne
  · rw [hze]
    rintro ⟨F, hF⟩
    obtain ⟨G, ⟨η₁⟩, ⟨η₂⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence F hF
    have hG : G.toFunctor.IsEquivalence :=
      Functor.IsEquivalence.mk' F.toFunctor (FinBimodCat.toFunctorIso η₂).symm
        (FinBimodCat.toFunctorIso η₁)
    obtain ⟨H, -, hH⟩ := (FinBimodCat.Composite.rightUnit M).exists_isInduced_isEquivalence c
      (𝟙 M) G (inferInstanceAs (𝟭 M.carrier).IsEquivalence) hG
    exact hne ⟨H, hH⟩
  · rw [hze]
    rfl

/-- A 2-subgroup can be proper without being trivial: over the lines of `ℤ/3` the module
categories give one with an object that is not `C`, in which objects with equivalent bimodule
categories are joined, and which lacks an equivalence of `C` that the Brauer–Picard 2-group
has. -/
theorem exists_proper_subgroup :
    ∃ S : BimodClass.{0, 0, 1, 2} ℂ lines,
      (∃ M, ¬ (S.toBimod M).IsEquivalent (FinBimodCat.regular lines)) ∧
      (∀ M N : S.Obj, (S.toBimod M).IsEquivalent (S.toBimod N) →
        ∃ F : S.toBimod M ⟶ S.toBimod N, S.IsEquiv F) ∧
      ∃ F : S.toBimod S.unit ⟶ S.toBimod S.unit, F.toFunctor.IsEquivalence ∧ ¬ S.IsHom F := by
  let S := picardClass ℂ lines lines_hasTrivialMugerCenter
  refine ⟨S, ?_, ?_, PicardSanity.exists_equivalence_not_isHom⟩
  · obtain ⟨X, hX⟩ := PicardSanity.exists_obj_bimod_not_unit
    refine ⟨X, fun ⟨F, hF⟩ => hX ?_⟩
    obtain ⟨U, hU⟩ := S.unit_isEquivalent
    obtain ⟨J, ⟨η₁⟩, ⟨η₂⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence U hU
    have hJ : J.toFunctor.IsEquivalence :=
      Functor.IsEquivalence.mk' U.toFunctor (FinBimodCat.toFunctorIso η₂).symm
        (FinBimodCat.toFunctorIso η₁)
    exact ⟨F ≫ J, @Functor.isEquivalence_trans _ _ _ _ _ _ F.toFunctor J.toFunctor hF hJ⟩
  · intro M N h
    obtain ⟨F, hF, hFe⟩ := SemisimpleModuleCat.isEquivalent_of_toBimod h
    exact ⟨F, ⟨hF, hFe⟩, hFe⟩

open FurtherTheory.OuterTwist in
/-- Over lines the 2-subgroup `Out(C)` lies strictly between the trivial one and `BrPic(C)`: the
inversion of `ℤ/3` gives an object that is not `C`, and some invertible bimodule category is not
equivalent to an object. -/
theorem exists_outClass_lines :
    (∃ x, ¬ ((outClass lines).toBimod x).IsEquivalent (FinBimodCat.regular lines)) ∧
      ∃ M : FinBimodCat ℂ lines lines, M.IsInvertible ∧
        ∀ x, ¬ ((outClass lines).toBimod x).IsEquivalent M := by
  obtain ⟨F, hF⟩ := exists_outer_not_regular
  obtain ⟨M, hM, h⟩ := exists_isInvertible_not_outer
  refine ⟨⟨⟨autTwisted F, autTwisted_mem F⟩, hF⟩, M, hM, fun x hx => h ?_⟩
  obtain ⟨G, hG⟩ := (outer_iff _).1 (((outClass_spec lines).1 _).1 ⟨x, rfl⟩)
  exact ((outer_iff M).2 ⟨G, BimoduleEquivalentSanity.trans hG hx⟩).2

end Lines

end TensorCat.BimodClassSanity

end
