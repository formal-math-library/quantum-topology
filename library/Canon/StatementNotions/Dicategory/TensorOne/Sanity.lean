/-
Tests for tensor products of 1-morphisms of a dicategory object.
-/
import Canon.Lemmas.FurtherNotions.Dicategory.ArrowValue
import Canon.StatementNotions.Dicategory.SymmetricMonoidal.Sanity
import Canon.StatementNotions.Dicategory.TensorOne

/-!
# Tests for tensor products of 1-morphisms

The tensor product of two 1-morphisms is equivalent to every 1-morphism isomorphic to the tensor
product of the 1-cells, and it is compatible with identities and composites up to equivalence. For
conformal nets it is the spatial tensor product of defects. Sources, targets and weights of pairs
multiply, in their order. When the 1-morphisms are the morphisms of a symmetric monoidal groupoid,
it is their tensor product.
-/

noncomputable section

namespace StatementNotions.TensorOneSanity

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory HomBicategory HoCatSanity
  HoCatMonoidalSanity FurtherNotions.CategoryObjects

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

section General

universe u v

variable {C : Dicategory smc.{u, v}} {a a' a'' b b' b'' : C.C₀.carrier}

/-- **The tensor product is equivalent to every 1-morphism isomorphic to the tensor product of the
1-cells**, over the comparisons of tensor products of sources and of targets. -/
theorem equivalent_tensorOne (D : HomBicategory C a a') (E : HomBicategory C b b')
    (F : HomBicategory C (a ⊗ b) (a' ⊗ b'))
    (h : HasSquare C (Smc.tensorator C.s₀ D.1 E.1).hom (Smc.tensorator C.t₀ D.1 E.1).hom F.1
      (D.1 ⊗ E.1)) : Bicategory.Equivalent _ (tensorOne D E) F :=
  oneClass_eq_iff_equivalent.1 (tensorHom_oneClass D E F h)

/-- **The tensor product of identities is equivalent to an identity.** -/
theorem equivalent_idOne (a b : C.C₀.carrier) :
    Bicategory.Equivalent _ (tensorOne (idOne C a) (idOne C b)) (idOne C (a ⊗ b)) :=
  oneClass_eq_iff_equivalent.1 (HoCat.oneClass_tensorOne_idOne a b)

/-- **The tensor product of composites is equivalent to the composite of the tensor products.** -/
theorem equivalent_hcomp (D : HomBicategory C a a') (D' : HomBicategory C a' a'')
    (E : HomBicategory C b b') (E' : HomBicategory C b' b'') : Bicategory.Equivalent _
      (tensorOne (hcomp D D') (hcomp E E')) (hcomp (tensorOne D E) (tensorOne D' E')) :=
  oneClass_eq_iff_equivalent.1 (HoCat.oneClass_tensorOne_hcomp D D' E E')

end General

section Nets

open ConformalNets

/-- **The tensor product of defects is their spatial tensor product, up to isomorphism.** -/
theorem exists_iso_defect {T : SpatialTensor} {C : Dicategory smc.{1, 0}}
    (h : HasNetTensorCells T C.toCells) {a a' b b' : C.C₀.carrier} (D : HomBicategory C a a')
    (E : HomBicategory C b b') {X Y : DefectObj} (hX : HEq D.1 X) (hY : HEq E.1 Y) :
    ∃ F : C.C₁.carrier, HEq F (T.monoidalDefect.tensorObj X Y) ∧ Nonempty ((tensorOne D E).1 ≅ F) :=
  have ⟨e, _⟩ := hasSquare_tensorOne D E
  ⟨D.1 ⊗ E.1, heq_tensorObj (Y := T.defectObj) h.eq.1.2.1 hX hY, ⟨e⟩⟩

end Nets

/-- **Sources, targets and weights of pairs multiply**, in this order. -/
theorem tensorOne_graded {N Q M : Type} [Monoid N] [CommMonoid Q] [CommMonoid M] (d : N →* Q)
    (r : Con M) {a a' b b' : DegreeCategory d} (D : HomBicategory (Graded.dicategory d r) a a')
    (E : HomBicategory (Graded.dicategory d r) b b') :
    (DegreeCategory.val (tensorOne D E).1).src = a.val * b.val ∧
      (DegreeCategory.val (tensorOne D E).1).tgt = a'.val * b'.val ∧
        (DegreeCategory.val (tensorOne D E).1).weight =
          (DegreeCategory.val D.1).weight * (DegreeCategory.val E.1).weight :=
  have ⟨e, _⟩ := hasSquare_tensorOne D E
  ⟨congrArg DegreeCategory.val (tensorOne D E).2.1, congrArg DegreeCategory.val (tensorOne D E).2.2,
    congrArg Prod.snd e.hom.down⟩

/-- **Morphisms of a symmetric monoidal groupoid have their tensor product.** -/
theorem arrowValue_tensorOne {G : Type} [SmallCategory G] [MonoidalCategory G] [SymmetricCategory G]
    [IsGroupoid G] {a a' b b' : G} (D : HomBicategory (arrowDicategory G) a a')
    (E : HomBicategory (arrowDicategory G) b b') :
    arrowValue (tensorOne D E) = arrowValue D ⊗ₘ arrowValue E := by
  have h := hasSquare_tensorOne D E
  obtain ⟨D, rfl, rfl⟩ := D
  obtain ⟨E, rfl, rfl⟩ := E
  have h := (hasSquare_iff (E := ⟨D ⊗ E, rfl, rfl⟩)).1 h
  exact (Category.comp_id _).symm.trans (h.trans ((Category.id_comp _).trans
    ((arrowValue_ofArrow _).trans
      (congrArg₂ (· ⊗ₘ ·) (arrowValue_ofArrow D.hom) (arrowValue_ofArrow E.hom)).symm)))

end StatementNotions.TensorOneSanity

end
