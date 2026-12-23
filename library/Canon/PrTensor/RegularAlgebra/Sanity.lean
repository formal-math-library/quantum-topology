/-
Tests for the regular central algebra of a braided tensor category.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Zigzag
import Canon.Lemmas.PrTensor.CompositeLeftUnit
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.Lemmas.PrTensor.RegularFunctorLaws
import Canon.PrTensor.Central.Sanity
import Canon.PrTensor.RegularAlgebra

namespace PrTensor

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace CentralAlg

section RegularAlgebra

attribute [local instance] sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {A₁ A₂ : BrTensCat k}

/-- The underlying tensor category of the regular central algebra of `A` is that of `A`. -/
theorem regular_toTensCat (A : BrTensCat k) : (regular A).toTensCat = A.toTensCat :=
  rfl

/-- The central functor of the regular central algebra sends `(a, b)` to the object
`a ⊗ b`. -/
theorem regular_functor_obj_fst (A : BrTensCat k) (a b : A.carrier) :
    ((regular A).functor.obj (a, b)).1 = a ⊗ b :=
  rfl

/-- The half-braiding of `F (a ⊠ b) = a ⊗ b` with `x` in the regular central algebra moves
`b` across `x` by the inverse of the braiding of `x` with `b` and then `a` across `x` by
the braiding of `a` with `x`. -/
theorem regular_functor_obj_β (A : BrTensCat k) (a b x : A.carrier) :
    (((regular A).functor.obj (a, b)).2.β x).hom =
      (α_ a b x).hom ≫ a ◁ (β_ x b).inv ≫ (α_ a x b).inv ≫ (β_ a x).hom ▷ b ≫
        (α_ x a b).hom :=
  rfl

/-- The central functor of the regular central algebra is the canonical functor
`regular.centralFunctor`. -/
theorem regular_functor (A : BrTensCat k) :
    (regular A).functor = regular.centralFunctor A :=
  rfl

/-- The canonical functor `regular.centralFunctor` sends `(a, b)` to the object `a ⊗ b` with
the half-braiding that moves `b` across `x` by the inverse of the braiding of `x` with `b`
and then `a` across `x` by the braiding of `a` with `x`. -/
theorem regular.centralFunctor_obj_β (A : BrTensCat k) (a b x : A.carrier) :
    (((regular.centralFunctor A).obj (a, b)).2.β x).hom =
      (α_ a b x).hom ≫ a ◁ (β_ x b).inv ≫ (α_ a x b).inv ≫ (β_ a x).hom ▷ b ≫
        (α_ x a b).hom :=
  rfl

/-- The restriction of the canonical functor `regular.centralFunctor` to the pairs `(a, 𝟙)`
is the canonical functor of the braiding, and its restriction to the pairs `(𝟙, b)` is the
canonical functor of the reversed braiding. -/
theorem regular.nonempty_sectL_comp_centralFunctor_iso (A : BrTensCat k) :
    Nonempty (Prod.sectL A.carrier (𝟙_ A.bop.carrier) ⋙ regular.centralFunctor A ≅
        Center.ofBraided A.carrier) ∧
      Nonempty (Prod.sectR (𝟙_ A.carrier) A.bop.carrier ⋙ regular.centralFunctor A ≅
        Center.ofBraided A.bop.carrier) :=
  ⟨⟨(Regular.canonical A).leftIso⟩, ⟨(Regular.canonical A).rightIso⟩⟩

/-- The regular central algebra is the central algebra of a regular central algebra
structure: the restrictions of its central functor to the two factors are the canonical
functors of the braiding and of the reversed braiding, by monoidal isomorphisms. -/
theorem exists_toCentralAlg_eq_regular (A : BrTensCat k) :
    ∃ R : Regular A, R.toCentralAlg = regular A :=
  ⟨Regular.canonical A, rfl⟩

/-- The restrictions of the central functor of the regular central algebra to the two
factors are the canonical functors of the braiding and of the reversed braiding. -/
theorem nonempty_left_regular_iso_and_right_regular_iso (A : BrTensCat k) :
    Nonempty ((regular A).left ≅ Center.ofBraided A.carrier) ∧
      Nonempty ((regular A).right ≅ Center.ofBraided A.bop.carrier) :=
  ⟨⟨(Regular.canonical A).leftIso⟩, ⟨(Regular.canonical A).rightIso⟩⟩

/-- If the canonical functors of the braiding and of the reversed braiding of `A` into the
Drinfeld centre are isomorphic, then the braiding of `A` is symmetric. -/
theorem braiding_comp_braiding_of_ofBraided_iso (A : BrTensCat k)
    (e : Center.ofBraided A.carrier ≅ Center.ofBraided A.bop.carrier) (a x : A.carrier) :
    (β_ a x).hom ≫ (β_ x a).hom = 𝟙 (a ⊗ x) := by
  obtain ⟨f, hf, hc⟩ : ∃ f : a ⟶ a, IsIso f ∧
      f ▷ x ≫ (β_ x a).inv = (β_ a x).hom ≫ x ◁ f :=
    ⟨(e.hom.app a).f, (Center.forget A.carrier).map_isIso (e.hom.app a),
      (e.hom.app a).comm x⟩
  rw [← BraidedCategory.braiding_naturality_left] at hc
  rw [← (cancel_epi (f ▷ x)).1 hc, Iso.inv_hom_id]

/-- The two factors of the regular central algebra cannot be exchanged: if the braiding of
`A` is not symmetric, then the restriction of its central functor to the first factor is
not the canonical functor of the reversed braiding, and its restriction to the second
factor is not the canonical functor of the braiding. -/
theorem not_nonempty_left_regular_iso_ofBraided_bop (A : BrTensCat k) {a x : A.carrier}
    (h : (β_ a x).hom ≫ (β_ x a).hom ≠ 𝟙 (a ⊗ x)) :
    ¬ Nonempty ((regular A).left ≅ Center.ofBraided A.bop.carrier) ∧
      ¬ Nonempty ((regular A).right ≅ Center.ofBraided A.carrier) :=
  ⟨fun ⟨e⟩ => h (braiding_comp_braiding_of_ofBraided_iso A
      ((Regular.canonical A).leftIso.symm ≪≫ e) a x),
    fun ⟨e⟩ => h (braiding_comp_braiding_of_ofBraided_iso A
      (e.symm ≪≫ (Regular.canonical A).rightIso) a x)⟩

/-- Over a field in which `2` is invertible there is a braided tensor category, the
representations of the Klein four-group with the twisted braiding, in whose regular central
algebra the two factors cannot be exchanged. -/
theorem exists_not_nonempty_left_regular_iso_ofBraided_bop [NeZero (2 : k)] :
    ∃ A : BrTensCat k,
      ¬ Nonempty ((regular A).left ≅ Center.ofBraided A.bop.carrier) ∧
        ¬ Nonempty ((regular A).right ≅ Center.ofBraided A.carrier) :=
  ⟨PrTensorLemmas.kleinBrTensCat k,
    not_nonempty_left_regular_iso_ofBraided_bop (PrTensorLemmas.kleinBrTensCat k)
      (PrTensorLemmas.kleinBraiding_not_symmetric k)⟩

/-- The tensorator of the central functor of the regular central algebra exchanges the two
middle factors of `(a ⊗ b) ⊗ (a' ⊗ b')` by the inverse of the braiding of `a'` with `b`, as
for a pair of functors with centralising images. -/
theorem regular_functor_μ (A : BrTensCat k) (a b a' b' : A.carrier) :
    (Functor.LaxMonoidal.μ (regular A).functor (a, b) (a', b')).f =
      (α_ a b (a' ⊗ b')).hom ≫ a ◁ (α_ b a' b').inv ≫ a ◁ ((β_ a' b).inv ▷ b') ≫
        a ◁ (α_ a' b b').hom ≫ (α_ a a' (b ⊗ b')).inv :=
  PrTensorLemmas.regularFunctor_μ_f A.carrier (a, b) (a', b')

/-- Non-example. Over a field in which `2` is invertible there is a braided tensor category
`A`, the representations of the Klein four-group with the twisted braiding, for which the
functor made of the braiding of `A` on both factors is not braided for `A` and `Aᵇᵒᵖ`: the
reversal on the second factor of the regular central algebra cannot be left out. -/
theorem exists_not_isProdBraided_unreversed [NeZero (2 : k)] :
    ∃ A : BrTensCat k, ¬ @TensorCat.IsProdBraided A.carrier _ _ _ A.carrier _ _
      (reverseBraiding A.carrier) (Center A.carrier) _ _ _
      ((Center.ofBraided A.carrier).prod (Center.ofBraided A.carrier) ⋙
        tensor (Center A.carrier)) inferInstance :=
  ⟨PrTensorLemmas.kleinBrTensCat k, fun h => PrTensorLemmas.kleinBraiding_not_symmetric k
    (PrTensorLemmas.centralize_of_isProdBraided_ofBraided_prod_ofBraided _ h _ _)⟩

/-- The regular central algebra of the lemma files, built from the same functor with its
monoidal structure named apart, is the regular central algebra. -/
theorem regularCentralAlg_eq_regular (A : BrTensCat k) :
    PrTensorLemmas.regularCentralAlg A = regular A :=
  rfl

/-- The regular central algebra of the category of vector spaces is not zero: its unit
object, the field, is not a zero object. -/
theorem not_isZero_tensorUnit_regular_vect :
    ¬ Limits.IsZero (𝟙_ (regular (BrTensCat.vect k)).carrier) :=
  PrTensorLemmas.not_isZero_tensorUnit_moduleCat k

/-- The central functor of every regular central algebra structure on `A` is isomorphic to
that of the regular central algebra. -/
theorem Regular.nonempty_functor_iso_regular {A : BrTensCat k} (R : Regular A) :
    Nonempty (R.functor ≅ (regular A).functor) :=
  R.nonempty_functor_iso (Regular.canonical A)

/-- The regular central algebra is a right unit of the composition of central algebras:
every central algebra is a composite of itself and the regular central algebra. -/
theorem nonempty_composite_regular (C : CentralAlg A₁ A₂) :
    Nonempty (Composite C (regular A₂) C) :=
  ⟨Composite.rightUnit C (Regular.canonical A₂)⟩

/-- The regular central algebra is idempotent: it is a composite of itself with itself. -/
theorem nonempty_composite_regular_regular (A : BrTensCat k) :
    Nonempty (Composite (regular A) (regular A) (regular A)) :=
  nonempty_composite_regular (regular A)

/-- Composition with the regular central algebra is the identity: every composite `E` of
`C` and the regular central algebra is equivalent to `C` by a cocontinuous linear
equivalence that carries `c ⊠ a` to `c ⊗ F_C (𝟙 ⊠ a)`. -/
theorem Composite.exists_equivalence_of_composite_regular {C E : CentralAlg A₁ A₂}
    (c : Composite C (regular A₂) E) :
    ∃ (e : E.carrier ≌ C.carrier) (_ : IsCocontinuousLinear k e.functor),
      ∀ (x : C.carrier) (a : A₂.carrier),
        Nonempty (e.functor.obj ((c.balanced.functor.obj x).obj a) ≅ x ⊗ (C.right.obj a).1) := by
  obtain ⟨e, he, ⟨i⟩⟩ := Composite.exists_equivalence_of_regular (Regular.canonical A₂) c
  exact ⟨e, he, fun x a => ⟨((TensorCat.BalancedFunctor.functorIso i).app x).app a⟩⟩

/-- The regular central algebra has a composite with every central algebra on its right. -/
theorem exists_composite_regular_left (C : CentralAlg A₁ A₂) :
    ∃ E : CentralAlg A₁ A₂, Nonempty (Composite (regular A₁) C E) := by
  obtain ⟨E, -, -, c, -⟩ := Composite.exists_of_isRelativeDeligneKellyProduct
    (C.isRelativeDeligneKellyProduct_leftUnitBalanced (Regular.canonical A₁))
  exact ⟨E, ⟨c⟩⟩

/-- The regular central algebra is a left unit of the composition of central algebras: for
every composite `E` of it and a central algebra `C`, the monoidal functor `c ↦ 𝟙 ⊠ c` from `C`
to `E` is an equivalence, and it carries the central functor of `C` to that of `E`. -/
theorem Composite.isEquivalence_unitFunctor_regular {C E : CentralAlg A₁ A₂}
    (c : Composite (regular A₁) C E) :
    c.unitFunctor.IsEquivalence ∧ Nonempty c.unitFunctor.Monoidal ∧
      ∀ p : A₁.carrier × A₂.bop.carrier,
        Nonempty (c.unitFunctor.obj (C.functor.obj p).1 ≅ (E.functor.obj p).1) :=
  ⟨Composite.isEquivalence_unitFunctor (Regular.canonical A₁) c, ⟨c.unitFunctorMonoidal⟩,
    Composite.nonempty_functor_unitFunctor_iso (Regular.canonical A₁) c⟩

/-- A central algebra with zero unit object is not a composite of a central algebra with
nonzero unit object and the regular central algebra. -/
theorem not_nonempty_composite_regular_of_isZero_tensorUnit (C : CentralAlg A₁ A₂)
    (h : ¬ Limits.IsZero (𝟙_ C.carrier)) (E : CentralAlg A₁ A₂)
    (hE : Limits.IsZero (𝟙_ E.carrier)) :
    ¬ Nonempty (Composite C (regular A₂) E) :=
  not_nonempty_composite_of_isZero_tensorUnit C (Regular.canonical A₂) h E hE

end RegularAlgebra

section Duality

open BraidedDualizability

variable {k : Type u} [Field k] {A P Q W : BrTensCat k} (π : BrTensCat.Product A A.bop P)
  (ρ : BrTensCat.Product A.bop A Q)

/-- The central functor of the regular central algebra also makes `A` the evaluation, a central
algebra from `A ⊠ Aᵇᵒᵖ` to the vector spaces, and the coevaluation, one from the vector spaces
to `Aᵇᵒᵖ ⊠ A`. -/
theorem nonempty_evaluation_iso_and_coevaluation_iso :
    Nonempty (π.functor ⋙ (evaluation π).left ≅ (regular A).functor) ∧
      Nonempty ((productBop ρ).functor ⋙ (coevaluation ρ).right ≅ (regular A).functor) :=
  ⟨⟨evaluationIso π⟩, ⟨coevaluationIso ρ⟩⟩

/-- The first zigzag identity for this evaluation and coevaluation: over two bracketings of
`A ⊠ Aᵇᵒᵖ ⊠ A` the product of the regular central algebra and the coevaluation and that of the
evaluation and the regular central algebra exist, and the regular central algebra is their
composite. -/
theorem exists_zigzag_regular (T : BrTensCat.Product A Q W) (T' : BrTensCat.Product P A W)
    (hT : IsAssociatedProduct π.functor ρ.functor T.functor T'.functor) :
    ∃ (U : BrTensCat.Product A (BrTensCat.vect k) A)
      (U' : BrTensCat.Product (BrTensCat.vect k) A A) (I : CentralAlg A W) (J : CentralAlg W A),
      IsRightUnitProduct U.functor ∧ IsLeftUnitProduct U'.functor ∧
        Nonempty (CentralAlg.Product (regular A) (coevaluation ρ) U T I) ∧
          Nonempty (CentralAlg.Product (evaluation π) (regular A) T' U' J) ∧
            Nonempty (Composite I J (regular A)) :=
  exists_bopZigzag π ρ T T' hT

end Duality

end CentralAlg

end PrTensor
