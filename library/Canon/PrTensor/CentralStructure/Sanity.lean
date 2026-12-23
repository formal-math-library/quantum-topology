/-
Tests for central structures on a tensor category.
-/
import Canon.PrTensor.CentralStructure
import Canon.PrTensor.Central.Sanity
import Canon.PrTensor.RegularAlgebra
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.PrTensor.RepVectCentral
import Canon.PrTensor.Cells.Sanity

/-!
# Tests for central structures

* Link with `PrTensor.CentralAlg`: the central algebras are the pairs of a tensor category
  and a central structure on it.
* Examples: on every braided tensor category `A`, the regular `A`–`A`-central structure,
  `(a, b) ↦ a ⊗ b` with the half-braiding given by the braiding of `a` and the inverse
  braiding of `b`; on the vector spaces this half-braiding is the symmetry. On the
  representations of a monoid, a central structure over the vector spaces on both sides.
* What fails: the constant functor at the unit object, which is monoidal and braided, is the
  central functor of no central structure on a tensor category that is not zero.
* Properties: the images of `A` and of `B` centralize each other in the Drinfeld centre; the
  central functor is additive in each variable.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace CentralStructure

variable {k : Type u} [Field k]

section Link

variable {A B : BrTensCat k} {C : TensCat k}

/-- The `A`–`B`-central algebra, or `A`–`B`-algebra, that an `A`–`B`-central structure makes
of the tensor category `C`. -/
def toCentralAlg (s : CentralStructure A B C) : CentralAlg A B where
  toTensCat := C
  functor := s.functor
  monoidal := s.monoidal
  isProdBraided := s.isProdBraided
  isCocontinuousBilinear := s.isCocontinuousBilinear

/-- The `A`–`B`-central structure of an `A`–`B`-central algebra on its tensor category. -/
def ofCentralAlg (X : CentralAlg A B) : CentralStructure A B X.toTensCat where
  functor := X.functor
  monoidal := X.monoidal
  isProdBraided := X.isProdBraided
  isCocontinuousBilinear := X.isCocontinuousBilinear

/-- The central algebra of a central structure on `C` has `C` as its tensor category and the
functor of the structure as its central functor. -/
theorem toCentralAlg_toTensCat_and_functor (s : CentralStructure A B C) :
    s.toCentralAlg.toTensCat = C ∧ s.toCentralAlg.functor = s.functor :=
  ⟨rfl, rfl⟩

/-- Link with `PrTensor.CentralAlg`: the `A`–`B`-central algebras are the pairs of a tensor
category and an `A`–`B`-central structure on it. -/
theorem nonempty_sigma_equiv_centralAlg :
    Nonempty ((Σ C : TensCat k, CentralStructure A B C) ≃ CentralAlg A B) :=
  ⟨{ toFun := fun p => p.2.toCentralAlg
     invFun := fun X => ⟨X.toTensCat, ofCentralAlg X⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

end Link

section Examples

/-- The regular `A`–`A`-central structure of a braided tensor category `A`, that of its
regular central algebra. -/
noncomputable def regular (A : BrTensCat k) : CentralStructure A A A.toTensCat :=
  ofCentralAlg (CentralAlg.regular A)

/-- The central functor of the regular central structure sends `(a, b)` to the object
`a ⊗ b`. -/
theorem regular_functor_obj_fst (A : BrTensCat k) (a b : A.carrier) :
    ((regular A).functor.obj (a, b)).1 = a ⊗ b :=
  rfl

/-- The half-braiding of `F (a ⊠ b) = a ⊗ b` with `x` in the regular central structure moves
`b` across `x` by the inverse of the braiding of `x` with `b` and then `a` across `x` by the
braiding of `a` with `x`. -/
theorem regular_functor_obj_β (A : BrTensCat k) (a b x : A.carrier) :
    (((regular A).functor.obj (a, b)).2.β x).hom =
      (α_ a b x).hom ≫ a ◁ (β_ x b).inv ≫ (α_ a x b).inv ≫ (β_ a x).hom ▷ b ≫
        (α_ x a b).hom :=
  rfl

variable (k) in
/-- On the vector spaces the half-braiding of `V ⊗ W` with `X` in the regular central
structure is the symmetry of `V ⊗ W` with `X`. -/
theorem regular_vect_functor_obj_β (V W X : (BrTensCat.vect k).carrier) :
    (((regular (BrTensCat.vect k)).functor.obj (V, W)).2.β X).hom = (β_ (V ⊗ W) X).hom := by
  have h : (β_ X W).inv = (β_ W X).hom :=
    calc (β_ X W).inv = ((β_ W X).hom ≫ (β_ X W).hom) ≫ (β_ X W).inv := by
          rw [BrTensCat.vect_braiding_comp_braiding, Category.id_comp]
      _ = (β_ W X).hom := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [regular_functor_obj_β, h, BraidedCategory.braiding_tensor_left_hom]

variable (k) in
/-- The representations of a monoid `G` on vector spaces carry a central structure over the
vector spaces on both sides, whose central functor sends a pair of vector spaces `(V, W)`
to `V ⊗ W` with the trivial action. -/
theorem exists_rep (G : Type) [Monoid G] :
    ∃ s : CentralStructure (BrTensCat.vect k) (BrTensCat.vect k)
        (PrTensorLemmas.repBrTensCat k G).toTensCat,
      s.functor = PrTensorLemmas.trivRegularFunctor k G :=
  ⟨ofCentralAlg (PrTensorLemmas.repVectCentralAlg k G), rfl⟩

end Examples

section Properties

variable {A B : BrTensCat k} {C : TensCat k}

/-- In a central structure the images of `A` and of `B` centralize each other in the Drinfeld
centre: the double braiding of `F (a ⊠ 𝟙)` and `F (𝟙 ⊠ b)` is an identity. -/
theorem centralize_left_right (s : CentralStructure A B C) (a : A.carrier) (b : B.carrier) :
    TensorCat.Centralize (s.functor.obj (a, 𝟙_ B.bop.carrier))
      (s.functor.obj (𝟙_ A.carrier, b)) :=
  PrTensorLemmas.centralize_sectL_sectR s.isProdBraided a b

/-- The central functor of a central structure is additive in the second variable: it
carries the pair of an identity and a zero morphism to zero. -/
theorem functor_map_zero_right (s : CentralStructure A B C) (a : A.carrier)
    (b b' : B.carrier) : (s.functor.map (Prod.mkHom (𝟙 a) (0 : b ⟶ b'))).f = 0 :=
  CentralAlg.functor_map_zero_right s.toCentralAlg a b b'

/-- The central functor of a central structure is additive in the first variable: it carries
the pair of a zero morphism and an identity to zero. -/
theorem functor_map_zero_left (s : CentralStructure A B C) (a a' : A.carrier)
    (b : B.carrier) : (s.functor.map (Prod.mkHom (0 : a ⟶ a') (𝟙 b))).f = 0 :=
  CentralAlg.functor_map_zero_left s.toCentralAlg a a' b

/-- The constant functor at the unit object of the Drinfeld centre, which is monoidal and
braided, is the central functor of no central structure on a tensor category whose unit
object is not zero: it is not linear in each variable. -/
theorem functor_ne_const_unit (s : CentralStructure A B C) (h : 𝟙 (𝟙_ C.carrier) ≠ 0) :
    s.functor ≠ (Functor.const (A.carrier × B.bop.carrier)).obj (𝟙_ (Center C.carrier)) :=
  fun hs => by
    have := s.isCocontinuousBilinear
    rw [hs] at this
    exact CentralAlg.not_isCocontinuousBilinear_const_unit A B C h this

end Properties

end CentralStructure

end PrTensor
