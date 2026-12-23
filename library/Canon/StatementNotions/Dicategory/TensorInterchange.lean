/-
Composites and identities of tensor products in a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.TensorIso

/-!
# Composites and identities of tensor products

In a dicategory object in symmetric monoidal categories, the composition and the identities of
1-cells are symmetric monoidal functors. So the composite of two tensor products of 1-morphisms is
isomorphic to the tensor product of the composites, and a tensor product of identities to an
identity.

## Main definitions

* `StatementNotions.HomBicategory.interchangeOne`: the isomorphism for composites.
* `StatementNotions.HomBicategory.tensorIdOneIso`: the isomorphism for identities.
* `StatementNotions.HomBicategory.tensorTwo`: the tensor product of two 2-morphisms.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

open Smc

attribute [local instance] monoidal symmetric braided

variable {C : Dicategory smc.{u, v}} {a a' a'' b b' b'' : C.C₀.carrier}

/-- The tensor product of two composites is isomorphic to the composite of the tensor products. On
tensor products of 1-cells this is the comparison of tensor products of the composition functor,
applied to an isomorphism of pairs. -/
theorem exists_interchangeOne (D : HomBicategory C a a') (D' : HomBicategory C a' a'')
    (E : HomBicategory C b b') (E' : HomBicategory C b' b'') :
    ∃ (φ : (tensorOne (hcomp D D') (hcomp E E')).1 ≅ (hcomp (tensorOne D E) (tensorOne D' E')).1)
      (i : (⟨(tensorOne D E).1, (tensorOne D' E').1, composable _ _⟩ : C.H.carrier) ≅
        (⟨D.1, D'.1, composable D D'⟩ : C.H.carrier) ⊗ ⟨E.1, E'.1, composable E E'⟩),
      mapTensorIso C.hLeft i = tensorOneIso D E ∧ mapTensorIso C.hRight i = tensorOneIso D' E' ∧
        φ ≪≫ mapTensorIso C.hcomp i = tensorOneIso (hcomp D D') (hcomp E E') :=
  ⟨tensorOneIso (hcomp D D') (hcomp E E') ≪≫ (hcompTensorOneIso D D' E E').symm,
    pairTensorOneIso D D' E E', mapTensorIso_fst_pairTensorIso ..,
    mapTensorIso_snd_pairTensorIso ..,
    (Iso.trans_assoc _ _ _).trans
      ((congrArg (tensorOneIso (hcomp D D') (hcomp E E') ≪≫ ·) (Iso.symm_self_id _)).trans
        (Iso.trans_refl _))⟩

/-- The isomorphism of the tensor product of two composites with the composite of the tensor
products. -/
def interchangeOne (D : HomBicategory C a a') (D' : HomBicategory C a' a'')
    (E : HomBicategory C b b') (E' : HomBicategory C b' b'') :
    (tensorOne (hcomp D D') (hcomp E E')).1 ≅ (hcomp (tensorOne D E) (tensorOne D' E')).1 :=
  (exists_interchangeOne D D' E E').choose

/-- The isomorphism is determined by the comparison of tensor products. -/
theorem interchangeOne_eq (D : HomBicategory C a a') (D' : HomBicategory C a' a'')
    (E : HomBicategory C b b') (E' : HomBicategory C b' b'') : interchangeOne D D' E E' =
      tensorOneIso (hcomp D D') (hcomp E E') ≪≫ (hcompTensorOneIso D D' E E').symm := by
  obtain ⟨i, hi, hi', h⟩ := (exists_interchangeOne D D' E E').choose_spec
  have e : mapTensorIso C.hLeft (pairTensorOneIso D D' E E') = tensorOneIso D E :=
    mapTensorIso_fst_pairTensorIso ..
  have e' : mapTensorIso C.hRight (pairTensorOneIso D D' E E') = tensorOneIso D' E' :=
    mapTensorIso_snd_pairTensorIso ..
  obtain rfl : i = pairTensorOneIso D D' E E' :=
    eq_of_mapTensorIso (hi.trans e.symm) (hi'.trans e'.symm)
  exact (Iso.trans_refl _).symm.trans ((congrArg (_ ≪≫ ·) (Iso.self_symm_id _).symm).trans
    ((Iso.trans_assoc _ _ _).symm.trans (congrArg (· ≪≫ _) h)))

/-- The tensor product of two identities is isomorphic to an identity. -/
def tensorIdOneIso (a b : C.C₀.carrier) :
    (tensorOne (idOne C a) (idOne C b)).1 ≅ (idOne C (a ⊗ b)).1 :=
  tensorOneIso (idOne C a) (idOne C b) ≪≫ tensorator C.id₁ a b

/-- A tensor product of two 2-morphisms. Any two are isomorphic. -/
def tensorTwo {D D' : HomBicategory C a a'} {E E' : HomBicategory C b b'} (h : D ⟶ D')
    (g : E ⟶ E') : tensorOne D E ⟶ tensorOne D' E' :=
  (exists_isTensorTwo h g).choose

end StatementNotions.HomBicategory
