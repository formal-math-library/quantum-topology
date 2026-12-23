/-
The grading of the glued extension.
-/
import Canon.Lemmas.Published5.FamilyDegree
import Canon.Published5.GluedExtension
import Canon.TensorCat.Graded

/-!
# The grading of the glued extension

The objects of the extension that is glued from extension data are families of objects of the
components. The families that are concentrated in one degree `g` are its homogeneous objects of
degree `g`.

## Main definitions

* `Published5.ExtensionData.grading`: this grading.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]

namespace ExtensionData

variable (D : ExtensionData C G)

/-- The families that are concentrated in degree `g`: they are zero in all other degrees. -/
def concentrated (g : G) : ObjectProperty D.Glued :=
  fun X : ∀ h, (D.component h).carrier => ∀ h, h ≠ g → IsZero (X h)

instance isClosedUnderSubobjects_concentrated (g : G) :
    (D.concentrated g).IsClosedUnderSubobjects where
  prop_of_mono {X Y} i hi hY := fun h p =>
    @isZero_of_mono _ (fun g => (D.component g).carrier) _ _ X Y i hi h (hY h p)

instance isClosedUnderQuotients_concentrated (g : G) :
    (D.concentrated g).IsClosedUnderQuotients where
  prop_of_epi f _ hX := fun h p =>
    isZero_of_jointly_epi (J := Unit) (fun _ => f) (fun _ _ q => (cancel_epi f).1 (q ()))
      fun _ => hX h p

variable [Finite G]

/-- The grading of the glued extension by the group `G`. The homogeneous objects of degree `g` are
the families that are concentrated in degree `g`, that is, zero in all other degrees. So the glued
extension is the direct sum of the components of the data, and the tensor product adds the degrees.
It is the graded category that Etingof, Nikshych and Ostrik attach to the data in *Fusion categories
and homotopy theory*.

See more: gjs-cyclic-extensions-fusion p.5
See more: egno-tensor-categories p.100 -/
def grading : Grading G D.Glued where
  component := D.concentrated
  tensor_mem {g h X Y} hX hY := fun m hm =>
    FamilyTensor.isZero_tensorObj (T := D.familyTensor) fun a b p => by
      by_contra! q
      exact hm (p.symm.trans (congrArg₂ (· * ·) (of_not_not fun r => q.1 (hX a r))
        (of_not_not fun r => q.2 (hY b r))))
  eq_zero_of_ne {g h} p X Y hX hY f := funext fun m => by
    by_cases q : m = g
    · exact (hY m fun r => p (q.symm.trans r)).eq_of_tgt _ _
    · exact (hX m q).eq_of_src _ _
  unit_mem := fun h hh => isZero_single hh.symm _
  exists_decomposition X :=
    ⟨_, _, _, familyBicone (Finite.equivFin G).symm X, fun i h p => isZero_single p.symm _,
      ⟨isBilimitFamilyBicone _ X⟩, ⟨Iso.refl _⟩⟩
  biproduct_mem g n Y b hb hY := fun h p => isZero_of_jointly_epi b.ι
    (fun _ _ q => hb.isColimit.hom_ext fun j => q j.as) fun j => hY j h p
  isClosedUnderIsomorphisms g := inferInstance
  isClosedUnderKernels g := inferInstance
  isClosedUnderCokernels g := inferInstance
  monoidalPreadditive := inferInstance

end ExtensionData

end Published5

end
