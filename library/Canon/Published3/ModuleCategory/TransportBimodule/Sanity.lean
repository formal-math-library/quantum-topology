import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence
import Canon.Published3.ModuleCategory.TransportBimodule
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for the transport of bimodule categories

The equivalence is a functor of bimodule categories; the identity gives the old structure back; the
copy with small sets of morphisms; a value for the group of permutations of three letters.
-/

namespace Published3.TransportBimoduleSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

variable {A B M N : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  [Category M] [Category N] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [BimoduleAction A B M] (e : M ≌ N)

/-- The inverse equivalence respects the left actions, by the isomorphisms `m ≅ e⁻¹ (e m)`. -/
@[instance_reducible]
def inverseLeftLinear :
    letI := transportLeftAction (A := A) e
    e.inverse.LaxLeftLinear A :=
  letI := transportLeftAction (A := A) e
  { μₗ a n := e.unit.app (a ⊙ₗ e.inverse.obj n)
    μₗ_naturality_left f n := e.unit.naturality (f ⊵ₗ e.inverse.obj n)
    μₗ_naturality_right a _ _ g := e.unit.naturality (a ⊴ₗ e.inverse.map g)
    μₗ_associativity a a' n :=
      (e.unit.naturality ((αₗ a a' (e.inverse.obj n)).hom ≫ (actUnitIso e a _).hom)).symm.trans
        (Category.assoc _ _ _)
    μₗ_unitality n := by
      change _ = _ ≫ e.inverse.map (e.functor.map _ ≫ e.counit.app n)
      simp }

/-- The inverse equivalence respects the right actions, by the isomorphisms `m ≅ e⁻¹ (e m)`. -/
@[instance_reducible]
def inverseRightLinear :
    letI := transportRightAction (B := B) e
    e.inverse.LaxRightLinear B :=
  letI := transportRightAction (B := B) e
  { μᵣ n b := e.unit.app (e.inverse.obj n ⊙ᵣ b)
    μᵣ_naturality_right n _ _ f := e.unit.naturality (e.inverse.obj n ⊴ᵣ f)
    μᵣ_naturality_left g b := e.unit.naturality (e.inverse.map g ⊵ᵣ b)
    μᵣ_associativity n b b' :=
      (e.unit.naturality ((αᵣ (e.inverse.obj n) b b').hom ≫ (unitActIso e _ b').hom)).symm.trans
        (Category.assoc _ _ _)
    μᵣ_unitality n := by
      change _ = _ ≫ e.inverse.map (e.functor.map _ ≫ e.counit.app n)
      simp }

/-- The two structures on the inverse equivalence are compatible with the middle associativity
isomorphisms: the inverse equivalence is a functor of bimodule categories. -/
theorem inverse_middleAssoc (a : A) (n : N) (b : B) :
    letI := transportLeftAction (A := A) e
    letI := transportRightAction (B := B) e
    letI := transportBimodule (A := A) (B := B) e
    letI := inverseLeftLinear (A := A) e
    letI := inverseRightLinear (B := B) e
    Functor.LaxLeftLinear.μₗ e.inverse a n ⊵ᵣ b ≫ Functor.LaxRightLinear.μᵣ e.inverse (a ⊙ₗ n) b ≫
        e.inverse.map (BimoduleAction.middleAssoc a n b).hom =
      (BimoduleAction.middleAssoc (B := B) a (e.inverse.obj n) b).hom ≫
        a ⊴ₗ Functor.LaxRightLinear.μᵣ e.inverse n b ≫
          Functor.LaxLeftLinear.μₗ e.inverse a (n ⊙ᵣ b) := by
  refine (congrArg ((unitActIso e (a ⊙ₗ e.inverse.obj n) b).hom ≫ ·)
    (e.unit.naturality (actActIso e a (e.inverse.obj n) b).hom).symm).trans ?_
  change (unitActIso e (a ⊙ₗ e.inverse.obj n) b).hom ≫ ((unitActIso e _ b).inv ≫
    _ ≫ (actUnitIso e a _).hom) ≫ _ = _ ≫ (actUnitIso e a _).hom ≫ _
  rw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc]
  rfl

/-- The middle associativity isomorphism between two identities. -/
theorem id_middleAssoc_id (a : A) (m : M) (b : B) :
    𝟙 (a ⊙ₗ m) ⊵ᵣ b ≫ (BimoduleAction.middleAssoc a m b).hom ≫ a ⊴ₗ 𝟙 (m ⊙ᵣ b) =
      (BimoduleAction.middleAssoc a m b).hom := by
  simp

/-- The transport along the identity gives the bimodule structure back. -/
theorem transport_refl (a : A) (m : M) (b : B) :
    (@BimoduleAction.middleAssoc A B M _ _ _ _ _ (transportLeftAction .refl)
      (transportRightAction .refl) (transportBimodule .refl) a m b : (a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ m ⊙ᵣ b) =
        BimoduleAction.middleAssoc a m b :=
  Iso.ext (id_middleAssoc_id a m b)

/-- The copy of a category with small sets of morphisms has the middle associativity isomorphisms
of the category, read in the copy. -/
theorem transport_shrinkHoms [LocallySmall M] (a : A) (m : M) (b : B) :
    letI := transportLeftAction (A := A) (ShrinkHoms.equivalence M)
    letI := transportRightAction (B := B) (ShrinkHoms.equivalence M)
    (transportBimodule (A := A) (B := B) (ShrinkHoms.equivalence M)).middleAssoc a
      (ShrinkHoms.toShrinkHoms m) b =
        (ShrinkHoms.functor M).mapIso (BimoduleAction.middleAssoc a m b) :=
  Iso.ext (congrArg (ShrinkHoms.functor M).map (id_middleAssoc_id a m b))

/-- The regular bimodule of the group of permutations of three letters, transported along the
multiplication by `(0 1)` from the left: `(1 2)` acts on the left as its conjugate `(0 2)`. -/
theorem act_shift :
    (transportLeftAction (A := Discrete (Equiv.Perm (Fin 3)))
        (Discrete.equivalence (Equiv.mulLeft (Equiv.swap (0 : Fin 3) 1)))).actionObj
      ⟨Equiv.swap 1 2⟩ ⟨1⟩ = ⟨Equiv.swap 0 2⟩ :=
  Discrete.ext (by decide +kernel)

/-- The same transport keeps the right action: `(1 2)` acts as the multiplication from the right. -/
theorem shift_act :
    (transportRightAction (B := Discrete (Equiv.Perm (Fin 3)))
        (Discrete.equivalence (Equiv.mulLeft (Equiv.swap (0 : Fin 3) 1)))).actionObj
      ⟨Equiv.swap 0 2⟩ ⟨Equiv.swap 1 2⟩ = ⟨Equiv.swap 0 2 * Equiv.swap 1 2⟩ :=
  Discrete.ext (by decide +kernel)

end Published3.TransportBimoduleSanity
