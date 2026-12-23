import Canon.Algebra.Homology.DerivedCategory.Ext
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.ZMod.Basic

open CategoryTheory MonoidalCategory

namespace RT.Witnesses.Algebra.Homology.DerivedCategory.Ext

/-- The discrete monoidal category of a commutative monoid is symmetric (its hom-sets
are subsingletons). -/
instance discreteSymmetric (M : Type) [CommMonoid M] : SymmetricCategory (Discrete M) where
  symmetry _ _ := Subsingleton.elim _ _

/-- Reduction mod `2`, `ℤ → ZMod 2`, as a hom of multiplicative groups. -/
def modTwoHom : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
  (Int.castAddHom (ZMod 2)).toMultiplicative

/-- Reduction mod `2` as a Picard functor `Discrete ℤ ⥤ Discrete (ZMod 2)` between strict
Picard groupoids: on objects `n ↦ n mod 2`, with tensor isomorphism the identity
`(m mod 2) + (n mod 2) = (m + n) mod 2`. It is surjective but not injective on objects and
not constant: a genuine, non-identity Picard functor. Catalogue: rt-def-picard-functor -/
noncomputable def modTwo :
    PicardFunctor (Discrete (Multiplicative ℤ)) (Discrete (Multiplicative (ZMod 2))) :=
  let F := Discrete.monoidalFunctor modTwoHom
  { toFunctor := F
    μIso := Functor.Monoidal.μIso F
    μIso_hom_natural_left := fun f X' => Functor.LaxMonoidal.μ_natural_left F f X'
    μIso_hom_natural_right := fun X' f => Functor.LaxMonoidal.μ_natural_right F X' f
    associativity := fun X Y Z => Functor.LaxMonoidal.associativity F X Y Z
    braided := fun _ _ => Subsingleton.elim _ _ }

/-- The witness is not a constant functor: it sends `1 ∈ ℤ` to the nontrivial class. -/
theorem modTwo_obj_one :
    (modTwo.obj ⟨Multiplicative.ofAdd 1⟩).as ≠ 1 := by
  have h : (modTwo.obj ⟨Multiplicative.ofAdd 1⟩).as = modTwoHom (Multiplicative.ofAdd 1) := rfl
  rw [h]
  simp [modTwoHom]

end RT.Witnesses.Algebra.Homology.DerivedCategory.Ext

