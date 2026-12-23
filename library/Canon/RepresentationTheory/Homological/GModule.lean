import Canon.GroupTheory.DimensionSubgroup
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra


open scoped MonoidAlgebra

universe u v w

namespace MonoidAlgebra

variable (k G : Type*) [CommRing k] [Group G]

noncomputable abbrev augmentation : k[G] →ₐ[k] k :=
  Bialgebra.counitAlgHom k k[G]


@[simp]
theorem augmentation_of (g : G) : augmentation k G (MonoidAlgebra.of k G g) = 1 := by
  simp [augmentation]

theorem augmentationIdeal_eq_ker : augmentationIdeal k G = RingHom.ker (augmentation k G) := by
  have h : MonoidAlgebra.lift k k G 1 = augmentation k G := by
    refine AlgHom.ext fun x => ?_
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single g r => simp [augmentation, MonoidAlgebra.lift_single]
  rw [augmentationIdeal, h]

end MonoidAlgebra

namespace Rep

variable (k : Type u) [CommRing k] (G : Type v) [Group G]

noncomputable abbrev coindBot (M₀ : Type (max v w)) [AddCommGroup M₀] [Module k M₀] :
    Rep.{max v w} k G :=
  Rep.coind (⊥ : Subgroup G).subtype (Rep.trivial k (⊥ : Subgroup G) M₀)

def IsCoinduced (M : Rep.{max v w} k G) : Prop :=
  ∃ (M₀ : Type (max v w)) (_ : AddCommGroup M₀) (_ : Module k M₀),
    Nonempty (M ≅ coindBot.{u, v, w} k G M₀)

end Rep
