/-
Tests of the braiding of the canonical functor to the equivariantization of a de-equivariantization.
-/
import Canon.Published5.FreeEquivariant.Sanity
import Canon.Published5.FreeEquivariantBraided
import Canon.TensorCat.Gauging.DeEquivariantization.Sanity

/-!
# Tests of the canonical functor to the equivariantization as a braided functor

* The braided functor is the canonical tensor functor. For the representations of the group with two
  elements its tensor structure multiplies the functions.
* The structure of the de-equivariantization is the only one that the braiding of `D` induces. On a
  homogeneous part `W` of degree `g` of an equivariant object, the braiding with `Y` is the crossed
  braiding followed by the action of `g` on `Y`.
* If the order of `G` is invertible, the functor is a braided equivalence. The braiding of `D` is
  the only one for which the functor is braided, and the functor is not braided for the opposite
  braiding unless `D` is symmetric.
-/

noncomputable section

universe v₁ u₁ u

namespace Published5

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.Gauging (braidedViaCenter centralFunctorOfBraided)
open Functor.LaxMonoidal

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection
  braidedViaCenter

/-- For the representations of the group with two elements, the tensor structure of the braided
functor multiplies the functions. -/
theorem μ_freeEquivariantBraided_two (hι : IsTensorFunctor ℚ (𝟭 (Rep.FinDim ℚ ℤˣ)))
    (X Y : Rep.FinDim ℚ ℤˣ) (f g : ℤˣ → ℚ) (x : X.obj.V) (y : Y.obj.V) :
    letI Φ := centralFunctorOfBraided (𝟭 (Rep.FinDim ℚ ℤˣ))
    letI := deEquivBraided hι
    (μ (Mod.forget Φ.regularAlgebra.X) ((freeEquivariantBraided hι).obj X).obj
      ((freeEquivariantBraided hι).obj Y).obj ≫
        (μ (freeEquivariantBraided hι).toFunctor X Y).1.hom).hom.hom
        ((f ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] (g ⊗ₜ[ℚ] y)) = (f * g) ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] y) :=
  μ_freeEquivariant_apply X Y f g x y

/-- Two braided `G`-crossed structures with the same action, the same degrees and the same crossed
braidings are equal. -/
theorem eq_of_crossedBraiding {k : Type u} [Field k] {G : Type u} [Group G] {C : Type u₁}
    [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {S S' : BraidedGCrossed k G C} {T : GroupAction G C} (h : S.action = T) (h' : S'.action = T)
    (hc : ∀ g M, S.grading.component g M ↔ S'.grading.component g M)
    (hb : ∀ g M (hM : S.grading.component g M) (hM' : S'.grading.component g M) N,
      (S.braiding g M hM N).hom ≫ eqToHom (congrArg (fun a => (a.F g).obj N) h) ▷ M =
        (S'.braiding g M hM' N).hom ≫ eqToHom (congrArg (fun a => (a.F g).obj N) h') ▷ M) :
    S = S' := by
  obtain ⟨⟨c, _, _, _, _, _, _, _, _, _⟩, a, b, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨⟨c', _, _, _, _, _, _, _, _, _⟩, a', b', _, _, _, _, _, _, _, _⟩ := S'
  obtain rfl : c = c' := funext fun g => funext fun M => propext (hc g M)
  obtain rfl : a = T := h
  obtain rfl : a' = a := h'
  obtain rfl : b = b' := by
    funext g M hM N
    exact Iso.ext (by simpa using hb g M hM hM N)
  rfl

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  [BraidedCategory D] [Preadditive D] [Linear k D] [MonoidalPreadditive D]
  [MonoidalLinear k D] {ι : Rep.FinDim k G ⥤ D} [ι.Braided] (hι : IsTensorFunctor k ι)

/-- The de-equivariantization has one structure of a braided `G`-crossed category with the
translations as the action of `G`, the degrees by the double braiding with the functions on `G` and
a crossed braiding over the braiding of `D`. -/
theorem isDeEquivariantization_iff_eq
    (S : BraidedGCrossed k G (Mod D (centralFunctorOfBraided ι).regularAlgebra.X)) :
    IsDeEquivariantization ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D) (hι := hι) S ↔
      S = deEquivCrossed hι := by
  refine ⟨fun h => ?_, fun h => h ▸ isDeEquivariantization_deEquivCrossed hι⟩
  have h' := isDeEquivariantization_deEquivCrossed hι
  exact eq_of_crossedBraiding h.action_eq h'.action_eq (h.unique h').2.1 (h.unique h').2.2

/-- **A braided category is the equivariantization of its de-equivariantization**, if the order of
the group is invertible: the canonical functor is a braided equivalence. -/
theorem isEquivalence_freeEquivariantBraided [NeZero (Nat.card G : k)] :
    letI := deEquivBraided hι
    (freeEquivariantBraided hι).toFunctor.IsEquivalence := by
  have := hι.additive
  have : ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).Additive :=
    ⟨fun {_ _ _ _} => ι.map_add⟩
  exact isEquivalence_freeEquivariant _

/-- The braided functor is the canonical tensor functor. -/
theorem toMonoidal_freeEquivariantBraided :
    letI := deEquivBraided hι
    (freeEquivariantBraided hι).braided.toMonoidal = (freeEquivariant _).monoidal :=
  rfl

/-- On a part `W` of degree `g` of an equivariant object, the braiding with `Y` is the crossed
braiding, which the braiding of `D` induces, followed by the action of `g` on `Y`. -/
theorem exists_deEquivBraided {g : G} {W : Mod D (centralFunctorOfBraided ι).regularAlgebra.X}
    (hW : (deEquivCrossed hι).grading.component g W)
    {X : Equivariant (centralFunctorOfBraided ι).deEquivAction}
    (j : W ⟶ X.obj) (Y : Equivariant (centralFunctorOfBraided ι).deEquivAction) :
    letI := deEquivBraided hι
    ∃ c : W ⊗ Y.obj ⟶ ((centralFunctorOfBraided ι).translationFunctor g).obj Y.obj ⊗ W,
      IsInducedBraiding ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D) (hι := hι) g W
          Y.obj c ∧
        j ▷ Y.obj ≫ (β_ X Y).hom.1 = c ≫ (Y.u g).hom ▷ W ≫ Y.obj ◁ j :=
  exists_isInducedBraiding (isDeEquivariantization_deEquivCrossed hι)
    (isEquivariantBraiding_deEquivBraided hι) hW j Y

/-- The braiding of `D` is the only morphism that becomes the braiding of the equivariant
modules. -/
theorem map_eq_braiding_iff [NeZero (Nat.card G : k)] {X Y : D} (f : X ⊗ Y ⟶ Y ⊗ X) :
    letI := deEquivBraided hι
    μ (freeEquivariantBraided hι).toFunctor X Y ≫ (freeEquivariantBraided hι).map f =
      (β_ _ _).hom ≫ μ (freeEquivariantBraided hι).toFunctor Y X ↔ f = (β_ X Y).hom := by
  let := deEquivBraided hι
  have := isEquivalence_freeEquivariantBraided hι
  rw [← Functor.LaxBraided.braided, cancel_epi,
    (freeEquivariantBraided hι).toFunctor.map_injective.eq_iff]

/-- The functor is not braided for the opposite braiding of `D`, unless `D` is symmetric. -/
theorem map_braiding_inv_iff [NeZero (Nat.card G : k)] (X Y : D) :
    letI := deEquivBraided hι
    μ (freeEquivariantBraided hι).toFunctor X Y ≫ (freeEquivariantBraided hι).map (β_ Y X).inv =
      (β_ _ _).hom ≫ μ (freeEquivariantBraided hι).toFunctor Y X ↔
        (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ :=
  (map_eq_braiding_iff hι _).trans ((Iso.eq_comp_inv (β_ Y X)).symm.trans
    (by rw [Category.id_comp, eq_comm])).symm

end Published5

end
