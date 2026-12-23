import Canon.Lemmas.Links2.Equivariantization.DirectSum
import Canon.Published2.Equivariantization.DirectSum
import Canon.TensorCat.Equivariantization.Basic.Sanity
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Tests for direct sums of equivariant objects

* The direct sum is the biproduct of the family in the equivariantization, with the inclusions and
  projections of `C`; its structure isomorphisms are the only ones for which the projections are
  morphisms of equivariant objects.
* The direct sum of the complex line with the identity action of the non-zero complex numbers and
  the line on which they act by multiplication is a plane with one invariant functional up to
  scalars, not two.
-/

namespace Published2.Equivariantization.DirectSumSanity

open CategoryTheory Limits TensorCat TensorCat.Equivariant

universe w v u

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {T : GroupAction G C} [∀ g, (T.F g).Additive] {J : Type*} [Finite J] (X : J → Equivariant T)
  [HasBiproduct fun j => (X j).obj]

/-- The direct sum is the biproduct of the family in the equivariantization. -/
theorem exists_iso_biproduct [HasBiproduct X] : ∃ e : directSum X ≅ ⨁ X,
    ∀ j, (e.hom ≫ biproduct.π X j).1 = biproduct.π (fun j => (X j).obj) j :=
  ⟨biproduct.uniqueUpToIso X (isBilimitDirectSumBicone X), fun j =>
    congrArg Subtype.val (biproduct.lift_π (directSumBicone X).π j)⟩

/-- The structure isomorphisms of the direct sum are the only ones for which the projections are
morphisms of equivariant objects. -/
theorem eq_directSum (Y : Equivariant T) (h : Y.obj = ⨁ fun j => (X j).obj)
    (hπ : ∀ j, IsHom Y (X j) (eqToHom h ≫ biproduct.π _ j)) : Y = directSum X := by
  obtain ⟨A, u, comm⟩ := Y
  dsimp only at h
  subst h
  have hu : u = (directSum X).u := funext fun g => Iso.ext (biproduct.hom_ext _ _ fun j => by
    have h₁ := hπ j g
    simp only [eqToHom_refl, Category.id_comp] at h₁
    exact h₁.symm.trans (isHom_π X j g))
  subst hu
  rfl

end General

/-- The complex line with the identity action of the non-zero complex numbers, and the complex line
on which they act by multiplication. -/
noncomputable def lines : Bool → Equivariant (GroupAction.trivial ℂˣ (ModuleCat.{0} ℂ))
  | true => complexTriv
  | false => complexScalar

instance (g : ℂˣ) : ((GroupAction.trivial ℂˣ (ModuleCat.{0} ℂ)).F g).Additive :=
  inferInstanceAs (𝟭 (ModuleCat.{0} ℂ)).Additive

/-- The morphisms from the direct sum of the two lines to the line with the identity action are the
invariant functionals on a plane. They form a space of dimension one. -/
theorem finrank_hom_directSum : Module.finrank ℂ (directSum lines ⟶ complexTriv) = 1 := by
  have h : ∀ {f f' : directSum lines ⟶ complexTriv},
      (directSumBicone lines).ι true ≫ f = (directSumBicone lines).ι true ≫ f' → f = f' :=
    fun {f f'} hf => (isBilimitDirectSumBicone lines).isColimit.hom_ext fun j => by
      obtain ⟨j⟩ := j
      cases j
      · exact (hom_complexScalar_complexTriv_eq_zero _).trans
          (hom_complexScalar_complexTriv_eq_zero _).symm
      · exact hf
  refine (LinearEquiv.ofBijective (Linear.leftComp ℂ complexTriv
    ((directSumBicone lines).ι true)) ⟨fun f f' hf => h hf, fun g => ?_⟩).finrank_eq.trans
      finrank_end_complexTriv
  exact ⟨(directSumBicone lines).π true ≫ g, by simp⟩

end Published2.Equivariantization.DirectSumSanity
