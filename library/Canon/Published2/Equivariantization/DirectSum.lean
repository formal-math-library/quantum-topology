import Canon.TensorCat.Equivariantization.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Direct sums of equivariant objects

Let a group `G` act by additive functors on an additive monoidal category `C`. The direct sum in `C`
of the underlying objects of finitely many equivariant objects is again equivariant, and is their
direct sum in the equivariantization.

* `Published2.Equivariantization.directSum X`: the direct sum of a family `X` of equivariant
  objects.
-/

noncomputable section

namespace Published2.Equivariantization

open CategoryTheory Limits TensorCat

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {T : GroupAction G C} [∀ g, (T.F g).Additive] {J : Type*} [Finite J]

/-- The **direct sum** of a finite family of equivariant objects `X j`, with the isomorphisms
`u_g : T_g (X j) ≅ X j`, as an object of the equivariantization. Its underlying object is the direct
sum `⨁ X j` in `C`. Its isomorphism `T_g (⨁ X j) ≅ ⨁ X j` is the direct sum of the `u_g`, since the
additive functor `T_g` carries `⨁ X j` to the direct sum of the objects `T_g (X j)`.

Convention: `C` is any preadditive monoidal category in which the direct sum `⨁ X j` exists.

See more: dgno-braided-fusion-i p.34; standard -/
def directSum (X : J → Equivariant T) [HasBiproduct fun j => (X j).obj] : Equivariant T where
  obj := ⨁ fun j => (X j).obj
  u g :=
    { hom := biproduct.lift fun j => (T.F g).map (biproduct.π _ j) ≫ ((X j).u g).hom
      inv := biproduct.desc fun j =>
        ((X j).u g).inv ≫ (T.F g).map (biproduct.ι (fun j => (X j).obj) j)
      hom_inv_id := by
        have := Fintype.ofFinite J
        have h : ∑ j, biproduct.π (fun j => (X j).obj) j ≫ biproduct.ι (fun j => (X j).obj) j =
            𝟙 (⨁ fun j => (X j).obj) := IsBilimit.total (biproduct.isBilimit _)
        rw [← Category.id_comp (biproduct.desc _), ← h, Preadditive.sum_comp, Preadditive.comp_sum,
          ← CategoryTheory.Functor.map_id, ← h, Functor.map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      inv_hom_id := by
        classical
        refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
        simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id,
          ← Functor.map_comp_assoc]
        by_cases h : i = j
        · subst h
          simp
        · simp [biproduct.ι_π_ne _ h] }
  comm g h := by
    refine biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, biproduct.lift_π, ← Functor.map_comp_assoc]
    rw [Functor.map_comp, Category.assoc, (X j).comm]
    exact (T.γ g h).hom.naturality_assoc (biproduct.π (fun j => (X j).obj) j) _

end Published2.Equivariantization
