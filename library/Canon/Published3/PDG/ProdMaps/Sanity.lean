import Canon.Lemmas.PDG.Fixture
import Canon.Published3.PDG.ProdMaps

/-!
# Tests of the projections and injections of a direct sum of p-DG modules

* The direct sum is the product of the two modules with its projections, and their coproduct with
  its injections.
* The composites of the injections and the projections are the identities and zero, and the two
  idempotents add up to the identity.
* The projections of the sum of two points are no isomorphisms.
-/

namespace Published3.PDG

open CategoryTheory

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : PDG.Alg k p δ} {L M N : PDG.Mod A}

/-- Property. The direct sum is the product of the modules: two morphisms to `M` and to `N` come
from exactly one morphism to `M ⊕ N`. -/
theorem existsUnique_comp_prodFst_prodSnd (f : L ⟶ M) (g : L ⟶ N) :
    ∃! h : L ⟶ prod M N, h ≫ prodFst M N = f ∧ h ≫ prodSnd M N = g := by
  refine ⟨⟨f.toLinearMap.prod g.toLinearMap, fun i l hl => ⟨f.map_mem i l hl, g.map_mem i l hl⟩,
    fun l => Prod.ext (f.map_d l) (g.map_d l)⟩, ⟨rfl, rfl⟩, ?_⟩
  rintro h ⟨rfl, rfl⟩
  rfl

/-- Property. The direct sum is the coproduct of the modules: two morphisms from `M` and from `N`
come from exactly one morphism from `M ⊕ N`. -/
theorem existsUnique_prodInl_prodInr_comp (f : M ⟶ L) (g : N ⟶ L) :
    ∃! h : prod M N ⟶ L, prodInl M N ≫ h = f ∧ prodInr M N ≫ h = g := by
  refine ⟨⟨f.toLinearMap.coprod g.toLinearMap, fun i x hx =>
    add_mem (f.map_mem i _ hx.1) (g.map_mem i _ hx.2), fun x => ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact (congrArg₂ (· + ·) (f.map_d x.1) (g.map_d x.2)).trans (map_add L.d _ _).symm
  · exact PDG.Mod.Hom.ext (LinearMap.coprod_inl _ _)
  · exact PDG.Mod.Hom.ext (LinearMap.coprod_inr _ _)
  · rintro h ⟨rfl, rfl⟩
    exact PDG.Mod.Hom.ext (LinearMap.coprod_comp_inl_inr h.toLinearMap).symm

/-- Property. The injections followed by the projections are the identities or zero. -/
theorem prodInl_comp_prodFst :
    prodInl M N ≫ prodFst M N = 𝟙 M ∧ prodInr M N ≫ prodSnd M N = 𝟙 N ∧
      (∀ m, (prodInl M N ≫ prodSnd M N).toLinearMap m = 0) ∧
        ∀ n, (prodInr M N ≫ prodFst M N).toLinearMap n = 0 :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- Property. The two idempotents of the direct sum add up to the identity. -/
theorem prodFst_comp_prodInl_add (x : (prod M N).carrier) :
    (prodFst M N ≫ prodInl M N).toLinearMap x + (prodSnd M N ≫ prodInr M N).toLinearMap x = x :=
  Prod.ext (add_zero _) (zero_add _)

section Fixture

open PDG.Fixture

/-- Non-example. The two projections of the sum of two points are different, and neither is an
isomorphism: a nonzero element goes to zero. -/
theorem prodFst_ne_prodSnd :
    prodFst pointMod pointMod ≠ prodSnd pointMod pointMod ∧
      ¬ IsIso (prodFst pointMod pointMod) := by
  refine ⟨fun h => one_ne_zero (α := K) (congrArg (fun f : prod pointMod pointMod ⟶ pointMod =>
    f.toLinearMap ((1 : K), (0 : K))) h), fun h => one_ne_zero (α := K) ?_⟩
  have h1 := congrArg (fun f : prod pointMod pointMod ⟶ prod pointMod pointMod =>
    f.toLinearMap ((0 : K), (1 : K))) (IsIso.hom_inv_id (prodFst pointMod pointMod))
  have h2 : ((0 : K), (0 : K)) = ((0 : K), (1 : K)) :=
    (map_zero (inv (prodFst pointMod pointMod)).toLinearMap).symm.trans h1
  exact (congrArg Prod.snd h2).symm

end Fixture

end Published3.PDG
