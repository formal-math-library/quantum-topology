/-
The cosimplicial simplicial set of straightening over a point.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision

/-!
# The twisted simplices

Straightening over a point is a functor from simplicial sets to simplicial sets.  It preserves
colimits, so it is given by its values on the standard simplices, the twisted simplices.  They
describe the spaces of maps in the nerve of a simplicial category.

## Main definitions

* `Published3.twistedSimplex`: the twisted simplices, a cosimplicial simplicial set.
-/

universe u

namespace Published3

open CategoryTheory

variable {n m : SimplexCategory} {k : SimplexCategoryᵒᵖ}

/-- Two chains of non-empty subsets of `{0, …, n}` agree above an element `i` that lies in all the
sets of both. -/
def twistedSimplex.AgreeAbove (σ τ : (SimplexCategory.sd.{u}.obj n).obj k) : Prop :=
  ∃ i, ∀ l, i ∈ (σ.obj l).finset ∧ i ∈ (τ.obj l).finset ∧
    ∀ j > i, j ∈ (σ.obj l).finset ↔ j ∈ (τ.obj l).finset

open twistedSimplex in
private theorem agreeAbove_map (f : n ⟶ m) {σ τ : (SimplexCategory.sd.{u}.obj n).obj k}
    (h : AgreeAbove σ τ) :
    AgreeAbove ((SimplexCategory.sd.map f).app k σ) ((SimplexCategory.sd.map f).app k τ) := by
  obtain ⟨i, h⟩ := h
  refine ⟨⟨f.toOrderHom i.down⟩, fun l => ?_⟩
  have mem (ρ : (SimplexCategory.sd.{u}.obj n).obj k) (j : ULift.{u} (Fin (m.len + 1))) :
      j ∈ (((SimplexCategory.sd.map f).app k ρ).obj l).finset ↔
        ∃ x ∈ (ρ.obj l).finset, ⟨f.toOrderHom x.down⟩ = j :=
    PartialOrder.NonemptyFiniteChains.mem_map_iff (ρ.obj l) _ j
  refine ⟨(mem σ _).2 ⟨i, (h l).1, rfl⟩, (mem τ _).2 ⟨i, (h l).2.1, rfl⟩, fun j hj => ?_⟩
  refine (mem σ j).trans (Iff.trans (exists_congr fun x => and_congr_left ?_) (mem τ j).symm)
  rintro rfl
  exact (h l).2.2 x (lt_of_not_ge fun h => hj.not_ge (f.toOrderHom.monotone h))

open twistedSimplex in
/-- The **twisted simplices** `Q^n`, the cosimplicial simplicial set of straightening over a point.
The `k`-simplices of `Q^n` are represented by the chains `I₀ ⊆ ⋯ ⊆ I_k` of non-empty subsets of
`{0, …, n}`.  Two chains are identified if some `i` lies in all the sets of both and the two chains
have the same elements above `i`.  A map `f` of simplices sends a set to its image under `f`.

See more: lurie-htt p.94 -/
noncomputable def twistedSimplex : SimplexCategory ⥤ SSet.{u} where
  obj n :=
    { obj := fun k => Quot (AgreeAbove.{u} (n := n) (k := k))
      map := fun f => ↾Quot.map ((SimplexCategory.sd.obj n).map f) fun _ _ ⟨i, h⟩ =>
        ⟨i, fun l => h (f.unop.toOrderHom l)⟩
      map_id := fun k => by
        ext ⟨σ⟩
        exact congrArg (Quot.mk _) (Functor.map_id_apply (SimplexCategory.sd.obj n) k σ)
      map_comp := fun f g => by
        ext ⟨σ⟩
        exact congrArg (Quot.mk _) (Functor.map_comp_apply (SimplexCategory.sd.obj n) f g σ) }
  map f :=
    { app := fun k => ↾Quot.map ((SimplexCategory.sd.map f).app k) fun _ _ => agreeAbove_map f
      naturality := fun k k' g => by
        ext ⟨σ⟩
        exact congrArg (Quot.mk _) (NatTrans.naturality_apply (SimplexCategory.sd.map f) g σ) }
  map_id n := by
    ext k ⟨σ⟩
    exact congrArg (fun g : SimplexCategory.sd.obj n ⟶ _ => Quot.mk _ (g.app k σ))
      (SimplexCategory.sd.map_id n)
  map_comp {n _ m} f g := by
    ext k ⟨σ⟩
    exact congrArg (fun g : SimplexCategory.sd.obj n ⟶ SimplexCategory.sd.obj m =>
      Quot.mk _ (g.app k σ)) (SimplexCategory.sd.map_comp f g)

namespace twistedSimplex

/-- The quotient map from the subdivision of `Δ[n]` to the twisted simplex `Q^n`, which sends a
chain of non-empty subsets of `{0, …, n}` to its class. -/
noncomputable def quotientMap : SimplexCategory.sd ⟶ twistedSimplex.{u} where
  app _ := { app := fun _ => ↾Quot.mk _ }

/-- The map out of a twisted simplex given by a map out of the subdivided simplex that takes the
same value on identified chains. -/
noncomputable def desc {X : SSet.{u}} (f : SimplexCategory.sd.obj n ⟶ X)
    (hf : ∀ k σ τ, AgreeAbove σ τ → f.app k σ = f.app k τ) : twistedSimplex.obj n ⟶ X where
  app k := ↾Quot.lift (f.app k) (hf k)
  naturality _ _ g := by
    ext ⟨σ⟩
    exact NatTrans.naturality_apply f g σ

end twistedSimplex

end Published3
