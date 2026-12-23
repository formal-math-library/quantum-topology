/-
The generators of the Heegaard diagram of a grid diagram.
-/
import Canon.Grid.State
import Canon.Published2.Grid.HeegaardDiagram

/-!
# The generators of the Heegaard diagram of a grid diagram

In the Heegaard diagram of a grid diagram every horizontal circle meets every vertical circle in one
point.  A grid state picks a horizontal circle for every vertical one, so it gives a point of
`T_α ∩ T_β` in the symmetric product of the torus, and every such point arises from one state.

## Main definitions

* `Published2.ToroidalGrid.stateGenerator`: the bijection.
-/

namespace Published2.ToroidalGrid

open FloerAnalysis

variable {n : ℕ} [NeZero n]

/-- The points `(i, x i)` of a grid state as a point of `T_α ∩ T_β`. -/
private noncomputable def ofState (G : Grid.Diagram n) (x : Grid.State n) :
    (torusDiagram G).Generator :=
  ⟨SymmetricProductSpace.mk fun i => point n i (x i),
    ⟨fun j => point n (x.symm j) j, fun j => ⟨Circle.exp (2 * Real.pi * x.symm j / n), rfl⟩,
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨x, funext fun i =>
        congrArg (fun k : Fin n => point n k (x i)) (x.symm_apply_apply i).symm⟩⟩,
    ⟨_, fun i => ⟨Circle.exp (2 * Real.pi * x i / n), rfl⟩, rfl⟩⟩

private theorem bijective_ofState (G : Grid.Diagram n) : Function.Bijective (ofState G) := by
  constructor
  · intro x y h
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (congrArg Subtype.val h)
    refine Equiv.ext fun i => ?_
    have h₁ : i = σ i := TorusArcs.exp_injective n (congrArg Prod.fst (congrFun hσ i))
    have h₂ : y i = x (σ i) := TorusArcs.exp_injective n (congrArg Prod.snd (congrFun hσ i))
    rw [h₂, ← h₁]
  · rintro ⟨_, ⟨p, hp, rfl⟩, q, hq, h⟩
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
    refine ⟨σ.symm, Subtype.ext ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, funext fun j => ?_⟩)⟩
    obtain ⟨u, hu⟩ := hp j
    obtain ⟨v, hv⟩ := hq (σ j)
    change q (σ j) = point n (σ j) (σ.symm (σ j))
    rw [σ.symm_apply_apply]
    exact Prod.ext (congrArg Prod.fst hv).symm (congrArg Prod.snd hu).symm

/-- The *generators of the Heegaard diagram of a grid diagram*: the bijection of the grid states
with the points of `T_α ∩ T_β` in the symmetric product of the torus.  A state `x` goes to the
unordered `n`-tuple of the points in which the vertical circle `i` meets the horizontal circle
`x i`.

See more: manolescu-ozsvath-sarkar-combinatorial p.14
See more: manolescu-ozsvath-sarkar-combinatorial p.2 -/
noncomputable def stateGenerator (G : Grid.Diagram n) :
    Grid.State n ≃ (torusDiagram G).Generator :=
  Equiv.ofBijective (ofState G) (bijective_ofState G)

end Published2.ToroidalGrid
