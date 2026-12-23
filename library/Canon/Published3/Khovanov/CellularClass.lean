/-
The class in Khovanov homology of a cellular cocycle of a Khovanov functor.
-/
import Canon.Lemmas.Links3.Khovanov.CellularCycle

/-!
# The Khovanov class of a cellular cocycle

The cells of a Khovanov space correspond to the Khovanov generators, and its cellular cochain
complex is the Khovanov complex. On the side of the functor to the Burnside category that gives the
space, a cellular cochain is a function on the elements of its sets.

## Main definition

* `Published3.Khovanov.cellularClass R he m hm`: the class in Khovanov homology of a cellular
  cocycle.
-/

universe u

open CategoryTheory Burnside KhovanovB

namespace Published3.Khovanov

variable (R : Type u) [CommRing R] {D : Diagram.PD} {o : D.Orientation} {j : ℤ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
  {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
    {l : D.Circle s → Bool //
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ)}}

/-- **The Khovanov class of a cellular cocycle.** The bijections `e` match the elements of the sets
of the Khovanov functor `F` with the Khovanov generators of quantum grading `j`. A cellular cochain
of degree `m` is a function on the elements over the vertices with `m` coordinates `1`; its
differential has the standard signs of the edges. A cocycle `c` goes to the class in `Kh^{i,j}`,
`m = i + n₋`, of the Khovanov chain whose coefficient at a generator is the value of `c` at its
element.

See more: lipshitz-sarkar-steenrod-square p.5
Convention: in place of the cells of the CW complex stand the elements of the sets of a functor to the Burnside category, matched with the Khovanov generators; the coefficients are in any commutative ring. -/
noncomputable def cellularClass (he : IsGeneratorMatching D o {j} F e) (m : ℕ) {i : ℤ}
    (hm : i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = m) :
    LinearMap.ker (CubeCochain.differential F R R (fun s c => edgeSign (D := D) s c) m) →ₗ[R]
      homology R D o i j where
  toFun c := Submodule.Quotient.mk
    ⟨BurnsideCochain.toChain R (bracketMatching e) m c.1, toChain_mem_cycles R he m hm c⟩
  map_add' c c' := congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ c.1 c'.1))
  map_smul' r c := congrArg Submodule.Quotient.mk (Subtype.ext (map_smul _ r c.1))

end Published3.Khovanov
