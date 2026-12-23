/-
The Heegaard diagram of a grid diagram.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles
import Canon.Lemmas.Links2.TorusArcs
import Canon.Lemmas.Surface.TorusType
import Canon.Published2.Grid.Torus
import Canon.Published2.LinkFloer.Diagram

/-!
# The link diagram of a grid diagram

A toroidal grid diagram is at the same time a Heegaard diagram of a link of genus one: the horizontal
and the vertical circles of the grid are the circles of the diagram, and the white and the black dots
are the basepoints of the two kinds. The link is that of the grid diagram with the opposite
orientation.

## Main definition

* `Published2.LinkFloer.gridDiagram G`: the Heegaard diagram of the grid diagram `G`.
-/

namespace Published2.LinkFloer

open HeegaardFloer FloerAnalysis ToroidalGrid TorusArcs

/-- The *Heegaard diagram* `(T, α, β, w, z)` *of a grid diagram* `G`: the torus serves as the surface, the
horizontal circles are the `α`-circles, the vertical ones the `β`-circles, the basepoints `w` are the
white dots and the basepoints `z` are the black dots.

The link that `G` draws runs, in each column, from the black dot to the white one. An oriented link with a
given Heegaard diagram runs from a basepoint `w` to a basepoint `z` off the `β`-circles, so here from
the white to the black dot in each column. Therefore this is a Heegaard diagram of the link of `G` with
the orientations of all components reversed. The source, whose rules these are, does not mention the
reversal.

See more: manolescu-ozsvath-sarkar-combinatorial p.14
Convention: `w i` and `z i` are the dots in column `i`; the link of the diagram is the reverse of the link of `G`. -/
noncomputable def gridDiagram {n : ℕ} [NeZero n] (G : Grid.Diagram n) : LinkDiagram where
  genus := 1
  k := n
  d := n
  d_add_one := add_comm n 1
  d_pos := NeZero.pos n
  Surface := AngleTorus
  riemannSurface := { toIsManifold := inferInstance, toT2Space := inferInstance }
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  isOfType := Surface.isOfType_torus
  lower := horizontal n
  upper := vertical n
  w := whiteDot G
  z := blackDot G
  lower_isSmoothEmbedding _ := TorusCircles.isSmoothEmbedding_meridianCurve _ 0
  upper_isSmoothEmbedding _ := TorusCircles.isSmoothEmbedding_longitudeCurve _ 0
  lower_disjoint i j hij := Set.disjoint_left.2 <| by
    rintro _ ⟨u, rfl⟩ ⟨v, h⟩
    exact hij (exp_injective n (congrArg Prod.snd h).symm)
  upper_disjoint i j hij := Set.disjoint_left.2 <| by
    rintro _ ⟨u, rfl⟩ ⟨v, h⟩
    exact hij (exp_injective n (congrArg Prod.fst h).symm)
  transverse _ _ s t _ := TorusCircles.velocity_cross _ _ 0 0 s t
  w_injective _ _ h := middle_injective n (congrArg Prod.fst h)
  w_notMem m h := by
    rcases h with h | h <;> obtain ⟨j, u, h⟩ := Set.mem_iUnion.1 h
    · exact exp_ne_middle j (G.O m) (congrArg Prod.snd h)
    · exact exp_ne_middle j m (congrArg Prod.fst h)
  lower_component _ hp := existsUnique_snd G.O (fun m => middle_mem_arc (G.O m)) hp
  upper_component _ hp := existsUnique_fst (Equiv.refl _) (w := whiteDot G) middle_mem_arc hp
  basepoint_injective := Function.Injective.sumElim
    (fun _ _ h => middle_injective n (congrArg Prod.fst h))
    (fun _ _ h => middle_injective n (congrArg Prod.fst h)) fun i j h => by
      obtain rfl := middle_injective n (congrArg Prod.fst h)
      exact G.O_ne_X i (middle_injective n (congrArg Prod.snd h))
  lower_component_z _ hp := existsUnique_snd G.X (fun m => middle_mem_arc (G.X m)) hp
  upper_component_z _ hp := existsUnique_fst (Equiv.refl _) (w := blackDot G) middle_mem_arc hp

end Published2.LinkFloer
