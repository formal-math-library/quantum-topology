import Canon.Published3.Cluster.FlipMutation
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.FurtherTheory.PtolemyTransport

/-!
# Tests for the mutations of flips

The matrix of a flipped triangulation is the mutated matrix. Composites of flips and relabellings
with the same ends give one morphism of the saturated cluster modular groupoid, and a composite has
the same operator as its feed cluster transformation. On the torus with one puncture the feed and
its mutation are computed.
-/

noncomputable section

open CategoryTheory Cluster FareySet FareySet.IdealTriangulation

namespace Published3.FlipMutation.Sanity

universe u

section

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type u} [Finite ι]
  {T T' : FareySet.IdealTriangulation G p cusp ι}

/-- The composite of moves of feeds is the one of the lemmas on the Ptolemy groupoid. -/
private theorem mapPath_eq (c : Quiver.Path T T') :
    (flipMutation p cusp).mapPath c = FurtherTheory.forwardPath c := by
  induction c with
  | nil => rfl
  | cons c e ih =>
    rw [Prefunctor.mapPath_cons, ih]
    rcases e with k | σ <;> rfl

/-- Property. The matrix of the feed of a flipped triangulation is the mutation of the matrix before
the flip, in the direction of the edge that is exchanged. -/
theorem matrix_of_flip [DecidableEq ι] {k : ι} (h : T.IsFlip T' k) :
    ((flipMutation p cusp).obj T').2.ε
      = matrixMutation (m := ι) (n := ι) id ((flipMutation p cusp).obj T).2.ε k :=
  h.signedAdjacency_eq

/-- Property. Two composites of flips and relabellings with the same ends become the same morphism
of the saturated cluster modular groupoid; so the relations between flips hold for their
mutations. -/
theorem same_ends (c c' : Quiver.Path T T') :
    (Quotient.functor SaturatedRel.{u}).map ((flipMutation p cusp).mapPath c) =
      (Quotient.functor SaturatedRel.{u}).map ((flipMutation p cusp).mapPath c') := by
  rw [mapPath_eq, mapPath_eq]
  exact FurtherTheory.map_forwardPath_eq c c'

attribute [local instance] FintypeCat.fintype

open Classical in
/-- Property. A composite of flips and relabellings has the same operator on the functions of the
labels as its feed cluster transformation. -/
theorem intertwiner (ħ : ℝ) (c : Quiver.Path T T') :
    letI := Fintype.ofFinite ι
    quantumIntertwiner ħ ((flipMutation p cusp).mapPath c) = ptolemyOperator ħ c := by
  rw [mapPath_eq]
  exact FurtherTheory.quantumIntertwiner_forwardPath ħ c

end

section Torus

open Modular

/-- The signed adjacency matrix of the punctured torus. -/
private theorem torus_matrix :
    puncturedTorus.signedAdjacency = !![0, -2, 2; 2, 0, -2; -2, 2, 0] := by
  have hn : puncturedTorus.IsNondegenerate :=
    isNondegenerate_iff.2 fun i => by simp [cornerCount_puncturedTorus]
  ext i j
  rw [hn.signedAdjacency_apply, adjacency_puncturedTorus]
  fin_cases i <;> fin_cases j <;> rfl

/-- Example. The torus with one puncture has a triangulation with three edges whose feed has the
multipliers `1` and a matrix with the entries `0` and `± 2`. The edge `1` has a flip, and the new
matrix is the opposite of the old one, so the two feeds are different and no isomorphism keeps the
labels. -/
theorem punctured_torus :
    ((flipMutation _ _).obj puncturedTorus).2.ε
        = (!![0, -2, 2; 2, 0, -2; -2, 2, 0] : Matrix (Fin 3) (Fin 3) ℤ) ∧
      ((flipMutation _ _).obj puncturedTorus).2.d = (1 : Fin 3 → ℚ) ∧
      ∃ T', puncturedTorus.IsFlip T' 1 ∧
        ((flipMutation _ _).obj T').2.ε
          = (!![0, 2, -2; -2, 0, 2; 2, -2, 0] : Matrix (Fin 3) (Fin 3) ℤ) ∧
        ¬ ((flipMutation _ _).obj puncturedTorus).2.IsIsomorphism ((flipMutation _ _).obj T').2
          (Equiv.refl (Fin 3)) := by
  obtain ⟨T', h, -⟩ := exists_isFlip_puncturedTorus
  have h' : T'.signedAdjacency = !![0, 2, -2; -2, 0, 2; 2, -2, 0] := by
    rw [h.signedAdjacency_eq, torus_matrix]
    decide
  refine ⟨torus_matrix, rfl, T', h, h', fun e => ?_⟩
  have e1 : T'.signedAdjacency 0 1 = puncturedTorus.signedAdjacency 0 1 :=
    e.1 (0 : Fin 3) (1 : Fin 3)
  rw [h', torus_matrix] at e1
  exact absurd e1 (by decide)

end Torus

end Published3.FlipMutation.Sanity

end
