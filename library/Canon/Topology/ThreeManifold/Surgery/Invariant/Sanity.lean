import Canon.Topology.ThreeManifold.Surgery.Invariant

/-!
# Tests for the bead values of bottom tangle diagrams

The values of a one-crossing curl and of Habiro's clasp.
-/

namespace HopfAlgebra.DiagramBeadSanity

open scoped TensorProduct

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- Two caps, a positive crossing of their inner legs and a cup: one component with one curl. -/
def curlDiagram : BottomTangleDiagram 1 where
  rows := [[.localMax, .localMax], [.vertical, .positive, .vertical],
    [.vertical, .localMin, .vertical]]
  widths := by decide
  ends := by decide
  covers := by decide

/-- The curl has value `∑ σ(S(r'_a) κ r''_a)`. -/
theorem hkrValue_curlDiagram (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (κ : Hˣ)
    (σ' : Module.Dual k H) {A : Type*} [Fintype A] (r' r'' : A → H) (R : H ⊗[k] H)
    (hR : ∑ a, r' a ⊗ₜ[k] r'' a = R) :
    hkrValue hS κ σ' r' r'' R hR curlDiagram =
      ∑ s : Fin curlDiagram.crossings.length → A,
        σ' (antipodeEquiv hS (r' (s ⟨0, by decide⟩)) * ((κ : H) * r'' (s ⟨0, by decide⟩))) := by
  have hw : curlDiagram.word 0 = [.turn true false, .crossing 0 1 false, .turn false true,
      .crossing 0 0 true, .turn true false] := by decide
  have hc : curlDiagram.crossings = [.positive] := by decide
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, hw,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, Function.comp_apply, diagramBead, hc,
    diagramBeadValue, List.length_cons, List.length_nil]
  simp

/-- Habiro's clasp has value `∑ σ(S(r'_a) S(r''_b)) σ(r'_b r''_a)`. -/
theorem hkrValue_cPlus (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (κ : Hˣ)
    (σ' : Module.Dual k H) {A : Type*} [Fintype A] (r' r'' : A → H) (R : H ⊗[k] H)
    (hR : ∑ a, r' a ⊗ₜ[k] r'' a = R) :
    hkrValue hS κ σ' r' r'' R hR BottomTangleDiagram.cPlus =
      ∑ s : Fin BottomTangleDiagram.cPlus.crossings.length → A,
        σ' (antipodeEquiv hS (r' (s ⟨0, by decide⟩)) * antipodeEquiv hS (r'' (s ⟨1, by decide⟩))) *
          σ' (r' (s ⟨1, by decide⟩) * r'' (s ⟨0, by decide⟩)) := by
  have hw0 : BottomTangleDiagram.cPlus.word 0 = [.crossing 1 1 true, .crossing 0 0 true,
      .turn true false] := by decide
  have hw1 : BottomTangleDiagram.cPlus.word 1 = [.turn true false, .crossing 0 1 false,
      .crossing 1 0 false] := by decide
  have hc : BottomTangleDiagram.cPlus.crossings = [.positive, .positive] := by decide
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Fin.prod_univ_two, hw0, hw1, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Function.comp_apply, diagramBead, hc, diagramBeadValue]
  simp

end HopfAlgebra.DiagramBeadSanity
