import Canon.Lemmas.Links.ToricCode.SpacetimeBoundary
import Canon.Published.ToricCode.ErrorHistory
import Canon.ToricCode.NoisyMemory

/-!
# Tests for error histories and detection events

A single error gives a single link. For every history of the toric code memory the boundary of the
error history on the space-time lattice is the set of the detection events of what is recorded. So
is the boundary of the syndrome chain, up to the last slice. A defect that persists is detected
once, a single wrong measurement twice.
-/

namespace Published.ToricCode.ErrorHistorySanity

open CombinatorialMapB _root_.ToricCode

/-- A single error of a qubit is a horizontal link, a single wrong measurement a vertical link. -/
theorem errorHistory_single {Q : SourceTargetQuiver} [DecidableEq Q.I₀] [DecidableEq Q.I₁] {T : ℕ}
    (e : Q.I₁) (x : Q.I₀) (t : Fin T) :
    errorHistory (Q := Q) (Pi.single t (Pi.single e 1)) 0 = Pi.single (.inl e, t) 1 ∧
      errorHistory (Q := Q) 0 (Pi.single t (Pi.single x 1)) = Pi.single (.inr x, t) 1 := by
  constructor <;> funext ⟨l, s⟩ <;> cases l <;> by_cases h : s = t <;>
    simp [errorHistory, Pi.single_apply, h, Prod.ext_iff]

/-- Value: on a lattice with one site and one loop a wrong measurement is the vertical link. -/
theorem errorHistory_loop :
    errorHistory (Q := ⟨Unit, Unit, id, id⟩) (T := 1) (fun _ _ => 0) (fun _ _ => 1) =
      Pi.single (.inr (), 0) 1 := by
  decide

/-- Value: a defect that is seen in all three rounds of a record is detected once, at the beginning.
-/
theorem detectionEvents_persistent :
    detectionEvents (V := Unit) (T := 2) (fun _ _ => 1, fun _ => 1) = Pi.single ((), 0) 1 := by
  decide +kernel

/-- Value: a defect that is seen only in the second of three rounds is detected when it appears and
when it disappears. -/
theorem detectionEvents_flicker :
    detectionEvents (V := Unit) (T := 2) (fun t _ => if t = 1 then 1 else 0, fun _ => 0) =
      Pi.single ((), 1) 1 + Pi.single ((), 2) 1 := by
  decide +kernel

section SyndromeChain

variable {Q : SourceTargetQuiver} [Fintype Q.I₁] [Fintype Q.I₀] [DecidableEq Q.I₀] {T : ℕ}

/-- The syndrome chain consists of the vertical links at which a round finds a nontrivial syndrome.
If the final round finds none, its boundary is the set of the detection events. -/
theorem linkBoundary_syndromeChain (f : Fin T → Q.I₀ → ZMod 2) :
    linkBoundary (spacetimeLattice Q T) (errorHistory 0 f) = detectionEvents (f, 0) := by
  rw [linkBoundary_errorHistory]
  simp

/-- Before the last slice the detection events are the boundary of the syndrome chain, whatever the
final round finds. -/
theorem linkBoundary_syndromeChain_castSucc (r : (Fin T → Q.I₀ → ZMod 2) × (Q.I₀ → ZMod 2))
    (x : Q.I₀) (t : Fin T) :
    linkBoundary (spacetimeLattice Q T) (errorHistory 0 r.1) (x, t.castSucc) =
      detectionEvents r (x, t.castSucc) := by
  rw [linkBoundary_syndromeChain]
  simp [detectionEvents]

end SyndromeChain

section Torus

variable (L : ℕ) [NeZero L] {T : ℕ}

/-- The phase flips and the wrong measurements of the star operators in a history of the toric code
memory have as boundary the detection events of the star operators. -/
theorem linkBoundary_siteHistory (ω : NoiseHistory L T) :
    linkBoundary (spacetimeLattice (torusLattice L) T)
        (errorHistory (fun t => (ω.1 t).2) fun t x => ω.2 t (.inl x)) =
      detectionEvents (fun t x => (syndromeHistory L ω).1 t (.inl x),
        fun x => (syndromeHistory L ω).2 (.inl x)) := by
  rw [linkBoundary_errorHistory (Q := torusLattice L)]
  refine congrArg detectionEvents (Prod.ext (funext fun t => ?_) ?_)
  · change linkBoundary (torusLattice L) _ + _ = fun v => (squareTorus L).boundary _ v + _
    rw [linkBoundary_torusLattice, Prod.snd_sum]
    rfl
  · change linkBoundary (torusLattice L) _ = (squareTorus L).boundary _
    rw [linkBoundary_torusLattice, Prod.snd_sum]

/-- The bit flips and the wrong measurements of the plaquette operators in a history of the toric
code memory have as boundary the detection events of the plaquette operators. -/
theorem linkBoundary_faceHistory (ω : NoiseHistory L T) :
    linkBoundary (spacetimeLattice (dualTorusLattice L) T)
        (errorHistory (fun t => (ω.1 t).1) fun t x => ω.2 t (.inr x)) =
      detectionEvents (fun t x => (syndromeHistory L ω).1 t (.inr x),
        fun x => (syndromeHistory L ω).2 (.inr x)) := by
  rw [linkBoundary_errorHistory (Q := dualTorusLattice L)]
  refine congrArg detectionEvents (Prod.ext (funext fun t => ?_) ?_)
  · change linkBoundary (dualTorusLattice L) _ + _ = fun v => (squareTorus L).dual.boundary _ v + _
    rw [linkBoundary_dualTorusLattice, Prod.fst_sum]
    rfl
  · change linkBoundary (dualTorusLattice L) _ = (squareTorus L).dual.boundary _
    rw [linkBoundary_dualTorusLattice, Prod.fst_sum]

end Torus

end Published.ToricCode.ErrorHistorySanity
