import Canon.Lemmas.Quantum.ProtectedGate.CircuitSpread
import Canon.Lemmas.Quantum.ProtectedGate.Descent
import Canon.Lemmas.Quantum.ProtectedGate.Grid
import Canon.Quantum.ProtectedGates.Statements

/-!
# Proof of the Bravyi–König bound in every dimension
-/

namespace Quantum

/-- The encoded gate of a circuit of bounded depth and range that preserves a local stabilizer code
of large distance on the `D`-dimensional torus lies in level `D` of the Clifford hierarchy.

Route: the inductive argument of Bravyi and König for `D` dimensions. The cleaning lemma and the
union lemma that it cites are `Quantum.exists_mul_supportedOn_compl` and
`Quantum.not_supportedOn_of_separated`; that an operator on a correctable set is a scalar on the
code space is `Quantum.exists_apply_eq_smul_of_supportedOn`; the causality argument is
`Quantum.spreads_reverse_prod_layers` with `Quantum.Spreads.supportedOn_commutator`; the induction
on the commutators is `Quantum.encodeHom_mem_level_of_regions`; the climb through the levels is
`Quantum.ProtectedGate.mem_phasePauliGroup_of_commutator` and
`Quantum.ProtectedGate.mem_level_succ`. Departures: the regions come from `D + 1` shifted families
of cuts of each coordinate (`Quantum.ProtectedGate.exists_colouring`) in place of a triangulation;
supports of conjugated operators replace the removal of gates outside a light cone; the induction
starts from `U` itself in place of `U P U†`; only one code is used, not a morphism of two codes. -/
theorem bravyiKoenig_cliffordHierarchy_proved (D r t w : ℕ) (hD : 1 ≤ D) (_hr : 1 ≤ r) (_ht : 1 ≤ t)
    (_hw : 1 ≤ w) (d : ℕ → ℕ) (hd : Filter.Tendsto d Filter.atTop Filter.atTop) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L →
      ∀ (S : Subgroup
          (unitary (QubitSpace (Fin D → ZMod L) →L[ℂ] QubitSpace (Fin D → ZMod L)))) (k : ℕ),
        IsStabilizerGroup S →
        (∃ G : Set (unitary (QubitSpace (Fin D → ZMod L) →L[ℂ] QubitSpace (Fin D → ZMod L))),
          Subgroup.closure G = S ∧
            ∀ g ∈ G, ∀ a ∈ support (g : QubitSpace (Fin D → ZMod L) →L[ℂ]
                QubitSpace (Fin D → ZMod L)),
              ∀ b ∈ support (g : QubitSpace (Fin D → ZMod L) →L[ℂ] QubitSpace (Fin D → ZMod L)),
                torusDist a b ≤ r) →
        1 ≤ k → Module.finrank ℂ (stabilizerCodeSpace S) = 2 ^ k →
        stabilizerDistance S = d L →
        ∀ V : QubitSpace (Fin k) →ₗᵢ[ℂ] QubitSpace (Fin D → ZMod L),
          IsPauliEncoding S V →
          (∀ Q ∈ pauliGroup (Fin D → ZMod L), (∀ s ∈ S, Commute Q s) →
            ∃ P ∈ pauliGroup (Fin k), ∀ ψ : QubitSpace (Fin k),
              (Q : QubitSpace (Fin D → ZMod L) →L[ℂ] QubitSpace (Fin D → ZMod L)) (V ψ) =
                V ((P : QubitSpace (Fin k) →L[ℂ] QubitSpace (Fin k)) ψ)) →
          ∀ U : unitary (QubitSpace (Fin D → ZMod L) →L[ℂ] QubitSpace (Fin D → ZMod L)),
            IsLocalCircuit torusDist w t U →
            (stabilizerCodeSpace S).map
                (U : QubitSpace (Fin D → ZMod L) →L[ℂ] QubitSpace (Fin D → ZMod L)).toLinearMap =
              stabilizerCodeSpace S →
            ∃ W : unitary (QubitSpace (Fin k) →L[ℂ] QubitSpace (Fin k)),
              (W : QubitSpace (Fin k) →L[ℂ] QubitSpace (Fin k)) =
                  ContinuousLinearMap.adjoint V.toContinuousLinearMap ∘L
                    (U : QubitSpace (Fin D → ZMod L) →L[ℂ] QubitSpace (Fin D → ZMod L)) ∘L
                      V.toContinuousLinearMap ∧
                W ∈ cliffordHierarchy (Fin k) D := by
  obtain ⟨d₀, hd₀⟩ := encodeHom_mem_levels_of_torus D r t w 1 hD
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hd d₀)
  refine ⟨L₀, fun L _ _ hL S k hS hloc _ _ hdist V henc _ U hcirc hUC => ?_⟩
  obtain ⟨G, hG, hdiam⟩ := hloc
  obtain ⟨layers, hlayers, hU⟩ := hcirc
  have hmem : U ∈ preserverSubgroup (stabilizerCodeSpace S) := fun ψ hψ =>
    hUC.le (Submodule.mem_map_of_mem hψ)
  refine ⟨encodeHom V henc.range_eq ⟨U, hmem⟩, coe_encodeHom V henc.range_eq _, ?_⟩
  have hle : ∀ (a b : Fin D → ZMod L) i, (b i - a i).valMinAbs.natAbs ≤ torusDist b a :=
    fun a b i => Finset.le_sup (f := fun i => (b i - a i).valMinAbs.natAbs) (Finset.mem_univ i)
  refine hd₀ L id (fun x => Finset.card_le_one.mpr fun a ha b hb =>
      ((Finset.mem_filter.mp ha).2 : a = x).trans ((Finset.mem_filter.mp hb).2 : b = x).symm)
    hS G hG (fun g hg a ha b hb i => (hle a b i).trans (hdiam g hg b hb a ha))
    (fun P hP => ProtectedGate.le_weight_of_le_stabilizerDistance
      (hdist ▸ Nat.cast_le.mpr (hL₀ L hL) : (d₀ : ℕ∞) ≤ stabilizerDistance S) hP)
    V henc.range_eq (fun P => (henc.mem_pauliGroup_iff P).mp) ⟨U, hmem⟩ ?_ _ ?_
      (fun j => by rw [cliffordHierarchy.eq_3]; rfl)
  · have hs : (fun a b : Fin D → ZMod L => Finset.univ.sup fun i =>
        (id b i - id a i).valMinAbs.natAbs) = torusDist := by
      funext a b
      exact Finset.sup_congr rfl fun i _ => by rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]; rfl
    rw [hs]
    change Spreads torusDist (t * w)
      (U : QubitSpace (Fin D → ZMod L) →L[ℂ] QubitSpace (Fin D → ZMod L))
    rw [hU]
    refine spreads_reverse_prod_layers (dist := torusDist)
      (fun a => Nat.le_zero.mp (Finset.sup_le fun i _ => by simp))
      (fun a b c => Finset.sup_le fun i _ => by
        rw [show a i - c i = (a i - b i) + (b i - c i) by ring]
        exact (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans
          (Nat.add_le_add (hle b a i) (hle c b i)))) layers fun s => ?_
    obtain ⟨m, g, A, hA, hg, hrange, hs⟩ := hlayers s
    exact ⟨m, g, A, hs, hA, hg, hrange⟩
  · rw [cliffordHierarchy.eq_2]
    rfl

end Quantum
