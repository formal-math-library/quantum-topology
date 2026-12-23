import Canon.Lemmas.Quantum.ProtectedGate.TwoDimensional
import Canon.Quantum.ProtectedGates.Statements

/-!
# Topologically protected gates in two dimensions: proof

The circuit bound for local stabilizer codes on the two-dimensional torus, applied to the grid and
to the torus, shows that the encoded gates are Clifford operators.
-/

namespace Quantum

/-- Proof of `Quantum.bravyiKoenig_two_dimensional`.

Route: the cleaning lemma is `exists_mul_supportedOn_compl`, the union lemma
`not_supportedOn_of_separated`; that a set with fewer qubits than the distance is correctable is
`le_weight_of_le_stabilizerDistance` with `SupportedOn.ncard_support_le`, and that an operator on a
correctable set is a scalar on the code is `exists_apply_eq_smul_of_supportedOn`.
Departures: the causality argument is replaced by the bound `spreads_reverse_prod_layers` on how far
conjugation moves supports, passed to commutators by `Spreads.supportedOn_commutator`; the three
regions come from shifted cuts of the coordinate circles (`ProtectedGate.exists_colouring`) in place
of a triangulation; the grid is embedded in the torus, the cyclic distance being at most that of
the grid, so that local data stay local; that commuting up to scalars with all Pauli operators
gives a Pauli operator is `ProtectedGate.mem_phasePauliGroup_of_commutator`. -/
theorem bravyiKoenig_two_dimensional_proved (c r t w : ℕ) (_hc : 1 ≤ c) (_hr : 1 ≤ r) (_ht : 1 ≤ t)
    (_hw : 1 ≤ w) (I : Set ℕ) (_hI : I.Infinite) (hpos : ∀ L ∈ I, 0 < L)
    (Q : ℕ → Type) [∀ L, Fintype (Q L)] [∀ L, DecidableEq (Q L)]
    (dist : ∀ L, Q L → Q L → ℕ)
    (hlayout : ∀ L ∈ I,
      (∃ pos : Q L → Fin 2 → Fin L, (∀ x, {a | pos a = x}.ncard ≤ c) ∧
          ∀ a b, dist L a b = gridDist (pos a) (pos b)) ∨
        ∃ pos : Q L → Fin 2 → ZMod L, (∀ x, {a | pos a = x}.ncard ≤ c) ∧
          ∀ a b, dist L a b = torusDist (pos a) (pos b))
    (S : ∀ L, Subgroup (unitary (QubitSpace (Q L) →L[ℂ] QubitSpace (Q L))))
    (hS : ∀ L ∈ I, IsStabilizerGroup (S L))
    (hlocal : ∀ L ∈ I, ∃ G : Set (unitary (QubitSpace (Q L) →L[ℂ] QubitSpace (Q L))),
      Subgroup.closure G = S L ∧
        ∀ g ∈ G, ∀ a ∈ support (g : QubitSpace (Q L) →L[ℂ] QubitSpace (Q L)),
          ∀ b ∈ support (g : QubitSpace (Q L) →L[ℂ] QubitSpace (Q L)), dist L a b ≤ r)
    (k : ℕ → ℕ) (_hk : ∀ L ∈ I, 1 ≤ k L)
    (_hdim : ∀ L ∈ I, Module.finrank ℂ (stabilizerCodeSpace (S L)) = 2 ^ k L)
    (hd : ∀ n : ℕ, ∃ L₁, ∀ L ∈ I, L₁ ≤ L → (n : ℕ∞) ≤ stabilizerDistance (S L)) :
    ∃ L₀ : ℕ, ∀ L ∈ I, L₀ ≤ L →
      ∀ U : unitary (QubitSpace (Q L) →L[ℂ] QubitSpace (Q L)),
        IsLocalCircuit (dist L) w t U →
        (stabilizerCodeSpace (S L)).map
            (U : QubitSpace (Q L) →L[ℂ] QubitSpace (Q L)).toLinearMap =
          stabilizerCodeSpace (S L) →
        ∀ V : QubitSpace (Fin (k L)) →ₗᵢ[ℂ] QubitSpace (Q L),
          IsPauliEncoding (S L) V →
          ∃ W : unitary (QubitSpace (Fin (k L)) →L[ℂ] QubitSpace (Fin (k L))),
            (W : QubitSpace (Fin (k L)) →L[ℂ] QubitSpace (Fin (k L))) =
                ContinuousLinearMap.adjoint V.toContinuousLinearMap ∘L
                  (U : QubitSpace (Q L) →L[ℂ] QubitSpace (Q L)) ∘L V.toContinuousLinearMap ∧
              W ∈ cliffordGroup (Fin (k L)) := by
  classical
  obtain ⟨d₀, hd₀⟩ := ProtectedGate.exists_encoded_normalizes_pauliGroup r t w c
  obtain ⟨L₀, hL₀⟩ := hd d₀
  refine ⟨L₀, fun L hL hle U hU hUC V hV => ?_⟩
  have : NeZero L := ⟨(hpos L hL).ne'⟩
  obtain ⟨layers, hlayers, hUl⟩ := hU
  obtain ⟨G, hG, hdiam⟩ := hlocal L hL
  obtain ⟨pos, hfib, hle'⟩ : ∃ pos : Q L → Fin 2 → ZMod L,
      (∀ x, (Finset.univ.filter fun a => pos a = x).card ≤ c) ∧
        ∀ a b i, (pos b i - pos a i).valMinAbs.natAbs ≤ dist L a b := by
    rcases hlayout L hL with ⟨pos, hfib, hdist⟩ | ⟨pos, hfib, hdist⟩
    · refine ⟨fun a i => ((pos a i : ℕ) : ZMod L), fun x => ?_, fun a b i => ?_⟩
      · exact ProtectedGate.card_fibre_comp_le (ProtectedGate.natCast_fin_injective 2 L)
          (fun y => (le_of_eq (by rw [← Set.ncard_coe_finset]; simp)).trans (hfib y)) x
      · rw [hdist, gridDist]
        refine (ProtectedGate.natAbs_valMinAbs_natCast_sub_le L _ _).trans ?_
        rw [Nat.dist_comm]
        exact Finset.le_sup (f := fun i => Nat.dist (pos a i : ℕ) (pos b i)) (Finset.mem_univ i)
    · refine ⟨pos, fun x => (le_of_eq (by rw [← Set.ncard_coe_finset]; simp)).trans (hfib x),
        fun a b i => ?_⟩
      rw [hdist, torusDist, ← ZMod.natAbs_valMinAbs_neg, neg_sub]
      exact Finset.le_sup (f := fun i => (pos a i - pos b i).valMinAbs.natAbs) (Finset.mem_univ i)
  obtain ⟨W, hW, hWn, -⟩ := hd₀ L pos hfib (dist L) hle' (hS L hL) G hG hdiam
    (fun P hP => ProtectedGate.le_weight_of_le_stabilizerDistance (hL₀ L hL hle) hP) V hV.range_eq
      (fun P => (hV.mem_pauliGroup_iff P).mp)
    U (fun ψ hψ => hUC ▸ Submodule.mem_map_of_mem hψ) layers hUl fun s => by
      obtain ⟨m, g, A, hA, hg, hgw, hs⟩ := hlayers s
      exact ⟨m, g, A, hs, hA, hg, hgw⟩
  exact ⟨W, hW, hWn⟩

end Quantum
