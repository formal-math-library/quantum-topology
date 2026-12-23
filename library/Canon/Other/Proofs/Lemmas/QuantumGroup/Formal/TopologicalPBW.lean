import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Comultiplication
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ExtremalFamily
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.MonomialLift
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Separation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TopologicalSpanning

/-!
# The topological PBW basis of the quantum group over formal power series

For a word of the longest element the monomials `F^(m) K_m H^κ E^(n)` are a topological basis of
`U_ℏ`: they span modulo `ℏ`, and tensor products of lattice representations of lowest and highest
weight separate them modulo `ℏ`.

## Main results

* `Canon.FormalQuantumGroup.isTopologicalBasis_pbwMonomial`
-/

noncomputable section

namespace Canon.FormalQuantumGroup

open PowerSeries

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I}

/-- The PBW monomials of a word of the longest element are a topological basis of `U_ℏ` at every
multiple of the symmetrisers. -/
theorem isTopologicalBasis_pbwMonomial (hD : D.IsFiniteType) {w : List I}
    (hw : D.IsLongestWord w) {c : k} (hc : c ≠ 0) {d : I → kˣ}
    (hd : ∀ i, (d i : k) = c * D.d i) :
    IsTopologicalBasis (k := k)
      fun p : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ) =>
        pbwMonomial D d w p.1 p.2.1 p.2.2 := by
  choose size Λ top hΛ using exists_extremalLattice (D := D) (d := d) hD hc hd hw
  have hsym : ∀ i j, (d i : k) * (D.a i j : k) = (d j : k) * (D.a j i : k) := fun i j => by
    have h := congrArg (fun m : ℤ => (m : k)) (D.symmetrizable i j)
    push_cast at h
    rw [hd, hd, mul_assoc, mul_assoc, h]
  have hΔ : ∀ r, Rel d D.a r → HAdic.extend (comul d) r ∈ relationIdeal d D.a 2 :=
    fun r hr => extend_comul_rel hsym D.a_self (fun _ _ h => D.a_nonpos h) hr
  choose s hs using exists_mk_coeff_pbwLift_eq_smul D d w
  have hind := linearIndependent_entries_lattice hD hw Λ top hΛ (comul d) hΔ coeff_zero_comul_symbol
    (b := fun p => coeff 0 (pbwLift D d w p))
    (s₀ := fun p => Units.mk0 (s p) (hs p).1) fun p => (hs p).2
  let φ : ∀ l : Bool × (I → ℕ), MatrixRep D.a d (size l.2) := fun l =>
    (bif l.1 then Λ l.2 else (Λ l.2).exchange).toMatrixRep
  let pair : (I → ℕ) × (I → ℕ) → Fin 2 → Bool × (I → ℕ) := fun s => ![(false, s.1), (true, s.2)]
  refine isTopologicalBasis_of_separates
    (size := fun s => Fintype.card (∀ i, Fin (size (pair s i).2)))
    (b := fun p => coeff 0 (pbwLift D d w p))
    (exists_convergent_combination_pbwMonomial d hD w fun i => hw.2 i)
    (fun p => ⟨pbwLift D d w p, mk_pbwLift D d w p, rfl⟩)
    (fun s => MatrixRep.tensor φ (comul d) hΔ (pair s)) ?_
  exact hind

end Canon.FormalQuantumGroup

end
