import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Bracket

/-!
# The two routes to the coloured invariants of `sl₂` agree

At every `ζ = s²` the number of a closed braid from the R-matrices of quantum `sl₂` on Weyl modules
is the value at `A = s` of the framed coloured Jones function of the closed-up diagram, which comes
from the Kauffman bracket: the module of highest weight `c` goes to the colour `c + 1`, and no
further sign appears.

## Main results

* `Canon.RankOneBridge.isColouredInvariant_iff_eval_framedColoredJones`
* `Canon.RankOneBridge.exists_closureDiagram_isColouredInvariant_iff`
-/

noncomputable section

open Finset

namespace Canon.RankOneBridge

open BraidGroup BraidWord CartanDatum MelvinMorton
open LusztigSpecialisation (WeylModule IsColouredInvariant)

variable {J : Type*} [Fintype J] [DecidableEq J] {g : J → ℕ} {n : ℕ} {colour : Fin n → J}

omit [Fintype J] [DecidableEq J] in
/-- A colour that is the same along each cycle gives each component a colour. -/
theorem exists_componentColours {w : BraidWord n} (hw : ∀ p, IsTouched w p)
    (hcol : ∀ p q, (toPerm (ofWord w)).SameCycle p q → colour p = colour q) :
    ∃ nC : w.closureDiagram.Component → ℕ, ∀ p, nC (axisComponent hw p) = g (colour p) + 1 := by
  classical
  refine ⟨fun i => if h : ∃ p, axisComponent hw p = i then g (colour h.choose) + 1 else 0,
    fun p => ?_⟩
  have h : ∃ q, axisComponent hw q = axisComponent hw p := ⟨p, rfl⟩
  beta_reduce
  rw [dif_pos h, hcol _ _ ((axisComponent_eq_iff hw).1 h.choose_spec)]

omit [Fintype J] [DecidableEq J] in
/-- A colour kept by a permutation is the same along each of its cycles. -/
theorem colour_eq_of_sameCycle {π : Equiv.Perm (Fin n)} (h : ∀ p, colour (π p) = colour p)
    {p q : Fin n} (hpq : π.SameCycle p q) : colour p = colour q := by
  obtain ⟨i, -, rfl⟩ := hpq.exists_pow_eq'
  clear hpq
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih]

variable {k : Type*} [Field k] [CharZero k] {s ζ : kˣ}

/-- For an ascending closed braid the coloured number of `sl₂` is the value at `A = s` of the
framed coloured Jones function. -/
theorem isColouredInvariant_iff_eval_framedColoredJones (hs : s ^ 2 = ζ) {w : BraidWord n}
    (hn : 0 < n) {hw : ∀ p, IsTouched w p} (hasc : IsAscending w)
    (hcol : ∀ p, colour (toPerm (ofWord w) p) = colour p)
    {nC : w.closureDiagram.Component → ℕ}
    (hnC : ∀ p, nC (axisComponent hw p) = g (colour p) + 1) (x : k) :
    IsColouredInvariant (typeA 1) ζ s (fun j => WeylModule (typeA 1) ζ fun _ => g j) (ofWord w)
        colour x ↔
      x = LaurentPolynomial.eval₂ (Int.castRingHom k) s
        (w.closureDiagram.framedColoredJones nC) := by
  have hval : LaurentPolynomial.eval₂ (Int.castRingHom k) s
      (w.closureDiagram.framedColoredJones nC) = wordTrace g s w colour := by
    rw [framedColoredJones_closureDiagram hn hasc (fun p q h => colour_eq_of_sameCycle hcol h) hnC,
      map_wordTrace]
    refine congrArg (wordTrace g · w colour) (Units.ext ?_)
    show LaurentPolynomial.eval₂ (Int.castRingHom k) s (laurentVariable : LaurentPolynomial ℤ) = _
    rw [laurentVariable, IsUnit.unit_spec, LaurentPolynomial.eval₂_T, zpow_one]
  rw [hval]
  have hW := isColouredInvariant_wordTrace g hs w hcol
  exact ⟨fun hx => hx.unique TypeA.isFiniteType hW, fun hx => hx ▸ hW⟩

/-- Every braid on two or more strands is written by a word on whose closed-up diagram the framed
coloured Jones function gives the coloured numbers of `sl₂`. -/
theorem exists_closureDiagram_isColouredInvariant_iff (hn : 2 ≤ n) (β : BraidGroup n)
    (hcol : ∀ p, colour (toPerm β p) = colour p) :
    ∃ (w : BraidWord n) (hw : ∀ p, IsTouched w p) (nC : w.closureDiagram.Component → ℕ),
      ofWord w = β ∧ (∀ p, nC (axisComponent hw p) = g (colour p) + 1) ∧
      ∀ (k : Type) [Field k] [CharZero k] (s ζ : kˣ), s ^ 2 = ζ → ∀ x : k,
        (IsColouredInvariant (typeA 1) ζ s (fun j => WeylModule (typeA 1) ζ fun _ => g j) β
            colour x ↔
          x = LaurentPolynomial.eval₂ (Int.castRingHom k) s
            (w.closureDiagram.framedColoredJones nC)) := by
  obtain ⟨w, hasc, hw, rfl⟩ := exists_isAscending_ofWord hn β
  obtain ⟨nC, hnC⟩ := exists_componentColours hw
    (fun p q h => colour_eq_of_sameCycle hcol h) (g := g)
  exact ⟨w, hw, nC, rfl, hnC, fun k _ _ s ζ hs x =>
    isColouredInvariant_iff_eval_framedColoredJones hs (by omega) hasc hcol hnC x⟩

end Canon.RankOneBridge

end
