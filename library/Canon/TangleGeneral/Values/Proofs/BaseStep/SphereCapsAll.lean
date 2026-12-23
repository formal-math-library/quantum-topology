import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfCorner
import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfMembership.NorthMembership
import Canon.TangleGeneral.Values.Proofs.BaseStep.SphereCapsStep

/-!
# The caps of the spheres in every dimension

An injectively fibrant tangle target is a target of local maps, and the corners of its halves are
universal caps.  So the recursion along the triangle of the band gives the invariant of the caps in
every dimension below which evaluation at the origin is a weak equivalence, as soon as it holds in
dimension zero.

## Main results

* `TangleGeneral.Values.sphereCaps_of_below`: **the invariant in every dimension.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherTangle
open TangleGeneral.Labels TangleGeneral.Slices

noncomputable section

namespace TangleGeneral.Values

/-- An injectively fibrant tangle target is a target of local maps. -/
theorem isTarget_of_isTangleTarget {k N : ℕ} {X : Local.Diagram N} (hX : IsTangleTarget k X)
    (hf : Canon.IsInjectivelyFibrant X) : Local.IsTarget X :=
  ⟨hf, hf.kanComplex_obj, fun i n ↦ HigherCat.Bridge.canon_isSegalSpace (hX.isNFoldSegal.1 i n)⟩

variable {c : ℕ}

/-- **The invariant in every dimension** below which evaluation at the origin is a weak
equivalence, from its start. -/
theorem sphereCaps_of_below (hzero : EvOriginEquivalence (c + 1) 1 → SphereCaps c 0) (m : ℕ)
    (hev : ∀ j, j ≤ m + 1 → EvOriginEquivalence (c + 1) j) : SphereCaps c m := by
  induction m with
  | zero => exact hzero (hev 1 le_rfl)
  | succ m ih =>
    intro X hX hf x hY
    exact (ih fun j hj ↦ hev j (by omega)).isWeakEquivalence_succ_bandTriangle hX hf
      (isTarget_of_isTangleTarget hX hf) (hev (m + 1) (by omega)) (hev (m + 2) le_rfl) x hY
      (fun _ hd hd' hb z ↦ mk_mem_capClasses_lowerCorner hX hf hd hd' hb z)
      fun ρ hρ hρ' hb z ↦ mk_mem_capClasses_upperCorner hX hf ρ hρ hρ' hb z

end TangleGeneral.Values
