/-
Finite type invariants separate string links up to link homotopy.
-/
import Canon.Lemmas.FurtherProofs.StringLinkSeparation.MilnorClassification
import Canon.Tangle.MilnorInvariant.Proofs

/-!
# Finite type invariants separate string links up to link homotopy

The conjecture on string links asks whether finite type invariants separate isotopy classes.  Here
they are shown to separate the classes of a coarser relation, link homotopy, in which a string may
cross itself: for `m` strings the integral invariants of order less than `m` suffice.  This is a
partial result: string links that are link homotopic and not isotopic are not treated.
-/

namespace ConjectureProofs.FiniteTypeSeparation

open FurtherProofs.StringLinkSeparation (toCylinder)

/-- **String links that finite type invariants do not separate are link homotopic.**  Let `L` and
`L'` be string links on `m` strings over the same points in the box of height `1`.  If every
integral Vassiliev invariant of order at most `m - 1` takes the same value on them, then their
strings, carried to the cylinder over the disc by an affine map of the box, are link homotopic.

Milnor's invariants with distinct indices are of finite type, and by the theorem of Habegger and Lin
they classify string links up to link homotopy. -/
theorem linkHomotopic_of_forall_eq {m : ℕ} (p : Fin m → ℝ) (L L' : TangleB m 0)
    (hL : L.IsStringLink p) (hL' : L'.IsStringLink p) (hh : L.height = 1) (hh' : L'.height = 1)
    (h : ∀ v : TangleB m 0 → ℤ, TangleB.IsVassilievStringLinkInvariant p 1 (m - 1) v →
      v L = v L') :
    DiscStringLink.LinkHomotopic (fun i => ((p i - 1 / 2) / 2 : ℝ))
      (fun i s => toCylinder (L.arc i s)) fun i s => toCylinder (L'.arc i s) := by
  refine FurtherProofs.StringLinkSeparation.linkHomotopic_of_isMilnorInvariant hL hL' hh hh'
    fun J j hJ hnd μ μ' hμ hμ' => ?_
  have hlen : J.length + 1 ≤ m := by simpa using hnd.length_le_card
  have hpos : 0 < J.length := List.length_pos_iff.2 hJ
  obtain ⟨huniq, v, hv, hvas⟩ := TangleB.isVassilievStringLinkInvariant_milnorInvariant_proved
    (by omega : 1 ≤ m) hpos p J.get j
  rw [List.ofFn_get] at huniq hv
  rw [(huniq L hL).2.unique hμ (hv L hL), (huniq L' hL').2.unique hμ' (hv L' hL')]
  exact h v ⟨(hvas 1).1, fun k K T hk => (hvas 1).2 k K T (by omega)⟩

end ConjectureProofs.FiniteTypeSeparation
