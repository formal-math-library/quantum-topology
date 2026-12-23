/-
The extended Rogers dilogarithm on the extended Bloch group.
-/
import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.RingTheory.KTheory.FlattenedBloch.Topology

/-!
# Well-definedness of the extended Rogers dilogarithm
-/

noncomputable section

open FlattenedBloch (Flattening)
open FiniteTypeFoundations (extendedRogers)
open scoped Real

namespace ExtendedBloch

/-- The extended Rogers dilogarithm on Neumann's extended Bloch group. In the cover of `ℂ ∖ {0, 1}`
by the flattenings `(z; p, q)` of every parity, those with `z` off the cuts `(-∞, 0)` and `[1, ∞)`
form a dense open set. The formula for `R (z; p, q)` on this set has a unique continuous extension
to the whole cover, namely `FiniteTypeFoundations.extendedRogers`; at `(z; 0, 0)` it is
`Li₂ z + ½ Log z Log (1 - z) - π²/6`; and its additive extension to formal combinations of
flattenings descends to a homomorphism of the extended Bloch group to `ℂ / π²ℤ`.

First proved or stated (we believe): Neumann (1998), Hilbert's 3rd problem and invariants of 3-manifolds [statement]; Neumann (1998), Extended Bloch group and the Chern–Simons class [working preprint, proof]; Neumann (2004), Extended Bloch group and the Cheeger–Chern–Simons class [published proof].
See more: neumann-extended-bloch-group p.6 ; neumann-extended-bloch-group p.5
Convention: the log-parameters of `(z; p, q)` are `Log z + p π i` and `-Log (1 - z) + q π i`, so a pair `(w₀, w₁)` with `±exp w₀ ± exp w₁ = 1` is the flattening with log-parameters `w₀` and `-w₁`.
Catalogue: qt-thm-w-well-definedness-of-the-extended-rogers-dilogari -/
theorem rogers_descends :
    IsOpen {F : Flattening | F.z.1 ∈ Complex.slitPlane ∧ 1 - F.z.1 ∈ Complex.slitPlane} ∧
    Dense {F : Flattening | F.z.1 ∈ Complex.slitPlane ∧ 1 - F.z.1 ∈ Complex.slitPlane} ∧
    Continuous extendedRogers ∧
    (∀ R : Flattening → ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2), Continuous R →
      Set.EqOn R extendedRogers
        {F | F.z.1 ∈ Complex.slitPlane ∧ 1 - F.z.1 ∈ Complex.slitPlane} → R = extendedRogers) ∧
    (∀ z : PreBloch.Shape, extendedRogers ⟨z, 0, 0⟩ = QuotientAddGroup.mk (Complex.dilog z.1
      + Complex.log z.1 * Complex.log (1 - z.1) / 2 - (π : ℂ) ^ 2 / 6)) ∧
    ∃ φ : FlattenedBloch.blochGroup →+ ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2),
      ∀ (c : Flattening →₀ ℤ)
        (hc : (QuotientAddGroup.mk c : FlattenedBloch.PreBlochGroup) ∈ FlattenedBloch.blochGroup),
        φ ⟨QuotientAddGroup.mk c, hc⟩ = c.sum fun F n => n • extendedRogers F := by
  sorry

end ExtendedBloch

end
