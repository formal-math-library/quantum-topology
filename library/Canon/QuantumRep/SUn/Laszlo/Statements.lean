/-
Hitchin's connection is the WZW connection: statement.
-/
import Canon.QuantumRep.SUn.Laszlo

/-!
# Laszlo's theorem

* `StatementNotions.carriesHitchinToWZW_thetaIdentification`: the identification of theta functions
  with vacua carries Hitchin's projective connection to the WZW connection.
-/

open FlatConnection QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace StatementNotions

/-- **Laszlo: Hitchin's connection coincides with the WZW connection.** Let `g ≥ 2`, `n ≥ 2`,
`k ≥ 1`. The moduli space of flat `SU(n)`-connections with trivial holonomy has its complex
structures and a prequantum bundle `L`, and whichever these are, `L` is ample at every point of
Teichmüller space. At each point `h` the identification of `H⁰(M, L ^ k)` with the vacua of the
curve exists and is unique up to a non-zero scalar. Hitchin's connection of the projectivised
bundle exists and has a covariantly constant section through every non-zero vector, and along
every path the identifications take such a section to a curve of vacua which, scaled by non-zero
numbers, is horizontal for the WZW connection; conversely every horizontal curve of vacua consists
of non-zero multiples of the images of one covariantly constant section.  So they carry the
horizontal lines of the one connection onto those of the other, and form an isomorphism of
projective bundles with flat connections, and so of the holomorphic structures that the
connections give.

Catalogue: qt-thm-w-laszlo-s-theorem-hitchin-s-connection-coincides
First proved or stated (we believe): Laszlo (1998), Hitchin's and WZW connections are the same (except genus two, rank two); Beauville, Laszlo (1993), Conformal blocks and generalized theta functions (identification of fibres, published 1994); Kumar, Narasimhan, Ramanathan (1994), Infinite Grassmannians and moduli spaces of G-bundles (identification of the fibres).
See more: andersen-asymptotic-faithfulness p.3
Convention: with `-*` on `M` the curve `Σ_σ` is the conjugate of `ℍ / h(π)`; connections of projective bundles are given by horizontal curves: both have one through every point, so they are equal; bundles over Teichmüller space are pulled back to marked Fuchsian representations, the base point moving. -/
theorem carriesHitchinToWZW_thetaIdentification (g n : ℕ) (hg : 2 ≤ g) (hn : 2 ≤ n) (k : ℕ+) :
    Nonempty (QuantumModuli g n 0) ∧ ∀ Q : QuantumModuli g n 0, Q.IsAmple ∧
      (∀ h hh, ∃ e, Q.IsThetaIdentification hn k h hh e ∧
        ∀ e', Q.IsThetaIdentification hn k h hh e' →
          ∃ a : ℂ, a ≠ 0 ∧ ∀ s, e' s = a • e s) ∧
      (∃ u, Q.IsProjectiveHitchinConnection k u) ∧
      ∀ (u : _) (hu : Q.IsProjectiveHitchinConnection k u),
        (∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh, s ≠ 0 →
          ∃ S, Q.IsCovariantConstant k u hu.toIsHitchinOperator S ∧ S h = s) ∧
        ∀ (e : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hn k (mirrorMarking h)),
          (∀ h hh, Q.IsThetaIdentification hn k h hh (e h hh)) →
          QuantisationTheory.CarriesHitchinToWZW Q hn k u hu e :=
  sorry

end StatementNotions

end
