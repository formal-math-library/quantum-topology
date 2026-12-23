/-
Sign-refined torsion of based chain complexes over a field (Turaev).
-/
import Canon.Torsion.Basic

/-!
# Sign-refined torsion of a based chain complex with based homology

`Torsion.signRefinedTorsion m C c h` is the sign-refined torsion `(-1)^{N(C)} τ(C)` of a based
chain complex `C = (C_m → ⋯ → C_0)` of length `m` with based homology, where `τ(C)` is
`Torsion.torsion`. The length is part of the data, since it enters `N(C)`.
-/

open CategoryTheory

namespace Torsion

universe u v

variable {F : Type u} [Field F]

/-- The residue `N(C) = ∑_{i=0}^{m} α_i(C) β_i(C)`, computed in `ℕ`, where
`α_i = ∑_{j ≤ i} dim C_j` and `β_i = ∑_{j ≤ i} dim H_j(C)`; only its parity is used. -/
def signRefinedTorsion.exponent (m : ℕ) (n k : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), (∑ j ∈ Finset.range (i + 1), n j) * ∑ j ∈ Finset.range (i + 1), k j

open Classical in
/-- The sign-refined torsion `(-1)^{N(C)} τ(C)` of a based chain complex
`C = (C_m → ⋯ → C_0)` of length `m` with based homology.

See more: turaev-surgery-formula-torsions-sw p.9 ; turaev-surgery-formula-torsions-sw p.10

Convention: the value is `0` if `C` is not a complex of length `m`, that is, if it has a non-zero chain space above degree `m`. -/
noncomputable def signRefinedTorsion (m : ℕ) (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) : F :=
  if ∀ i, m < i → n i = 0 then (-1) ^ signRefinedTorsion.exponent m n k * torsion C c h else 0

end Torsion
