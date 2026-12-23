/-
Torsion of acyclic based chain complexes over a field.
-/
import Canon.Torsion.Basic
import Canon.Lemmas.Torsion.Bridge

/-!
# Torsion of an acyclic based chain complex

For an acyclic chain complex `C` of vector spaces over a field `F` with bases `c i` of the chain
spaces, no basis of the homology has to be fixed: `Torsion.acyclicTorsion C c` is the torsion
`τ(C) ∈ F` of `Torsion.torsion` for the empty bases of the homology. It is set to `0` when `C` is
not acyclic, the value that the torsions of spaces take in that case.
-/

namespace Torsion

open CategoryTheory

universe u v

variable {F : Type u} [Field F]

/-- The empty basis of the homology space `H_i(C)` of an acyclic complex. -/
noncomputable def emptyHomologyBasis (C : ChainComplex (ModuleCat.{v} F) ℕ) (hC : C.Acyclic)
    (i : ℕ) : Module.Basis (Fin 0) F (C.homology i) :=
  haveI : Subsingleton (C.homology i) := subsingleton_homology_of_acyclic C hC i
  Module.Basis.empty (C.homology i)

open Classical in
/-- The torsion `τ(C) ∈ F` of an acyclic finite-dimensional chain complex `C` over a field `F`
whose chain spaces carry the bases `c i`: the torsion `Torsion.torsion` of `C`, where no basis of
the homology has to be fixed.

See more: turaev-surgery-formula-torsions-sw p.9

Convention: the value is `0` for a complex that is not acyclic (Mathlib's `HomologicalComplex.Acyclic`), as for the torsions of spaces (p.15). -/
noncomputable def acyclicTorsion (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) : F :=
  if hC : C.Acyclic then torsion C c (emptyHomologyBasis C hC) else 0

end Torsion
