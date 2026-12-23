import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule

universe u

namespace QuantumSl2

/-- A weight module is the internal direct sum of its weight spaces: the eigenspaces of `H`,
indexed by `μ : ℂ`.
See more: bcgp-non-semisimple-tqft, §2.1, unnumbered.
Catalogue: qt-def-weight-module. -/
theorem WeightModule.isInternal_eigenspace {r : ℕ} (M : WeightModule.{u} r) :
    DirectSum.IsInternal fun μ : ℂ => (M.ρ (Restricted.gen .H)).eigenspace μ :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨Module.End.eigenspaces_iSupIndep _, M.iSup_eigenspace⟩

end QuantumSl2
