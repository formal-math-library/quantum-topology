import Canon.RepresentationTheory.Categorification.KLR.Module

noncomputable section

open QuiverHecke

namespace SimpleGraph

namespace KlrModuleFurtherChecks3

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k] {ν : I →₀ ℕ}

/-- On a graded `R(ν)`-module every element `a` of the hull acts as `1_ν a 1_ν`: since `1_ν` acts
as the identity, `a • x = (1_ν * a * 1_ν) • x` for all `a` and `x`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose.
Catalogue: qt-def-categories-of-graded-r-modules. -/
theorem smul_eq_klrUnit_mul_mul_klrUnit_smul (M : G.GradedKlrModule k ν) :
    ∀ (a : G.KlrHull k ν.degree) (x : M.carrier),
      a • x = (G.klrUnit k ν * a * G.klrUnit k ν) • x := by
  intro a x
  rw [mul_smul, mul_smul, M.klrUnit_smul, M.klrUnit_smul]

end KlrModuleFurtherChecks3

end SimpleGraph
