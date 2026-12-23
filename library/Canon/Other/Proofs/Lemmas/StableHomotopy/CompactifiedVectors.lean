import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CubeSphere

/-!
# The collapsed cube as compactified vectors

The cube of dimension the cardinality of a finite type, its boundary collapsed, is the one-point
compactification of the real vectors on that type.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open OnePoint LinkHomology

/-- The collapsed cube as the one-point compactification of the vectors on a finite type. -/
def compactifiedVectors (A : Type) [Fintype A] :
    SphereWedge (Fintype.card A) Unit ≃ₜ OnePoint (A → ℝ) :=
  (sphereWedgeHomeomorphOnePoint _).trans
    (Homeomorph.piCongrLeft (Y := fun _ : A => ℝ) (Fintype.equivFin A).symm).onePointCongr

theorem compactifiedVectors_base (A : Type) [Fintype A] :
    compactifiedVectors A SphereWedge.base = ∞ := rfl

end StableHomotopy

end Canon

end
