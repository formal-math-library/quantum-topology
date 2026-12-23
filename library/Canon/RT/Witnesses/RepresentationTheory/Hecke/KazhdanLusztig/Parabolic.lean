import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Parabolic
import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Parabolic.Sanity

noncomputable section

namespace RT.Witnesses.RepresentationTheory.Hecke.KazhdanLusztig.Parabolic

open LaurentPolynomial CoxeterSystem.ParabolicSanity

/-- `p^I_{1,s₁} = v⁻¹` in the model `(W_{s₁}, {s₁}) ⊆ S₃`, weight `L = 1`. -/
theorem typeA2Parabolic_klPolynomial_one_simple :
    typeA2Parabolic.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) 1
      (typeA2Parabolic.system.simple ⟨1, rfl⟩) = T (-1) :=
  parabolic_klPolynomial_one_simple (c := 1) (P := typeA2Parabolic) (hc := one_pos) (i := _)

/-- `r^I_{1,s₁} = v⁻¹ − v` in the model `(W_{s₁}, {s₁}) ⊆ S₃`, weight `L = 1`. -/
theorem typeA2Parabolic_heckeBarCoeff_one_simple :
    typeA2Parabolic.heckeBarCoeff (fun _ ↦ 1) (fun _ _ _ ↦ rfl) 1
      (typeA2Parabolic.system.simple ⟨1, rfl⟩) = T (-1) - T 1 :=
  parabolic_heckeBarCoeff_one_simple (c := 1) (P := typeA2Parabolic) (i := _)

end RT.Witnesses.RepresentationTheory.Hecke.KazhdanLusztig.Parabolic
