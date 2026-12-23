import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Skein.Algebra.Kauffman
import Canon.Skein.CharacterVariety.Trace
import Canon.Skein.CharacterVariety.Universal
import Canon.Skein.CharacterVariety.SpinMonodromy
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

open MvPolynomial Matrix
open scoped MatrixGroups

noncomputable section

namespace Skein

variable (π : Type*) [Group π]

def homConjSetoid (G : Type*) [Group G] : Setoid (π →* G) where
  r ρ ρ' := ∃ g : G, ∀ t, ρ' t = g * ρ t * g⁻¹
  iseqv := ⟨fun _ => ⟨1, by simp only [one_mul, inv_one, mul_one, implies_true]⟩,
    fun ⟨g, h⟩ => ⟨g⁻¹, fun t => by rw [h]; group⟩,
    fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, fun t => by rw [h', h]; group⟩⟩

abbrev HomConjQuotient (G : Type*) [Group G] : Type _ := Quotient (homConjSetoid π G)

def negTraceCharacter (G : Subgroup SL(2, ℂ)) (t : π) : HomConjQuotient π G → ℂ :=
  Quotient.lift (fun ρ : π →* G => -((ρ t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace) <| by
    have key (g x : SL(2, ℂ)) : ((g * x * g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace =
        (x : Matrix (Fin 2) (Fin 2) ℂ).trace := by
      rw [SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul,
        inv_mul_cancel_left]
    rintro ρ ρ' ⟨g, h⟩
    rw [h, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, key]

variable {π} in
def repTrace (γ : π) (ρ : π →* SL(2, ℂ)) : ℂ := (ρ γ : Matrix (Fin 2) (Fin 2) ℂ).trace

end Skein
