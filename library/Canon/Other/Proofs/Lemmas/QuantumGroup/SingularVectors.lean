import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightRepresentationSupport
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective

/-!
# Singular vectors

The singular vectors of a weight are the vectors of that weight killed by every `E i`. Over a
principal ideal domain they form a direct summand of the weight representation, as a multiple of a
vector by a non-zero scalar is singular only if the vector is.

## Main definitions

* `Canon.WeightRepresentation.singular`: the singular vectors of a weight.

## Main results

* `Canon.WeightRepresentation.singular_exists_isCompl`
-/

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

namespace WeightRepresentation

/-- The vectors of weight `ν` killed by every `E i`. -/
def singular (V : WeightRepresentation R q) (ν : X) : Submodule S V.space :=
  V.weightSpace ν ⊓ ⨅ i, LinearMap.ker (V.E i)

theorem mem_singular {V : WeightRepresentation R q} {ν : X} {x : V.space} :
    x ∈ singular V ν ↔ x ∈ V.weightSpace ν ∧ ∀ i, V.E i x = 0 := by
  simp [singular]

variable [IsDomain S] (V : WeightRepresentation R q)

/-- A vector with a non-zero multiple in a weight space lies there. -/
theorem mem_weightSpace_of_smul_mem {ν : X} {c : S} (hc : c ≠ 0) {x : V.space}
    (hx : c • x ∈ V.weightSpace ν) : x ∈ V.weightSpace ν := by
  have h := V.weightProj_self hx
  rw [map_smul] at h
  rw [← smul_right_injective V.space hc h]
  exact V.weightProj_mem ν x

/-- A vector with a non-zero singular multiple is singular. -/
theorem mem_singular_of_smul_mem {ν : X} {c : S} (hc : c ≠ 0) {x : V.space}
    (hx : c • x ∈ singular V ν) : x ∈ singular V ν := by
  obtain ⟨hw, hE⟩ := mem_singular.1 hx
  refine mem_singular.2 ⟨V.mem_weightSpace_of_smul_mem hc hw, fun i => ?_⟩
  have h := hE i
  rw [map_smul] at h
  exact (smul_eq_zero.1 h).resolve_left hc

variable [IsPrincipalIdealRing S]

/-- Over a principal ideal domain the singular vectors of a weight form a direct summand. -/
theorem singular_exists_isCompl (ν : X) : ∃ P, IsCompl (singular V ν) P := by
  have : Module.IsTorsionFree S (V.space ⧸ singular V ν) := by
    refine ⟨fun c hc x y h => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    simp only [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      ← smul_sub] at h ⊢
    exact V.mem_singular_of_smul_mem hc.ne_zero h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (singular V ν).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  let π : V.space →ₗ[S] singular V ν := (LinearMap.id - s ∘ₗ (singular V ν).mkQ).codRestrict
    (singular V ν) fun x => by
      have h := LinearMap.congr_fun hs ((singular V ν).mkQ x)
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      simpa [sub_eq_zero] using h.symm
  refine ⟨LinearMap.ker π, LinearMap.isCompl_of_proj (f := π) fun x => Subtype.ext ?_⟩
  have h : (Submodule.Quotient.mk x.1 : V.space ⧸ singular V ν) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 x.2
  simp [π, h]

end WeightRepresentation

end Canon
