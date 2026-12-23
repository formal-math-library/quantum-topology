/-
The symmetric bilinear form whose signature is the Maslov index of three Lagrangian subspaces.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The form behind the Maslov index of a triple

The Maslov index of three Lagrangian subspaces `L₁`, `L₂`, `L₃` of a symplectic vector space is
the signature of a symmetric bilinear form on the subspace `L₃ ∩ (L₁ + L₂)`.  To evaluate it at `v`
and `w`, write `v` as a vector of `L₁` plus a vector `b` of `L₂` and take `ω b w`.

## Main definitions

* `Published3.maslovSpace L₁ L₂ L₃`: the subspace `L₃ ∩ (L₁ + L₂)`;
* `Published3.maslovForm ω h₁ h₂ L₃`: the bilinear form on it.

## Main results

* `Published3.apply_eq_of_sub_mem`: the value does not depend on how `v` is decomposed.
-/

namespace Published3

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {L₁ L₂ L₃ : Submodule ℝ V}

/-- The **space of the Maslov form** of three subspaces `L₁`, `L₂`, `L₃` of a real vector space:
the subspace `L₃ ∩ (L₁ + L₂)`, that is, the vectors of `L₃` that are the sum of a vector of `L₁`
and a vector of `L₂`.

See more: bcgp-non-semisimple-tqft p.12
Convention: the three subspaces are arbitrary. -/
def maslovSpace (L₁ L₂ L₃ : Submodule ℝ V) : Submodule ℝ V :=
  L₃ ⊓ (L₁ ⊔ L₂)

/-- A vector of `L₃ ∩ (L₁ + L₂)` is a vector of `L₁` plus a vector `b` of `L₂`. -/
theorem exists_sub_mem (v : maslovSpace L₁ L₂ L₃) : ∃ b ∈ L₂, (v : V) - b ∈ L₁ := by
  obtain ⟨a, ha, b, hb, h⟩ := Submodule.mem_sup.1 v.2.2
  exact ⟨b, hb, by rwa [← h, add_sub_cancel_right]⟩

/-- If `ω` vanishes on `L₁` and on `L₂`, then for `w` in `L₁ + L₂` the number `ω b w` is the same
for all decompositions `v = (v - b) + b` of `v` into vectors of `L₁` and `L₂`. -/
theorem apply_eq_of_sub_mem {ω : LinearMap.BilinForm ℝ V} (h₁ : ∀ x ∈ L₁, ∀ y ∈ L₁, ω x y = 0)
    (h₂ : ∀ x ∈ L₂, ∀ y ∈ L₂, ω x y = 0) {v b c w : V} (hb : b ∈ L₂) (hvb : v - b ∈ L₁)
    (hc : c ∈ L₂) (hvc : v - c ∈ L₁) (hw : w ∈ L₁ ⊔ L₂) : ω b w = ω c w := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
  have h : b - c ∈ L₁ := by simpa using L₁.sub_mem hvc hvb
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, map_add, h₁ _ h _ hx,
    h₂ _ (L₂.sub_mem hb hc) _ hy, add_zero]

/-- The **Maslov form** of three subspaces `L₁`, `L₂`, `L₃` for a bilinear form `ω` that vanishes on
`L₁` and on `L₂`: the bilinear form on `L₃ ∩ (L₁ + L₂)` whose value at `v` and `w` is `ω b w`, where
`v = a + b` with `a` in `L₁` and `b` in `L₂`.  For a symplectic form and three Lagrangian subspaces
it is symmetric, and its signature is the Maslov index of the triple.

See more: bcgp-non-semisimple-tqft p.12
Convention: defined for every bilinear form `ω` that vanishes on `L₁` and on `L₂`, and every subspace `L₃`. -/
noncomputable def maslovForm (ω : LinearMap.BilinForm ℝ V) (h₁ : ∀ x ∈ L₁, ∀ y ∈ L₁, ω x y = 0)
    (h₂ : ∀ x ∈ L₂, ∀ y ∈ L₂, ω x y = 0) (L₃ : Submodule ℝ V) :
    LinearMap.BilinForm ℝ (maslovSpace L₁ L₂ L₃) :=
  LinearMap.mk₂ ℝ (fun v w => ω (exists_sub_mem v).choose w)
    (fun u v w => by
      have hu := (exists_sub_mem u).choose_spec
      have hv := (exists_sub_mem v).choose_spec
      have huv := (exists_sub_mem (u + v)).choose_spec
      rw [← LinearMap.add_apply, ← map_add]
      refine apply_eq_of_sub_mem h₁ h₂ huv.1 huv.2 (L₂.add_mem hu.1 hv.1) ?_ w.2.2
      rw [Submodule.coe_add, add_sub_add_comm]
      exact L₁.add_mem hu.2 hv.2)
    (fun r v w => by
      have hv := (exists_sub_mem v).choose_spec
      have hrv := (exists_sub_mem (r • v)).choose_spec
      rw [← LinearMap.smul_apply, ← map_smul]
      refine apply_eq_of_sub_mem h₁ h₂ hrv.1 hrv.2 (L₂.smul_mem r hv.1) ?_ w.2.2
      rw [Submodule.coe_smul, ← smul_sub]
      exact L₁.smul_mem r hv.2)
    (fun v w w' => map_add _ _ _) (fun r v w => map_smul _ _ _)

end Published3
