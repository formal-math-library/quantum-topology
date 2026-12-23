import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Mapping cones with labelled copies

The surgery formulas of knot Floer homology use the mapping cone of a map `⊕ₛ Aₛ → ⊕ₜ Bₜ`, where the
`Bₜ` are copies of one complex and `Aₛ` is mapped to two of them, by `vₛ` and by `hₛ`. For all
surgery coefficients the labels are integers; for the second map of the surgery triangle those of
the copies count modulo a number.

## Main definitions

* `Published3.labelledCone τ σ hA hB hv hh`: the differential of the cone, for complexes and chain
  maps by the laws `hA`, `hB`, `hv` and `hh`.
-/

open Finsupp

namespace Published3

/-- The differential of the **mapping cone** of a chain map `⊕ₛ Aₛ → ⊕ₜ Bₜ` into copies `Bₜ` of one
complex `B`. An element `a` of `Aₛ` is mapped to `vₛ a` in the copy with the label `τ s` plus `hₛ a`
in the copy with the label `σ s`, for chain maps `vₛ` and `hₛ`, and the cone adds this to the
differentials `dA` and `dB` of all copies. So it is a complex again.

For the second map of the surgery triangle of the coefficients `n`, `m + n` and infinity the `Aₛ`
have `m + n` successive integers `s` as labels, the copies of `B` have labels modulo `m`, and `τ s`
and `σ s` are the classes of `s` and `s + n`.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.29
See more: ozsvath-szabo-knot-floer-integer-surgeries p.12
Convention: over the field with two elements, so without signs; the complexes have given bases `α s` and `β`, and the gradings are left out. -/
noncomputable def labelledCone {ι κ β : Type*} {α : ι → Type*} (τ σ : ι → κ)
    {dA : ∀ s, Module.End (ZMod 2) (α s →₀ ZMod 2)} {dB : Module.End (ZMod 2) (β →₀ ZMod 2)}
    {v h : ∀ s, (α s →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)} (hA : ∀ s, dA s ∘ₗ dA s = 0)
    (hB : dB ∘ₗ dB = 0) (hv : ∀ s, v s ∘ₗ dA s = dB ∘ₗ v s) (hh : ∀ s, h s ∘ₗ dA s = dB ∘ₗ h s) :
    {d : Module.End (ZMod 2) ((Σ s, α s) ⊕ κ × β →₀ ZMod 2) // d ∘ₗ d = 0} where
  val := linearCombination (ZMod 2) <| Sum.elim
    (fun p => mapDomain (fun a => .inl ⟨p.1, a⟩) (dA p.1 (single p.2 1)) +
      mapDomain (fun b => .inr (τ p.1, b)) (v p.1 (single p.2 1)) +
      mapDomain (fun b => .inr (σ p.1, b)) (h p.1 (single p.2 1)))
    fun q => mapDomain (fun b => .inr (q.1, b)) (dB (single q.2 1))
  property := by
    set D : Module.End (ZMod 2) ((Σ s, α s) ⊕ κ × β →₀ ZMod 2) := linearCombination _ _ with hD
    have hl (s : ι) : D ∘ₗ lmapDomain (ZMod 2) (ZMod 2) (fun a => .inl ⟨s, a⟩) =
        lmapDomain (ZMod 2) (ZMod 2) (fun a => .inl ⟨s, a⟩) ∘ₗ dA s +
          lmapDomain (ZMod 2) (ZMod 2) (fun b => .inr (τ s, b)) ∘ₗ v s +
          lmapDomain (ZMod 2) (ZMod 2) (fun b => .inr (σ s, b)) ∘ₗ h s :=
      Finsupp.lhom_ext' fun a => LinearMap.ext_ring (by simp [hD])
    have hr (t : κ) : D ∘ₗ lmapDomain (ZMod 2) (ZMod 2) (fun b => .inr (t, b)) =
        lmapDomain (ZMod 2) (ZMod 2) (fun b => .inr (t, b)) ∘ₗ dB :=
      Finsupp.lhom_ext' fun b => LinearMap.ext_ring (by simp [hD])
    have hl' (s : ι) : D ∘ₗ D ∘ₗ lmapDomain (ZMod 2) (ZMod 2) (fun a => .inl ⟨s, a⟩) = 0 := by
      rw [hl, LinearMap.comp_add, LinearMap.comp_add, ← LinearMap.comp_assoc, hl,
        ← LinearMap.comp_assoc, hr, ← LinearMap.comp_assoc, hr, LinearMap.add_comp,
        LinearMap.add_comp]
      simp only [LinearMap.comp_assoc, hA, hv, hh, LinearMap.comp_zero, zero_add]
      rw [add_assoc]
      exact LinearMap.ext fun u => Finsupp.ext fun p => CharTwo.add_self_eq_zero _
    have hr' (t : κ) : D ∘ₗ D ∘ₗ lmapDomain (ZMod 2) (ZMod 2) (fun b => .inr (t, b)) = 0 := by
      rw [hr, ← LinearMap.comp_assoc, hr, LinearMap.comp_assoc, hB, LinearMap.comp_zero]
    refine Finsupp.lhom_ext fun x c => ?_
    rcases x with ⟨s, a⟩ | ⟨t, b⟩
    · simpa using LinearMap.congr_fun (hl' s) (single a c)
    · simpa using LinearMap.congr_fun (hr' t) (single b c)

end Published3
