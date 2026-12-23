/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.Proofs.ClassMaps

/-!
# The classes that act trivially on the moduli space, read off one class over them

The mapping classes that fix a puncture act on the moduli space of flat `SU(n)`-connections on the
punctured surface.  Those over one class of the closed surface differ by pushes of the puncture, so
any one of them tells whether the class below induces the identity.  In degree zero the pushes act
trivially and the class over it can be any.

## Main results

* `QuantumRep.SUn.mem_moduliKernel_iff_of_forgetsTo`: a class induces the identity if and only if a
  given class over it acts as a push does.
* `QuantumRep.SUn.mem_moduliKernel_zero_iff`: in degree zero, if and only if it acts trivially.
-/

open FurtherTheory.Faithful FurtherTheory.Faithful.Marking FlatConnection
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep.SUn

variable {g n : ℕ} {d : ZMod n} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (Sg : Surface.ClosedOriented S g) {p : S} {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
  {a : Surface.Mod Sg.orientation (∅ : Set S)} {φ : Surface.Mod Sg.orientation ({p} : Set S)}
  {α : SurfaceGroupExtension.centreAut g}

/-- **A class of the closed surface induces the identity of the moduli space if and only if a given
class `φ` over it acts as a push of the puncture does.** -/
theorem mem_moduliKernel_iff_of_forgetsTo (hφ : ForgetsTo φ a)
    (hα : Surface.Mod.InducesExtensionAut Sg μ φ α) :
    a ∈ moduliKernel Sg μ n d ↔
      ∃ ψ β, ForgetsTo ψ (1 : Surface.Mod Sg.orientation (∅ : Set S)) ∧
        Surface.Mod.InducesExtensionAut Sg μ ψ β ∧
          ∀ x : SpecialUnitaryModuli g n d, α • x = β • x := by
  refine ⟨fun ⟨φ', hφ', α', hα', h⟩ => ⟨φ * φ'⁻¹, α * α'⁻¹, forgetsTo_mul_inv Sg hφ hφ',
    inducesExtensionAut_mul hα (inducesExtensionAut_inv hα'), fun x => ?_⟩,
    fun ⟨ψ, β, hψ, hβ, h⟩ => ⟨ψ⁻¹ * φ, ?_, β⁻¹ * α,
      inducesExtensionAut_mul (inducesExtensionAut_inv hβ) hα, fun x => ?_⟩⟩
  · rw [mul_smul, inv_smul_eq_iff.2 (h x).symm]
  · obtain ⟨f, f₀, hf, rfl, rfl⟩ := hφ
    obtain ⟨k, k₀, hk, rfl, e⟩ := hψ
    exact ⟨k⁻¹ * f, k₀⁻¹ * f₀, by simp [hf, hk], rfl, by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e, inv_one, one_mul]⟩
  · rw [mul_smul, h, inv_smul_smul]

/-- **In degree zero a class of the closed surface induces the identity of the moduli space if and
only if a given class `φ` over it acts trivially**, whichever it is. -/
theorem mem_moduliKernel_zero_iff (hg : 2 ≤ g) (hφ : ForgetsTo φ a)
    (hα : Surface.Mod.InducesExtensionAut Sg μ φ α) :
    a ∈ moduliKernel Sg μ n (0 : ZMod n) ↔
      ∀ x : SpecialUnitaryModuli g n (0 : ZMod n), α • x = x := by
  obtain ⟨m, hl⟩ := exists_liesOver Sg hg μ
  rw [mem_moduliKernel_iff_of_forgetsTo Sg hφ hα]
  exact ⟨fun ⟨ψ, β, hψ, hβ, h⟩ x => (h x).trans (smul_eq_self_of_forgetsTo_one hl hψ hβ x),
    fun h => ⟨1, 1, ⟨1, 1, rfl, rfl, rfl⟩, inducesExtensionAut_one, fun x =>
      (h x).trans (one_smul _ x).symm⟩⟩

end QuantumRep.SUn
