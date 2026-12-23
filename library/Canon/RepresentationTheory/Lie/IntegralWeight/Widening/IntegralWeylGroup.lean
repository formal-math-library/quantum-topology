import Canon.RepresentationTheory.Lie.IntegralWeight
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace IntegralWeylGroupWidening

/-- Multiplication `ℂ × ℂ → ℂ` is a perfect pairing.

See more: milicic-localization-book, §2, unnumbered (p. 21, prose; pdf p. 25).
Catalogue: rt-def-integral-weyl-group. -/
instance mulIsPerfPair : (LinearMap.mul ℂ ℂ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The roots `1, -1, 2, -2` of the pairing `BC₁`.

See more: milicic-localization-book, §2, unnumbered (p. 21, prose; pdf p. 25).
Catalogue: rt-def-integral-weyl-group. -/
def bcOneRoot : Fin 4 ↪ ℂ := ⟨![1, -1, 2, -2], fun a b h => by
  fin_cases a <;> fin_cases b <;> first | rfl | (norm_num at h)⟩

/-- The coroots `2, -2, 1, -1` of the pairing `BC₁`.

See more: milicic-localization-book, §2, unnumbered (p. 21, prose; pdf p. 25).
Catalogue: rt-def-integral-weyl-group. -/
def bcOneCoroot : Fin 4 ↪ ℂ := ⟨![2, -2, 1, -1], fun a b h => by
  fin_cases a <;> fin_cases b <;> first | rfl | (norm_num at h)⟩

/-- The permutation `0 ↔ 1, 2 ↔ 3` of the indices: the negation of roots and coroots.

See more: milicic-localization-book, §2, unnumbered (p. 21, prose; pdf p. 25).
Catalogue: rt-def-integral-weyl-group. -/
def bcOneNeg : Equiv.Perm (Fin 4) :=
  ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

/-- The roots of `BC₁`, entry by entry.

See more: milicic-localization-book, §2, unnumbered (p. 21, prose; pdf p. 25).
Catalogue: rt-def-integral-weyl-group. -/
theorem bcOneRoot_apply (i : Fin 4) : bcOneRoot i = ![1, -1, 2, -2] i := rfl

/-- The coroots of `BC₁`, entry by entry.

See more: milicic-localization-book, §2, unnumbered (p. 21, prose; pdf p. 25).
Catalogue: rt-def-integral-weyl-group. -/
theorem bcOneCoroot_apply (i : Fin 4) : bcOneCoroot i = ![2, -2, 1, -1] i := rfl

/-- The index permutation of `BC₁`, entry by entry.

See more: milicic-localization-book, §2, unnumbered (p. 21, prose; pdf p. 25).
Catalogue: rt-def-integral-weyl-group. -/
theorem bcOneNeg_apply (i : Fin 4) : bcOneNeg i = ![1, 0, 3, 2] i := rfl

/-- The non-reduced rank-one pairing `BC₁` over `ℂ`: roots `±1, ±2`, coroots `±2, ±1`, the
pairing `α̌(λ) = λ · α̌` being multiplication; every reflection is `x ↦ -x`.

See more: milicic-localization-book, §2, unnumbered (p. 21, prose; pdf p. 25).
Catalogue: rt-def-integral-weyl-group. -/
def bcOne : RootPairing (Fin 4) ℂ ℂ ℂ where
  toLinearMap := LinearMap.mul ℂ ℂ
  root := bcOneRoot
  coroot := bcOneCoroot
  root_coroot_two i := by
    fin_cases i <;> simp [bcOneRoot_apply, bcOneCoroot_apply]
  reflectionPerm _ := bcOneNeg
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;>
      simp [bcOneRoot_apply, bcOneCoroot_apply, bcOneNeg_apply] <;> norm_num
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;>
      simp [bcOneRoot_apply, bcOneCoroot_apply, bcOneNeg_apply] <;> norm_num

/-- The widening, at the pairing `BC₁`, with `s` the reflection in the root `1`: (1) by
`RootPairing.integralWeylGroup`, `s ∈ W_{1/2}` (`s(1/2) − 1/2 = -1`, a root) and `s ∉ W_{1/4}`
(`s(1/4) − 1/4 = -1/2 ∉ Q(Σ) = ℤ`); (2) the pairing is not reduced (the roots `1` and `2` are
proportional, and `1 ≠ ±2`), while the root system of a complex semisimple Lie algebra, the
source's `Σ`, is reduced.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose; pdf p. 25).
Catalogue: rt-def-integral-weyl-group. -/
theorem integralWeylGroup_bcOne :
    RootPairing.weylGroup.ofIdx bcOne 0 ∈ bcOne.integralWeylGroup (2⁻¹ : ℂ) ∧
      RootPairing.weylGroup.ofIdx bcOne 0 ∉ bcOne.integralWeylGroup (4⁻¹ : ℂ) ∧
      ¬ bcOne.IsReduced := by
  have hs (x : ℂ) : (RootPairing.Equiv.reflection bcOne 0) • x = -x := by
    rw [RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply]
    show x - (x * bcOneCoroot 0) • bcOneRoot 0 = -x
    rw [show bcOneCoroot 0 = 2 from rfl, show bcOneRoot 0 = 1 from rfl, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · show (RootPairing.Equiv.reflection bcOne 0) • (2⁻¹ : ℂ) - 2⁻¹ ∈ bcOne.rootSpan ℤ
    have e : (RootPairing.Equiv.reflection bcOne 0) • (2⁻¹ : ℂ) - 2⁻¹ = bcOne.root 1 := by
      rw [hs]
      show _ = bcOneRoot 1
      rw [show bcOneRoot 1 = -1 from rfl]
      norm_num
    rw [e]
    exact Submodule.subset_span (Set.mem_range_self 1)
  · intro h
    have h' : (RootPairing.Equiv.reflection bcOne 0) • (4⁻¹ : ℂ) - 4⁻¹ ∈ bcOne.rootSpan ℤ := h
    rw [hs] at h'
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 h'
    rw [Fin.sum_univ_four] at hc
    have q0 : bcOne.root 0 = 1 := rfl
    have q1 : bcOne.root 1 = -1 := rfl
    have q2 : bcOne.root 2 = 2 := rfl
    have q3 : bcOne.root 3 = -2 := rfl
    rw [q0, q1, q2, q3] at hc
    simp only [zsmul_eq_mul] at hc
    have h2 : ((2 * (c 0 - c 1 + 2 * c 2 - 2 * c 3) : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
      push_cast
      linear_combination 2 * hc
    have : 2 * (c 0 - c 1 + 2 * c 2 - 2 * c 3) = -1 := Int.cast_injective h2
    omega
  · intro h
    have r0 : bcOneRoot 0 = 1 := rfl
    have r2 : bcOneRoot 2 = 2 := rfl
    have hdep : ¬ LinearIndependent ℂ ![bcOne.root 0, bcOne.root 2] := by
      rw [LinearIndependent.pair_iff]
      intro hli
      have := hli 2 (-1) (by
        show (2 : ℂ) • bcOneRoot 0 + (-1 : ℂ) • bcOneRoot 2 = 0
        rw [r0, r2]
        norm_num)
      norm_num at this
    rcases h.eq_or_eq_neg 0 2 hdep with e | e
    · have e' : bcOneRoot 0 = bcOneRoot 2 := e
      rw [r0, r2] at e'
      norm_num at e'
    · have e' : bcOneRoot 0 = -bcOneRoot 2 := e
      rw [r0, r2] at e'
      norm_num at e'

end IntegralWeylGroupWidening
