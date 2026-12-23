import Canon.Lemmas.Links.CompactQuantumGroup.HaarGNSMap
import Canon.Published.CompactQuantumGroup.HaarGNSMap

/-!
# Tests of the GNS maps of the Haar state

* The GNS maps `Λ` of the Haar state `h` are the maps with dense range and `⟪Λ a, Λ b⟫ = h (a* b)`.
* Every Haar state has a GNS map, and two of them differ by a unique unitary.
* For a finite group the functions themselves, as vectors, are the GNS space of the average.  The
  GNS map of an evaluation is not one of the Haar state.
-/

noncomputable section

open scoped InnerProductSpace
open CStarMinTensor CompactMatrixQuantumGroup

universe u

namespace Published.CompactQuantumGroup.HaarGNSMapSanity

variable {A : Type u} [CStarAlgebra A] {H K : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : A →ₗ[ℂ] ℂ} {Λ : A →L[ℂ] H}
  {Λ' : A →L[ℂ] K}

/-- The GNS maps are the maps with dense range and the inner products of the Haar state. -/
theorem isHaarGNSMap_iff : IsHaarGNSMap Δ h Λ ↔ IsHaarState Δ h ∧
    (∀ a b, ⟪Λ a, Λ b⟫_ℂ = h (star a * b)) ∧ DenseRange Λ :=
  CompactQuantumGroup.isHaarGNSMap_iff

/-- The GNS map has dense range. -/
theorem denseRange (hΛ : IsHaarGNSMap Δ h Λ) : DenseRange Λ := hΛ.denseRange

/-- The image of the unit is a unit vector, so the zero map is no GNS map of a Haar state. -/
theorem norm_map_one (hΛ : IsHaarGNSMap Δ h Λ) : ‖Λ 1‖ = 1 := hΛ.norm_map_one

/-- Every Haar state has a GNS map. -/
theorem exists_isHaarGNSMap (hh : IsHaarState Δ h) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (Λ : A →L[ℂ] K), IsHaarGNSMap Δ h Λ := by
  obtain ⟨K, _, _, _, π, Ω, -, hK⟩ := hh.1.exists_gns
  let f : A →L[ℂ] K := (ContinuousLinearMap.apply ℂ K Ω).comp (homCLM π)
  let S : Submodule ℂ K := (LinearMap.range f.toLinearMap).topologicalClosure
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let Λ : A →L[ℂ] S := f.codRestrict S fun a =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self f.toLinearMap a)
  refine ⟨S, inferInstance, inferInstance, inferInstance, Λ,
    isHaarGNSMap_iff.2 ⟨hh, fun a b => ?_, ?_⟩⟩
  · change ⟪π a Ω, π b Ω⟫_ℂ = _
    rw [hK, map_mul, StarHomClass.map_star π, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  · refine Subtype.dense_iff.2 fun x hx => closure_mono ?_ hx
    rintro _ ⟨a, rfl⟩
    exact ⟨Λ a, ⟨a, rfl⟩, rfl⟩

/-- Two GNS maps of the Haar state differ by a unique unitary. -/
theorem existsUnique_linearIsometryEquiv (hΛ : IsHaarGNSMap Δ h Λ) (hΛ' : IsHaarGNSMap Δ h Λ') :
    ∃! U : H ≃ₗᵢ[ℂ] K, ∀ a, U (Λ a) = Λ' a := by
  have hn : ∀ a, ‖Λ' a‖ = ‖Λ a‖ := fun a => by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hΛ.inner_apply, hΛ'.inner_apply]
  let U : H →L[ℂ] K := Λ'.toLinearMap.extendOfNorm Λ.toLinearMap
  let W : K →L[ℂ] H := Λ.toLinearMap.extendOfNorm Λ'.toLinearMap
  have hU : ∀ a, U (Λ a) = Λ' a := LinearMap.extendOfNorm_eq (f := Λ'.toLinearMap)
    (e := Λ.toLinearMap) hΛ.denseRange ⟨1, fun a => by simp [hn]⟩
  have hW : ∀ a, W (Λ' a) = Λ a := LinearMap.extendOfNorm_eq (f := Λ.toLinearMap)
    (e := Λ'.toLinearMap) hΛ'.denseRange ⟨1, fun a => by simp [hn]⟩
  have hUW : U.comp W = .id ℂ K := hΛ'.clm_ext fun a => (congrArg U (hW a)).trans (hU a)
  have hWU : W.comp U = .id ℂ H := hΛ.clm_ext fun a => (congrArg W (hU a)).trans (hW a)
  refine ⟨⟨LinearEquiv.ofLinearMap U.toLinearMap W.toLinearMap
    (congrArg ContinuousLinearMap.toLinearMap hUW) (congrArg ContinuousLinearMap.toLinearMap hWU),
    fun x => hΛ.denseRange.induction_on x (isClosed_eq U.continuous.norm continuous_norm)
      fun a => (congrArg norm (hU a)).trans (hn a)⟩, hU, fun V hV =>
        LinearIsometryEquiv.ext fun x => ?_⟩
  exact DFunLike.congr_fun (hΛ.clm_ext (S := V.toContinuousLinearEquiv.toContinuousLinearMap)
    (T := U) fun a => (hV a).trans (hU a).symm) x

/-! ### Finite groups -/

section Group

open FinitePoints Published.Links.GNSMap

/-- The square summable functions are the space of the Haar state of a finite group. -/
theorem isHaarGNSMap_toL2 {G : Type} [Group G] [Fintype G] [DecidableEq G] :
    IsHaarGNSMap (comul fun x y : G => x * y) (average G).toLinearMap (toL2 G) :=
  CompactQuantumGroup.isHaarGNSMap_toL2

/-- The evaluation at the unit of a group with two elements has a GNS map, but not one of a Haar
state. -/
theorem not_isHaarGNSMap_proj :
    ¬IsHaarGNSMap (comul fun x y : Multiplicative (ZMod 2) => x * y) (LinearMap.proj 1)
      (ContinuousLinearMap.proj 1 : (Multiplicative (ZMod 2) → ℂ) →L[ℂ] ℂ) := by
  intro h
  obtain ⟨-, L, R, -, hR, hinv⟩ := h.1
  let φ : StrongDual ℂ (Multiplicative (ZMod 2) → ℂ) := ContinuousLinearMap.proj 1
  obtain rfl : R = sliceLeft φ := clm_ext fun a b => (hR a b).trans (sliceLeft_tmul φ a b).symm
  have h2 := (sliceLeft_comul_apply _ φ (e 1) (Multiplicative.ofAdd 1)).symm.trans
    (congrFun (hinv (e 1)).2 (Multiplicative.ofAdd 1))
  have h3 : ∀ x, φ (e x) = if x = 1 then 1 else 0 := fun x => by
    simp [φ, e, Pi.single_apply, eq_comm]
  have h4 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  simp only [h3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    one_mul] at h2
  simp [e, h4] at h2

end Group

end Published.CompactQuantumGroup.HaarGNSMapSanity

end
