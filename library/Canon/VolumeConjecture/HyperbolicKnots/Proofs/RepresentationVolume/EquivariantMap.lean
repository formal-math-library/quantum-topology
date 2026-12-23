import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Centres
import Canon.Lemmas.Homology.EquivariantComparison
import Canon.Lemmas.Hyperbolic.InfinityStabiliser
import Canon.Lemmas.Manifold3.Pattern.Step.FacePoint

/-!
# Equivariant maps of the points at infinity

The stabilisers of the points at infinity in the group of an oriented hyperbolic manifold of finite
volume are commutative, and commuting matrices have a common fixed point.  Hence every
representation of the group has an equivariant map of the points at infinity.

## Main results

* `KashaevVolumeConjecture.RepresentationVolume.moebiusAtInfinity_eq_self_of_commute`
* `KashaevVolumeConjecture.RepresentationVolume.exists_equivariantMap`
-/

noncomputable section

open Matrix Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.RepresentationVolume

/-- A matrix that commutes with a matrix other than `±1` fixes its fixed points. -/
theorem moebiusAtInfinity_eq_self_of_commute {A B : SL(2, ℂ)} (h : Commute A B)
    (h1 : moebius A ≠ 1) {z : OnePoint ℂ} (hz : moebiusAtInfinity A z = z) :
    moebiusAtInfinity B z = z := by
  obtain ⟨G, rfl⟩ := exists_moebiusAtInfinity_infty_eq z
  have hlow : ∀ D : SL(2, ℂ), moebiusAtInfinity D (moebiusAtInfinity G ∞) = moebiusAtInfinity G ∞ ↔
      (G⁻¹ * D * G) 1 0 = 0 := fun D => by
    rw [← Kleinian.moebiusAtInfinity_infty_iff, moebiusAtInfinity_mul, moebiusAtInfinity_mul]
    refine ⟨fun h => by rw [h, moebiusAtInfinity_inv_apply], fun h => ?_⟩
    have h2 := congrArg (moebiusAtInfinity G) h
    rwa [Kleinian.moebiusAtInfinity_apply_inv] at h2
  rw [hlow] at hz ⊢
  have hc : G⁻¹ * A * G * (G⁻¹ * B * G) = G⁻¹ * B * G * (G⁻¹ * A * G) := by
    rw [show G⁻¹ * A * G * (G⁻¹ * B * G) = G⁻¹ * (A * B) * G by group, h.eq]
    group
  have hA1 : moebius (G⁻¹ * A * G) ≠ 1 := fun h2 => h1 (by
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at h2
    exact (mul_eq_right.1 h2.symm))
  generalize G⁻¹ * A * G = M at hz hc hA1
  generalize G⁻¹ * B * G = N at hc ⊢
  by_contra hN
  have e : ∀ i j, M i 0 * N 0 j + M i 1 * N 1 j = N i 0 * M 0 j + N i 1 * M 1 j := fun i j => by
    have := congrArg (fun D : SL(2, ℂ) => D i j) hc
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have e0 := e 0 0
  have e1 := e 1 0
  rw [hz, mul_zero, add_zero, mul_comm, add_eq_left, mul_eq_zero] at e0
  rw [hz, zero_mul, zero_add, mul_zero, add_zero, mul_comm] at e1
  have h01 := e0.resolve_right hN
  have h11 := mul_left_cancel₀ hN e1
  have hdet := M.2
  rw [Matrix.det_fin_two, hz, mul_zero, sub_zero, h11, mul_self_eq_one_iff] at hdet
  refine hA1 ((moebius_eq_one_iff M).2 (hdet.imp (fun h => ?_) fun h => ?_)) <;>
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_ <;> fin_cases i <;> fin_cases j <;>
    simp [h, h01, h11, hz]

/-- Commuting matrices have a common fixed point. -/
theorem exists_forall_moebiusAtInfinity_eq_self {G : Type*} [Group G] (f : G →* SL(2, ℂ))
    {H : Subgroup G} (hH : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) :
    ∃ z, ∀ a ∈ H, moebiusAtInfinity (f a) z = z := by
  by_cases h1 : ∀ a ∈ H, moebius (f a) = 1
  · refine ⟨∞, fun a ha => ?_⟩
    rw [SiteCells.moebiusAtInfinity_eq_of_moebius_eq ((h1 a ha).trans (map_one moebius).symm),
      moebiusAtInfinity_one]
  · push Not at h1
    obtain ⟨a, ha, h1⟩ := h1
    obtain ⟨z, hz⟩ := exists_moebiusAtInfinity_eq_self (f a)
    exact ⟨z, fun b hb => moebiusAtInfinity_eq_self_of_commute
      (by rw [commute_iff_eq, ← map_mul, hH a ha b hb, map_mul]) h1 hz⟩

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The stabiliser of a parabolic fixed point consists of conjugates of translations. -/
theorem exists_eq_conj_translation (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {p : OnePoint ℂ} (hp : IsParabolicFixedPoint S.Γ p) :
    letI := infinityAction hΓ
    ∃ P : SL(2, ℂ), ∀ γ : S.Γ, γ • p = p →
      ∃ w : ℂ, γ.1 = moebius P * translation w * (moebius P)⁻¹ := by
  let _ := infinityAction hΓ
  obtain ⟨A, i, hA, rfl⟩ := h.exists_centre_eq hΓ hp
  refine ⟨A * g i, fun γ hγ => ?_⟩
  rw [← moebius_lift hΓ γ]
  obtain ⟨-, h1⟩ := h.eq_of_centre_eq (i := i) (j := i) (A := A⁻¹ * (lift hΓ).toFun γ * A) (by
    rw [map_mul, map_mul, map_inv]
    exact S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem hA) (moebius_lift_mem hΓ γ)) hA) (by
    rw [mul_assoc, moebiusAtInfinity_mul, moebiusAtInfinity_mul]
    refine (congrArg _ hγ).trans ?_
    rw [← moebiusAtInfinity_mul, inv_mul_cancel_left])
  obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) h1
  have h2 := eq_conj_translation hw
  rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq] at h2
  refine ⟨w, h2.trans ?_⟩
  rw [map_mul]
  group

/-- **The stabilisers of the points at infinity are commutative.** -/
theorem mul_comm_of_smul_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (p : OnePoint ℂ) :
    letI := infinityAction hΓ
    ∀ γ ∈ MulAction.stabilizer S.Γ p, ∀ δ ∈ MulAction.stabilizer S.Γ p, γ * δ = δ * γ := by
  let _ := infinityAction hΓ
  intro γ hγ δ hδ
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul]
  by_cases hp : IsParabolicFixedPoint S.Γ p
  · obtain ⟨P, hP⟩ := exists_eq_conj_translation hΓ h hp
    obtain ⟨v, hv⟩ := hP γ hγ
    obtain ⟨w, hw⟩ := hP δ hδ
    rw [hv, hw]
    exact ((Commute.conj_iff _).2
      (by rw [commute_iff_eq, ← translation_add, add_comm, translation_add])).eq
  · rw [← moebius_lift hΓ γ, ← moebius_lift hΓ δ, ← map_mul, ← map_mul,
      mul_comm_of_fixed hp (moebius_lift_mem hΓ γ) (moebius_lift_mem hΓ δ) hγ hδ]

/-- **Every representation has an equivariant map of the points at infinity** with given values at
points of different orbits, if the images of the stabilisers fix these values. -/
theorem exists_equivariantMap (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (f : S.Γ →* SL(2, ℂ)) {ι : Type*} (p z : ι → OnePoint ℂ) :
    letI := infinityAction hΓ
    (∀ i j (γ : S.Γ), γ • p i = p j → moebiusAtInfinity (f γ) (z i) = z j) →
    ∃ φ : OnePoint ℂ → OnePoint ℂ,
      (∀ (γ : S.Γ) w, φ (γ • w) = moebiusAtInfinity (f γ) (φ w)) ∧ ∀ i, φ (p i) = z i := by
  let _ := infinityAction hΓ
  intro hz
  have key : ∀ (i j) (γ δ : S.Γ), γ • p i = δ • p j →
      moebiusAtInfinity (f γ) (z i) = moebiusAtInfinity (f δ) (z j) := fun i j γ δ h => by
    rw [← hz i j (δ⁻¹ * γ) (by rw [mul_smul, h, inv_smul_smul]), ← moebiusAtInfinity_mul, ← map_mul,
      mul_inv_cancel_left]
  obtain ⟨φ, hφ, hφ'⟩ := @EquivariantChain.exists_equivariant_section S.Γ _ (OnePoint ℂ)
    (OnePoint ℂ) _ (.compHom _ (SpecialLinearGroup.toGL.comp f))
    (fun x y => ∀ i (γ : S.Γ), γ • p i = x → moebiusAtInfinity (f γ) (z i) = y)
    (fun γ x y h i δ hδ => by
      show _ = moebiusAtInfinity (f γ) y
      rw [← h i (γ⁻¹ * δ) (by rw [mul_smul, hδ, inv_smul_smul]), ← moebiusAtInfinity_mul,
        ← map_mul, mul_inv_cancel_left])
    (fun x => by
      by_cases hx : ∃ i, ∃ γ : S.Γ, γ • p i = x
      · obtain ⟨i, γ, rfl⟩ := hx
        refine ⟨moebiusAtInfinity (f γ) (z i), fun j δ h => key j i δ γ h, fun δ hδ => ?_⟩
        show moebiusAtInfinity (f δ) _ = _
        rw [← moebiusAtInfinity_mul, ← map_mul]
        exact key _ _ _ _ (by rw [mul_smul, hδ])
      · obtain ⟨w, hw⟩ := exists_forall_moebiusAtInfinity_eq_self f (mul_comm_of_smul_eq hΓ h x)
        exact ⟨w, fun i γ hi => (hx ⟨i, γ, hi⟩).elim, hw⟩)
  exact ⟨φ, hφ, fun i => by
    have := hφ' (p i) i 1 (one_smul _ _)
    rwa [map_one, moebiusAtInfinity_one, eq_comm] at this⟩

end KashaevVolumeConjecture.RepresentationVolume
