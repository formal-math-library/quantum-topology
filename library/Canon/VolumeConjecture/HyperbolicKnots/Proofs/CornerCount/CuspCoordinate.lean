import Canon.Lemmas.Hyperbolic.InfinityStabiliser
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.CornerCount.Cocycle
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer

/-!
# Integer coordinates at a cusp

The stabiliser of a parabolic fixed point of an oriented hyperbolic manifold of finite volume is a
lattice of translations.  If two elements generate it, then the other points at infinity have
integer coordinates that these two elements raise by `(1, 0)` and `(0, 1)`.

## Main results

* `KashaevVolumeConjecture.CornerCount.exists_frame`: the stabiliser as a lattice.
* `KashaevVolumeConjecture.CornerCount.eq_one_of_smul_eq`: it acts freely on the other points.
* `KashaevVolumeConjecture.CornerCount.exists_latticeCoordinate`: the coordinates.
* `KashaevVolumeConjecture.CornerCount.isTranslated_of_closure`: the stabiliser translates them.
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.CornerCount

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- An element that is a translation in a frame acts at infinity by that translation. -/
theorem smul_eq_of_eq_conj_translation (hΓ : S.IsOriented) {σ : S.Γ} {B : SL(2, ℂ)} {w : ℂ}
    (h : (σ : UpperHalfSpace ≃ᵢ UpperHalfSpace) = moebius B * translation w * (moebius B)⁻¹)
    (y : OnePoint ℂ) :
    letI := infinityAction hΓ
    σ • moebiusAtInfinity B y =
      moebiusAtInfinity B (moebiusAtInfinity (translationMatrix w) y) := by
  show moebiusAtInfinity ((lift hΓ).toFun σ) _ = _
  rw [← moebiusAtInfinity_mul, ← moebiusAtInfinity_mul]
  refine SiteCells.moebiusAtInfinity_eq_of_moebius_eq ?_ y
  rw [map_mul, moebius_lift, h, map_mul, moebius_translationMatrix]
  group

/-- Translations fix infinity. -/
theorem moebiusAtInfinity_translationMatrix_infty (w : ℂ) :
    moebiusAtInfinity (translationMatrix w) ∞ = ∞ :=
  OnePoint.smul_infty_eq_self_iff.2 (by simp [translationMatrix, Matrix.SpecialLinearGroup.toGL])

/-- A translation that fixes a finite point is trivial. -/
theorem eq_zero_of_moebiusAtInfinity_translationMatrix_eq {w : ℂ} {y : OnePoint ℂ} (hy : y ≠ ∞)
    (h : moebiusAtInfinity (translationMatrix w) y = y) : w = 0 := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hy
  rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite] at h
  simpa [translationMatrix, Matrix.SpecialLinearGroup.toGL] using h

/-- **The stabiliser of a parabolic fixed point is a lattice of translations** in one frame. -/
theorem exists_frame (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) {F : OnePoint ℂ}
    (hF : IsParabolicFixedPoint S.Γ F) :
    letI := infinityAction hΓ
    ∃ B : SL(2, ℂ), moebiusAtInfinity B ∞ = F ∧
      (∀ σ ∈ MulAction.stabilizer S.Γ F, ∃ w : ℂ,
        (σ : UpperHalfSpace ≃ᵢ UpperHalfSpace) = moebius B * translation w * (moebius B)⁻¹) ∧
      ∃ μ ∈ MulAction.stabilizer S.Γ F, ∃ ν ∈ MulAction.stabilizer S.Γ F, ∃ v w : ℂ,
        LinearIndependent ℝ ![v, w] ∧
        (μ : UpperHalfSpace ≃ᵢ UpperHalfSpace) = moebius B * translation v * (moebius B)⁻¹ ∧
        (ν : UpperHalfSpace ≃ᵢ UpperHalfSpace) = moebius B * translation w * (moebius B)⁻¹ := by
  let _ := infinityAction hΓ
  obtain ⟨A, i, hA, rfl⟩ := h.exists_centre_eq hΓ hF
  have hfix : ∀ (σ : S.Γ) (w : ℂ), (σ : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
      moebius (A * g i) * translation w * (moebius (A * g i))⁻¹ →
      σ ∈ MulAction.stabilizer S.Γ (moebiusAtInfinity (A * g i) ∞) := fun σ w hσ => by
    rw [MulAction.mem_stabilizer_iff, smul_eq_of_eq_conj_translation hΓ hσ,
      moebiusAtInfinity_translationMatrix_infty]
  refine ⟨A * g i, rfl, fun σ hσ => ?_, ?_⟩
  · obtain ⟨-, hmem⟩ := h.eq_of_centre_eq (i := i) (j := i)
      (A := A⁻¹ * (lift hΓ).toFun σ * A) (by
        rw [map_mul, map_mul, map_inv]
        exact S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem hA) (moebius_lift_mem hΓ σ)) hA) (by
        have h1 : moebiusAtInfinity ((lift hΓ).toFun σ) (moebiusAtInfinity (A * g i) ∞) =
          moebiusAtInfinity (A * g i) ∞ := hσ
        rw [mul_assoc, mul_assoc, moebiusAtInfinity_mul, moebiusAtInfinity_mul, h1,
          moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply])
    obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hmem
    refine ⟨w, ?_⟩
    have h2 := eq_conj_translation hw
    rw [map_mul, map_mul, map_inv, moebius_lift] at h2
    rw [map_mul, mul_inv_rev, show moebius A * moebius (g i) * translation w *
      ((moebius (g i))⁻¹ * (moebius A)⁻¹) = moebius A * (moebius (g i) * translation w *
        (moebius (g i))⁻¹) * (moebius A)⁻¹ by group, ← h2]
    group
  · let A' : S.Γ := ⟨moebius A, hA⟩
    have hμ : ((A' * m i * A'⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
        moebius (A * g i) * translation (a i) * (moebius (A * g i))⁻¹ := by
      show moebius A * m i * (moebius A)⁻¹ = _
      rw [eq_conj_translation (h.shift_meridian i), map_mul]
      group
    have hν : ((A' * l i * A'⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
        moebius (A * g i) * translation (b i) * (moebius (A * g i))⁻¹ := by
      show moebius A * l i * (moebius A)⁻¹ = _
      rw [eq_conj_translation (h.shift_longitude i), map_mul]
      group
    exact ⟨_, hfix _ _ hμ, _, hfix _ _ hν, _, _, h.linearIndependent i, hμ, hν⟩

/-- An element that fixes a parabolic fixed point and another point at infinity is the identity. -/
theorem eq_one_of_smul_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) {F y : OnePoint ℂ}
    (hF : IsParabolicFixedPoint S.Γ F) (hy : y ≠ F) {σ : S.Γ} :
    letI := infinityAction hΓ
    σ • F = F → σ • y = y → σ = 1 := by
  let _ := infinityAction hΓ
  intro h1 h2
  obtain ⟨B, rfl, hB, -⟩ := exists_frame hΓ h hF
  obtain ⟨u, hu⟩ := hB σ h1
  obtain ⟨z, rfl⟩ : ∃ z, moebiusAtInfinity B z = y := ⟨moebiusAtInfinity B⁻¹ y, by
    simpa using moebiusAtInfinity_inv_apply B⁻¹ y⟩
  rw [smul_eq_of_eq_conj_translation hΓ hu] at h2
  have h3 := congrArg (moebiusAtInfinity B⁻¹) h2
  rw [moebiusAtInfinity_inv_apply, moebiusAtInfinity_inv_apply] at h3
  rw [eq_zero_of_moebiusAtInfinity_translationMatrix_eq (fun h => hy (by rw [h])) h3,
    show translation 0 = 1 from IsometryEquiv.ext fun p => UpperHalfSpace.ext (add_zero _) rfl,
    mul_one, mul_inv_cancel] at hu
  exact Subtype.ext hu

/-- **Integer coordinates of the points at infinity at a cusp** whose stabiliser is generated by two
elements. -/
theorem exists_latticeCoordinate (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {F : OnePoint ℂ} (hF : IsParabolicFixedPoint S.Γ F) {β κ : S.Γ} :
    letI := infinityAction hΓ
    MulAction.stabilizer S.Γ F = Subgroup.closure {β, κ} →
    ∃ q : OnePoint ℂ → ℤ × ℤ, ∀ y, y ≠ F → q (β • y) = q y + (1, 0) ∧ q (κ • y) = q y + (0, 1) := by
  let _ := infinityAction hΓ
  intro hst
  obtain ⟨B, rfl, hB, μ, hμ, ν, hν, v, w, hvw, hμv, hνw⟩ := exists_frame hΓ h hF
  set H := MulAction.stabilizer S.Γ (moebiusAtInfinity B ∞)
  -- the translation vectors are additive
  set R : S.Γ → ℂ → Prop := fun σ u =>
    (σ : UpperHalfSpace ≃ᵢ UpperHalfSpace) = moebius B * translation u * (moebius B)⁻¹
  have hadd : ∀ u u', translation (u + u') = translation u * translation u' := fun u u' =>
    IsometryEquiv.ext fun p => UpperHalfSpace.ext (by
      show p.z + (u + u') = p.z + u' + u
      ring) rfl
  have hzero : translation 0 = 1 := IsometryEquiv.ext fun p => UpperHalfSpace.ext (add_zero _) rfl
  have hRu : ∀ {σ u u'}, R σ u → R σ u' → u = u' := fun {σ u u'} h h' => by
    have h1 := mul_left_cancel (mul_right_cancel (h.symm.trans h'))
    simpa using congrArg UpperHalfSpace.z (DFunLike.congr_fun h1 (UpperHalfSpace.mk 0 1 one_pos))
  have hRm : ∀ {σ τ u u'}, R σ u → R τ u' → R (σ * τ) (u + u') := fun {σ τ u u'} h h' => by
    show σ.1 * τ.1 = _
    rw [h, h', hadd]
    group
  have hR1 : R 1 0 := by
    show (1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) = _
    rw [hzero]
    group
  have hRi : ∀ {σ u}, R σ u → R σ⁻¹ (-u) := fun {σ u} h => by
    have h1 : translation u * translation (-u) = 1 := by rw [← hadd, add_neg_cancel, hzero]
    show σ.1⁻¹ = _
    rw [h, eq_inv_of_mul_eq_one_right h1]
    group
  have hβH : β ∈ H := hst ▸ Subgroup.subset_closure (Set.mem_insert _ _)
  have hκH : κ ∈ H := hst ▸ Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  obtain ⟨x, hβ⟩ : ∃ x, R β x := hB β hβH
  obtain ⟨y, hκ⟩ : ∃ y, R κ y := hB κ hκH
  have hmem : ∀ σ ∈ H, ∃ p : ℤ × ℤ, R σ (p.1 * x + p.2 * y) := fun σ hσ => by
    rw [hst] at hσ
    induction hσ using Subgroup.closure_induction with
    | mem σ h =>
      rcases h with rfl | rfl
      · exact ⟨(1, 0), by simpa using hβ⟩
      · exact ⟨(0, 1), by simpa using hκ⟩
    | one => exact ⟨0, by simpa using hR1⟩
    | mul σ τ _ _ h h' =>
      obtain ⟨p, hp⟩ := h
      obtain ⟨p', hp'⟩ := h'
      refine ⟨p + p', ?_⟩
      convert hRm hp hp' using 1
      push_cast [Prod.fst_add, Prod.snd_add]
      ring
    | inv σ _ h =>
      obtain ⟨p, hp⟩ := h
      refine ⟨-p, ?_⟩
      convert hRi hp using 1
      push_cast [Prod.fst_neg, Prod.snd_neg]
      ring
  -- the vectors of the two generators are independent
  have hxy : LinearIndependent ℝ ![x, y] := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
    rw [← hvw.span_eq_top_of_card_eq_finrank (by simp), Submodule.span_le]
    have hsp : ∀ σ ∈ H, ∀ u, R σ u → u ∈ Submodule.span ℝ (Set.range ![x, y]) := by
      intro σ hσ u hu
      obtain ⟨p, hp⟩ := hmem σ hσ
      rw [hRu hu hp, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
      exact Submodule.mem_span_pair.2 ⟨p.1, p.2, by simp⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hsp μ hμ v hμv
    · exact hsp ν hν w hνw
  have huniq : ∀ {p p' : ℤ × ℤ}, (p.1 * x + p.2 * y : ℂ) = p'.1 * x + p'.2 * y → p = p' :=
    fun {p p'} h => by
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hxy (p.1 - p'.1) (p.2 - p'.2) (by
      simp only [Complex.real_smul]
      push_cast
      linear_combination h)
    exact Prod.ext (by exact_mod_cast sub_eq_zero.1 h1) (by exact_mod_cast sub_eq_zero.1 h2)
  choose! c hc using hmem
  -- the stabiliser acts freely on the other points
  obtain ⟨f, hf, -⟩ := EquivariantChain.exists_equivariant_section (G := H)
    (X := SubMulAction.ofStabilizer S.Γ (moebiusAtInfinity B ∞)) (Y := H) (fun _ _ => True)
    (fun _ _ _ _ => trivial) fun z => ⟨1, trivial, fun σ hσ => by
      rw [smul_eq_mul, mul_one]
      exact Subtype.ext (eq_one_of_smul_eq hΓ h hF z.2 σ.2 (congrArg Subtype.val hσ))⟩
  classical
  set q : OnePoint ℂ → ℤ × ℤ := fun z =>
    if hz : z ≠ moebiusAtInfinity B ∞ then c (f ⟨z, hz⟩) else 0
  have hq : ∀ z (hz : z ≠ moebiusAtInfinity B ∞), q z = c (f ⟨z, hz⟩) := fun z hz => dif_pos hz
  refine ⟨q, fun z hz => ?_⟩
  have hmv : ∀ σ ∈ H, σ • z ≠ moebiusAtInfinity B ∞ := fun σ hσ h =>
    hz (smul_left_cancel σ (h.trans (MulAction.mem_stabilizer_iff.1 hσ).symm))
  have hcf : ∀ (σ : S.Γ) (hσ : σ ∈ H) (p : ℤ × ℤ), R σ (p.1 * x + p.2 * y) →
      c (f ⟨σ • z, hmv σ hσ⟩) = c (f ⟨z, hz⟩) + p := fun σ hσ p hp => by
    have h1 : (f ⟨σ • z, hmv σ hσ⟩ : S.Γ) = σ * f ⟨z, hz⟩ :=
      congrArg Subtype.val (hf ⟨σ, hσ⟩ ⟨z, hz⟩)
    have h2 := hRm hp (hc _ (f ⟨z, hz⟩).2)
    rw [← h1] at h2
    refine huniq ((hRu (hc _ (f _).2) h2).trans ?_)
    rw [Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  rw [hq z hz, hq _ (hmv β hβH), hq _ (hmv κ hκH)]
  exact ⟨hcf β hβH (1, 0) (by simpa using hβ), hcf κ hκH (0, 1) (by simpa using hκ)⟩

/-- If the generators of the stabiliser translate the coordinates, then the stabiliser does. -/
theorem isTranslated_of_closure {G P R : Type*} [Group G] [MulAction G P] [CommRing R] {F : P}
    {q : P → R × R} {β κ : G} (hst : MulAction.stabilizer G F = Subgroup.closure {β, κ})
    {b k : R × R} (hq : ∀ y, y ≠ F → q (β • y) = q y + b ∧ q (κ • y) = q y + k) :
    IsTranslated G F q := fun σ hσ => by
  have hne : ∀ τ ∈ Subgroup.closure {β, κ}, ∀ y, y ≠ F → τ • y ≠ F := fun τ hτ y hy h =>
    hy (smul_left_cancel τ (h.trans (MulAction.mem_stabilizer_iff.1 (hst ▸ hτ)).symm))
  replace hσ : σ ∈ Subgroup.closure {β, κ} := hst ▸ MulAction.mem_stabilizer_iff.2 hσ
  induction hσ using Subgroup.closure_induction with
  | mem σ h =>
    rcases h with rfl | rfl
    · exact ⟨_, fun y hy => (hq y hy).1⟩
    · exact ⟨_, fun y hy => (hq y hy).2⟩
  | one => exact ⟨0, fun y _ => by rw [one_smul, add_zero]⟩
  | mul σ τ _ hτ h h' =>
    obtain ⟨p, hp⟩ := h
    obtain ⟨p', hp'⟩ := h'
    exact ⟨p' + p, fun y hy => by rw [mul_smul, hp _ (hne τ hτ y hy), hp' y hy, add_assoc]⟩
  | inv σ hσ h =>
    obtain ⟨p, hp⟩ := h
    refine ⟨-p, fun y hy => ?_⟩
    have h1 := hp _ (hne σ⁻¹ (inv_mem hσ) y hy)
    rw [smul_inv_smul] at h1
    rw [h1, add_neg_cancel_right]

end KashaevVolumeConjecture.CornerCount

end
