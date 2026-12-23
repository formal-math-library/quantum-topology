import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Relation

/-!
# The commutator of two curves meeting twice with opposite signs

The mixed smoothings of the axes of a pillow map are the same in both orders of the axes, so the
commutator of the axes is `A² - A⁻²` times the difference of the rising and the falling line.
-/

noncomputable section

open Real Set Function Module
open scoped Manifold ContDiff

namespace Canon.QuantumCommutation

open Skein Skein.Torus

/-- A quarter turn of the pillowcase. -/
lemma pillowAffine_quarterTurn (v : ℝ × ℝ) : pillowAffine 0 (-1) 1 0 v = (2 * π - v.2, v.1) := by
  simp [pillowAffine]; ring

lemma slope_quarterTurn {σ x y : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : x * (σ * y) = -bend ((x + σ * y) ^ 2)) :
    -y * (-σ * x) = -bend ((-y + -σ * x) ^ 2) ∧ y * (-σ * -x) = -bend ((y + -σ * -x) ^ 2) := by
  have hσ' : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  constructor
  · rw [show (-y + -σ * x) ^ 2 = (x + σ * y) ^ 2 by linear_combination (x ^ 2 - y ^ 2) * hσ']
    linear_combination h
  · rw [show (y + -σ * -x) ^ 2 = (x + σ * y) ^ 2 by linear_combination (x ^ 2 - y ^ 2) * hσ']
    linear_combination h

/-- A quarter turn keeps the points of a mixed smoothing, up to the symmetries of the
pillowcase. -/
lemma exists_rel_quarterTurn {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {v : ℝ × ℝ}
    (hv : v ∈ smoothedSet (slopeModel σ) (slopeModel (-σ))) :
    ∃ w ∈ smoothedSet (slopeModel σ) (slopeModel (-σ)),
      PillowRel (pillowAffine 0 (-1) 1 0 v) w := by
  rcases hv with ⟨hg, hn⟩ | ⟨k, hk, p, ⟨hp, hpb⟩, rfl⟩
  · refine ⟨pillowAffine 0 (-1) 1 0 v, .inl ⟨?_, ?_⟩, ⟨0, 0, .inl ⟨by simp, by simp⟩⟩⟩
    · rw [pillowAffine_quarterTurn]
      rcases hg with ⟨n, hn'⟩ | ⟨m, hm⟩
      · exact .inr ⟨1 - n, by push_cast; linarith⟩
      · exact .inl ⟨m, hm⟩
    · rw [pillowAffine_quarterTurn]
      rintro ⟨m, n, hm, hn'⟩
      refine hn ⟨n, 1 - m, hn', ?_⟩
      rw [← abs_neg]
      refine lt_of_eq_of_lt (congrArg abs ?_) hm
      push_cast; ring
  rcases hk with rfl | rfl
  · let q : EuclideanSpace ℝ (Fin 3) := !₂[-p 1, p 0, 0]
    simp only [↓reduceIte] at hp
    refine ⟨_, .inr ⟨1, .inr rfl, q, ⟨?_, fun i => ?_⟩, rfl⟩, 0, 0, .inl ⟨?_, ?_⟩⟩
    · rw [if_neg one_ne_zero]
      exact ⟨by simpa [q] using (slope_quarterTurn hσ hp.1).1, by simp [q]⟩
    · fin_cases i <;> simp [q, abs_neg, hpb 0, hpb 1]
    · simp [pillowAffine_quarterTurn, q]; ring
    · simp [pillowAffine_quarterTurn, q]
  · let q : EuclideanSpace ℝ (Fin 3) := !₂[p 1, -p 0, 0]
    rw [if_neg one_ne_zero] at hp
    have hσ₁ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    refine ⟨_, .inr ⟨0, .inl rfl, q, ⟨?_, fun i => ?_⟩, rfl⟩, 0, 0, .inr ⟨?_, ?_⟩⟩
    · rw [if_pos rfl]
      exact ⟨by simpa [q] using (slope_quarterTurn hσ₁ hp.1).2, by simp [q]⟩
    · fin_cases i <;> simp [q, abs_neg, hpb 0, hpb 1]
    · simp [pillowAffine_quarterTurn, q]
    · simp [pillowAffine_quarterTurn, q]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {P : ℝ × ℝ → F}

namespace IsPillowMap

/-- The mixed smoothings are the same after a quarter turn. -/
theorem mk_isSmoothed_quarterTurn (hP : IsPillowMap o P) (R : Type*) [CommRing R] (A : Rˣ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hL : IsSmoothed P (slopeModel σ) (slopeModel (-σ)) L)
    (hL' : IsSmoothed (P ∘ pillowAffine 0 (-1) 1 0) (slopeModel σ) (slopeModel (-σ)) L') :
    SkeinAlgebra.mk o R A L' = SkeinAlgebra.mk o R A L := by
  have hM : (0 : ℤ) * 0 - (-1) * 1 = 1 := by norm_num
  have hmid : ∀ {Q : ℝ × ℝ → F} {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)},
      IsSmoothed Q (slopeModel σ) (slopeModel (-σ)) L →
      L.shadowPoints = Q '' smoothedSet (slopeModel σ) (slopeModel (-σ)) ∧
        ∀ i j s t, (L.curve i s).1 = (L.curve j t).1 → i = j ∧ ∃ m : ℤ, t = s + m := by
    intro Q L hL
    have himg := IsSmoothed.image_eq_image hL slopeModel_height slopeModel_height
    have hmid : ∀ i t, (L.curve i t).2 = toHeight (1 / 2) := fun i t => by
      obtain ⟨v, -, hv⟩ := himg.subset (FramedLink.mem_image.2 ⟨i, t, rfl⟩)
      exact congrArg Prod.snd hv.symm
    refine ⟨?_, fun i j s t h => L.isFramedLinkBand.injective i j s t
      (Prod.ext h ((hmid i s).trans (hmid j t).symm))⟩
    rw [show L.shadowPoints = Prod.fst '' L.image by
      rw [FramedLink.shadowPoints_eq_image, FramedLink.image, image_image], himg, image_image]
  obtain ⟨h₁, i₁⟩ := hmid hL'
  obtain ⟨h₂, i₂⟩ := hmid hL
  refine SkeinAlgebra.mk_eq_of_shadowPoints_eq o R A hL'.framing.isVerticallyFramed i₁
    hL.framing.isVerticallyFramed i₂ ?_
  rw [h₁, h₂]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hvw⟩ := exists_rel_quarterTurn hσ hv
    exact ⟨w, hw, (hP.eq_of_rel (mapsTo_pillowAffine hM (smoothedSet_subset_pillowDomain hv))
      (smoothedSet_subset_pillowDomain hw) hvw).symm⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hvw⟩ := exists_rel_quarterTurn hσ hv
    refine ⟨w, hw, ?_⟩
    refine hP.eq_of_rel (mapsTo_pillowAffine hM (smoothedSet_subset_pillowDomain hw))
      (smoothedSet_subset_pillowDomain hv) ?_
    obtain ⟨m, n, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := hvw.symm.affine 0 (-1) 1 0 <;>
      simp only [pillowAffine_quarterTurn] at e₁ e₂ ⊢
    · exact ⟨m, n, .inr ⟨e₁, e₂⟩⟩
    · exact ⟨m, n, .inl ⟨by simp only; linarith, by simp only; linarith⟩⟩

/-- The commutator of the axes is a multiple of the difference of the two diagonals. -/
theorem axisCurve_mul_crossCurve_sub (hP : IsPillowMap o P) (hE : finrank ℝ E = 2) (R : Type*)
    [CommRing R] (A : Rˣ) :
    let C := SkeinAlgebra.mk o R A hP.axisCurve.flatLift
    let D := SkeinAlgebra.mk o R A hP.crossCurve.flatLift
    C * D - D * C = ((A : R) * A - (↑A⁻¹ : R) * ↑A⁻¹) •
      (SkeinAlgebra.mk o R A (hP.curve isPillowPath_risingLine).flatLift -
        SkeinAlgebra.mk o R A (hP.curve isPillowPath_fallingLine).flatLift) := by
  intro C D
  have hM : (0 : ℤ) * 0 - (-1) * 1 = 1 := by norm_num
  have hQ := hP.comp_affine hM
  obtain ⟨LAA, LAB, LBA, LBB, h, hAA, hAB, hBA, hBB⟩ := hP.exists_smoothings hE R A
  obtain ⟨KAA, KAB, KBA, KBB, h', kAA, kAB, kBA, kBB⟩ := hQ.exists_smoothings hE R A
  have hcls : ∀ {γ δ : SimpleClosedCurve I F}, γ.range = δ.range →
      SkeinAlgebra.mk o R A γ.flatLift = SkeinAlgebra.mk o R A δ.flatLift := fun h =>
    SkeinAlgebra.mk_eq_of_isIsotopic o R A (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq h)
  obtain ⟨t₁, t₂, t₃, t₄⟩ := hP.range_quarterTurn
  rw [hP.mk_isSmoothed_AA R A hAA, hP.mk_isSmoothed_BB R A hBB] at h
  rw [hQ.mk_isSmoothed_AA R A kAA, hQ.mk_isSmoothed_BB R A kBB, hcls t₁, hcls t₂, hcls t₃,
    hcls t₄, hP.mk_isSmoothed_quarterTurn R A (σ := 1) (.inl rfl)
      (L := LAB) (L' := KAB) (by rwa [slopeModel_one, slopeModel_neg_one])
      (by rwa [slopeModel_one, slopeModel_neg_one]),
    hP.mk_isSmoothed_quarterTurn R A (σ := -1) (.inr rfl)
      (L := LBA) (L' := KBA) (by rwa [neg_neg, slopeModel_one, slopeModel_neg_one])
      (by rwa [neg_neg, slopeModel_one, slopeModel_neg_one])] at h'
  simp only [C, D, h, h']
  module

end IsPillowMap

end Canon.QuantumCommutation

end
