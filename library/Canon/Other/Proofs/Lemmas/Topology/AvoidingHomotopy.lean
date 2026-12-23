import Canon.Other.Proofs.Lemmas.Topology.PathSubdivision

/-!
# Homotopies that avoid a point, from a chain of simply connected sets

Two paths on an interval that run through the same simply connected sets, in the same order, none
of which contains a given point, are homotopic relative to the ends without meeting that point.
-/

open Set

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Two functions on `[a, b]` that agree at the ends, miss `x₀` and can be cut up so that their
pieces run through the same simply connected sets without `x₀`, with joined cut points, are
homotopic relative to the ends off `x₀`. -/
theorem exists_homotopy_avoiding {x₀ : X} {P Q : ℝ → X} {a b : ℝ} (hab : a < b)
    (hP : ContinuousOn P (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hPx : ∀ t ∈ Icc a b, P t ≠ x₀) (hQx : ∀ t ∈ Icc a b, Q t ≠ x₀)
    (ha : P a = Q a) (hb : P b = Q b) {n : ℕ} (A : ℕ → Set X)
    (hA : ∀ i ≤ n, IsSimplyConnected (A i)) (hAx : ∀ i ≤ n, x₀ ∉ A i) (t u : ℕ → ℝ)
    (ht : ∀ i, t i ∈ Icc a b) (hu : ∀ i, u i ∈ Icc a b) (ht₀ : t 0 = a) (hu₀ : u 0 = a)
    (htn : t (n + 1) = b) (hun : u (n + 1) = b)
    (hp : ∀ i ≤ n, P '' uIcc (t i) (t (i + 1)) ⊆ A i)
    (hq : ∀ i ≤ n, Q '' uIcc (u i) (u (i + 1)) ⊆ A i)
    (hjoin : ∀ i < n, JoinedIn (A i ∩ A (i + 1)) (P (t (i + 1))) (Q (u (i + 1)))) :
    ∃ G : ℝ × ℝ → X, ContinuousOn G (Icc 0 1 ×ˢ Icc a b) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, G p ≠ x₀) ∧
      (∀ s ∈ Icc a b, G (0, s) = P s) ∧ (∀ s ∈ Icc a b, G (1, s) = Q s) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, G (r, a) = P a) ∧ ∀ r ∈ Icc (0 : ℝ) 1, G (r, b) = P b := by
  have hl : 0 < b - a := sub_pos.2 hab
  let φ := iccHomeoI a b hab
  have hφ : ∀ x : Icc a b, (φ x : ℝ) = (x - a) / (b - a) := fun x => iccHomeoI_apply_coe _ _ _ _
  have hφs : ∀ τ : unitInterval, (φ.symm τ : ℝ) = (b - a) * τ + a := fun τ =>
    iccHomeoI_symm_apply_coe _ _ _ _
  let lift : ∀ f : ℝ → X, (∀ s ∈ Icc a b, f s ≠ x₀) → unitInterval → ({x₀}ᶜ : Set X) :=
    fun f hf τ => ⟨f (φ.symm τ), hf _ (φ.symm τ).2⟩
  have hcont : ∀ f (hf : ∀ s ∈ Icc a b, f s ≠ x₀), ContinuousOn f (Icc a b) →
      Continuous (lift f hf) := fun f hf hc =>
    (hc.comp_continuous (continuous_subtype_val.comp φ.symm.continuous)
      fun τ => (φ.symm τ).2).subtype_mk _
  have h0 : ∀ f hf, lift f hf 0 = ⟨f a, hf a ⟨le_rfl, hab.le⟩⟩ := fun f hf =>
    Subtype.ext (congrArg f (by simp [hφs]))
  have h1 : ∀ f hf, lift f hf 1 = ⟨f b, hf b ⟨hab.le, le_rfl⟩⟩ := fun f hf =>
    Subtype.ext (congrArg f (by simp [hφs]))
  let p : Path (lift P hPx 0) (lift P hPx 1) := ⟨⟨lift P hPx, hcont P hPx hP⟩, rfl, rfl⟩
  let q : Path (lift P hPx 0) (lift P hPx 1) :=
    ⟨⟨lift Q hQx, hcont Q hQx hQ⟩, by simp [h0, ha], by simp [h1, hb]⟩
  let T : ∀ w : ℕ → ℝ, (∀ i, w i ∈ Icc a b) → ℕ → unitInterval := fun w hw i =>
    φ ⟨w i, hw i⟩
  have hemb : Topology.IsEmbedding (Subtype.val : ({x₀}ᶜ : Set X) → X) :=
    Topology.IsEmbedding.subtypeVal
  have himg : ∀ (f : ℝ → X) hf (w : ℕ → ℝ) (hw : ∀ i, w i ∈ Icc a b) i,
      f '' uIcc (w i) (w (i + 1)) ⊆ A i →
      lift f hf '' uIcc (T w hw i) (T w hw (i + 1)) ⊆ Subtype.val ⁻¹' A i := by
    rintro f hf w hw i hsub _ ⟨τ, hτ, rfl⟩
    refine hsub ⟨_, ?_, rfl⟩
    have hmono : ∀ x y : unitInterval, x ≤ y ↔ (φ.symm x : ℝ) ≤ φ.symm y := fun x y => by
      rw [hφs, hφs, ← Subtype.coe_le_coe, add_le_add_iff_right, mul_le_mul_iff_of_pos_left hl]
    rw [mem_uIcc] at hτ ⊢
    simpa [hmono, T] using hτ
  obtain ⟨H⟩ := homotopic_of_subdivision p q (T t ht) (T u hu)
    (Subtype.ext (by simp [T, hφ, ht₀])) (Subtype.ext (by simp [T, hφ, hu₀]))
    (Subtype.ext (by simp [T, hφ, htn, div_self hl.ne']))
    (Subtype.ext (by simp [T, hφ, hun, div_self hl.ne']))
    (fun i => Subtype.val ⁻¹' A i) (fun i hi => by
      rw [← hemb.isSimplyConnected_image, image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.2 (subset_compl_singleton_iff.2 (hAx i hi))]
      exact hA i hi)
    (fun i hi => himg P hPx t ht i (hp i hi)) (fun i hi => himg Q hQx u hu i (hq i hi))
    fun i hi => by
      refine (hemb.isInducing.joinedIn_image (F := Subtype.val ⁻¹' (A i ∩ A (i + 1)))
        (by simpa [p, T, lift] using (hjoin i hi).source_mem)
        (by simpa [q, T, lift] using (hjoin i hi).target_mem)).1 ?_
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2
        (inter_subset_left.trans (subset_compl_singleton_iff.2 (hAx i hi.le)))]
      simpa [p, q, T, lift] using hjoin i hi
  let g : ℝ × ℝ → X := fun z => (H (projIcc (0 : ℝ) 1 zero_le_one z.1,
    φ (projIcc a b hab.le z.2)) : X)
  refine ⟨g, (continuous_subtype_val.comp (H.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk
      (φ.continuous.comp (continuous_projIcc.comp continuous_snd))))).continuousOn,
    fun z _ => (H _).2, fun s hs => ?_, fun s hs => ?_, fun r _ => ?_, fun r _ => ?_⟩
  · simp [g, projIcc_of_mem hab.le hs, p, lift]
  · simp [g, projIcc_of_mem hab.le hs, q, lift]
  · have e : φ (projIcc a b hab.le a) = 0 := Subtype.ext (by simp [hφ])
    simp only [g]
    rw [e, H.source, h0]
  · have e : φ (projIcc a b hab.le b) = 1 :=
      Subtype.ext (by simp [hφ, div_self hl.ne'])
    simp only [g]
    rw [e, H.target, h1]

end Canon
