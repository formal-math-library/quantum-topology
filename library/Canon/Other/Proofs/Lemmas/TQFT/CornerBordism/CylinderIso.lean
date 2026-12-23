import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Bicollar
import Canon.Other.Proofs.TQFT.CornerBordism.Category
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Diffeomorphisms into a cylinder

Two diffeomorphisms relative to the boundary from a bordism to the cylinder of a diffeomorphism
which agree in the manifold coordinate differ along the lines of the cylinder only, and so have
equivalent mapping cylinders.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function CategoryTheory

noncomputable section

namespace Canon

open Canon.Manifold

/-- The line is the open interval, by the sigmoid. -/
theorem Manifold.isLocalDiffeomorph_intervalMk_sigmoid :
    IsLocalDiffeomorph 𝓘(ℝ) (𝓡∂ 1) ∞ fun t ↦ intervalMk (halfLineMk (Real.sigmoid t)) := by
  intro t
  have h : IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) ∞ (fun t ↦ halfLineMk (Real.sigmoid t)) t :=
    ⟨{ toFun := fun t ↦ halfLineMk (Real.sigmoid t)
       invFun := fun x ↦ Real.log (halfLineCoord x) - Real.log (1 - halfLineCoord x)
       source := univ
       target := {x | 0 < halfLineCoord x ∧ halfLineCoord x < 1}
       map_source' := fun t _ ↦ by
         simp [(Real.sigmoid_pos t).le, Real.sigmoid_pos, Real.sigmoid_lt_one]
       map_target' := fun _ _ ↦ mem_univ _
       left_inv' := fun t _ ↦ by
         have h : 1 + Real.exp (-t) ≠ 0 := by positivity
         simp only [halfLineCoord_mk, max_eq_left (Real.sigmoid_pos t).le]
         rw [← Real.log_div (Real.sigmoid_pos t).ne' (sub_pos.2 (Real.sigmoid_lt_one t)).ne',
           show Real.sigmoid t / (1 - Real.sigmoid t) = Real.exp t by
             rw [Real.sigmoid_def, Real.exp_neg]
             field_simp
             ring]
         exact Real.log_exp t
       right_inv' := fun x hx ↦ by
         obtain ⟨s, hs⟩ := Real.range_sigmoid.ge (show halfLineCoord x ∈ Ioo (0 : ℝ) 1 from hx)
         have h : 1 + Real.exp (-s) ≠ 0 := by positivity
         have he : Real.sigmoid s / (1 - Real.sigmoid s) = Real.exp s := by
           rw [Real.sigmoid_def, Real.exp_neg]
           field_simp
           ring
         rw [← hs, ← Real.log_div (Real.sigmoid_pos s).ne' (sub_pos.2 (Real.sigmoid_lt_one s)).ne',
           he, Real.log_exp, hs, halfLineMk_coord]
       open_source := isOpen_univ
       open_target := (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage continuous_halfLineCoord
       contMDiffOn_toFun := contMDiffOn_halfLineMk.comp
         (contDiff_sigmoid.of_le le_top : ContDiff ℝ ∞ Real.sigmoid).contMDiff.contMDiffOn
         fun t _ ↦ (Real.sigmoid_pos t).le
       contMDiffOn_invFun := ((Real.contDiffOn_log.mono fun s (hs : s ∈ Ioo (0 : ℝ) 1) ↦
           hs.1.ne').sub (Real.contDiffOn_log.comp (contDiffOn_const.sub contDiffOn_id)
             fun s hs ↦ (sub_pos.2 hs.2).ne')).contMDiffOn.comp
         contMDiff_halfLineCoord.contMDiffOn fun _ hx ↦ hx },
      mem_univ _, fun _ _ ↦ rfl⟩
  exact h.comp _ _ (isLocalDiffeomorphAt_intervalMk
    (by simp [(Real.sigmoid_pos t).le, Real.sigmoid_lt_one]))

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

namespace CornerBordism

/-- A diffeomorphism of the cylinder relative to the boundary which keeps the manifold coordinate
has the mapping cylinder of the identity. -/
theorem isEquivalent_mappingCylinder_refl_of_fst {f : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
    {hf : IsOrientationPreserving X.orientation Y.orientation f}
    (θ : Bordism.Iso (Bordism.cylinder f hf) (Bordism.cylinder f hf))
    (hθ : ∀ q, (θ.toDiffeomorph q).1 = q.1) :
    IsEquivalent (mappingCylinder_o θ) (refl (Bordism.cylinder f hf)) := by
  obtain ⟨ε, hε, hbot⟩ := exists_height_of_eventually
    (P := fun p : X.Collar ↦
      θ.toDiffeomorph ((Bordism.cylinder f hf).inCollar p) = (Bordism.cylinder f hf).inCollar p)
    θ.inCollar_eq
  obtain ⟨η, hη, htop⟩ := exists_height_of_eventually
    (P := fun p : Y.Collar ↦
      θ.toDiffeomorph ((Bordism.cylinder f hf).outCollar p) = (Bordism.cylinder f hf).outCollar p)
    θ.outCollar_eq
  set μ := min (min ε η) (1 / 16) with hμ
  have hμ₀ : 0 < μ := lt_min (lt_min hε hη) (by norm_num)
  have hends : ∀ q : X.carrier × Icc (0 : ℝ) 1, (q.2 : ℝ) < μ ∨ 1 - μ < (q.2 : ℝ) →
      θ.toDiffeomorph q = q := by
    rintro ⟨x, u⟩ (hu | hu)
    · have hu' : halfLineCoord (halfLineMk (u : ℝ)) = u := by simp [u.2.1]
      have he : (Bordism.cylinder f hf).inCollar (x, halfLineMk (u : ℝ)) = (x, u) := by
        refine Prod.ext rfl (Subtype.ext ?_)
        show collarProfile (halfLineCoord (halfLineMk (u : ℝ))) = u
        rw [hu', collarProfile_of_le (hu.le.trans (min_le_right _ _))]
      rw [← he]
      exact hbot x _ (by rw [hu']; exact hu.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    · have hu₀ : 1 - (u : ℝ) < μ := by linarith
      have hu' : halfLineCoord (halfLineMk (1 - (u : ℝ))) = 1 - u := by
        simp [sub_nonneg.2 u.2.2]
      have he : (Bordism.cylinder f hf).outCollar (f x, halfLineMk (1 - (u : ℝ))) = (x, u) := by
        refine Prod.ext (f.symm_apply_apply x) (Subtype.ext ?_)
        show 1 - collarProfile (halfLineCoord (halfLineMk (1 - (u : ℝ)))) = u
        rw [hu', collarProfile_of_le (hu₀.le.trans (min_le_right _ _))]
        ring
      rw [← he]
      exact htop (f x) _
        (by rw [hu']; exact hu₀.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  set σ : X.carrier × ℝ → X.carrier × Icc (0 : ℝ) 1 :=
    Prod.map id fun t ↦ intervalMk (halfLineMk (Real.sigmoid t))
  have hcoe : ∀ t, (intervalMk (halfLineMk (Real.sigmoid t)) : ℝ) = Real.sigmoid t := fun t ↦ by
    rw [coe_intervalMk (by simp [(Real.sigmoid_pos t).le, (Real.sigmoid_lt_one t).le])]
    simp [(Real.sigmoid_pos t).le]
  have hσinj : Injective σ := injective_id.prodMap fun s t h ↦
    Real.sigmoid_injective (((hcoe s).symm.trans (congrArg Subtype.val h)).trans (hcoe t))
  have hσ : IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞ σ :=
    (Diffeomorph.refl (𝓡 d) X.carrier ∞).isLocalDiffeomorph.prodMap
      Manifold.isLocalDiffeomorph_intervalMk_sigmoid
  have hσmem : ∀ q : X.carrier × Icc (0 : ℝ) 1, 0 < (q.2 : ℝ) → (q.2 : ℝ) < 1 →
      ∃ t, σ (q.1, t) = q ∧ Real.sigmoid t = q.2 := fun q h₀ h₁ ↦ by
    obtain ⟨t, ht⟩ := Real.range_sigmoid.ge (show (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1 from ⟨h₀, h₁⟩)
    exact ⟨t, Prod.ext rfl (Subtype.ext ((hcoe t).trans ht)), ht⟩
  obtain ⟨a, ha⟩ : ∃ a, Real.sigmoid a = 1 - μ / 2 := Real.range_sigmoid.ge
    ⟨by linarith [show μ ≤ 1 / 16 from min_le_right _ _], by linarith⟩
  refine isEquivalent_mappingCylinder_refl_of_bicollar θ hσinj hσ (a := a) (fun q hq ↦ ?_)
    fun x t ↦ ?_
  · by_contra hne
    have h₀ : μ ≤ (q.2 : ℝ) := not_lt.1 fun h ↦ hne (hends q (Or.inl h))
    have h₁ : (q.2 : ℝ) ≤ 1 - μ := not_lt.1 fun h ↦ hne (hends q (Or.inr h))
    obtain ⟨t, htq, ht⟩ := hσmem q (by linarith) (by linarith)
    refine hq ⟨(q.1, t), ⟨mem_univ _, ?_, ?_⟩, htq⟩
    · refine neg_le.1 (Real.sigmoid_le_iff.1 ?_)
      rw [Real.sigmoid_neg, ht, ha]
      linarith
    · refine Real.sigmoid_le_iff.1 ?_
      rw [ht, ha]
      linarith
  · have hlev : 0 < ((θ.toDiffeomorph (σ (x, t))).2 : ℝ) ∧
        ((θ.toDiffeomorph (σ (x, t))).2 : ℝ) < 1 := by
      by_contra hne
      rw [not_and_or, not_lt, not_lt] at hne
      have hfix : θ.toDiffeomorph (θ.toDiffeomorph (σ (x, t))) = θ.toDiffeomorph (σ (x, t)) :=
        hends _ (hne.imp (fun h ↦ h.trans_lt hμ₀) fun h ↦ by linarith)
      have h := congrArg (fun q : X.carrier × Icc (0 : ℝ) 1 ↦ (q.2 : ℝ))
        (θ.toDiffeomorph.injective hfix)
      simp only [σ, Prod.map_snd, hcoe] at h hne
      rw [h] at hne
      rcases hne with hne | hne
      · exact (Real.sigmoid_pos t).not_ge hne
      · exact (Real.sigmoid_lt_one t).not_ge hne
    obtain ⟨t', ht', -⟩ := hσmem _ hlev.1 hlev.2
    exact ⟨t', ht'.symm.trans (congrArg (fun z ↦ σ (z, t')) (hθ (σ (x, t))))⟩

/-- Two diffeomorphisms relative to the boundary into a cylinder which agree in the manifold
coordinate have equivalent mapping cylinders. -/
theorem isEquivalent_mappingCylinder_of_fst {W : Bordism X Y}
    {f : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
    {hf : IsOrientationPreserving X.orientation Y.orientation f}
    (φ ψ : Bordism.Iso W (Bordism.cylinder f hf))
    (h : ∀ w, (φ.toDiffeomorph w).1 = (ψ.toDiffeomorph w).1) :
    IsEquivalent (mappingCylinder_o φ) (mappingCylinder_o ψ) := by
  have hθ := homMk_sound (isEquivalent_mappingCylinder_refl_of_fst (φ.symm.trans ψ) fun q ↦ by
    obtain ⟨w, rfl⟩ := φ.toDiffeomorph.surjective q
    exact (congrArg (fun z ↦ (ψ.toDiffeomorph z).1) (φ.toDiffeomorph.symm_apply_apply w)).trans
      (h w).symm)
  rw [Bordism.Iso.homMk_mappingCylinder_trans, homMk_refl] at hθ
  exact homMk_eq_iff.1 <| (cancel_epi φ.toCategoryIso.inv).1
    ((φ.toCategoryIso.inv_hom_id).trans hθ.symm)

end CornerBordism

/-- Two diffeomorphisms relative to the boundary into a cylinder which agree in the manifold
coordinate give the same isomorphism of bordisms. -/
theorem Bordism.Iso.toCategoryIso_eq_of_fst {W : Bordism X Y}
    {f : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
    {hf : IsOrientationPreserving X.orientation Y.orientation f}
    (φ ψ : Bordism.Iso W (Bordism.cylinder f hf))
    (h : ∀ w, (φ.toDiffeomorph w).1 = (ψ.toDiffeomorph w).1) :
    φ.toCategoryIso = ψ.toCategoryIso :=
  CategoryTheory.Iso.ext
    (CornerBordism.homMk_sound (CornerBordism.isEquivalent_mappingCylinder_of_fst φ ψ h))

end Canon
