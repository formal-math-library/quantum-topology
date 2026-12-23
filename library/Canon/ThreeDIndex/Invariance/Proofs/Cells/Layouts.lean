/-
Equivariant layouts exist.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Layout
import Canon.ThreeDIndex.Invariance.Proofs.Cells.TwoCells

/-!
# Equivariant layouts

Linear symmetries carry cone triangulations, flips and traces.  Choosing a lower cell and flips
once in each orbit of 2-cells, over any equivariant choice of quadruple triangulations of the
cells, gives an equivariant layout.

## Main results

* `SpineCalculus.Filling.IsConeTriangulation.image`, `IsFlip.image`, `faceTrace_image`.
* `SpineCalculus.exists_layout`: equivariant layouts exist.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure
open SpineCalculus.EpsteinPenner
open scoped MatrixGroups OnePoint Classical

namespace SpineCalculus

namespace Filling

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] {w : ι → V} (e : ι ≃ ι) (L : V ≃ₗ[ℝ] V)
  (he : ∀ i, w (e i) = L (w i))

include he

/-- The span of moved vectors is the moved span. -/
theorem span_image_eq_map (s : Finset ι) :
    Submodule.span ℝ (w '' (s.image e : Finset ι)) =
      (Submodule.span ℝ (w '' s)).map (L : V →ₗ[ℝ] V) := by
  rw [Submodule.map_span, Finset.coe_image, image_image, image_image]
  exact congrArg _ (image_congr fun i _ => he i)

/-- Combinations of moved vectors are moved combinations. -/
theorem linearCombination_equivMapDomain_eq (c : ι →₀ ℝ) :
    Finsupp.linearCombination ℝ w (Finsupp.equivMapDomain e c) =
      L (Finsupp.linearCombination ℝ w c) := by
  rw [Finsupp.linearCombination_equivMapDomain, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun i _ => by simp [he]

omit he in
/-- Weights pulled back along the symmetry. -/
theorem isWeights_equivMapDomain_symm {A : Finset ι} {c : ι →₀ ℝ} (hc : IsWeights (A.image e) c) :
    IsWeights A (Finsupp.equivMapDomain e.symm c) := by
  refine ⟨fun i => by simpa using hc.nonneg (e i), fun i hi => ?_⟩
  rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply, Equiv.symm_symm] at hi
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 (hc.support_subset (Finsupp.mem_support_iff.2 hi))
  exact e.injective hji ▸ hj

/-- **Symmetries carry cone triangulations.** -/
theorem IsConeTriangulation.image {A : Finset ι} {T : Finset (Finset ι)}
    (hT : IsConeTriangulation w A T) :
    IsConeTriangulation w (A.image e) (T.image (Finset.image e)) := by
  have hback : ∀ c : ι →₀ ℝ, Finsupp.linearCombination ℝ w c =
      L (Finsupp.linearCombination ℝ w (Finsupp.equivMapDomain e.symm c)) := fun c => by
    rw [← linearCombination_equivMapDomain_eq e L he, ← Finsupp.equivMapDomain_trans,
      Equiv.symm_trans_self, Finsupp.equivMapDomain_refl]
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hs
    exact Finset.image_subset_image (hT.subset s hs')
  · obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hs
    rw [Finset.coe_image, ← linearIndepOn_equiv e]
    have : w ∘ e = L ∘ w := funext he
    rw [this]
    exact (hT.indep s hs').map' (L : V →ₗ[ℝ] V) L.ker
  · obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hs
    rw [span_image_eq_map e L he, span_image_eq_map e L he, hT.span_eq s hs']
  · obtain ⟨c, hc, rfl⟩ := hz
    obtain ⟨s, hs, d, hd, ed⟩ := hT.cover _ ⟨_, isWeights_equivMapDomain_symm e hc, rfl⟩
    refine ⟨s.image e, Finset.mem_image_of_mem _ hs, Finsupp.equivMapDomain e d,
      ⟨fun i => by simpa using hd.nonneg (e.symm i), fun i hi => ?_⟩, ?_⟩
    · rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at hi
      exact Finset.mem_image.2
        ⟨_, hd.support_subset (Finsupp.mem_support_iff.2 hi), e.apply_symm_apply i⟩
    · rw [linearCombination_equivMapDomain_eq e L he, ed, ← hback]
  · intro s hs s' hs' c c' hc hc' hcc
    obtain ⟨s, hs₀, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨s', hs₀', rfl⟩ := Finset.mem_image.1 hs'
    rw [hback c, hback c'] at hcc
    have := hT.unique s hs₀ s' hs₀' _ _ (isWeights_equivMapDomain_symm e hc)
      (isWeights_equivMapDomain_symm e hc') (L.injective hcc)
    ext i
    simpa using DFunLike.congr_fun this (e.symm i)

/-- **Symmetries carry flips.** -/
theorem IsFlip.image {T T' : Finset (Finset ι)} {q : Fin 4 → ι} (h : IsFlip w T T' q) :
    IsFlip w (T.image (Finset.image e)) (T'.image (Finset.image e)) (e ∘ q) := by
  have hold : oldPair (e ∘ q) = (oldPair q).image (Finset.image e) := by
    simp [oldPair, Finset.image_insert]
  have hnew : newPair (e ∘ q) = (newPair q).image (Finset.image e) := by
    simp [newPair, Finset.image_insert]
  refine ⟨e.injective.comp h.injective, hold ▸ Finset.image_subset_image h.old_subset, ?_, ?_⟩
  · rw [hold, hnew, h.eq_union, Finset.image_union,
      Finset.image_sdiff _ _ (Finset.image_injective e.injective)]
  · obtain ⟨α, β, γ, hα, hβ, hγ, hd⟩ := h.ratio
    exact ⟨α, β, γ, hα, hβ, hγ, by simp [he, hd]⟩

/-- **Symmetries carry traces.** -/
theorem faceTrace_image (F : Finset ι) (T : Finset (Finset ι)) :
    faceTrace w (F.image e) (T.image (Finset.image e)) =
      (faceTrace w F T).image (Finset.image e) := by
  ext t
  simp only [faceTrace, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨_, ⟨s, hs, rfl⟩, rfl⟩, hsp⟩
    rw [← Finset.image_inter _ _ e.injective] at hsp ⊢
    rw [span_image_eq_map e L he, span_image_eq_map e L he] at hsp
    exact ⟨s ∩ F, ⟨⟨s, hs, rfl⟩, Submodule.map_injective_of_injective L.injective hsp⟩, rfl⟩
  · rintro ⟨_, ⟨⟨s, hs, rfl⟩, hsp⟩, rfl⟩
    rw [Finset.image_inter _ _ e.injective, ← Finset.image_inter _ _ e.injective]
    refine ⟨⟨_, ⟨s, hs, rfl⟩, (Finset.image_inter _ _ e.injective).symm⟩, ?_⟩
    rw [span_image_eq_map e L he, span_image_eq_map e L he, hsp]

end Filling

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

/-- A moved cell is a cell, with the moved vector. -/
theorem isCellSet_image_smul {A : Finset (CuspSite hΓ g)}
    (hA : Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) A) (γ : S.Γ) :
    Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) (A.image (γ • ·)) ∧
      Filling.centre (cuspSites (hΓ := hΓ) hk h) (A.image (γ • ·)) =
        (cuspSiteAction (hΓ := hΓ) hk h).rep γ
          (Filling.centre (cuspSites (hΓ := hΓ) hk h) A) := by
  obtain ⟨hv, hc⟩ := hA.centre_spec
  have hA' : Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) (A.image (γ • ·)) :=
    ⟨_, isVertex_rep (cuspSiteAction (hΓ := hΓ) hk h) γ hv,
      by rw [contact_rep, hc, Finset.coe_image, Set.image_smul]⟩
  refine ⟨hA', (hA'.eq_centre fun v hv' => ?_).symm⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv'
  rw [(cuspSiteAction (hΓ := hΓ) hk h).value_rep]
  exact hA.value_centre hu

/-- A moved 2-cell is a 2-cell. -/
theorem isTwoCell_image_smul {F : Finset (CuspSite hΓ g)}
    (hF : Filling.IsTwoCell (cuspSites (hΓ := hΓ) hk h) F) (γ : S.Γ) :
    Filling.IsTwoCell (cuspSites (hΓ := hΓ) hk h) (F.image (γ • ·)) := by
  obtain ⟨A, B, hA, hB, hne, rfl, h3⟩ := hF
  exact ⟨_, _, (isCellSet_image_smul h hk hA γ).1, (isCellSet_image_smul h hk hB γ).1,
    fun e => hne (Finset.image_injective (MulAction.injective γ) e),
    (Finset.image_inter _ _ (MulAction.injective γ)).symm,
    by rwa [Finset.card_image_of_injective _ (MulAction.injective γ)]⟩

/-- The group moves 2-cells freely. -/
theorem eq_one_of_image_smul_eq {F : Finset (CuspSite hΓ g)}
    (hF : Filling.IsTwoCell (cuspSites (hΓ := hΓ) hk h) F) {γ : S.Γ}
    (he : F.image (γ • ·) = F) : γ = 1 := by
  obtain ⟨A, B, hA, -, -, rfl, h3⟩ := hF
  obtain ⟨hv, hc⟩ := hA.centre_spec
  refine EpsteinPenner.eq_one_of_smul_eq (cuspSiteAction (hΓ := hΓ) hk h) hv.1
    (A := ((A ∩ B : Finset _) : Set (CuspSite hΓ g))) ?_ ?_ ?_
  · rw [hc, Finset.coe_inter]
    exact inter_subset_left
  · exact Finset.one_lt_card_iff_nontrivial.1 (by omega)
  · rw [← Set.image_smul, ← Finset.coe_image, he]

/-- **Equivariant layouts exist**, over any equivariant quadruple triangulations of the cells. -/
theorem exists_layout (R : Space → Finset (Fin 4 → CuspSite hΓ g))
    (hR : ∀ x, IsVertex (cuspSites (hΓ := hΓ) hk h) x → IsQuadrupleTriangulation h hk x (R x))
    (hmove : ∀ (γ : S.Γ) x, IsVertex (cuspSites (hΓ := hΓ) hk h) x →
      R ((cuspSiteAction (hΓ := hΓ) hk h).rep γ x) = (R x).image fun t => γ • t) :
    ∃ L : Filling.Layout (CuspSite hΓ g), Filling.IsLayout (cuspSites (hΓ := hΓ) hk h) L ∧
      (∀ A, L.tri A = (R (Filling.centre (cuspSites (hΓ := hΓ) hk h) A)).image
        fun t => Finset.univ.image t) ∧
      (∀ γ : S.Γ, ∀ A, Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) A →
        L.tri (A.image (γ • ·)) = (L.tri A).image (Finset.image (γ • ·))) ∧
      ∀ γ : S.Γ, ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hΓ) hk h) F →
        L.below (F.image (γ • ·)) = (L.below F).image (γ • ·) ∧
        L.above (F.image (γ • ·)) = (L.above F).image (γ • ·) ∧
        L.len (F.image (γ • ·)) = L.len F ∧
        (∀ j i, L.flip (F.image (γ • ·)) j i = γ • L.flip F j i) ∧
        ∀ j, L.stage (F.image (γ • ·)) j = (L.stage F j).image (Finset.image (γ • ·)) := by
  set C := cuspSites (hΓ := hΓ) hk h
  set ρ := cuspSiteAction (hΓ := hΓ) hk h
  set tri : Finset (CuspSite hΓ g) → Finset (Finset (CuspSite hΓ g)) := fun A =>
    (R (Filling.centre C A)).image fun t => Finset.univ.image t
  have hL : ∀ γ : S.Γ, ∃ L : Space ≃ₗ[ℝ] Space,
      ∀ v : CuspSite hΓ g, C.site (MulAction.toPerm γ v) = L (C.site v) := fun γ =>
    ⟨LinearEquiv.ofLinearMap (ρ.rep γ) (ρ.rep γ⁻¹)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl),
      fun v => (ρ.rep_site γ v).symm⟩
  have hperm : ∀ γ : S.Γ, ⇑(MulAction.toPerm γ : CuspSite hΓ g ≃ CuspSite hΓ g) = (γ • ·) :=
    fun _ => rfl
  have htri : ∀ A, Filling.IsCellSet C A → Filling.IsConeTriangulation C.site A (tri A) := by
    intro A hA
    obtain ⟨hv, hc⟩ := hA.centre_spec
    have := (hR _ hv).isConeTriangulation hv
    have e : hv.1.finite_contact.toFinset = A := Finset.coe_injective (by simpa using hc)
    rw [e] at this
    exact this
  have htrimove : ∀ γ : S.Γ, ∀ A, Filling.IsCellSet C A →
      tri (A.image (γ • ·)) = (tri A).image (Finset.image (γ • ·)) := fun γ A hA => by
    simp only [tri]
    rw [(isCellSet_image_smul h hk hA γ).2, hmove γ _ hA.centre_spec.1, Finset.image_image,
      Finset.image_image]
    refine Finset.image_congr fun t _ => ?_
    show Finset.univ.image (γ • t) = (Finset.univ.image t).image (γ • ·)
    rw [Finset.image_image]
    rfl
  let act : S.Γ → Finset (CuspSite hΓ g) × Finset (CuspSite hΓ g) × ℕ ×
      (ℕ → Fin 4 → CuspSite hΓ g) × (ℕ → Finset (Finset (CuspSite hΓ g))) →
      Finset (CuspSite hΓ g) × Finset (CuspSite hΓ g) × ℕ ×
      (ℕ → Fin 4 → CuspSite hΓ g) × (ℕ → Finset (Finset (CuspSite hΓ g))) :=
    fun γ d => (d.1.image (γ • ·), d.2.1.image (γ • ·), d.2.2.1,
      fun j i => γ • d.2.2.2.1 j i, fun j => (d.2.2.2.2 j).image (Finset.image (γ • ·)))
  let _ : MulAction S.Γ (Finset (CuspSite hΓ g)) :=
    { smul := fun γ F => F.image (γ • ·)
      one_smul := fun F => show F.image _ = F by simp
      mul_smul := fun γ δ F => show F.image _ = (F.image _).image _ by
        simp [Finset.image_image, Function.comp_def, mul_smul] }
  have : Nonempty (Finset (CuspSite hΓ g) × Finset (CuspSite hΓ g) × ℕ ×
      (ℕ → Fin 4 → CuspSite hΓ g) × (ℕ → Finset (Finset (CuspSite hΓ g)))) :=
    ⟨(∅, ∅, 0, fun _ _ => Orbit.of 1 ⟨0, hk⟩, fun _ => ∅)⟩
  obtain ⟨f, hfmove, hf⟩ := Filling.exists_equivariant_choice
    (D := {F | Filling.IsTwoCell C F})
    (fun γ F hF => isTwoCell_image_smul h hk hF γ)
    (fun γ F hF he => eq_one_of_image_smul_eq h hk hF he)
    act
    (fun γ δ d => by simp [act, Finset.image_image, Function.comp_def, mul_smul])
    (fun F d => Filling.IsCellSet C d.1 ∧ Filling.IsCellSet C d.2.1 ∧ d.1 ≠ d.2.1 ∧
      d.1 ∩ d.2.1 = F ∧
      (∀ j ≤ d.2.2.1, Filling.IsConeTriangulation C.site F (d.2.2.2.2 j)) ∧
      (∀ j < d.2.2.1, Filling.IsFlip C.site (d.2.2.2.2 j) (d.2.2.2.2 (j + 1)) (d.2.2.2.1 j)) ∧
      d.2.2.2.2 0 = Filling.faceTrace C.site F (tri d.1) ∧
      d.2.2.2.2 d.2.2.1 = Filling.faceTrace C.site F (tri d.2.1))
    (fun γ F _ ⟨A, B, n, q, T⟩ ⟨hA, hB, hne, hAB, hT, hq, h0, hn⟩ => by
      obtain ⟨L, hLγ⟩ := hL γ
      show _ ∧ _ ∧ A.image (γ • ·) ≠ B.image (γ • ·) ∧
        A.image (γ • ·) ∩ B.image (γ • ·) = F.image (γ • ·) ∧ _
      refine ⟨(isCellSet_image_smul h hk hA γ).1, (isCellSet_image_smul h hk hB γ).1,
        fun e => hne (Finset.image_injective (MulAction.injective γ) e), ?_, fun j hj => ?_,
        fun j hj => ?_, ?_, ?_⟩
      · rw [← Finset.image_inter _ _ (MulAction.injective γ), hAB]
      · exact (hT j hj).image (MulAction.toPerm γ) L hLγ
      · exact (hq j hj).image (MulAction.toPerm γ) L hLγ
      · show (T 0).image _ = Filling.faceTrace C.site (F.image (γ • ·)) (tri (A.image (γ • ·)))
        rw [show T 0 = Filling.faceTrace C.site F (tri A) from h0, htrimove γ A ‹_›]
        exact (Filling.faceTrace_image (MulAction.toPerm γ) L hLγ F (tri A)).symm
      · show (T n).image _ = Filling.faceTrace C.site (F.image (γ • ·)) (tri (B.image (γ • ·)))
        rw [show T n = Filling.faceTrace C.site F (tri B) from hn, htrimove γ B ‹_›]
        exact (Filling.faceTrace_image (MulAction.toPerm γ) L hLγ F (tri B)).symm)
    (fun F hF => by
      obtain ⟨A, B, hA, hB, hne, rfl, h3⟩ := hF
      obtain ⟨n, q, T, hT, hq, h0, hn⟩ := exists_flips h hk hA hB hne h3
        (hR _ hA.centre_spec.1) (hR _ hB.centre_spec.1)
      exact ⟨(A, B, n, q, T), hA, hB, hne, rfl, hT, hq, h0, hn⟩)
  refine ⟨⟨tri, fun F => (f F).1, fun F => (f F).2.1, fun F => (f F).2.2.1,
    fun F => (f F).2.2.2.1, fun F => (f F).2.2.2.2⟩,
    ⟨quad_site_cuspSites h hk, htri,
      fun F hF => ⟨(hf F hF).1, (hf F hF).2.1, (hf F hF).2.2.1, (hf F hF).2.2.2.1⟩,
      fun F hF => (hf F hF).2.2.2.2.1, fun F hF => (hf F hF).2.2.2.2.2.1,
      fun F hF => (hf F hF).2.2.2.2.2.2.1, fun F hF => (hf F hF).2.2.2.2.2.2.2⟩,
    fun _ => rfl, htrimove, fun γ F hF => ?_⟩
  have e : f (F.image (γ • ·)) = act γ (f F) := hfmove γ F hF
  show (f (F.image (γ • ·))).1 = _ ∧ (f (F.image (γ • ·))).2.1 = _ ∧
    (f (F.image (γ • ·))).2.2.1 = _ ∧ (∀ j i, (f (F.image (γ • ·))).2.2.2.1 j i = _) ∧
    ∀ j, (f (F.image (γ • ·))).2.2.2.2 j = _
  rw [e]
  exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩

end SpineCalculus
