import Canon.Other.Proofs.Lemmas.Manifold.BoundarylessTarget
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Canon.Other.Proofs.Manifold.Orientation

/-!
# Adding linear increments to a map along its middle

A map `G (p, w)` of parameters and of normal coordinates may be changed, in charts and near
`w = 0`, so that its middle stays and its derivative in `w` grows by prescribed tangent vectors.
No compactness is needed: the result is smooth on an open set containing the middle, and it is
unchanged wherever the increments vanish.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type*}
      [Fintype ι]

omit [BoundarylessManifold I M] [IsManifold I ∞ M] in
/-- The slices of a map that is smooth near the middle are differentiable at the middle. -/
lemma mdifferentiableAt_slice {O : Set (P × (ι → ℝ))} (hO : IsOpen O) {G : P × (ι → ℝ) → M}
    (hG : ContMDiffOn 𝓘(ℝ, P × (ι → ℝ)) I ∞ G O) {p : P} {w : ι → ℝ} (hp : (p, w) ∈ O) :
    MDifferentiableAt 𝓘(ℝ, ι → ℝ) I (fun w => G (p, w)) w :=
  ((hG.contMDiffAt (hO.mem_nhds hp)).comp w
    (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt (by simp)

/-- One chart: the derivative across the middle grows by `β` times the given vectors. -/
theorem exists_add_linear_step {O : Set (P × (ι → ℝ))} (hO : IsOpen O) (h0 : ∀ p, (p, 0) ∈ O)
    {G : P × (ι → ℝ) → M} (hG : ContMDiffOn 𝓘(ℝ, P × (ι → ℝ)) I ∞ G O) {a : P}
    (hper : ∀ p w, G (p + a, w) = G (p, w)) {R : ι → P → TangentBundle I M}
    (hR : ∀ i, ContMDiff 𝓘(ℝ, P) I.tangent ∞ (R i)) (hRper : ∀ i p, R i (p + a) = R i p)
    (hRp : ∀ i p, (R i p).proj = G (p, 0)) {β : P → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβper : ∀ p, β (p + a) = β p) {x : M}
    (hsrc : ∀ p ∈ tsupport β, G (p, 0) ∈ (extChartAt I x).source) :
    ∃ (O' : Set (P × (ι → ℝ))) (G' : P × (ι → ℝ) → M), IsOpen O' ∧ (∀ p, (p, 0) ∈ O') ∧
      ContMDiffOn 𝓘(ℝ, P × (ι → ℝ)) I ∞ G' O' ∧ (∀ p w, G' (p + a, w) = G' (p, w)) ∧
      (∀ p, G' (p, 0) = G (p, 0)) ∧
      (∀ p w, (∀ i, ((R i p).2 : E) = 0) → G' (p, w) = G (p, w)) ∧
      ∀ p w, differential 𝓘(ℝ, ι → ℝ) I (fun w => G' (p, w)) 0 w =
        differential 𝓘(ℝ, ι → ℝ) I (fun w => G (p, w)) 0 w + β p • ∑ i, w i • ((R i p).2 : E) := by
  classical
  set φ := extChartAt I x
  set c : ι → P → E := fun i p => (tangentCoord I x (R i p)).2
  set l : P × (ι → ℝ) → E := fun z => β z.1 • ∑ i, z.2 i • c i z.1
  set G' : P × (ι → ℝ) → M := fun z => if l z = 0 then G z else φ.symm (φ (G z) + l z)
  have hmid : Continuous fun p => G (p, 0) := continuous_iff_continuousAt.2 fun p =>
    ((hG.continuousOn.continuousAt (hO.mem_nhds (h0 p))).comp
      (f := fun p : P => (p, (0 : ι → ℝ))) (by fun_prop : Continuous _).continuousAt)
  set A : Set (P × (ι → ℝ)) := O ∩ Prod.fst ⁻¹' (tsupport β)ᶜ
  set B₁ : Set (P × (ι → ℝ)) :=
    O ∩ G ⁻¹' φ.source ∩ Prod.fst ⁻¹' ((fun p => G (p, 0)) ⁻¹' φ.source)
  have hs : IsOpen φ.source := isOpen_extChartAt_source x
  have hB₁ : IsOpen B₁ := (hG.continuousOn.isOpen_inter_preimage hO hs).inter
    ((hs.preimage hmid).preimage continuous_fst)
  have hc : ∀ i, ContMDiffOn 𝓘(ℝ, P × (ι → ℝ)) 𝓘(ℝ, E) ∞ (fun z => c i z.1) B₁ := fun i => by
    have h₁ : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E × E) ∞ (fun p => tangentCoord I x (R i p))
        ((fun p => G (p, 0)) ⁻¹' φ.source) :=
      (contMDiffOn_tangentCoord x).comp (hR i).contMDiffOn fun p hp => by
        simpa [φ, hRp] using hp
    exact ((contDiff_snd.contMDiff (n := ∞)).comp_contMDiffOn h₁).comp
      contDiff_fst.contMDiff.contMDiffOn fun z hz => hz.2
  have hl : ContMDiffOn 𝓘(ℝ, P × (ι → ℝ)) 𝓘(ℝ, E) ∞ l B₁ :=
    (hβ.comp contDiff_fst).contMDiff.contMDiffOn.smul (contMDiffOn_finsetSum fun i _ =>
      ((contDiff_apply ℝ ℝ i).comp contDiff_snd).contMDiff.contMDiffOn.smul (hc i))
  have hφG : ContMDiffOn 𝓘(ℝ, P × (ι → ℝ)) 𝓘(ℝ, E) ∞ (fun z => φ (G z) + l z) B₁ :=
    ((contMDiffOn_extChartAt (n := ∞)).comp (hG.mono fun z hz => hz.1.1) fun z hz => by
      simpa [φ, extChartAt_source] using hz.1.2).add hl
  set B : Set (P × (ι → ℝ)) := B₁ ∩ (fun z => φ (G z) + l z) ⁻¹' φ.target
  have hB : IsOpen B := hφG.continuousOn.isOpen_inter_preimage hB₁
      (isOpen_extChartAt_target_of_boundaryless x)
  have hl0 : ∀ p, l (p, 0) = 0 := fun p => by simp [l]
  have hlβ : ∀ p w, β p = 0 → l (p, w) = 0 := fun p w h => by simp [l, h]
  have hGB : ∀ z ∈ B₁, G' z = φ.symm (φ (G z) + l z) := fun z hz => by
    by_cases h : l z = 0
    · simp only [G', if_pos h, h, add_zero]
      exact (φ.left_inv hz.1.2).symm
    · simp only [G', if_neg h]
  have hB0 : ∀ p ∈ tsupport β, (p, (0 : ι → ℝ)) ∈ B := fun p hp =>
    ⟨⟨⟨h0 p, hsrc p hp⟩, hsrc p hp⟩, by
      show φ (G (p, 0)) + l (p, 0) ∈ φ.target
      rw [hl0, add_zero]
      exact φ.map_source (hsrc p hp)⟩
  refine ⟨A ∪ B, G', (hO.inter ((isClosed_tsupport β).isOpen_compl.preimage continuous_fst)).union
    hB, fun p => ?_, ?_, fun p w => ?_, fun p => ?_, fun p w h => ?_, fun p w => ?_⟩
  · by_cases hp : p ∈ tsupport β
    exacts [Or.inr (hB0 p hp), Or.inl ⟨h0 p, hp⟩]
  · refine ContMDiffOn.union_of_isOpen ?_ ?_
      (hO.inter ((isClosed_tsupport β).isOpen_compl.preimage continuous_fst)) hB
    · exact (hG.mono inter_subset_left).congr fun z hz => if_pos (hlβ z.1 z.2
        (image_eq_zero_of_notMem_tsupport hz.2))
    · refine (((contMDiffOn_extChartAt_symm (n := ∞) x).comp (hφG.mono inter_subset_left)
        fun z hz => hz.2)).congr fun z hz => hGB z hz.1
  · simp only [G', l, c, hper, hRper, hβper]
  · exact if_pos (hl0 p)
  · refine if_pos ?_
    have hz : ∀ i, c i p = 0 := fun i => by
      show mfderiv I 𝓘(ℝ, E) φ (R i p).proj (R i p).2 = 0
      rw [show (R i p).2 = (0 : TangentSpace I (R i p).proj) from h i]
      exact ContinuousLinearMap.map_zero _
    simp [l, hz]
  · by_cases hβp : β p = 0
    · have e : (fun w => G' (p, w)) = fun w => G (p, w) := funext fun w => if_pos (hlβ p w hβp)
      rw [e, hβp, zero_smul, add_zero]
    · have hp : p ∈ tsupport β := subset_tsupport β hβp
      have hpB := hB0 p hp
      have hG0 : G' (p, 0) = G (p, 0) := if_pos (hl0 p)
      have hs0 : G (p, 0) ∈ φ.source := hsrc p hp
      have hd := mdifferentiableAt_slice hO hG (h0 p)
      have hd' : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I (fun w => G' (p, w)) 0 := by
        refine mdifferentiableAt_slice hB ?_ hpB
        exact ((contMDiffOn_extChartAt_symm (n := ∞) x).comp (hφG.mono inter_subset_left)
          fun z hz => hz.2).congr fun z hz => hGB z hz.1
      let D : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) φ (G (p, 0))
      let D₁ : (ι → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, ι → ℝ) I (fun w => G (p, w)) 0
      let D₂ : (ι → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, ι → ℝ) I (fun w => G' (p, w)) 0
      let L : (ι → ℝ) →L[ℝ] E :=
        β p • ∑ i, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (c i p)
      have hφd : ∀ y ∈ φ.source, MDifferentiableAt I 𝓘(ℝ, E) φ y := fun y hy =>
        mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hy)
      have h₁ : HasFDerivAt (fun w => φ (G (p, w))) (D.comp D₁) 0 :=
        hasMFDerivAt_iff_hasFDerivAt.1
          ((hφd _ hs0).hasMFDerivAt.comp (f := fun w => G (p, w)) (0 : ι → ℝ) hd.hasMFDerivAt)
      have hd'' := (hφd (G' (p, 0)) (by rwa [hG0])).hasMFDerivAt.comp
        (f := fun w => G' (p, w)) (0 : ι → ℝ) hd'.hasMFDerivAt
      rw [hG0] at hd''
      have h₂ : HasFDerivAt (fun w => φ (G' (p, w))) (D.comp D₂) 0 :=
        hasMFDerivAt_iff_hasFDerivAt.1 hd''
      have h₃ : HasFDerivAt (fun w => φ (G' (p, w))) (D.comp D₁ + L) 0 := by
        refine (h₁.add L.hasFDerivAt).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually_mem
          (hB.mem_nhds hpB)] with w hw
        show φ (G' (p, w)) = φ (G (p, w)) + L w
        have e : G' (p, w) = φ.symm (φ (G (p, w)) + l (p, w)) := hGB (p, w) hw.1
        have hw₂ : φ (G (p, w)) + l (p, w) ∈ φ.target := hw.2
        rw [e, φ.right_inv hw₂]
        simp [L, l]
      let r : ι → E := fun i => (R i p).2
      have hc' : ∀ i, c i p = D (r i) := fun i => by
        show mfderiv I 𝓘(ℝ, E) φ (R i p).proj (R i p).2 = _
        rw [hRp]
        rfl
      refine (injective_mfderiv_extChartAt (I := I) hs0 :) (a₁ := D₂ w)
        (a₂ := D₁ w + β p • ∑ i, w i • ((R i p).2 : E)) ?_
      show D (D₂ w) = D (D₁ w + β p • ∑ i, w i • r i)
      have := DFunLike.congr_fun (h₂.unique h₃) w
      rw [map_add, map_smul, map_sum]
      simpa [L, hc', map_smul] using this

/-- Finitely many charts: the derivative across the middle grows by `∑ β` times the vectors. -/
theorem exists_add_linear {O : Set (P × (ι → ℝ))} (hO : IsOpen O) (h0 : ∀ p, (p, 0) ∈ O)
    {G : P × (ι → ℝ) → M} (hG : ContMDiffOn 𝓘(ℝ, P × (ι → ℝ)) I ∞ G O) {a : P}
    (hper : ∀ p w, G (p + a, w) = G (p, w)) {R : ι → P → TangentBundle I M}
    (hR : ∀ i, ContMDiff 𝓘(ℝ, P) I.tangent ∞ (R i)) (hRper : ∀ i p, R i (p + a) = R i p)
    (hRp : ∀ i p, (R i p).proj = G (p, 0)) {κ : Type*} (S : Finset κ) {β : κ → P → ℝ}
    (hβ : ∀ m, ContDiff ℝ ∞ (β m)) (hβper : ∀ m p, β m (p + a) = β m p) {x : κ → M}
    (hsrc : ∀ m, ∀ p ∈ tsupport (β m), G (p, 0) ∈ (extChartAt I (x m)).source) :
    ∃ (O' : Set (P × (ι → ℝ))) (G' : P × (ι → ℝ) → M), IsOpen O' ∧ (∀ p, (p, 0) ∈ O') ∧
      ContMDiffOn 𝓘(ℝ, P × (ι → ℝ)) I ∞ G' O' ∧ (∀ p w, G' (p + a, w) = G' (p, w)) ∧
      (∀ p, G' (p, 0) = G (p, 0)) ∧
      (∀ p w, (∀ i, ((R i p).2 : E) = 0) → G' (p, w) = G (p, w)) ∧
      ∀ p w, differential 𝓘(ℝ, ι → ℝ) I (fun w => G' (p, w)) 0 w =
        differential 𝓘(ℝ, ι → ℝ) I (fun w => G (p, w)) 0 w +
          (∑ m ∈ S, β m p) • ∑ i, w i • ((R i p).2 : E) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨O, G, hO, h0, hG, hper, fun _ => rfl, fun _ _ _ => rfl, fun p w => by simp⟩
  | insert m S hm ih =>
    obtain ⟨O₁, G₁, hO₁, h0₁, hG₁, hper₁, hmid₁, hfix₁, hd₁⟩ := ih
    obtain ⟨O₂, G₂, hO₂, h0₂, hG₂, hper₂, hmid₂, hfix₂, hd₂⟩ :=
      exists_add_linear_step hO₁ h0₁ hG₁ hper₁ hR hRper
        (fun i p => (hRp i p).trans (hmid₁ p).symm) (hβ m) (hβper m)
        (x := x m) fun p hp => by rw [hmid₁]; exact hsrc m p hp
    refine ⟨O₂, G₂, hO₂, h0₂, hG₂, hper₂, fun p => (hmid₂ p).trans (hmid₁ p),
      fun p w h => (hfix₂ p w h).trans (hfix₁ p w h), fun p w => ?_⟩
    have e := hd₂ p w
    rw [hd₁ p w] at e
    refine e.trans ?_
    rw [Finset.sum_insert hm, add_smul, add_assoc, add_comm (β m p • _)]

end Canon.Skein

end
