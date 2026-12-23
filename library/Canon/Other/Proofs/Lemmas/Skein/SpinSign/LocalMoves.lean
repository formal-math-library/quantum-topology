import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.ModelCircle
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.ModelMirror
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.Replace
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Mathlib.Analysis.Convex.Contractible

/-!
# Spin signs under the local moves

Cut-out functions of two local models that agree outside the inner cube are carried into the
manifold by the chart of the move, where they change the spin signs by the parity of the jumps of
their roots along the framing.
-/

noncomputable section

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {K : Set (TangentBundle I M)}
  {S S' : Set (EuclideanSpace ℝ (Fin 3))} {L L' : FramedLink I M}
  {f g : EuclideanSpace ℝ (Fin 3) → ℂ} {q r : EuclideanSpace ℝ (Fin 3) → Circle}
  {P P' : Finset (EuclideanSpace ℝ (Fin 3))}

/-- The closed cube of half side `49/50` without its interior. -/
def modelShell : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (∀ i, |p i| ≤ 49 / 50) ∧ ¬∀ i, |p i| < 49 / 50}

lemma isCompact_closedCube (c : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| ≤ c} := by
  have he : {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| ≤ c} =
      (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' (univ.pi fun _ => Icc (-c) c) := by
    ext p
    simp [abs_le, Pi.le_def, forall_and]
  rw [he]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun _ => isCompact_Icc)

lemma isOpen_openCube (c : ℝ) : IsOpen {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| < c} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

lemma convex_modelBox : Convex ℝ modelBox := by
  have he : modelBox =
      (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap ⁻¹' (univ.pi fun _ => Ioo (-1) 1) := by
    ext p
    simp [modelBox, abs_lt]
  rw [he]
  exact (convex_pi fun _ _ => convex_Ioo _ _).linear_preimage _

omit [T2Space M] in
/-- In the image of the cube a link that agrees with a model is the model. -/
lemma mem_image_iff_of_agreesWith (hφ : IsPositiveEmbedding o φ) (hL : AgreesWith φ K S L)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ modelBox) : φ x ∈ L.image ↔ x ∈ S := by
  rw [image_of_agreesWith hL]
  refine ⟨fun h => h.elim (fun h => (hL.1.notMem_of_mem_left h ⟨x, hx, rfl⟩).elim) ?_,
    fun h => Or.inr ⟨x, ⟨h, hx⟩, rfl⟩⟩
  rintro ⟨y, hy, he⟩
  exact hφ.1.injective he ▸ hy.1

omit [T2Space M] [FiniteDimensional ℝ E] in
lemma exists_of_mem_support_of_agreesWith (hL : AgreesWith φ K S L) {p : TangentBundle I M}
    (hp : p ∈ L.support) (hb : p.proj ∈ φ '' modelBox) :
    ∃ x ∈ S ∩ modelBox, tangentMap (𝓡 3) I φ ⟨x, vertical⟩ = p := by
  rw [hL.2] at hp
  exact hp.resolve_left fun h => hL.1.notMem_of_mem_left ⟨p, h, rfl⟩ hb

omit [T2Space M] in
/-- The derivative of a function carried into the manifold. -/
lemma differential_comp_invFun (hφ : IsPositiveEmbedding o φ)
    (hf : ContDiff ℝ 1 f) (x v : EuclideanSpace ℝ (Fin 3)) :
    differential I 𝓘(ℝ, ℂ) (f ∘ invFun φ) (φ x) (mfderiv (𝓡 3) I φ x v) = fderiv ℝ f x v := by
  have hψ := contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv x)
  have hF : MDifferentiableAt I 𝓘(ℝ, ℂ) (f ∘ invFun φ) (φ x) :=
    ((hf.contMDiff.contMDiffAt).comp (φ x) (hψ.of_le (by simp))).mdifferentiableAt one_ne_zero
  have h := mfderiv_comp x hF ((hφ.2.1 x).mdifferentiableAt (by simp))
  rw [comp_assoc, invFun_comp hφ.1.injective, comp_id, mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).symm

omit [T2Space M] in
lemma IsModelCut.isCutOut (hf : IsModelCut S f q P) (hφ : IsPositiveEmbedding o φ)
    (hL : AgreesWith φ K S L) : IsCutOut L (φ '' modelBox) (f ∘ invFun φ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact (hf.contDiff.contMDiff.contMDiffAt.comp (φ x)
      ((contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv x)).of_le (by simp))).contMDiffWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    rw [comp_apply, leftInverse_invFun hφ.1.injective x, hf.eq_zero_iff x hx,
      mem_image_iff_of_agreesWith hφ hL hx]
  · rintro _ ⟨x, hx, rfl⟩ hxL w
    obtain ⟨v, hv⟩ := hf.surjective x hx ((mem_image_iff_of_agreesWith hφ hL hx).1 hxL) w
    exact ⟨_, (differential_comp_invFun hφ hf.contDiff x v).trans hv⟩

lemma IsModelCut.subset_modelBox (hf : IsModelCut S f q P) :
    (P : Set (EuclideanSpace ℝ (Fin 3))) ⊆ S ∩ modelBox := fun _ hp =>
  ⟨(hf.subset hp).1, fun i => ((hf.subset hp).2 i).trans_lt (by norm_num)⟩

omit [T2Space M] in
open Classical in
lemma IsModelCut.isFramingRoot (hf : IsModelCut S f q P) (hφ : IsPositiveEmbedding o φ)
    (hL : AgreesWith φ K S L) :
    IsFramingRoot L (φ '' modelBox) (f ∘ invFun φ) (q ∘ invFun φ) (P.image φ) := by
  have hinv := leftInverse_invFun hφ.1.injective
  have hB : IsOpen (φ '' modelBox) := hφ.1.isOpenMap _ isOpen_modelBox
  refine ⟨fun z hz => ?_, fun p hp hb => ?_, ?_, fun z hz b hb => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    have hx' := hf.subset_modelBox (Finset.mem_coe.2 hx)
    exact ⟨(mem_image_iff_of_agreesWith hφ hL hx'.2).2 hx'.1, x, hx'.2, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := exists_of_mem_support_of_agreesWith hL hp hb
    show q (invFun φ (φ x)) ^ 2 =
      direction (differential I 𝓘(ℝ, ℂ) (f ∘ invFun φ) (φ x) (mfderiv (𝓡 3) I φ x vertical))
    rw [hinv x, differential_comp_invFun hφ hf.contDiff, hf.sq x hx.2 hx.1]
  · rintro _ ⟨hzL, x, hx, rfl⟩ hzP
    have hψ : ContinuousAt (invFun φ) (φ x) :=
      (contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv x)).continuousAt
    rw [← continuousWithinAt_inter (hB.mem_nhds ⟨x, hx, rfl⟩)]
    refine ContinuousWithinAt.comp (t := S) ?_ hψ.continuousWithinAt ?_
    · rw [hinv x]
      exact hf.continuousWithinAt x hx ((mem_image_iff_of_agreesWith hφ hL hx).1 hzL)
        fun h => hzP (Finset.mem_image_of_mem φ h)
    · rintro _ ⟨hy, y, hyb, rfl⟩
      rw [hinv y]
      exact (mem_image_iff_of_agreesWith hφ hL hyb).1 hy
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    have hxb := (hf.subset_modelBox (Finset.mem_coe.2 hx)).2
    refine hf.not_tendsto x hx b ((hb.comp (f := φ) ?_).congr fun y => by simp [hinv y])
    refine tendsto_nhdsWithin_iff.2 ⟨hφ.1.continuous.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_modelBox.mem_nhds hxb)] with y hy hyb
    exact ⟨(mem_image_iff_of_agreesWith hφ hL hyb).2 hy.1, fun h => hy.2 (hφ.1.injective h)⟩

open Classical in
/-- Links that agree with two models change the spin signs by the parity of the jumps of the
roots of cut-out functions of the models that agree outside the inner cube. -/
theorem spinSigns_eq_of_modelCut (hE : Module.finrank ℝ E = 3) (hφ : IsPositiveEmbedding o φ)
    (hL : AgreesWith φ K S L) (hL' : AgreesWith φ K S' L') (hf : IsModelCut S f q P)
    (hg : IsModelCut S' g r P') (hfg : EqOn f g (modelBox \ innerCube))
    (hqr : EqOn q r ((S ∩ modelBox) \ innerCube)) (hfin : (S ∩ modelShell).Finite) :
    spinSigns L' = (fun s : ℤˣ => (-1) ^ (P.card + P'.card) * s) '' spinSigns L := by
  have hinv := leftInverse_invFun hφ.1.injective
  let B : Opens M := ⟨φ '' modelBox, hφ.1.isOpenMap _ isOpen_modelBox⟩
  have : ContractibleSpace modelBox :=
    convex_modelBox.contractibleSpace ⟨0, fun i => by simp⟩
  let e : modelBox ≃ₜ (φ '' modelBox : Set M) := hφ.1.isEmbedding.homeomorphImage modelBox
  have : ContractibleSpace B := e.symm.contractibleSpace
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners I
  have : LocallyPathConnectedSpace B := B.isOpen.locallyPathConnectedSpace
  set U₀ := {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| < 49 / 50}
  set C₀ := {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| ≤ 49 / 50}
  have hsub : U₀ ⊆ C₀ := fun p hp i => (hp i).le
  have hcl : closure (φ '' U₀) ⊆ φ '' C₀ :=
    closure_minimal (image_mono hsub) ((isCompact_closedCube _).image hφ.1.continuous).isClosed
  have hsame : ∀ x ∈ modelBox \ innerCube, x ∈ S ↔ x ∈ S' := fun x hx => by
    rw [← hf.eq_zero_iff x hx.1, ← hg.eq_zero_iff x hx.1, hfg hx]
  have hU : IsOpen (φ '' U₀) := hφ.1.isOpenMap _ (isOpen_openCube _)
  have key := spinSigns_eq_of_cutOut (B := B) (L := L) (L' := L') (K := φ '' innerCube)
    (U := φ '' U₀) hE ((isCompact_closedCube _).image hφ.1.continuous).isClosed hU
    (image_mono fun p hp i => (hp i).trans_lt (by norm_num))
    (hcl.trans (image_mono fun p hp i => (hp i).trans_lt (by norm_num)))
    ((hfin.image φ).subset ?_) ?_ (hf.isCutOut hφ hL) (hg.isCutOut hφ hL') ?_
    (hf.isFramingRoot hφ hL) (hg.isFramingRoot hφ hL') ?_ ?_ ?_
  · rwa [Finset.card_image_of_injective _ hφ.1.injective,
      Finset.card_image_of_injective _ hφ.1.injective] at key
  · rintro z ⟨hz, hzL⟩
    rw [hU.frontier_eq] at hz
    obtain ⟨x, hx, rfl⟩ := hcl hz.1
    exact ⟨x, ⟨(mem_image_iff_of_agreesWith hφ hL fun i => (hx i).trans_lt (by norm_num)).1 hzL,
      hx, fun h => hz.2 ⟨x, h, rfl⟩⟩, rfl⟩
  · intro p hp
    rw [hL.2, hL'.2]
    refine or_congr_right (show p ∈ localPiece φ S ↔ p ∈ localPiece φ S' from ?_)
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, ⟨?_, hx.2⟩, rfl⟩
    · exact (hsame x ⟨hx.2, fun h => hp ⟨x, h, rfl⟩⟩).1 hx.1
    · exact (hsame x ⟨hx.2, fun h => hp ⟨x, h, rfl⟩⟩).2 hx.1
  · rintro _ ⟨⟨x, hx, rfl⟩, hxK⟩
    simp only [comp_apply, hinv x]
    exact hfg ⟨hx, fun h => hxK ⟨x, h, rfl⟩⟩
  · rintro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact ⟨x, (hf.subset (Finset.mem_coe.2 hx)).2, rfl⟩
  · rintro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact ⟨x, (hg.subset (Finset.mem_coe.2 hx)).2, rfl⟩
  · rintro _ ⟨⟨hzL, x, hx, rfl⟩, hxK⟩
    simp only [comp_apply, hinv x]
    exact hqr ⟨⟨(mem_image_iff_of_agreesWith hφ hL hx).1 hzL, hx⟩, fun h => hxK ⟨x, h, rfl⟩⟩

/-- A crossing meets the outer shell in finitely many points. -/
lemma finite_crossingModel_inter_modelShell : (crossingModel ∩ modelShell).Finite := by
  refine Set.Finite.subset (((({49 / 50, -(49 / 50)} : Set ℝ).toFinite).image
    fun x => modelPoint x 0 0).union ((({49 / 50, -(49 / 50)} : Set ℝ).toFinite).image
    fun y => modelPoint 0 y 0)) ?_
  rintro p ⟨hp, hle, hnot⟩
  obtain ⟨i, hi⟩ := not_forall.1 hnot
  have hi' : |p i| = 49 / 50 := (hle i).antisymm (not_lt.1 hi)
  rcases hp with ⟨h1, h2⟩ | ⟨h0, h2⟩
  · have hb := bend_le (p 0 ^ 2)
    have hb' := bend_nonneg (p 0 ^ 2)
    fin_cases i <;> simp only [] at hi'
    · have h20 : p 2 = 0 := h2.trans (bend_eq_zero (by
        have := congrArg (· ^ 2) hi'; simp only [sq_abs] at this; simp at this ⊢; linarith))
      refine Or.inl ⟨p 0, ?_, (eq_modelPoint_iff.2 ⟨rfl, h1, h20⟩).symm⟩
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 49 / 50) |>.1 hi' with e | e <;> simp_all
    · simp [h1] at hi'; norm_num at hi'
    · exfalso
      simp at hi'
      rw [h2, abs_of_nonneg hb'] at hi'
      linarith
  · fin_cases i <;> simp only [] at hi'
    · simp [h0] at hi'; norm_num at hi'
    · refine Or.inr ⟨p 1, ?_, (eq_modelPoint_iff.2 ⟨h0, rfl, h2⟩).symm⟩
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 49 / 50) |>.1 hi' with e | e <;> simp_all
    · simp [h2] at hi'; norm_num at hi'

/-- At a Kauffman triple the spin signs of both smoothings are those of the crossing negated. -/
theorem spinSigns_kauffmanTriple {LA LB : FramedLink I M} (hE : Module.finrank ℝ E = 3)
    (h : IsKauffmanTriple o L LA LB) :
    spinSigns LA = Neg.neg '' spinSigns L ∧ spinSigns LB = Neg.neg '' spinSigns L := by
  classical
  obtain ⟨φ, K, hφ, hL, hA, hB⟩ := h
  obtain ⟨f, g, q, r, hf, hg, hfg, hqr⟩ := exists_modelCut_crossing_smoothingA
  obtain ⟨f', g', q', r', hf', hg', hfg', hqr'⟩ := exists_modelCut_crossing_smoothingB
  refine ⟨?_, ?_⟩
  · rw [spinSigns_eq_of_modelCut hE hφ hL hA hf hg hfg hqr finite_crossingModel_inter_modelShell]
    simp
  · rw [spinSigns_eq_of_modelCut hE hφ hL hB hf' hg' hfg' hqr'
      finite_crossingModel_inter_modelShell]
    simp

/-- A trivial circle does not change the spin signs. -/
theorem spinSigns_trivialCircle (hE : Module.finrank ℝ E = 3)
    (h : IsTrivialCircleExtension o L L') : spinSigns L' = spinSigns L := by
  classical
  obtain ⟨φ, hφ, hdisj, hsupp⟩ := h
  obtain ⟨f, g, q, r, hf, hg, hfg⟩ := exists_modelCut_unknot
  have hL : AgreesWith φ L.support ∅ L := ⟨hdisj, by simp [localPiece]⟩
  rw [spinSigns_eq_of_modelCut hE hφ hL ⟨hdisj, hsupp⟩ hf hg hfg
    (fun x hx => absurd hx.1.1 (notMem_empty x)) (by simp)]
  simp

end Canon.Skein
