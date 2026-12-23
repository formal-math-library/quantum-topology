import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscClosure

/-!
# The half turns of closures

Links that agree outside a disc and have the same spokes turn by the same amount outside it. So
their half turns differ as much as those of their closures by one inverted part do.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon

open Skein

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FibreWindow

variable {W : FibreWindow I o p} {c r : ℝ} {v : ℝ × ℝ} {Θ : Set (ℝ × ℝ)}
  {L₀ : FramedLink J M}

/-- The part of a link outside the closed disc contributes a number of half turns that only
depends on the link there: the half turns are this number and those of the part over the disc in
the coordinates of the window. -/
theorem exists_halfTurns_eq_add (hp : IsLineFibred I J p) (w : TurnForms o) (hr : r ^ 2 < 1)
    (h₀ : W.IsTransverseToRim L₀) (him₀ : ∀ i t, L₀.shadowVelocity I p i t ≠ 0) :
    ∃ K : ℝ, ∀ (T : FramedLink J M), (∀ i t, T.shadowVelocity I p i t ≠ 0) →
      W.AgreesOutside r L₀ T → W.HasSpokes c Θ T →
      ∀ {α β : Type} [Fintype α] [Fintype β] {P : α ⊕ β → ℝ → TangentBundle (𝓡 3) E3}
        {len : α ⊕ β → ℝ} {θ : α × Bool → ℝ × ℝ}, IsSpokedFamily (W.discPart T) Θ P len θ →
      (halfTurns I w p T : ℝ) = (∑ k, framingTurn 𝓘(ℝ, ℝ × ℝ)
        (w.pullback W.isPositiveEmbedding) planeProj (P k) 0 (len k)) + K := by
  classical
  have hpc := hp.contMDiff.continuous
  obtain ⟨κ, _, e, he⟩ := W.exists_isRimCut hpc h₀
  let Out := {k : κ // ¬(e k).Inside}
  let Q : Out → ℝ → TangentBundle J M := fun k t => L₀.band (e k.1).comp ((e k.1).start + t)
  let lenQ : Out → ℝ := fun k => (e k.1).stop - (e k.1).start
  refine ⟨∑ k, framingTurn I w p (Q k) 0 (lenQ k), ?_⟩
  intro T him hagree hT α β _ _ P len θ hP
  have hφ := W.isPositiveEmbedding
  -- the outer intervals avoid the open cylinder, and the inner times the closed one
  have hout : ∀ k : Out, ∀ u ∈ Icc (e k.1).start (e k.1).stop,
      L₀.curve (e k.1).comp u ∉ W.openTube 1 := fun k u hu => by
    refine ((W.isOpen_openTube 1).isClosed_compl.preimage
      (L₀.continuous_curve (e k.1).comp)).closure_subset_iff.2 (fun x hx hxo =>
        RimInterval.disjoint_of_not_inside hpc k.2 x hx (W.openTube_subset_tube 1 hxo)) ?_
    rw [closure_Ioo (e k.1).lt.ne]
    exact hu
  have hsmall : W.tube r ⊆ W.openTube 1 := image_mono fun q (hq : axisDistSq q ≤ r ^ 2) =>
    show axisDistSq q < 1 ^ 2 by linarith
  let R : (α ⊕ β) ⊕ Out → ℝ → TangentBundle J M :=
    Sum.elim (fun k τ => tangentMap (𝓡 3) J W.space (P k τ)) Q
  let lenR : (α ⊕ β) ⊕ Out → ℝ := Sum.elim len lenQ
  have hshift : ∀ k : Out, ∀ t ∈ Icc 0 (lenQ k),
      (e k.1).start + t ∈ Icc (e k.1).start (e k.1).stop :=
    fun k t ht => ⟨by linarith [ht.1], by linarith [show t ≤ _ - _ from ht.2]⟩
  have hband : ∀ k, ∀ t ∈ Icc 0 (lenR k), IsShadowBandAt I p (R k) t := by
    rintro (k | k) t ht
    · exact W.isShadowBandAt_space hp (hP.shadow k t ht)
    · refine ⟨((L₀.isFramedLinkBand.isBandAt (e k.1).comp _).comp
        (u := fun τ => (e k.1).start + τ) (contDiffAt_const.add contDiffAt_id)
        (by simp)), fun h0 => ?_⟩
      refine him₀ (e k.1).comp ((e k.1).start + t)
        ((shadowVelocity_eq_differential hp.contMDiff _ _).trans ?_)
      rw [show (curveVelocity J (fun u => (R (.inr k) u).proj) t : E') =
        (curveVelocity J (L₀.curve (e k.1).comp) ((e k.1).start + t) : E') from
          (curveVelocity_comp (γ := L₀.curve (e k.1).comp) (h := fun τ => (e k.1).start + τ)
            ((L₀.contMDiff_curve _).mdifferentiableAt (by simp))
            (differentiableAt_id.const_add _)).trans (by simp)] at h0
      exact h0
  have hlen : ∀ k, 0 < lenR k :=
    Sum.rec (fun k => (hP.isBandPath k).pos) fun k => sub_pos.2 (e k.1).lt
  have hinTube : ∀ k, ∀ t ∈ Icc 0 (len k), W.space (P k t).proj ∈ W.tube 1 := fun k t ht =>
    ⟨_, by simpa using hP.axisDistSq_le_one hT.unit k ht, rfl⟩
  have hsupp : T.support = ⋃ k, R k '' Icc 0 (lenR k) := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset ?_)
    · by_cases hz1 : z.proj ∈ W.tube 1
      · obtain ⟨q, hq, hqz⟩ := hz1
        have hback : tangentMap (𝓡 3) J W.space (tangentMap J (𝓡 3) (invFun W.space) z) = z :=
          tangentMap_invFun_right hφ.2.1 hφ.1 hφ.bijective_mfderiv ⟨q, hqz⟩
        have hmem : tangentMap J (𝓡 3) (invFun W.space) z ∈ W.discPart T := by
          refine ⟨hback.symm ▸ hz, ?_⟩
          show axisDistSq (invFun W.space z.proj) ≤ 1
          rw [← hqz, leftInverse_invFun hφ.1.injective q]
          simpa using hq
        obtain ⟨k, t, ht, hkt⟩ := mem_iUnion.1 (hP.cover.subset hmem)
        exact mem_iUnion.2 ⟨.inl k, t, ht, by simp [R, hkt, hback]⟩
      · have hzr : z.proj ∉ W.tube r := fun h => hz1 (W.openTube_subset_tube 1 (hsmall h))
        obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 (he.cover.subset (hagree.symm.subset ⟨hz, hzr⟩).1)
        have hin : ¬(e k).Inside := fun h => hz1 (h.mem_tube hpc u hu)
        exact mem_iUnion.2 ⟨.inr ⟨k, hin⟩, u - (e k).start,
          ⟨by linarith [hu.1], by show _ ≤ (e k).stop - (e k).start; linarith [hu.2]⟩,
          by simp [R, Q]⟩
    · rintro (k | k) _ ⟨t, ht, rfl⟩
      · exact (hP.mem k ht).1
      · exact (hagree.subset ⟨mem_iUnion.2 ⟨_, _, rfl⟩,
          fun h => hout k _ (hshift k t ht) (hsmall h)⟩).1
  have hinner : ∀ i k, ∀ s ∈ Ioo 0 (lenR i), ∀ t ∈ Icc 0 (lenR k),
      (R i s).proj = (R k t).proj → i = k ∧ s = t := by
    rintro (i | i) (k | k) s hs t ht hst
    · obtain ⟨rfl, h⟩ := hP.inner i k s hs t ht (hφ.1.injective hst)
      exact ⟨rfl, h⟩
    · refine absurd ?_ (hout k _ (hshift k t ht))
      show (R (.inr k) t).proj ∈ W.openTube 1
      rw [← hst]
      exact ⟨_, by simpa using hP.lt_one i s hs, rfl⟩
    · refine absurd ?_ (RimInterval.disjoint_of_not_inside hpc i.2 ((e i.1).start + s)
        ⟨by linarith [hs.1], by linarith [show s < _ - _ from hs.2]⟩)
      show (R (.inr i) s).proj ∈ W.tube 1
      rw [hst]
      exact hinTube k t ht
    · obtain ⟨hik, h⟩ := he.inner i.1 k.1 _
        ⟨by linarith [hs.1], by linarith [show s < _ - _ from hs.2]⟩ _ (hshift k t ht) hst
      obtain rfl : i = k := Subtype.ext hik
      exact ⟨rfl, add_left_cancel h⟩
  rw [halfTurns_eq_sum_pieces hp him hlen hband hsupp hinner, Fintype.sum_sum_type]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_)
  exact W.framingTurn_space hp w fun t ht =>
    ((hP.isBandPath k).band t ((uIcc_of_le (hP.isBandPath k).pos.le).subset ht)).smooth

/-- The half turns of two links that agree outside a disc differ as much as those of their
closures by one inverted part. -/
theorem halfTurns_sub_eq_of_closure (hp : IsLineFibred I J p) (w : TurnForms o)
    (hv : IsAxisShift r v) (him₀ : ∀ i t, L₀.shadowVelocity I p i t ≠ 0)
    (h₀ : W.HasSpokes c Θ L₀) {T T' S : FramedLink J M}
    (him : ∀ i t, T.shadowVelocity I p i t ≠ 0) (him' : ∀ i t, T'.shadowVelocity I p i t ≠ 0)
    (himS : ∀ i t, S.shadowVelocity I p i t ≠ 0)
    (ha : W.AgreesOutside r L₀ T) (ha' : W.AgreesOutside r L₀ T')
    (hT : W.HasSpokes c Θ T) (hT' : W.HasSpokes c Θ T') (hS : W.HasSpokes c Θ S)
    (hpole : AvoidsPole r v (W.discPart S)) {C C' : FramedLink (𝓡 3) E3}
    (hC : C.support = W.discPart T ∪ outerPoint r v '' W.discPart S)
    (hC' : C'.support = W.discPart T' ∪ outerPoint r v '' W.discPart S) :
    halfTurns I w p T - halfTurns I w p T' =
      halfTurns 𝓘(ℝ, ℝ × ℝ) (w.pullback W.isPositiveEmbedding) planeProj C -
        halfTurns 𝓘(ℝ, ℝ × ℝ) (w.pullback W.isPositiveEmbedding) planeProj C' := by
  obtain ⟨K, hK⟩ := exists_halfTurns_eq_add (c := c) (Θ := Θ) hp w hv.sq_lt_one
    h₀.isTransverseToRim him₀
  obtain ⟨α, β, _, _, P, len, θ, hP, -⟩ := hT.exists_isSpokedFamily hp.contMDiff him
  obtain ⟨α', β', _, _, P', len', θ', hP', -⟩ := hT'.exists_isSpokedFamily hp.contMDiff him'
  obtain ⟨α'', β'', _, _, Q, lenQ, θQ, hQ, -⟩ := hS.exists_isSpokedFamily hp.contMDiff himS
  have h1 := (closurePath_immersed_and_halfTurns hT.unit hP hQ hv hpole hC).2
    (w.pullback W.isPositiveEmbedding)
  have h2 := (closurePath_immersed_and_halfTurns hT.unit hP' hQ hv hpole hC').2
    (w.pullback W.isPositiveEmbedding)
  have h3 := hK T him ha hT hP
  have h4 := hK T' him' ha' hT' hP'
  exact_mod_cast show (halfTurns I w p T : ℝ) - halfTurns I w p T' =
    (halfTurns 𝓘(ℝ, ℝ × ℝ) (w.pullback W.isPositiveEmbedding) planeProj C : ℝ) -
      halfTurns 𝓘(ℝ, ℝ × ℝ) (w.pullback W.isPositiveEmbedding) planeProj C' by
    rw [h1, h2, h3, h4]; ring

end FibreWindow

end Canon

end
