import Canon.Other.Proofs.Lemmas.Skein.MarkedIsotopy
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Moving a diagram by a family of maps of the surface

A family of injective maps of the surface that starts at the identity, fixes the marked points and
is smooth with injective differentials at the unmarked interior points carries a diagram through an
isotopy, provided that the moved arcs stay smooth at their ends with allowed directions there.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The unmarked points of the interior. -/
def freePoints (S : MarkedSurface) : Set S.carrier :=
  (𝓡∂ 2).interior S.carrier \ S.marked

lemma mem_freePoints {x : S.carrier} :
    x ∈ S.freePoints ↔ (𝓡∂ 2).IsInteriorPoint x ∧ x ∉ S.marked := Iff.rfl

lemma isOpen_freePoints : IsOpen S.freePoints :=
  ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).sdiff S.marked.finite_toSet.isClosed

lemma IsTransverseMulticurve.mem_freePoints {n : ℕ} {isArc : Fin n → Bool}
    {c : Fin n → ℝ → S.carrier} (h : IsTransverseMulticurve S isArc c) {i : Fin n} {t : ℝ}
    (ht : t ∈ innerDomain (isArc i)) : c i t ∈ S.freePoints :=
  h.2.2.2.2.1 i t ht

/-- The velocity of a moved curve is the image of its velocity. -/
lemma curveVelocityWithin_map {f : S.carrier → S.carrier} {c : ℝ → S.carrier} {a : Bool} {t : ℝ}
    (hf : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f (c t))
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain a) t) (ht : t ∈ paramDomain a) :
    curveVelocityWithin S a (fun u => f (c u)) t =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) f (c t) (curveVelocityWithin S a c t) :=
  DFunLike.congr_fun ((hf.hasMFDerivAt.comp_hasMFDerivWithinAt t
    hc.hasMFDerivWithinAt).mfderivWithin (uniqueDiffOn_paramDomain a t ht).uniqueMDiffWithinAt) 1

variable {D : CurveDiagram S} {F : ℝ → S.carrier → S.carrier}

/-- A diagram moved by such a family is isotopic to the original one. -/
theorem CurveDiagram.exists_isIsotopic_map (h0 : F 0 = id)
    (hsmooth : ∀ s, ∀ x ∈ S.freePoints,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.carrier => F p.1 p.2) (s, x))
    (hfree : ∀ s, ∀ x ∈ S.freePoints, F s x ∈ S.freePoints)
    (himm : ∀ s, ∀ x ∈ S.freePoints, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F s) x))
    (hinj : ∀ s, Function.Injective (F s)) (hfix : ∀ s, ∀ x ∈ S.marked, F s x = x)
    (hsm_end : ∀ i, D.isArc i = true → ∀ β s,
      ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
        (fun p : ℝ × ℝ => F p.1 (D.curve i p.2)) (univ ×ˢ paramDomain true) (s, endParam β))
    (hne : ∀ i, D.isArc i = true → ∀ β s,
      endVelocity S (fun t => F s (D.curve i t)) β ≠ 0 ∧
      ((𝓡∂ 2).IsBoundaryPoint (D.curve i (endParam β)) →
        endVelocity S (fun t => F s (D.curve i t)) β 0 ≠ 0))
    (hdir : ∀ i j, D.isArc i = true → D.isArc j = true → ∀ α β,
      D.curve i (endParam α) = D.curve j (endParam β) → ¬(i = j ∧ α = β) → ∀ s, ∀ r : ℝ, 0 < r →
      endVelocity S (fun t => F s (D.curve i t)) α ≠
        r • endVelocity S (fun t => F s (D.curve j t)) β) :
    ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧ D'.image = F 1 '' D.image := by
  set Φ : Fin D.numCurves → ℝ → ℝ → S.carrier := fun i s t => F s (D.curve i t)
  have hT := D.isTransverse
  have hsm : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => Φ i p.1 p.2) (univ ×ˢ paramDomain (D.isArc i)) := by
    rintro i ⟨s, t⟩ ⟨-, ht⟩
    rcases mem_innerDomain_or_eq_endParam ht with h | ⟨hi, β, rfl⟩
    · exact (hsmooth s _ (hT.mem_freePoints h)).comp_contMDiffWithinAt (s, t)
        (f := fun p : ℝ × ℝ => (p.1, D.curve i p.2))
        (contMDiffWithinAt_fst.prodMk ((hT.contMDiffOn i t ht).comp (s, t)
          (f := fun p : ℝ × ℝ => p.2) contMDiffWithinAt_snd fun p hp => hp.2))
    · rw [hi]; exact hsm_end i hi β s
  have hd : ∀ s x, x ∈ S.freePoints → MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (F s) x := fun s x hx =>
    ((hsmooth s x hx).comp x (f := fun y => (s, y))
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hvel : ∀ s i, ∀ t ∈ innerDomain (D.isArc i),
      curveVelocityWithin S (D.isArc i) (Φ i s) t = mfderiv (𝓡∂ 2) (𝓡∂ 2) (F s) (D.curve i t)
        (curveVelocityWithin S (D.isArc i) (D.curve i) t) := fun s i t ht =>
    curveVelocityWithin_map (hd s _ (hT.mem_freePoints ht))
      ((hT.contMDiffOn i t (innerDomain_subset _ ht)).mdifferentiableWithinAt (by simp))
      (innerDomain_subset _ ht)
  have hend : ∀ s i, D.isArc i = true → ∀ β, Φ i s (endParam β) = D.curve i (endParam β) :=
    fun s i hi β => hfix s _ (hT.end_mem_marked hi β)
  have hΦ : D.IsFamilyFrom Φ := by
    refine ⟨hsm, fun s => ?_, fun i t _ => congrFun h0 _⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hT
    refine ⟨fun i hi t => congrArg (F s) (h₁ i hi t), fun i => ?_, fun i t ht => ?_,
      fun i hi β => ?_, fun i t ht => hfree s _ (h₅ i t ht),
      fun i j u hu t ht e hne' => ?_,
      fun i j k r hr u hu t ht e e' => h₇ i j k r hr u hu t ht (hinj s e) (hinj s e'),
      fun i j hi hj α β e hne' r hr => ?_⟩
    · exact (hsm i).comp (f := fun t : ℝ => (s, t))
        (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun t ht => ⟨trivial, ht⟩
    · rcases mem_innerDomain_or_eq_endParam ht with h | ⟨hi, β, rfl⟩
      · rw [hvel s i t h]
        exact fun h0' => h₃ i t ht (himm s _ (h₅ i t h) (h0'.trans (map_zero _).symm))
      · intro h0'
        refine (hne i hi β s).1 ?_
        rw [endVelocity, ← hi]
        exact (congrArg _ h0').trans (smul_zero _)
    · simp only [hend s i hi β]
      exact ⟨(h₄ i hi β).1, (hne i hi β s).2⟩
    · rw [hvel s i u hu, hvel s j t ht, ← hinj s e]
      have hli := h₆ i j u hu t ht (hinj s e) hne'
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      refine LinearIndependent.pair_iff.1 hli a b (himm s _ (h₅ i u hu) (Eq.trans ?_ (map_zero
        _).symm))
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (map_smul _ a _) (map_smul _ b _)).trans hab)
    · simp only [hend s i hi α, hend s j hj β] at e
      exact hdir i j hi hj α β e hne' s r hr
  refine ⟨⟨D.numCurves, D.isArc, fun i => Φ i 1, hΦ.2.1 1⟩,
    .rel _ _ ⟨Φ, hΦ, rfl⟩, ?_⟩
  simp only [image, component, image_iUnion, ← image_comp]
  rfl

/-- The same for a family supported in a compact set of unmarked interior points. -/
theorem CurveDiagram.exists_isIsotopic_map_of_support {K : Set S.carrier} (hK : IsCompact K)
    (hKfree : K ⊆ S.freePoints) (h0 : F 0 = id)
    (hsmooth : ∀ s, ∀ x ∈ S.freePoints,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.carrier => F p.1 p.2) (s, x))
    (himm : ∀ s, ∀ x ∈ S.freePoints, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F s) x))
    (hinj : ∀ s, Function.Injective (F s)) (hoff : ∀ s, ∀ x ∉ K, F s x = x)
    (D : CurveDiagram S) : ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧ D'.image = F 1 '' D.image := by
  have hfix : ∀ s, ∀ x ∈ S.marked, F s x = x := fun s x hx =>
    hoff s x fun h => (hKfree h).2 hx
  have hfree : ∀ s, ∀ x ∈ S.freePoints, F s x ∈ S.freePoints := fun s x hx => by
    by_contra h
    exact h (by rw [hinj s (hoff s _ fun hk => h (hKfree hk))]; exact hx)
  have hev : ∀ i, D.isArc i = true → ∀ β,
      ∀ᶠ t in 𝓝[paramDomain true] (endParam β), D.curve i t ∉ K := fun i hi β => by
    have hc := D.isTransverse.continuousOn i
    rw [hi] at hc
    exact (hc _ (endParam_mem_paramDomain β)).preimage_mem_nhdsWithin
      (hK.isClosed.isOpen_compl.mem_nhds fun h =>
        (hKfree h).2 (D.isTransverse.end_mem_marked hi β))
  have hvel : ∀ i, D.isArc i = true → ∀ β s,
      endVelocity S (fun t => F s (D.curve i t)) β = endVelocity S (D.curve i) β := by
    intro i hi β s
    have he : (fun t => F s (D.curve i t)) =ᶠ[𝓝[paramDomain true] (endParam β)] D.curve i :=
      (hev i hi β).mono fun t ht => hoff s _ ht
    rw [endVelocity, endVelocity, curveVelocityWithin, curveVelocityWithin,
      he.mfderivWithin_eq (hfix s _ (D.isTransverse.end_mem_marked hi β))]
    rfl
  refine exists_isIsotopic_map h0 hsmooth hfree himm hinj hfix (fun i hi β s => ?_)
    (fun i hi β s => ?_) fun i j hi hj α β e hne s r hr => ?_
  · have hc := D.isTransverse.contMDiffOn i
    rw [hi] at hc
    have hlim : Tendsto Prod.snd (𝓝[univ ×ˢ paramDomain true] (s, endParam β))
        (𝓝[paramDomain true] (endParam β)) := by
      rw [nhdsWithin_prod_eq]; exact tendsto_snd
    refine ((hc _ (endParam_mem_paramDomain β)).comp (s, endParam β)
      (f := fun p : ℝ × ℝ => p.2) contMDiffWithinAt_snd fun p hp => hp.2).congr_of_eventuallyEq
      ((hlim.eventually (hev i hi β)).mono fun p hp => hoff _ _ hp) ?_
    exact hfix s _ (D.isTransverse.end_mem_marked hi β)
  · rw [hvel i hi β s]
    refine ⟨?_, (D.isTransverse.2.2.2.1 i hi β).2⟩
    have := D.isTransverse.2.2.1 i (endParam β) (by rw [hi]; exact endParam_mem_paramDomain β)
    rw [hi] at this
    cases β <;> simpa [endVelocity] using this
  · rw [hvel i hi α s, hvel j hj β s]
    exact D.isTransverse.2.2.2.2.2.2.2 i j hi hj α β e hne r hr

end Canon.MarkedSurface

end
