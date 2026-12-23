import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Reverse
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyDeletion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.AuxiliaryLoop
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Comparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.KirbyChoice
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.KirbyLift
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Pullback
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Reversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Steps

/-!
# Surgeries that differ by an isotopy step

The end of the isotopy of the step carries the graph read by the one surgery onto the graph read by
the other, and the meridians onto meridians, turned over on the reversed components. So the degrees
change sign there, the Kirby colours are those of the opposite parameters, and the values agree.

## Main results

* `Canon.SphereSurgery.compares_of_isIsotopyStep`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The half turn of space about the first axis. -/
private def turnOver : E3 ≃L[ℝ] E3 :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).trans (ContinuousLinearEquiv.piCongrRight fun i : Fin 3 =>
    if i = 0 then ContinuousLinearEquiv.refl ℝ ℝ else ContinuousLinearEquiv.neg ℝ)).trans
      (EuclideanSpace.equiv (Fin 3) ℝ).symm

private lemma turnOver_apply (q : E3) : turnOver q = !₂[q 0, -q 1, -q 2] := by
  ext i; fin_cases i <;> simp [turnOver]

private lemma isOrientationPreserving_turnOver :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) turnOver := fun x => by
  have hd : differential (𝓡 3) (𝓡 3) turnOver x = (turnOver : E3 →L[ℝ] E3) :=
    mfderiv_eq_fderiv.trans turnOver.fderiv
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) turnOver x).toLinearMap
    (euclideanOrientation 3) (euclideanOrientation 3)
  rw [hd]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, turnOver_apply]

/-- A meridian run clockwise is a meridian of the curve run backwards. -/
lemma IsMeridianLoop.inv {K : Set E3} {a : ℝ → E3} {γ : C(Circle, ↥Kᶜ)}
    (h : IsMeridianLoop (standardOrientation 3) K a univ γ) :
    IsMeridianLoop (standardOrientation 3) K (fun t => a (-t)) univ
      (γ.comp ⟨fun w => w⁻¹, continuous_inv⟩) := by
  obtain ⟨φ, hφ, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := h
  refine ⟨φ ∘ turnOver, fun x => (turnOver.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (hφ _),
    hinj.comp turnOver.injective, hor.comp isOrientationPreserving_turnOver
      (fun x => (hφ x).mdifferentiableAt (by simp))
      (turnOver.toDiffeomorph.mdifferentiable (by simp)), fun x => ?_,
    ⟨fun z => -s (-z), fun a b hab => neg_lt_neg (hs (neg_lt_neg hab)),
      (hsc.comp continuous_neg).neg, fun z => ⟨mem_univ _, ?_⟩⟩, fun w => ?_⟩
  · simp [hK, turnOver_apply]
  · show φ (turnOver !₂[0, 0, z]) = a (- -s (-z))
    rw [turnOver_apply, neg_neg]
    simpa using (hsa (-z)).2
  · show (γ w⁻¹ : E3) = φ (turnOver _)
    rw [turnOver_apply, hw, Circle.coe_inv_eq_conj]
    simp

variable {r : ℕ} [r.AtLeastTwo]

namespace SpaceRibbonGraph

/-- The value with Kirby colours of given parameters as a sum over their terms. -/
private lemma valueWithLoops_kirbyColour_eq_sum (G : SpaceRibbonGraph r)
    (L : FramedLink (𝓡 3) E3) (hd : Disjoint L.image G.1.image)
    (α : Fin L.numComponents → ℂ) :
    G.valueWithLoops L (fun i => kirbyColour r (α i)) =
      ∑ k : Fin L.numComponents → Fin r,
        (∏ i, modifiedDim r (α i + r - 1 - 2 * (k i : ℕ))) *
          (G.withLoops L (fun i => highestWeightModule r (α i + r - 1 - 2 * (k i : ℕ))) hd).value :=
            by
  classical
  rw [valueWithLoops, dif_pos hd]
  exact sum_piFinset_support_mul_eq _
    (fun i k => highestWeightModule r (α i + r - 1 - 2 * (k : Fin r).val))
    (fun i k => modifiedDim r (α i + r - 1 - 2 * (k : Fin r).val))
    (fun i => kirbyColour_eq_sum_fin (α i)) fun c => (G.withLoops L c hd).value

end SpaceRibbonGraph

namespace SphereSurgery

variable {A B : SphereSurgery}

/-- Along an isotopy step the values with Kirby colours agree. -/
private theorem valueWithLoops_eq_of_isIsotopyStep
    (h : A.link.IsIsotopyStep A.glue B.link B.glue) : A.Compares B r 1 := by
  classical
  intro GA GB G' θ gA gB ΩA ΩB hθ hG hA hB _ _ kA kB
  obtain ⟨s, e, φ, hcurve, -, hext, htr⟩ := h.exists_transfer (r := r) B.isGluedBy
  obtain ⟨hcar, hiso⟩ := htr GA GB _ hA.disjoint hB.disjoint hA.carried hB.carried
  set f := φ.toFun 1
  have hf : ContDiff ℝ ∞ f := φ.smooth_at 1
  let D : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toEquiv := ⟨f, φ.invFun 1, φ.left_inv 1, φ.right_inv 1⟩
      contMDiff_toFun := hf.contMDiff
      contMDiff_invFun := (φ.smooth_inv_at 1).contMDiff }
  set A' := A.link.reverseComponents s
  have himg : A'.toLink.image = A.link.toLink.image :=
    A.link.toLink.image_reverseComponents_eq s
  have hd : Disjoint A.link.toFramedLink.image GA.1.image := by
    rw [A.link.toFramedLink_image_eq]; exact hA.disjoint
  have hd' : Disjoint A'.toFramedLink.image GA.1.image := by
    rw [A'.toFramedLink_image_eq, himg]; exact hA.disjoint
  have hdB : Disjoint B.link.toFramedLink.image GB.1.image := by
    rw [B.link.toFramedLink_image_eq]; exact hB.disjoint
  -- the meridians go to meridians, turned over on the reversed components
  obtain ⟨j, hj⟩ := ColouredTriple.exists_exteriorMap (X := G'.sphereTriple θ) A.gluing hA.disjoint
    hA.carried
  have hdeg : ∀ i, gA i = if s i then -gB (e i) else gB (e i) := fun i => by
    obtain ⟨γ, hγ⟩ := A.tubes.1.exists_isMeridianLoop_union GA.1.isCompact_image.isClosed
      hA.disjoint i
    obtain ⟨γ₁, hγ₁, hcl⟩ : ∃ γ₁,
        IsMeridianLoop (standardOrientation 3) (A.link.toLink.image ∪ GA.1.image) (A'.curve i) univ
          γ₁ ∧
        loopHomologyClass (j.comp γ₁) =
          if s i then -loopHomologyClass (j.comp γ) else loopHomologyClass (j.comp γ) := by
      by_cases hs : s i
      · refine ⟨γ.comp ⟨fun w => w⁻¹, continuous_inv⟩, ?_, ?_⟩
        · convert hγ.inv using 1
          funext t
          exact if_pos hs
        · rw [if_pos hs, ← ContinuousMap.comp_assoc, loopHomologyClass_inv]
      · refine ⟨γ, ?_, by rw [if_neg hs]⟩
        convert hγ using 1
        funext t
        exact if_neg hs
    have hK : D '' (A.link.toLink.image ∪ GA.1.image) = B.link.toLink.image ∪ GB.1.image := by
      show f '' _ = _
      rw [image_union, hcar.image_eq]
      congr 1
      rw [← himg]
      ext y
      simp only [Link.image, mem_image, mem_iUnion, mem_range]
      constructor
      · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
        exact ⟨e i, t, (hcurve i t).symm⟩
      · rintro ⟨m, t, rfl⟩
        obtain ⟨i, rfl⟩ := e.surjective m
        exact ⟨_, ⟨i, t, rfl⟩, hcurve i t⟩
    have hm : ∀ w, f (γ₁ w) ∈ (B.link.toLink.image ∪ GB.1.image)ᶜ := fun w hw => by
      rw [← hK] at hw
      exact (γ₁ w).2 (D.injective.mem_set_image.1 hw)
    have hγB := hγ₁.map (o := standardOrientation 3) (o' := standardOrientation 3) D
      (fun x => φ.preservesOrientationAt_toFun 1 x) hK (fun t _ => hcurve i t)
      (γ' := ⟨fun w => ⟨f (γ₁ w), hm w⟩,
        (hf.continuous.comp (continuous_subtype_val.comp γ₁.continuous)).subtype_mk hm⟩)
      (fun _ => rfl)
    have hb := hB.degree (e i) _ (j.comp γ₁) hγB fun w =>
      (hj _).trans (hext _ fun hw => (γ₁ w).2 (.inl hw)).2.symm
    rw [hb, hA.degree i γ (j.comp γ) hγ fun w => hj _, hcl]
    by_cases hs : s i <;> simp [hs]
  choose β hβ hgβ hΩβ using kB
  let α : Fin A.link.numComponents → ℂ := fun i => if s i then -β (e i) else β (e i)
  have hα : ∀ i (n : ℤ), α i ≠ n := fun i n hn => by
    by_cases hs : s i <;> simp [α, hs] at hn
    · exact hβ (e i) (-n) (by push_cast; linear_combination -hn)
    · exact hβ (e i) n hn
  have hgα : ∀ i, QuotientAddGroup.mk (α i) = gA i := fun i => by
    rw [hdeg i, ← hgβ (e i)]
    by_cases hs : s i <;> simp [α, hs]
  rw [one_mul, show ΩB = fun i => kirbyColour r (β i) from funext hΩβ,
    SpaceRibbonGraph.valueWithLoops_eq_of_isKirbyColour hθ A.tubes A.gluing hA
      (Ω := ΩA) (Ω' := fun i => kirbyColour r (α i)) kA
      (fun i => ⟨α i, hα i, hgα i, rfl⟩)]
  refine (GA.valueWithLoops_kirbyColour_eq_sum _ hd α).trans
    (Eq.trans ?_ (GB.valueWithLoops_kirbyColour_eq_sum _ hdB β).symm)
  -- term by term, the order of the colours being turned over with the component
  let σ : (Fin A.link.numComponents → Fin r) ≃ (Fin B.link.numComponents → Fin r) :=
    (Equiv.piCongrRight fun i => if s i then Fin.revPerm else Equiv.refl _).trans
      (e.arrowCongr (Equiv.refl _))
  refine Fintype.sum_equiv σ _ _ fun k => ?_
  change Fin A.link.numComponents → Fin r at k
  set a : Fin A.link.numComponents → ℂ := fun i => α i + r - 1 - 2 * (k i : ℕ)
  have hb : ∀ i, β (e i) + r - 1 - 2 * (σ k (e i) : ℕ) = if s i then -a i else a i := fun i => by
    by_cases hs : s i
    · simp [σ, a, α, hs]
      ring
    · simp [σ, a, α, hs]
  have hiso' := hiso (fun i => highestWeightModule r (if s i then -a i else a i)) hd' hdB
  congr 1
  · refine Fintype.prod_equiv e _ _ fun i => ?_
    change Fin A.link.numComponents at i
    rw [hb i]
    show modifiedDim r (a i) = _
    have hai : ∀ n : ℤ, a i ≠ n := fun n hn =>
      hα i (n - r + 1 + 2 * (k i : ℕ)) (by simp only [a] at hn; push_cast; linear_combination hn)
    by_cases hs : s i <;> simp [hs, modifiedDim_neg hai]
  · refine (SpaceRibbonGraph.value_withLoops_reverse (r := r) GA A.link s hd hd' a
      (SpaceRibbonGraph.hasProjectiveStrand_withLoops
        (SpaceRibbonGraph.hasProjectiveStrand_of_isCarriedBy hA.carried hG) _ _ hd)).symm.trans
      ((SpaceRibbonGraph.value_eq_value_of_isIsotopic hiso').trans ?_)
    congr 2
    funext m
    obtain ⟨i, rfl⟩ := e.surjective m
    refine Eq.trans ?_ (congrArg (highestWeightModule r) (hb i)).symm
    exact congrArg (fun j => highestWeightModule r (if s j then -a j else a j))
      (e.symm_apply_apply i)

/-- Surgeries that differ by an isotopy step compare by `1` in both directions and have the same
normalisation. -/
theorem compares_of_isIsotopyStep (h : A.link.IsIsotopyStep A.glue B.link B.glue) :
    A.Compares B r 1 ∧ B.Compares A r 1 ∧ A.normalisation r = B.normalisation r := by
  have key := valueWithLoops_eq_of_isIsotopyStep (r := r) h
  refine ⟨key, fun GB GA G' θ gB gA ΩB ΩA hθ hG hB hA hb ha kB kA => ?_, ?_⟩
  · rw [one_mul]
    exact ((key GA GB G' θ gA gB ΩA ΩB hθ hG hA hB ha hb kA kB).trans (one_mul _)).symm
  · obtain ⟨hp, hn⟩ := h.sigma_eq
    rw [normalisation, normalisation, hp, hn]

end SphereSurgery

end Canon

end
