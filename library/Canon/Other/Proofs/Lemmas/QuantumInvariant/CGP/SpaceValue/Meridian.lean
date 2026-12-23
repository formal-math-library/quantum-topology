import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Carried
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundleFraming
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.EncircledDrawing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.EncircledStrand
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Invariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.MeridianBundle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Substitution

/-!
# The value of a meridian

A meridian of a strand coloured `V_β`, coloured `V_α` and with framing number zero, that links
the strand negatively multiplies the value of the graph by the scalar of the open Hopf link:
`∑ q^(-β ν)` over the weights `ν` of `V_α`.

## Main results

* `Canon.SpaceRibbonGraph.value_withLoops_meridian_antitone`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule UnrolledQuantumGroup Skein Skein.Encircled

/-- The half turn about the first axis. -/
private def axisFlip : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => !₂[x 0, -x 1, -x 2]
      invFun := fun x => !₂[x 0, -x 1, -x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }

@[simp] private lemma axisFlip_apply (x : EuclideanSpace ℝ (Fin 3)) :
    axisFlip x = !₂[x 0, -x 1, -x 2] := rfl

private lemma det_axisFlip : LinearMap.det (axisFlip.toLinearEquiv :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]

/-- A positive chart composed with the half turn is a positive chart. -/
private lemma isOrientationPreserving_comp_axisFlip
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ) :
    (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ axisFlip) x) ∧
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (φ ∘ axisFlip) := by
  refine ⟨fun x => (axisFlip.toDiffeomorph.isLocalDiffeomorph x).comp
      (K := 𝓡 3) (P := EuclideanSpace ℝ (Fin 3)) (hφ _),
    fun x => ?_⟩
  refine PreservesOrientationAt.comp (ho _) ?_ ((hφ _).contMDiffAt.mdifferentiableAt (by simp))
    (axisFlip.contDiff.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  rw [GraphSplitting.preservesOrientationAt_iff_det_pos, axisFlip.fderiv]
  exact zero_lt_one.trans_le det_axisFlip.ge

namespace SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]

/-- A diagram evaluated to a multiple of the identity cancels that multiple of an identity
diagram. -/
private lemma sum_smul_eval_pair {s : List (TangleEnd (UnrolledWeightModule r))} (c : ℂ)
    (d₀ d₁ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s s)
    (h₀ : d₀.eval id (fun _ _ f => f) = 𝟙 (endsObject id s))
    (h₁ : d₁.eval id (fun _ _ f => f) = c • 𝟙 (endsObject id s)) :
    ∑ i, ![c, -1] i • (![d₀, d₁] i).eval id (fun _ _ f => f) = 0 := by
  rw [Fin.sum_univ_two]
  simp [h₀, h₁]

/-- A graph that shows a drawing of a circle round the strand of a unit framed bundle in the
chart of its cube, and what the bundle shows outside, has the value of the bundle times the
scalar of the open Hopf link. -/
private lemma value_eq_mul_of_encircled (o : Bool) (α β : ℂ) {T G : SpaceRibbonGraph r}
    (hT : T.HasProjectiveStrand) (h : T.1.IsDiscBundle 2 [(highestWeightModule r β, true)])
    (hu : ∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧
        ((T.1.band a u).2 : EuclideanSpace ℝ (Fin 3)) = b • EuclideanSpace.single 0 1)
    (hout : (RibbonPicture.ofGraph G.1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph T.bundleCharted.1).restrict closedBoxᶜ)
    (hin : IsDrawing ((RibbonPicture.ofGraph G.1).restrict closedBox)
      (SlicedTangle.encircling o [(highestWeightModule r β, true)] (highestWeightModule r α)))
    (hrow : ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
      IsStraightRow (RibbonPicture.ofGraph G.1) [(highestWeightModule r β, true)]
        (lane [(highestWeightModule r β, true)].length) a b) :
    G.value =
      (∑ j : Fin r, qPow r (if o then β * hwWeight r α j else -(β * hwWeight r α j))) *
        T.value := by
  set c := ∑ j : Fin r, qPow r (if o then β * hwWeight r α j else -(β * hwWeight r α j))
  set s : List (TangleEnd (UnrolledWeightModule r)) := [(highestWeightModule r β, true)]
  have hC : (RibbonPicture.ofGraph T.bundleCharted.1).restrict closedBox = linesPicture s := by
    rw [ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted]
    exact h.restrict_chartPicture hu
  have hrowC : ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 →
      IsStraightRow (RibbonPicture.ofGraph T.bundleCharted.1) s (lane s.length) a b :=
    fun a b ha hb => by
      rw [ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted]
      exact h.isStraightRow_chartPicture hu ha hb
  have key := sum_mul_value_eq_zero_of_substitution_of_id ![T.bundleCharted, G] ![c, -1]
    ![SlicedTangle.id s, SlicedTangle.encircling o s (highestWeightModule r α)]
    (fun i j => by fin_cases i <;> fin_cases j <;> first | rfl | exact hout | exact hout.symm)
    (fun i => by
      fin_cases i
      · exact hC ▸ isDrawing_linesPicture s
      · exact hin)
    (δ := 1 / 3) (by norm_num) (x := lane s.length) (x' := lane s.length) (fun i => by
      fin_cases i
      · exact ⟨hrowC _ _ (by norm_num) (by norm_num), hrowC _ _ (by norm_num) (by norm_num)⟩
      · exact ⟨hrow _ _ (by norm_num) (by norm_num) (by norm_num),
          hrow _ _ (by norm_num) (by norm_num) (by norm_num)⟩)
    (i₀ := 0) rfl ((hasProjectiveStrand_iff_of_isIsotopic T.isIsotopic_bundleCharted).1 hT)
    (sum_smul_eval_pair c _ _
      (SlicedTangle.eval_id (F := id) (G := fun _ _ f => f) s)
      (eval_encircling_highestWeightModule o α β))
  rw [Fin.sum_univ_two] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at key
  rw [← value_eq_of_isIsotopic T.isIsotopic_bundleCharted] at key
  linear_combination -key

/-- The scalar of the open Hopf link. -/
private lemma value_withLoops_circle (o : Bool) (R : SpaceRibbonGraph r)
    (hR : R.HasProjectiveStrand)
    (α β : ℂ) (hB : R.1.IsDiscBundle 2 [(highestWeightModule r β, true)])
    (K : SpatialFramedLink) (hK : K.numComponents = 1) (hf : ∀ i, K.framingNumber i = 0)
    (hcurve : ∀ i t, K.curve i t =
      !₂[Real.cos (2 * Real.pi * t), (if o then 1 else -1) * Real.sin (2 * Real.pi * t), 0])
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    (R.withLoops K.toFramedLink (fun _ => highestWeightModule r α) hd).value =
      (∑ j : Fin r, qPow r (if o then β * hwWeight r α j else -(β * hwWeight r α j))) *
        R.value := by
  obtain ⟨T, him, hcar, hB', hu, hunion⟩ := ClosedEmbeddedRibbonGraph.exists_unitFramed R hB
  have hdT : Disjoint K.toFramedLink.image T.1.image := him ▸ hd
  have hRT : R.IsIsotopic T := isIsotopic_of_isCarriedBy_id hcar
  have hloops : (R.withLoops K.toFramedLink (fun _ => highestWeightModule r α) hd).IsIsotopic
      (SpaceRibbonGraph.withLoops T K.toFramedLink (fun _ => highestWeightModule r α) hdT) :=
    (hunion (K.toFramedLink.toRibbonGraph fun _ => highestWeightModule r α)
      (hd.symm.mono_right (FramedLink.image_toRibbonGraph _ _).le)
      (hdT.symm.mono_right (FramedLink.image_toRibbonGraph _ _).le)).2
  obtain ⟨S, hS, hout, hin, hrow⟩ := exists_encircled_drawing_of_framingNumber o T hB' hu K hK hf
    (fun i t => (hcurve i t).trans (by cases o <;> simp [side])) (highestWeightModule r α) hdT
  rw [value_eq_of_isIsotopic hloops, value_eq_of_isIsotopic hS, value_eq_of_isIsotopic hRT]
  refine value_eq_mul_of_encircled o α β ((hasProjectiveStrand_iff_of_isIsotopic hRT).1 hR) hB' hu
    ?_ hin hrow
  have hK : closedBoxᶜ ⊆ modelBoxᶜ := compl_subset_compl.2 fun z hz i => (hz i).le
  rw [← RibbonPicture.restrict_restrict _ hK, hout, RibbonPicture.restrict_restrict _ hK]

/-- A loop on the unit circle of a chart in which one strand is the axis, run upwards. -/
private lemma value_withLoops_meridian_chart (o : Bool) (R : SpaceRibbonGraph r) (e : R.1.Strand)
    (β : ℂ) (he : R.1.strandColour e = highestWeightModule r β) (hR : R.HasProjectiveStrand)
    (K : SpatialFramedLink) (hK : K.numComponents = 1) (hf : ∀ i, K.framingNumber i = 0)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ R.1.image ↔ x 0 = 0 ∧ x 1 = 0) {s : ℝ → ℝ} (hs : StrictMono s)
    (hsc : Continuous s) (hsd : ∀ z, s z ∈ R.1.domain e)
    (hrun : ∀ z, φ !₂[0, 0, z] = R.1.curve e (s z))
    (hcurve : ∀ i t, K.curve i t = φ !₂[Real.cos (2 * Real.pi * t),
      (if o then 1 else -1) * Real.sin (2 * Real.pi * t), 0])
    (α : ℂ) (hd : Disjoint K.toFramedLink.image R.1.image) :
    (R.withLoops K.toFramedLink (fun _ => highestWeightModule r α) hd).value =
      (∑ j : Fin r, qPow r (if o then β * hwWeight r α j else -(β * hwWeight r α j))) *
        R.value := by
  obtain ⟨R', K', eK, hd', hB, hfr, hc, hiso, hloops⟩ := exists_meridian_bundle R e K hφ hinj ho
    haxis hs hsc hsd hrun hcurve (fun t => by
      have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      refine ⟨?_, fun hx => ?_⟩
      · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_iff]
        cases o <;> simp
      · cases o <;> simp at hx <;> simp [hx.1, hx.2] at h) hd
  rw [he] at hB
  rw [value_eq_of_isIsotopic hiso, value_eq_of_isIsotopic (hloops _)]
  exact value_withLoops_circle o R' ((hasProjectiveStrand_iff_of_isIsotopic hiso).1 hR) α β hB K'
    (by rw [← hK]; exact (Fin.equiv_iff_eq.1 ⟨eK⟩).symm)
    (fun i => by rw [← eK.apply_symm_apply i, hfr, hf]) hc hd'

/-- A meridian circle of a strand coloured `V_β` that runs against the axis multiplies the value
by `∑ q^(-β ν)` over the weights `ν` of its colour `V_α`. -/
theorem value_withLoops_meridian_antitone (R : SpaceRibbonGraph r) (e : R.1.Strand) (β : ℂ)
    (he : R.1.strandColour e = highestWeightModule r β) (hR : R.HasProjectiveStrand)
    (K : SpatialFramedLink) (hK : K.numComponents = 1) (hf : ∀ i, K.framingNumber i = 0)
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ R.1.image ↔ x 0 = 0 ∧ x 1 = 0)
    (hrun : ∃ s : ℝ → ℝ, StrictAnti s ∧ Continuous s ∧
      ∀ z, s z ∈ R.1.domain e ∧ φ !₂[0, 0, z] = R.1.curve e (s z))
    (hcurve : ∀ i t, K.curve i t =
      φ !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0])
    (α : ℂ) (hd : Disjoint K.toFramedLink.image R.1.image) :
    (R.withLoops K.toFramedLink (fun _ => highestWeightModule r α) hd).value =
      (∑ j : Fin r, qPow r (-(β * hwWeight r α j))) * R.value := by
  obtain ⟨s, hs, hsc, hsd⟩ := hrun
  obtain ⟨hφ', ho'⟩ := isOrientationPreserving_comp_axisFlip hφ ho
  simpa using value_withLoops_meridian_chart false R e β he hR K hK hf hφ'
    (hinj.comp axisFlip.injective) ho' (fun x => by rw [comp_apply, haxis]; simp)
    (s := fun z => s (-z)) (fun a b h => hs (neg_lt_neg h)) (hsc.comp continuous_neg)
    (fun z => (hsd _).1) (fun z => by
      rw [comp_apply, ← (hsd (-z)).2]
      congr 1
      ext i; fin_cases i <;> simp)
    (fun i t => by
      rw [comp_apply, hcurve]
      congr 1
      ext i; fin_cases i <;> simp) α hd

end SpaceRibbonGraph

end Canon

end
