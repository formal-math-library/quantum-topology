/-
The exchange of the legs of the pair of pants as a motion of its planar model.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.PlanarDomain.Diffeo.Isotopy
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PiecePants

/-!
# The half twist in the pair of pants

An isomorphism `q` of surfaces out of a pair of pants with a standard model which exchanges the
legs clockwise gives the target the planar model in which `q` is the half twist of the plane: in
it the target is the standard pair of pants with the legs in exchanged places, and off the legs
it is the model of the copy of the pair of pants.  An isotopy which fixes the three circles
carries `q` to a diffeomorphism which is the half twist with sloping ends, so it carries each arc
of the braiding to the next.

## Main results

* `ShortProofs.TuraevViroExtended.exists_braidModel`: the model of the target.
* `ShortProofs.TuraevViroExtended.exists_braidMotion`: the motion to the half twist with sloping
  ends.
-/

open Function Set BordismB TuraevViro TuraevViro.Surfaces
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {W X : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- The boundary of a standard pair of pants lies on the three circles of the model. -/
theorem onCircles_of_isStandardPants (h : IsStandardPants W ι)
    (y : (circle.sum (circle.sum circle).reverse).carrier) :
    ‖ι (W.bendIn.outCollar (⟨0, le_rfl⟩, y))‖ = 1 ∨
      ‖ι (W.bendIn.outCollar (⟨0, le_rfl⟩, y)) + 1 / 4‖ = 1 / 12 ∨
      ‖ι (W.bendIn.outCollar (⟨0, le_rfl⟩, y)) - 1 / 4‖ = 1 / 12 := by
  obtain ⟨j, t, -, rfl⟩ := isCircleLoops_pantsLoops.exists_eq y
  have hn : ‖Complex.exp (2 * Real.pi * t * Complex.I)‖ = 1 := by
    simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)
  have e := circleCurve_pantsLoops h j t
  simp only [circleCurve] at e
  rw [e]
  fin_cases j
  · refine Or.inl ?_
    simp [pantsCentres, pantsRadii, hn]
  · refine Or.inr (Or.inl ?_)
    simp [pantsCentres, pantsRadii]
    norm_num
    exact hn
  · refine Or.inr (Or.inr ?_)
    simp [pantsCentres, pantsRadii, hn]

/-- A planar half twist is an orientation-preserving diffeomorphism of the plane. -/
theorem exists_homeomorph_of_isPlanarHalfTwist {ε : ℝ} {h : ℂ → ℂ}
    (hh : IsPlanarHalfTwist ε h) :
    ∃ H : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo H ∧ ⇑H = h := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, -, -⟩ := hh
  obtain ⟨H, hH, hHe⟩ := PlaneDiffeo.exists_isOrientedDiffeo_of_isotopy hΦ hΨ hinv h0
  exact ⟨H, hH, funext fun z => (hHe z).trans (h1 z)⟩

/-- A point which a planar half twist carries off the discs of radius `1 / 8` about the legs lies
off them. -/
theorem halfTwist_off_legs {h : ℂ → ℂ} (hh : IsPlanarHalfTwist (-1) h) {z : ℂ}
    (h1 : 1 / 8 ≤ ‖h z + 1 / 4‖) (h2 : 1 / 8 ≤ ‖h z - 1 / 4‖) :
    1 / 8 ≤ ‖z + 1 / 4‖ ∧ 1 / 8 ≤ ‖z - 1 / 4‖ := by
  obtain ⟨Φ, Ψ, -, -, -, -, hend, -, hdisc⟩ := hh
  have he : Complex.exp (((-1 : ℝ) : ℂ) * Real.pi * ((1 : ℝ) : ℂ) * Complex.I) = -1 := by
    simp [Complex.exp_neg]
  constructor <;> by_contra hlt
  · have := (hdisc 1 (z + 1 / 4) (not_le.1 hlt).le).1
    rw [he, show -1 / 4 + (z + 1 / 4) = z by ring, hend] at this
    rw [this, show -((-1 : ℂ) / 4) + (z + 1 / 4) - 1 / 4 = z + 1 / 4 by ring] at h2
    exact hlt h2
  · have := (hdisc 1 (z - 1 / 4) (not_le.1 hlt).le).2
    rw [he, show 1 / 4 + (z - 1 / 4) = z by ring, hend] at this
    rw [this, show (-1 : ℂ) / 4 + (z - 1 / 4) + 1 / 4 = z - 1 / 4 by ring] at h1
    exact hlt h1

/-- **The target of an exchange of legs as a planar surface.**  There is a planar embedding of
the target with the image of the standard pair of pants in which `q` is the half twist `hp` and
which, off the legs, is the model of the copy `j` of the pair of pants. -/
theorem exists_braidModel (h : IsStandardPants W ι) (q : CollarDiffeo W X) {hp : ℂ → ℂ}
    (hh : IsPlanarHalfTwist (-1) hp) {j : W.carrier → X.carrier}
    (hj : IsPlanarMapOffLegs ι hp q j) :
    ∃ κ : X.carrier → ℂ, X.IsPlanarEmbedding κ ∧ range κ = pantsAt (1 / 4) ∧
      (∀ x, κ (q x) = hp (ι x)) ∧
      ∀ w, 1 / 8 ≤ ‖ι w + 1 / 4‖ → 1 / 8 ≤ ‖ι w - 1 / 4‖ → κ (j w) = ι w := by
  obtain ⟨H, hH, hHe⟩ := exists_homeomorph_of_isPlanarHalfTwist hh
  obtain ⟨K, -, -, hK1, hKb, -⟩ := exists_pants_isotopy hh
  have hrange : range ι = pantsAt (1 / 4) := h.2.1
  have hpants : hp '' pantsAt (1 / 4) = pantsAt (1 / 4) := by
    conv_lhs => rw [← (hKb 1).image_eq, image_image]
    simp only [hK1]
    refine Subset.antisymm ?_ fun z hz => ⟨slopingHalfTwist.symm z, ?_, by simp⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (slopingHalfTwist_mem_iff z).2 hz
    · rw [← slopingHalfTwist_mem_iff, Homeomorph.apply_symm_apply]
      exact hz
  have hqd : ∀ x, H (ι (q.toDiffeomorph.symm (q x))) = hp (ι x) := fun x => by
    rw [show q.toDiffeomorph.symm (q x) = x from q.toDiffeomorph.symm_apply_apply x, hHe]
  let κ : X.carrier → ℂ := H ∘ (ι ∘ q.toDiffeomorph.symm)
  have hdom : Manifold.IsSmoothDomain (𝓡∂ 2) κ :=
    (h.1.isSmoothDomain.comp_diffeomorph q.toDiffeomorph.symm).comp_homeomorph H hH.contDiff
      hH.contDiff_symm
  have hor : X.orientation.Preserves PlanarDomain.planeOrientation κ := fun x =>
    Manifold.Orientation.PreservesAt.ofModel_comp _
      ((h.1.preserves _).comp (q.preserves.diffeomorph_symm x)
        (h.1.2.1.mdifferentiable (by simp) _) (q.toDiffeomorph.symm.mdifferentiable (by simp) _))
      (hH.det_pos _) (hH.contDiff.differentiable (by simp) _)
      ((h.1.2.1.comp q.toDiffeomorph.symm.contMDiff).mdifferentiable (by simp) _)
  have hκr : range κ = pantsAt (1 / 4) := by
    have hs : Surjective q.toDiffeomorph.symm := q.toDiffeomorph.symm.surjective
    rw [range_comp, hs.range_comp, hrange, hHe]
    exact hpants
  refine ⟨κ, isPlanarEmbedding_iff.2 ⟨hdom, hor⟩, hκr, hqd, fun w hw1 hw2 => ?_⟩
  obtain ⟨z, hz, hzw⟩ := hpants.symm ▸ (hrange ▸ mem_range_self w : ι w ∈ pantsAt (1 / 4))
  obtain ⟨p, rfl⟩ : ∃ p, ι p = z := by
    have : z ∈ range ι := hrange.symm ▸ hz
    exact this
  rw [← hzw] at hw1 hw2
  obtain ⟨h1, h2⟩ := halfTwist_off_legs hh hw1 hw2
  rw [← hj p w h1 h2 hzw.symm]
  exact (hqd p).trans hzw

/-- **An exchange of legs, moved to the half twist with sloping ends.**  An isotopy of the target
which fixes the three circles carries `q` to a diffeomorphism `L` which is the half twist with
sloping ends in the models, so carries the arc `braidArc i` to `braidArc (i + 1)`. -/
theorem exists_braidMotion (h : IsStandardPants W ι) (q : CollarDiffeo W X) {hp : ℂ → ℂ}
    (hh : IsPlanarHalfTwist (-1) hp) {κ : X.carrier → ℂ} (hκ : ∀ x, κ (q x) = hp (ι x)) :
    ∃ (L : W.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ X.carrier)
      (G : I → X.carrier → X.carrier), W.orientation.Preserves X.orientation L ∧
      (∀ x, κ (L x) = slopingHalfTwist (ι x)) ∧
      (∀ y, L (W.bendIn.outCollar (⟨0, le_rfl⟩, y)) = X.bendIn.outCollar (⟨0, le_rfl⟩, y)) ∧
      Continuous (fun p : I × X.carrier => G p.1 p.2) ∧ (∀ t, Bijective (G t)) ∧
      (∀ x, G 0 x = x) ∧
      (∀ t y, G t (X.bendIn.outCollar (⟨0, le_rfl⟩, y)) = X.bendIn.outCollar (⟨0, le_rfl⟩, y)) ∧
      ∀ x, G 1 (q x) = L x := by
  obtain ⟨H, hH, hHe⟩ := exists_homeomorph_of_isPlanarHalfTwist hh
  obtain ⟨K, hK, hK0, hK1, hKb, hKc⟩ := exists_pants_isotopy hh
  have hrange : range ι = pantsAt (1 / 4) := h.2.1
  obtain ⟨G₀, hG₀, hG₀b, hG₀e⟩ := exists_surfaceIsotopy h.1.continuous h.1.1 hK.continuous
    fun s => hrange.symm ▸ hKb s
  let F : ℂ ≃ₜ ℂ := slopingHalfTwist.trans H.symm
  have hF : PlaneDiffeo.IsOrientedDiffeo F := isOrientedDiffeo_slopingHalfTwist.trans hH.symm
  have hFK : ∀ z, F z = K (1, z) := fun z => H.injective (by
    rw [show H (F z) = slopingHalfTwist z from H.apply_symm_apply _, ← hK1, hHe])
  have hG1 : ∀ x, ι (G₀ 1 x) = F (ι x) := fun x => by
    rw [hG₀e, hFK, Set.Icc.coe_one]
  have hG1' : ∀ y, ι ((Equiv.ofBijective _ (hG₀b 1)).symm y) = F.symm (ι y) := fun y => by
    have := hG1 ((Equiv.ofBijective _ (hG₀b 1)).symm y)
    rw [(Equiv.ofBijective_apply_symm_apply (G₀ 1) (hG₀b 1) y)] at this
    exact F.injective (by rw [F.apply_symm_apply, this])
  have hd := h.1.isSmoothDomain
  let L₁ : W.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ W.carrier :=
    ⟨Equiv.ofBijective _ (hG₀b 1), hd.contMDiff_of_ambient hd hF.contDiff hG1,
      hd.contMDiff_of_ambient hd hF.contDiff_symm hG1'⟩
  have hL₁ : W.orientation.Preserves W.orientation L₁ := fun x =>
    Manifold.IsSmoothDomain.preservesAt_of_ambient _ hG1 (h.1.preserves x)
      (h.1.preserves (L₁ x)) (hF.det_pos _) (hF.contDiff.differentiable (by simp) _)
      (h.1.2.1.mdifferentiable (by simp) _) (h.1.2.1.mdifferentiable (by simp) _)
      (L₁.mdifferentiable (by simp) _)
  have hfix₀ : ∀ (t : I) y, G₀ t (W.bendIn.outCollar (⟨0, le_rfl⟩, y)) =
      W.bendIn.outCollar (⟨0, le_rfl⟩, y) := fun t y =>
    h.1.1 ((hG₀e _ _).trans (hKc _ _ (onCircles_of_isStandardPants h y)))
  have hq : ∀ y, q (W.bendIn.outCollar (⟨0, le_rfl⟩, y)) =
      X.bendIn.outCollar (⟨0, le_rfl⟩, y) := fun y => by
    obtain ⟨ε, hε, hi⟩ := q.inCollar
    obtain ⟨δ, hδ, ho⟩ := q.outCollar
    rcases (y : Circle ⊕ (Circle ⊕ Circle)) with x | x
    · exact ho (⟨0, le_rfl⟩, x) hδ
    · exact hi (⟨0, le_rfl⟩, x) hε
  have hqs : ∀ y, q.toDiffeomorph.symm (X.bendIn.outCollar (⟨0, le_rfl⟩, y)) =
      W.bendIn.outCollar (⟨0, le_rfl⟩, y) := fun y => by
    rw [← hq y]
    exact q.toDiffeomorph.symm_apply_apply _
  refine ⟨L₁.trans q.toDiffeomorph, fun t x => q (G₀ t (q.toDiffeomorph.symm x)),
    fun x => (q.preserves _).comp (hL₁ x) (q.toDiffeomorph.mdifferentiable (by simp) _)
      (L₁.mdifferentiable (by simp) _), fun x => ?_, fun y => ?_, ?_, fun t => ?_, fun x => ?_,
    fun t y => ?_, fun x => ?_⟩
  · show κ (q (G₀ 1 x)) = _
    rw [hκ, hG1, ← hHe]
    exact H.apply_symm_apply _
  · show q (G₀ 1 _) = _
    rw [hfix₀]
    exact hq y
  · exact q.toDiffeomorph.continuous.comp
      (hG₀.comp (continuous_fst.prodMk (q.toDiffeomorph.symm.continuous.comp continuous_snd)))
  · exact q.toDiffeomorph.bijective.comp ((hG₀b t).comp q.toDiffeomorph.symm.bijective)
  · have e : G₀ 0 (q.toDiffeomorph.symm x) = q.toDiffeomorph.symm x :=
      h.1.1 ((hG₀e _ _).trans (by rw [Set.Icc.coe_zero, hK0]))
    show q (G₀ 0 _) = x
    rw [e]
    exact q.toDiffeomorph.apply_symm_apply x
  · show q (G₀ t _) = _
    rw [hqs, hfix₀]
    exact hq y
  · show q (G₀ 1 _) = q (L₁ x)
    rw [show q.toDiffeomorph.symm (q x) = x from q.toDiffeomorph.symm_apply_apply x]
    rfl

end ShortProofs.TuraevViroExtended
