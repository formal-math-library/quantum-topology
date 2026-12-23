import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SplitInertia
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SurgeryFormula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Content
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumMoved
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumReading
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightArcs

/-!
# The value of a sum

Seen from the first triple, the second triple of a sum along a sphere is a morphism out of the
ends that cross the sphere: when the first shows in the ball of the sphere a drawing that
evaluates, up to a factor, to this morphism, the invariant of the sum is the factor times that of
the first; when the morphism is zero, so is the invariant of every sum.

## Main results

* `Canon.ColouredTriple.exists_sum_content`
-/

noncomputable section

open CategoryTheory Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- A point on the radial lines in the collar is coloured by the end of its line. -/
lemma Skein.IsRadialRow.exists_colour {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {P : SpacePicture κ Coupon}
    {t : List (TangleEnd κ)} {x : Fin t.length → ℝ} (h : IsRadialRow P t x) (j : Fin t.length) :
    ∃ d ∈ P.ribbons, d.colour = (t.get j).1 := by
  have hv : (2 : ℝ) • (!₂[x j, -1, 0] : E3) ∈ collarShell := by
    have hn : ‖(2 : ℝ) • (!₂[x j, -1, 0] : E3)‖ ^ 2 = 4 * (x j ^ 2 + 1) := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      ring_nf
      simp [sq_abs]
    have hx : x j ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (h.abs_lt j)
    refine ⟨?_, ?_⟩ <;> nlinarith [norm_nonneg ((2 : ℝ) • (!₂[x j, -1, 0] : E3)), sq_nonneg (x j)]
  obtain ⟨d, hd, hp⟩ := h.covered j 2 two_pos hv
  obtain ⟨-, i, s, c, -, he, -, hend, -⟩ := h.straight d hd
  rw [show d.framed.proj = _ from hp] at he
  have e0 := congrArg (fun q : E3 => q 0) he
  have e1 := congrArg (fun q : E3 => q 1) he
  simp at e0 e1
  obtain rfl : i = j := h.strictMono.injective (by rw [← e1] at e0; linarith)
  exact ⟨d, hd, hend.1⟩

namespace SpaceRibbonGraph

/-- A graph that shows a row with a projective end in a region has a projective strand. -/
lemma hasProjectiveStrand_of_row {G : SpaceRibbonGraph r} {U : Set E3}
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
    (h : IsRadialRow P t x) (he : (RibbonPicture.ofGraph G.1).restrict U = P)
    (hP : ∃ e ∈ t, Projective e.1) : G.HasProjectiveStrand := by
  obtain ⟨e, het, hproj⟩ := hP
  obtain ⟨j, rfl⟩ := List.get_of_mem het
  obtain ⟨d, hd, hc⟩ := h.exists_colour j
  subst he
  obtain ⟨⟨e, u, hu, a, ha, rfl⟩, -⟩ := hd
  exact ⟨e, by rwa [show G.1.strandColour e = _ from hc]⟩

end SpaceRibbonGraph

namespace ColouredTriple

/-- A value is the normalised value of every generic reading that shows a projective strand. -/
theorem IsCGPInvariant.eq_normalizedValue {X : ColouredTriple r} {x : ℂ}
    (hx : X.IsCGPInvariant x) {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ G g)
    (hgen : ∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ)) (hP : G.HasProjectiveStrand)
    {Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ}
    (hΩ : ∀ i, IsKirbyColour r (g i) (Ω i)) :
    x = L.normalizedValue r (G.valueWithLoops L.toFramedLink Ω) := by
  obtain ⟨hX, hr, D, d, L', Ω', v, hPr, hcomp, hv, rfl⟩ := hx
  obtain ⟨num, G', τ', ψ', σ', hτ', hg', hR', hp', hval⟩ :=
    SurgeryRibbonDiagram.exists_read hPr
  rw [← hval Ω' v hv]
  refine normalizedValue_eq_of_isReadBy hr hX hτ' hg' hR' hτ hg hR
    (fun i k => hcomp.2.elim (fun h => h.2 _ k) fun h => (Fin.cast h.1 (num i)).elim0) hgen
    (fun h0 => hcomp.2.elim (fun h => ?_) fun h => hp' h.2) (fun _ => hP) (Ω := Ω' ∘ num) (Ω' := Ω)
    (fun i => hv.1 (num i)) hΩ
  exact absurd ((Fin.equiv_iff_eq.1 ⟨num⟩).symm.trans h0) h.1

/-- **The content of a capped ball.** A triple with a capped ball, one of whose ends is
projective, counts in sums as one morphism `c` out of the ends: if the first triple of a sum shows
in the box of the ball a drawing of a diagram `d` with `a • d = c`, then the invariant of the sum
is `a` times that of the first. If `c` is zero, the sums have invariant zero whatever the first
shows there. -/
theorem exists_sum_content (Y₂ : ColouredTriple r) (hc₂ : ConnectedSpace Y₂.manifold.carrier)
    (hY₂ : Y₂.IsCompatible)
    (hω₂ : ∃ γ : C(Circle, ↥Y₂.graph.imageᶜ),
      ∀ m : ℤ, Y₂.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ))
    (φ₂ : E3 → Y₂.manifold.carrier) {t : List (TangleEnd (UnrolledWeightModule r))}
    (hP : ∃ e ∈ t, Projective e.1) :
    ∃ c : endsObject id t ⟶ endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))),
      ∀ (X Y₁ : ColouredTriple r) (φ₁ : E3 → Y₁.manifold.carrier)
        (e₁ : Y₁.manifold.carrier → X.manifold.carrier)
        (e₂ : Y₂.manifold.carrier → X.manifold.carrier) (x : Fin t.length → ℝ),
        X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x → ConnectedSpace Y₁.manifold.carrier →
        (∃ γ : C(Circle, ↥Y₁.graph.imageᶜ),
          ∀ m : ℤ, Y₁.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) →
        ∀ xX x₁ : ℂ, X.IsCGPInvariant xX → Y₁.IsCGPInvariant x₁ →
          (c = 0 → xX = 0) ∧
          ∀ (P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))
            (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t [])
            (a : ℂ), IsDrawing P d →
            (RibbonPicture.ofGraph Y₁.graph).restrict ((φ₁ ∘ ballBox) '' closedBox) =
              P.map (φ₁ ∘ ballBox) →
            a • d.eval id (fun _ _ f => f) = c → xX = a * x₁ := by
  classical
  have hread := fun (X : ColouredTriple r) (hc : ConnectedSpace X.manifold.carrier)
    (_ : X.IsCompatible) => X.exists_surgery_isReadBy hc
  by_cases hex : ∃ (X Y₁ : ColouredTriple r) (φ₁ : E3 → Y₁.manifold.carrier)
      (e₁ : Y₁.manifold.carrier → X.manifold.carrier)
      (e₂ : Y₂.manifold.carrier → X.manifold.carrier) (x : Fin t.length → ℝ),
      X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x ∧ ConnectedSpace Y₁.manifold.carrier ∧
      Y₁.IsCompatible ∧ ∃ γ : C(Circle, ↥Y₁.graph.imageᶜ),
          ∀ m : ℤ, Y₁.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)
  swap
  · exact ⟨0, fun X Y₁ φ₁ e₁ e₂ x h hc hω xX x₁ _ h₁ =>
      (hex ⟨X, Y₁, φ₁, e₁, e₂, x, h, hc, h₁.1, hω⟩).elim⟩
  obtain ⟨X₀, Y₀, φ₀, a₀, b₀, x₀, h₀, hc₀, hY₀, hω₀⟩ := hex
  obtain ⟨L₂, τ₂, ψ₂, σ₂, hτ₂, hg₂, hcore₂, hclass₂, hk₂, hd₂⟩ :=
    exists_turnRead hread Y₂ hc₂ hY₂ hω₂ h₀.chart₂
  obtain ⟨L₀, τ₀, ψ₀, σ₀, hτ₀, hg₀, hcore₀, hclass₀, hpole₀, hk₀, hd₀⟩ :=
    exists_chartRead hread Y₀ hc₀ hY₀ hω₀ h₀.chart₁
  obtain ⟨hap₀, ψX₀, σX₀, G₀, g₀, H₀, gH₀, -, -, hS₀, -⟩ := h₀.exists_reading hg₀ hτ₀ hcore₀
    hclass₀ hpole₀ hk₀ hd₀ hg₂ hτ₂ hcore₂ hclass₂ hk₂ hd₂
  -- the box
  obtain ⟨B, hB⟩ := exists_motion_ballBox
  set f := B.symm.toFun 1 with hfdef
  have hbf : ∀ w, ballBox (f w) = w := fun w => hB ▸ B.right_inv 1 w
  have hfb : ∀ v, f (ballBox v) = v := fun v => hB ▸ B.left_inv 1 v
  have hbd : Differentiable ℝ ballBox := hB ▸ (B.smooth_at 1).differentiable (by simp)
  have hfd : Differentiable ℝ f := (B.symm.smooth_at 1).differentiable (by simp)
  have hbox : ∀ z ∈ closedBox, ballBox z ∈ ball (0 : E3) 4 := fun z hz =>
    ballBox_mem_ball (hz 0)
      ⟨by linarith [(abs_le.1 (hz 1)).1], by linarith [(abs_le.1 (hz 1)).2]⟩ (hz 2)
  have hmid : ∀ w ∈ closedBall (0 : E3) 1, f w ∈ modelBox := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := closedBall_one_subset_ballBox hw
    rwa [hfb]
  have hL₂ball : ∀ j s, L₂.curve j s ∈ ball (0 : E3) 1 := fun j s => by
    rw [← hg₂.tubes.core j s]; exact hd₂ j _
  have hsub₂ : L₂.toLink.image ⊆ ball 0 1 := fun z hz => by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hz
    exact hL₂ball j s
  -- a moved picture in the collar
  have hQ : ∀ {T T' : SpaceRibbonGraph r}
      {R : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))},
      RibbonPicture.ofGraph T'.1 = (RibbonPicture.ofGraph T.1).map f →
      (RibbonPicture.ofGraph T.1).restrict collarShell = R →
      ((RibbonPicture.ofGraph T'.1).restrict (ballBox ⁻¹' collarShell)).map ballBox = R := by
    intro T T' R hT' hR
    exact SpaceRibbonGraph.restrict_collar_of_moved hB hT' hR
  have hrows : ∀ {T' : SpaceRibbonGraph r} {t' : List (TangleEnd (UnrolledWeightModule r))}
      {x : Fin t'.length → ℝ}
      {R : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))},
      IsRadialRow R t' x →
      ((RibbonPicture.ofGraph T'.1).restrict (ballBox ⁻¹' collarShell)).map ballBox = R →
      IsStraightRow (RibbonPicture.ofGraph T'.1) t' x (-(1 + 1 / 20)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph T'.1) [] Fin.elim0 1 (1 + 1 / 20) := by
    intro T' t' x R hR hTR
    rw [show (1 : ℝ) + 1 / 20 = 21 / 20 by norm_num]
    exact ⟨(hR.isStraightRow (RibbonPicture.direction_proj T'.1) hTR (by norm_num)).mono (by
      norm_num)
        le_rfl,
      hR.isStraightRow_top hTR _⟩
  -- the graph of the second triple in the box
  obtain ⟨G₀', hG₀', hG₀i, -⟩ := G₀.exists_moved_valueWithLoops B.symm
  obtain ⟨R₀, hR₀, hR₀e⟩ := hS₀.row
  have hcollar : collarShell ⊆ (closedBall (0 : E3) 1)ᶜ := fun z hz hm => by
    linarith [mem_closedBall_zero_iff.1 hm, hz.1]
  have hG₀c : (RibbonPicture.ofGraph G₀.1).restrict collarShell = R₀ := by
    rw [← RibbonPicture.restrict_restrict _ hcollar, hS₀.outside,
      RibbonPicture.restrict_restrict _ hcollar, hR₀e]
  have hrow₀ : IsStraightRow (RibbonPicture.ofGraph G₀'.1) t x₀ (-(1 + 1 / 25)) (-1) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hrows hR₀ (hQ hG₀' hG₀c)).1
    have hle : columnBox (-(1 + 1 / 25)) (-1) ⊆ columnBox (-(1 + 1 / 20)) (-1) :=
      columnBox_subset (by norm_num) le_rfl
    exact ⟨h1, h2, subset_empty_iff.1 fun c hc => h3 ▸ ⟨hc.1, hc.2.imp fun _ hp => hle hp⟩,
      fun j y hy => h4 j y ⟨le_trans (by norm_num) hy.1, hy.2⟩,
      fun d hd hU => h5 d hd (hle hU)⟩
  set L₂' := L₂.stage B.symm 1
  have hL₂' : L₂'.toFramedLink.image = f '' L₂.toLink.image :=
    SpatialFramedLink.image_stage_toFramedLink L₂ B.symm
  have hL₂box : L₂'.toFramedLink.image ⊆ modelBox := by
    rw [hL₂']
    rintro _ ⟨w, hw, rfl⟩
    exact hmid w (ball_subset_closedBall (hsub₂ hw))
  have hL₂G₀ : Disjoint L₂'.toFramedLink.image G₀'.1.image := by
    rw [hL₂', hG₀i, disjoint_image_iff (B.symm.injective_at 1)]
    exact hS₀.read.disjoint.mono_left
      (subset_union_right.trans (SpatialFramedLink.image_join hap₀).ge)
  choose α hα using fun j =>
    QuotientAddGroup.mk_surjective (g₀ (Fin.natAdd L₀.numComponents j))
  set Ω₂ : Fin L₂.numComponents → UnrolledWeightModule r →₀ ℂ := fun j => kirbyColour r (α j)
  have hΩ₂ : ∀ j, IsKirbyColour r (g₀ (Fin.natAdd L₀.numComponents j)) (Ω₂ j) := fun j =>
    ⟨α j, fun m e => hS₀.nonintegral (Fin.natAdd L₀.numComponents j) m (by rw [← hα j, e]),
      hα j, rfl⟩
  obtain ⟨c, hc⟩ := SpaceRibbonGraph.exists_content hP (hR₀.isCollared (hQ hG₀' hG₀c)) hrow₀
    L₂'.toFramedLink hL₂box hL₂G₀ Ω₂
  set D₂ := deltaPlus r ^ L₂.sigmaPos * deltaMinus r ^ L₂.sigmaNeg with hD₂
  refine ⟨D₂⁻¹ • c, fun X Y₁ φ₁ a₁ a₂ x h hc₁ hω₁ xX x₁ hX hY₁ => ?_⟩
  have hr : ¬ 4 ∣ r := hY₁.2.1
  have hD : D₂ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (deltaPlus_ne_zero hr)) (pow_ne_zero _ (deltaMinus_ne_zero hr))
  -- the sum read in space
  obtain ⟨L₁, τ₁, ψ₁, σ₁, hτ₁, hg₁, hcore₁, hclass₁, hpole₁, hk₁, hd₁⟩ :=
    exists_chartRead hread Y₁ hc₁ hY₁.1 hω₁ h.chart₁
  obtain ⟨hap, ψ, σ, G, g, G₁, g₁, hτ, hg, hS, -⟩ := h.exists_reading hg₁ hτ₁ hcore₁
    hclass₁ hpole₁ hk₁ hd₁ hg₂ hτ₂ hcore₂ hclass₂ hk₂ hd₂
  obtain ⟨R, hR, hRe⟩ := hS.row
  have hGc : (RibbonPicture.ofGraph G.1).restrict collarShell = R := by
    rw [← RibbonPicture.restrict_restrict _ hcollar, hS.outside,
      RibbonPicture.restrict_restrict _ hcollar, hRe]
  choose β hβ using fun i => QuotientAddGroup.mk_surjective (g₁ i)
  set Ω₁ : Fin L₁.numComponents → UnrolledWeightModule r →₀ ℂ := fun i => kirbyColour r (β i)
  have hΩ₁ : ∀ i, IsKirbyColour r (g₁ i) (Ω₁ i) := fun i =>
    ⟨β i, fun m e => hS.nonintegral₁ i m (by rw [← hβ i, e]), hβ i, rfl⟩
  have hΩ : ∀ i, IsKirbyColour r (g i) (Sum.elim Ω₁ Ω₂ (finSumFinEquiv.symm i)) := fun i => by
    induction i using Fin.addCases with
    | left i =>
      rw [hS.degree_castAdd, finSumFinEquiv_symm_apply_castAdd]
      exact hΩ₁ i
    | right j =>
      rw [hS.degree_natAdd_eq hS₀ hg₂ hsub₂ j, finSumFinEquiv_symm_apply_natAdd]
      exact hΩ₂ j
  rw [hX.eq_normalizedValue hτ hg hS.read hS.nonintegral
      (SpaceRibbonGraph.hasProjectiveStrand_of_row hR hGc hP) hΩ]
  -- moved into the box
  obtain ⟨G', hG', hGi, hGv⟩ := G.exists_moved_valueWithLoops B.symm
  obtain ⟨G₁', hG₁', hG₁i, hG₁v⟩ := G₁.exists_moved_valueWithLoops B.symm
  have hF₂inj := hg₂.injOn_comp_toSphereThree
  have hin : (RibbonPicture.ofGraph G.1).restrict (ball 0 4) =
      (RibbonPicture.ofGraph G₀.1).restrict (ball 0 4) := by
    refine RibbonPicture.eq_of_map_eq hF₂inj (fun z hz =>
      (bijective_differential (hg₂.isLocalDiffeomorphAt_comp_toSphereThree hz) (by simp)).injective)
      (fun z hz => ?_) (fun z hz => ?_) (fun q hq => RibbonPicture.direction_proj G.1 q hq.1)
      (fun q hq => RibbonPicture.direction_proj G₀.1 q hq.1) (hS.inside.trans hS₀.inside.symm)
    · exact fun hm => disjoint_left.1 hS.read.disjoint
        ((SpatialFramedLink.image_join hap).ge (.inr hm))
        ((RibbonPicture.points_ofGraph G.1).le (RibbonPicture.points_restrict_subset _ _ hz))
    · exact fun hm => disjoint_left.1 hS₀.read.disjoint
        ((SpatialFramedLink.image_join hap₀).ge (.inr hm))
        ((RibbonPicture.points_ofGraph G₀.1).le (RibbonPicture.points_restrict_subset _ _ hz))
  have hpre4 : f ⁻¹' closedBox ⊆ ball (0 : E3) 4 := fun w hw => hbf w ▸ hbox _ hw
  have hGbox : (RibbonPicture.ofGraph G'.1).restrict closedBox =
      (RibbonPicture.ofGraph G₀'.1).restrict closedBox := by
    rw [SpaceRibbonGraph.restrict_of_moved hG', SpaceRibbonGraph.restrict_of_moved hG₀',
      ← RibbonPicture.restrict_restrict _ hpre4, hin, RibbonPicture.restrict_restrict _ hpre4]
  have hpre1 : f ⁻¹' closedBoxᶜ ⊆ (closedBall (0 : E3) 1)ᶜ := fun w hw hm =>
    hw (RibbonTangle.modelBox_subset_closedBox (hmid w hm))
  have hGout : (RibbonPicture.ofGraph G₁'.1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph G'.1).restrict closedBoxᶜ := by
    rw [SpaceRibbonGraph.restrict_of_moved hG', SpaceRibbonGraph.restrict_of_moved hG₁',
      ← RibbonPicture.restrict_restrict _ hpre1, ← hS.outside,
      RibbonPicture.restrict_restrict _ hpre1]
  set L₁' := L₁.stage B.symm 1
  have hband : ∀ i, ((L₁.join L₂ hap).stage B.symm 1).toFramedLink.band i =
      Sum.elim L₁'.toFramedLink.band L₂'.toFramedLink.band (finSumFinEquiv.symm i) :=
    SpatialFramedLink.band_stage_join hap B.symm
  have hL₁' : L₁'.toFramedLink.image = f '' L₁.toLink.image :=
    SpatialFramedLink.image_stage_toFramedLink L₁ B.symm
  have hout₁ : ∀ i s, L₁.curve i s ∉ closedBall (0 : E3) 4 := fun i s hm =>
    (hk₁ _ hm).1 (mem_image_of_mem _ (mem_iUnion.2 ⟨i, s, rfl⟩))
  have hcol : Disjoint L₁'.toFramedLink.image (columnBox (-(1 + 1 / 20)) (1 + 1 / 20)) := by
    rw [hL₁']
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hm
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hw
    refine hout₁ i s (ball_subset_closedBall ?_)
    rw [← hbf (L₁.curve i s)]
    exact ballBox_mem_ball hm.1 ⟨by linarith [hm.2.2.1], by linarith [hm.2.2.2]⟩ hm.2.1
  have hL₁G : Disjoint L₁'.toFramedLink.image G'.1.image := by
    rw [hL₁', hGi, disjoint_image_iff (B.symm.injective_at 1)]
    exact hS.read.disjoint.mono_left
      (subset_union_left.trans (SpatialFramedLink.image_join hap).ge)
  have hrow' := hrows hR (hQ hG' hGc)
  refine ⟨fun hc0 => ?_, fun P d a hd hPd had => ?_⟩
  · have hval := hc (L := ((L₁.join L₂ hap).stage B.symm 1).toFramedLink)
      (L₁ := L₁'.toFramedLink) finSumFinEquiv.symm hband Ω₁ G' (δ := 1 / 20) (by norm_num) hcol
      hL₁G hGbox hrow'.1 hrow'.2 (n := 0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (by rw [Fin.sum_univ_zero, (smul_eq_zero.1 hc0).resolve_left (inv_ne_zero hD)])
    simp only [Fin.sum_univ_zero] at hval
    rw [← hGv (L₁.join L₂ hap) fun i => Sum.elim Ω₁ Ω₂ (finSumFinEquiv.symm i),
      SpatialFramedLink.normalizedValue]
    exact (congrArg (· / _) hval).trans (zero_div _)
  have had' : (a * D₂) • d.eval id (fun _ _ f => f) = c := by
    rw [mul_comm, ← smul_smul, had, smul_smul, mul_inv_cancel₀ hD, one_smul]
  have hPbox : (RibbonPicture.ofGraph G₁'.1).restrict closedBox = P := by
    set F₁ := ψ₁ ∘ toSphereThree
    have hV₁ : InjOn F₁ L₁.toLink.imageᶜ := hg₁.injOn_comp_toSphereThree
    have h4 : ∀ w ∈ closedBall (0 : E3) 4, w ∈ L₁.toLink.imageᶜ := fun w hw hm =>
      (hk₁ w hw).1 (mem_image_of_mem _ hm)
    have hgerm : ∀ z ∈ closedBox, F₁ ∘ ballBox =ᶠ[𝓝 z] φ₁ ∘ ballBox := fun z hz => by
      filter_upwards [hbd.continuous.continuousAt.eventually
        (isOpen_ball.mem_nhds (hbox z hz))] with u hu using (hk₁ _ (ball_subset_closedBall hu)).2
    have hPpts : P.points ⊆ closedBox := fun z hz => by
      obtain ⟨h0, h1, h2⟩ := hd.1 z hz
      intro k
      fin_cases k
      exacts [h0.le, h1, h2.le]
    have hPdir : ∀ q ∈ P.ribbons, q.direction.proj = q.framed.proj := fun q hq => by
      have hm : (tangentMap (𝓡 3) (𝓡 3) (φ₁ ∘ ballBox) q.framed,
          tangentMap (𝓡 3) (𝓡 3) (φ₁ ∘ ballBox) q.direction, q.colour) ∈
          ((RibbonPicture.ofGraph Y₁.graph).restrict ((φ₁ ∘ ballBox) '' closedBox)).ribbons :=
        hPd ▸ ⟨q, hq, rfl⟩
      exact (h.chart₁.injective.comp (hB ▸ B.injective_at 1))
        (RibbonPicture.direction_proj Y₁.graph _ hm.1 :)
    have hG₁V : G₁.1.image ⊆ L₁.toLink.imageᶜ := fun z hz =>
      disjoint_right.1 hS.read₁.disjoint hz
    have hd₁' : ∀ z ∈ L₁.toLink.imageᶜ, Injective (mfderiv (𝓡 3) (𝓡 3) F₁ z) := fun z hz =>
      (bijective_differential (hg₁.isLocalDiffeomorphAt_comp_toSphereThree hz) (by simp)).injective
    have hkey : (RibbonPicture.ofGraph G₁.1).restrict (ballBox '' closedBox) = P.map ballBox := by
      refine RibbonPicture.eq_of_map_eq hV₁ hd₁' ?_ ?_
        (fun q hq => RibbonPicture.direction_proj G₁.1 q hq.1) ?_ ?_
      · exact (RibbonPicture.points_restrict_subset _ _).trans
          ((RibbonPicture.points_ofGraph G₁.1).le.trans hG₁V)
      · rw [RibbonPicture.points_map]
        rintro _ ⟨z, hz, rfl⟩
        exact h4 _ (ball_subset_closedBall (hbox z (hPpts hz)))
      · rintro _ ⟨q, hq, rfl⟩
        exact congrArg ballBox (hPdir q hq)
      rw [RibbonPicture.map_map_of_eventuallyEq (g := ballBox) (f := F₁) (k := φ₁ ∘ ballBox) hPdir
        (fun z hz => hgerm z (hPpts hz)) (fun z _ => (hbd z).mdifferentiableAt)
        (fun z hz => (hg₁.isLocalDiffeomorphAt_comp_toSphereThree
          (h4 _ (ball_subset_closedBall (hbox z (hPpts hz))))).mdifferentiableAt (by simp)),
        ← hPd, ← hS.picture₁, RibbonPicture.restrict_map]
      refine congrArg _ (RibbonPicture.restrict_congr _ fun z hz => ?_)
      rw [RibbonPicture.points_ofGraph] at hz
      refine ⟨?_, fun ⟨u, hu, e⟩ => ⟨u, hu, ?_⟩⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, (hgerm u hu).self_of_nhds.symm⟩
      · exact hV₁ (h4 _ (ball_subset_closedBall (hbox u hu))) (hG₁V hz)
          ((hgerm u hu).self_of_nhds.trans e)
    have hpre : f ⁻¹' closedBox = ballBox '' closedBox := Set.ext fun w =>
      ⟨fun hw => ⟨f w, hw, hbf w⟩, by rintro ⟨u, hu, rfl⟩; rwa [mem_preimage, hfb]⟩
    rw [SpaceRibbonGraph.restrict_of_moved hG₁', hpre, hkey,
      RibbonPicture.map_map_of_eventuallyEq (g := ballBox) (f := f) (k := id) hPdir
        (fun z _ => Eventually.of_forall hfb) (fun z _ => (hbd z).mdifferentiableAt)
        (fun z _ => (hfd _).mdifferentiableAt), RibbonPicture.map_id_self]
  rw [hY₁.eq_normalizedValue hτ₁ hg₁ hS.read₁ hS.nonintegral₁
      (SpaceRibbonGraph.hasProjectiveStrand_of_row hR hRe hP) hΩ₁]
  have hval := hc (L := ((L₁.join L₂ hap).stage B.symm 1).toFramedLink)
    (L₁ := L₁'.toFramedLink) finSumFinEquiv.symm hband Ω₁ G' (δ := 1 / 20) (by norm_num) hcol
    hL₁G hGbox hrow'.1 hrow'.2 (n := 1) (fun _ => G₁') (fun _ => a * D₂) (fun _ => d)
    (fun _ => hGout) (fun _ => hPbox ▸ hd) (fun _ => hrows hR (hQ hG₁' hRe))
    (by rw [Fin.sum_univ_one]; exact had')
  simp only [Fin.sum_univ_one] at hval
  rw [hG₁v L₁ Ω₁] at hval
  rw [← hGv (L₁.join L₂ hap) fun i => Sum.elim Ω₁ Ω₂ (finSumFinEquiv.symm i)]
  rw [SpatialFramedLink.normalizedValue, SpatialFramedLink.normalizedValue]
  obtain ⟨hp, hm⟩ := SpatialFramedLink.sigma_join_of_ball hap (R := 2)
    (fun i s => lt_of_lt_of_le (by norm_num : (2 : ℝ) < 4)
      (le_of_lt (not_le.1 fun hle => hout₁ i s (mem_closedBall_zero_iff.2 hle))))
    (fun j s => (mem_ball_zero_iff.1 (hL₂ball j s)).le.trans (by norm_num))
  rw [hp, hm]
  refine (congrArg (· / _) hval).trans ?_
  simp only [hD₂]
  have := deltaPlus_ne_zero hr
  have := deltaMinus_ne_zero hr
  field_simp
  ring

end ColouredTriple

end Canon

end
