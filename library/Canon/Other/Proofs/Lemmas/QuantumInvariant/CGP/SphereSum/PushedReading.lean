import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PeriodWindow
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.PushedPiece
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumPosition
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumValue

/-!
# The pushed piece read in the window

A surgery that sees the two balls of a self-sum reads the piece after the push by a graph in one
period of space. A motion carries it beside the unit circle, where the reading of the self-sum
takes it to the image of the pushed piece, on the link of the self-sum less the circle and with
the same degrees, so with the value of the piece.

## Main results

* `Canon.ColouredTriple.ColumnPushes.exists_pushedReading`
-/

noncomputable section

open CategoryTheory Set Function Metric Filter
open scoped Real Manifold ContDiff Topology

namespace Canon.ColouredTriple.ColumnPushes

open CircleSurgery Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ} {f : ℝ → ℝ}
  {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → E3}
  {ψ : SphereThree → Y.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → Y.manifold.carrier}

/-- A point beyond the radius `exp (2π)` is seen in the chart of the second ball. -/
private lemma exists_periodTurn {z : E3} (hz : Real.exp (2 * π) ≤ ‖z‖) :
    ∃ w : E3, w ≠ 0 ∧ ‖w‖ ≤ 4 ∧ periodTurnChart w = toSphereThree z ∧
      sphereTurn w = (Real.exp (2 * π))⁻¹ • z ∧ ‖w‖ = 4 * Real.exp (2 * π) / ‖z‖ := by
  have hΛ := Real.exp_pos (2 * π)
  have hz0 : 0 < ‖z‖ := hΛ.trans_le hz
  have hn : ‖sphereTurn ((Real.exp (2 * π))⁻¹ • z)‖ = 4 * Real.exp (2 * π) / ‖z‖ := by
    rw [norm_sphereTurn, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hΛ.le)]
    field_simp
  have h0 : sphereTurn ((Real.exp (2 * π))⁻¹ • z) ≠ 0 := norm_pos_iff.1 (by rw [hn]; positivity)
  refine ⟨_, h0, ?_, ?_, sphereTurn_sphereTurn _, hn⟩
  · rw [hn, div_le_iff₀ hz0]; linarith
  · rw [periodTurnChart_eq h0, sphereTurn_sphereTurn, smul_smul, mul_inv_cancel₀ hΛ.ne', one_smul]

variable (C : ColumnPushes Y φ₁ φ₂ f) (h : X.IsSelfSum Y φ₁ φ₂ e t x)
  (hfx : ∀ j, f (Encircled.lane t.length j) = x j)
  (hg : L.toLink.IsSurgeryGluing Y.manifold.orientation τ ψ σ)
  (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
    toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
  (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
    periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
include hk₁ hk₂ hg

/-- Off the link, a point of the shell between the balls is seen off both. -/
private lemma notMem_balls {z : E3} (h4 : 4 < ‖z‖) (hΛ : ‖z‖ < Real.exp (2 * π))
    (hzL : z ∉ L.toLink.image) :
    ψ (toSphereThree z) ∉ φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4 := by
  have hL : toSphereThree z ∉ L.toLink.sphereImage := fun hm =>
    hzL (toSphereThree_injective.mem_set_image.1 hm)
  rintro (⟨w, hw, e'⟩ | ⟨w, hw, e'⟩)
  · rw [← (hk₁ w hw).2] at e'
    rw [← toSphereThree_injective (hg.exterior_injective (hk₁ w hw).1 hL e')] at h4
    exact h4.not_ge (mem_closedBall_zero_iff.1 hw)
  · rw [← (hk₂ w hw).2] at e'
    have e'' := hg.exterior_injective (hk₂ w hw).1 hL e'
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [periodTurnChart, smul_zero, turnChart_zero] at e''
      exact toSphereThree_ne_northPole z e''.symm
    rw [periodTurnChart_eq hw0] at e''
    rw [← toSphereThree_injective e'', norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_sphereTurn] at hΛ
    have h1 : (1 : ℝ) ≤ 4 / ‖w‖ := by
      rw [le_div_iff₀ (norm_pos_iff.2 hw0), one_mul]
      exact mem_closedBall_zero_iff.1 hw
    nlinarith [Real.exp_pos (2 * π)]

include h hfx

/-- What reads the pushed piece lies in the period that starts in the middle of the column: its
classes there are off the south ray unless they are graph points, and on the sphere of radius
`2 exp (2π)` it is on the side of the row. -/
private lemma bounds_of_mem_pushed {z : E3} (hzL : z ∉ L.toLink.image)
    (hz : ψ (toSphereThree z) ∈ C.pushed.points) :
    (columnRadius 3 < ‖z‖ ∧ ‖z‖ < columnRadius 3 * Real.exp (2 * π)) ∧
      ((∃ u : E3, 2 < ‖u‖ ∧ ‖u‖ ≤ 3 ∧ u ∈ range boxShell ∧ shellProj z = shellProj u) ∨
        ψ (toSphereThree z) ∈ Y.graph.image) ∧
      (‖z‖ = 2 * Real.exp (2 * π) → z 0 = 0 → z 1 < 0) := by
  set Λ := Real.exp (2 * π) with hΛdef
  have hΛ : 7 < Λ := seven_lt_exp_two_pi
  have hcol : ∀ {v : E3} {a b : ℝ}, v ∈ openColumnImage f a b →
      columnRadius b < ‖v‖ ∧ ‖v‖ < columnRadius a ∧ v ∈ range boxShell := by
    rintro _ a b ⟨y, ⟨-, -, hy⟩, rfl⟩
    rw [Function.comp_apply, norm_boxShell_windowColumn]
    exact ⟨strictAnti_columnRadius hy.2, strictAnti_columnRadius hy.1, _, rfl⟩
  have hinj : ∀ {v : E3}, v ∈ closedBall (0 : E3) 4 → ψ (toSphereThree z) = φ₁ v → z = v :=
    fun {v} hv he => toSphereThree_injective <| hg.exterior_injective
      (fun hm => hzL (toSphereThree_injective.mem_set_image.1 hm)) (hk₁ v hv).1
      (he.trans (hk₁ v hv).2.symm)
  have hinj₂ : ∀ {v : E3}, v ∈ collarShell → ψ (toSphereThree z) = φ₂ (sphereTurn v) →
      z = Λ • v := fun {v} hv he => by
    have hw : sphereTurn v ∈ closedBall (0 : E3) 4 :=
      mem_closedBall_zero_iff.2 (sphereTurn_mem_collarShell hv).2.le
    refine toSphereThree_injective <| (hg.exterior_injective
      (fun hm => hzL (toSphereThree_injective.mem_set_image.1 hm)) (hk₂ _ hw).1
      (he.trans (hk₂ _ hw).2.symm)).trans ?_
    rw [periodTurnChart_eq (norm_pos_iff.1 (zero_lt_one.trans (sphereTurn_mem_collarShell hv).1)),
      sphereTurn_sphereTurn]
  rcases C.pushed_cases h hfx hz with ⟨v, hv, e'⟩ | ⟨_, ⟨v, hv, rfl⟩, e'⟩ | ⟨hy, hy₁, hy₂⟩
  · obtain ⟨h1, h2, hr⟩ := hcol hv
    obtain ⟨hρ, hρ'⟩ := columnRadius_mem (14 / 5)
    obtain ⟨hρ2, hρ2'⟩ := columnRadius_mem 2
    have h3 := strictAnti_columnRadius (show (14 / 5 : ℝ) < 3 by norm_num)
    obtain rfl := hinj (mem_closedBall_zero_iff.2 (by linarith)) e'.symm
    exact ⟨⟨by linarith, by nlinarith [(columnRadius_mem 3).1]⟩,
      .inl ⟨z, by linarith, by linarith, hr, rfl⟩, fun h0 => by linarith⟩
  · obtain ⟨h1, h2, hr⟩ := hcol hv
    obtain ⟨hρ, hρ'⟩ := columnRadius_mem (15 / 4)
    have h3 := strictAnti_columnRadius (show (3 : ℝ) < 16 / 5 by norm_num)
    obtain ⟨hρ3, hρ3'⟩ := columnRadius_mem 3
    obtain ⟨hρ4, hρ4'⟩ := columnRadius_mem (16 / 5)
    obtain rfl := hinj₂ ⟨by linarith, by linarith⟩ e'.symm
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ Λ)]
    exact ⟨⟨by nlinarith, by nlinarith⟩,
      .inl ⟨v, by linarith, by linarith, hr, shellProj_exp_smul v⟩, fun h0 => by nlinarith⟩
  · obtain ⟨hρ, hρ'⟩ := columnRadius_mem 3
    have hlow : columnRadius 3 < ‖z‖ := by
      by_contra hle
      rw [not_lt] at hle
      refine hy₁ ⟨z, mem_closedBall_zero_iff.2 (hle.trans ?_),
        ((hk₁ z (mem_closedBall_zero_iff.2 (by linarith))).2).symm⟩
      exact (strictAnti_columnRadius (show (203 / 100 : ℝ) < 3 by norm_num)).le
    refine ⟨⟨hlow, ?_⟩, .inr hy, fun hn _ => ?_⟩
    · by_contra hle
      rw [not_lt] at hle
      have hΛz : Λ ≤ ‖z‖ := by nlinarith
      obtain ⟨w, -, hw4, hwz, -, hwn⟩ := exists_periodTurn hΛz
      refine hy₂ ⟨w, mem_closedBall_zero_iff.2 ?_, by
        rw [← (hk₂ w (mem_closedBall_zero_iff.2 hw4)).2, hwz]⟩
      rw [hwn, ← hΛdef, div_le_div_iff₀ (by linarith) (by linarith [(columnRadius_mem (37/10)).1])]
      nlinarith [strictAnti_columnRadius (show (3 : ℝ) < 37 / 10 by norm_num)]
    · obtain ⟨w, -, hw4, hwz, hwt, hwn⟩ := exists_periodTurn (z := z) (by rw [hn]; linarith)
      have hw2 : ‖w‖ = 2 := by rw [hwn, ← hΛdef, hn]; field_simp; ring
      have hw : φ₂ w ∈ Y.graph.image := by
        rwa [← (hk₂ w (mem_closedBall_zero_iff.2 hw4)).2, hwz]
      obtain ⟨j, k, hk, he⟩ := h.exists_ray₂ ⟨by linarith, by linarith⟩ hw
      have h1 := congrArg (fun q : E3 => q 1) he
      have h1' := congrArg (fun q : E3 => q 1) hwt
      simp [sphereTurn, ModifiedStrand.mirror_apply_o] at h1 h1'
      have h4 : 0 < 4 / ‖w‖ ^ 2 * k := by rw [hw2]; positivity
      rw [h1] at h1'
      exact neg_of_mul_neg_right (by linarith) (inv_nonneg.2 (Real.exp_pos (2 * π)).le)

omit h hfx hg hk₁ hk₂ in
/-- The value with loops on a moved link is that on the link with the same curves and framing
numbers. -/
private lemma valueWithLoops_stage_eq (G : SpaceRibbonGraph r) (M : AmbientIsotopy)
    {L' : SpatialFramedLink} (hn : L'.numComponents = L.numComponents)
    (hc : ∀ i s, L'.curve i s = M.toFun 1 (L.curve (Fin.cast hn i) s))
    (hf : ∀ i, L'.framingNumber i = L.framingNumber (Fin.cast hn i))
    (Ω : Fin L'.numComponents → UnrolledWeightModule r →₀ ℂ) :
    G.valueWithLoops (L.stage M 1).toFramedLink (fun i => Ω (Fin.cast hn.symm i)) =
      G.valueWithLoops L'.toFramedLink Ω := by
  classical
  have hc' : ∀ i, L'.curve i = (L.stage M 1).curve (Fin.cast hn i) := fun i => funext (hc i)
  have hw : ∀ i, IsFraming (L'.curve i) ((L.stage M 1).framing (Fin.cast hn i)) := fun i => by
    rw [hc']; exact (L.stage M 1).isFraming _
  set e₀ : Fin (L.stage M 1).numComponents ≃ Fin L'.numComponents := finCongr hn.symm
  have hk : ∀ k, Fin.cast hn (e₀ k) = k := fun k => Fin.ext rfl
  have haux : ∀ {j k}, j = k → AreFramingsHomotopic (fun t => (L.stage M 1).curve j t)
      (fun t => (L.stage M 1).framing k t) fun t => (L.stage M 1).framing j t := by
    rintro j _ rfl
    exact ((L.stage M 1).isFraming j).homotopic_refl
  set W : SpatialFramedLink := ⟨L'.toLink, fun i => (L.stage M 1).framing (Fin.cast hn i), hw⟩
  have hW : ∀ i, W.framingNumber (e₀ i) = (L.stage M 1).framingNumber i := fun i =>
    SpatialFramedLink.IsIsotopicVia.framingNumber_eq (F := L.stage M 1) (G := W) (e := e₀)
      ⟨.refl, fun _ => .id, fun k s => by
          show (L.stage M 1).curve k s = L'.curve (e₀ k) s
          rw [hc']; exact congrArg (fun j => (L.stage M 1).curve j s) (hk k).symm, fun k => by
        simp [AmbientIsotopy.refl, CircleReparam.id, W, hc']
        exact haux (hk k)⟩ i
  have him : L'.toFramedLink.image = (L.stage M 1).toFramedLink.image := by
    rw [SpatialFramedLink.toFramedLink_image_eq, SpatialFramedLink.toFramedLink_image_eq]
    simp only [Link.image, hc']
    exact (finCongr hn).surjective.iUnion_comp fun i => range ((L.stage M 1).curve i)
  by_cases hd : Disjoint (L.stage M 1).toFramedLink.image G.1.image
  · have hd' : Disjoint L'.toFramedLink.image G.1.image := him.symm ▸ hd
    simp only [SpaceRibbonGraph.valueWithLoops, dif_pos hd, dif_pos hd']
    refine Finset.sum_equiv (Equiv.arrowCongr e₀ (Equiv.refl _)) (fun c => ?_) fun c _ => ?_
    · simp only [Fintype.mem_piFinset]
      refine ⟨fun hm i => hm (e₀.symm i), fun hm i => ?_⟩
      have hm' := hm (e₀ i)
      exact (congrArg c (e₀.symm_apply_apply i)) ▸ hm'
    refine congrArg₂ (· * ·) (Fintype.prod_equiv e₀ _ _ fun i => ?_) ?_
    · exact congrArg (Ω (e₀ i)) (congrArg c (e₀.symm_apply_apply i)).symm
    refine SpaceRibbonGraph.value_eq_value_of_isIsotopic ?_
    refine SpaceRibbonGraph.withLoops_isIsotopic_of_motion (L.stage M 1) L' e₀ .refl
      (fun i => ⟨.id, fun s => ?_, ?_⟩) ?_ c hd hd'
    · show (L.stage M 1).curve i s = L'.curve (e₀ i) s
      rw [hc']; exact congrArg (fun j => (L.stage M 1).curve j s) (hk i).symm
    · have := SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq (L := L'.toLink) hw
        L'.isFraming (e₀ i) ((hW i).trans ((L.framingNumber_stage M i).trans (hf (e₀ i)).symm))
      replace this := (congrArg (fun j => AreFramingsHomotopic (fun t => L'.curve (e₀ i) t)
        (fun t => (L.stage M 1).framing j t) fun t => L'.framing (e₀ i) t) (hk i)).mp this
      simpa [AmbientIsotopy.refl, CircleReparam.id] using this
    · exact .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun i t => congrFun tangentMap_id (G.1.loop i t))
        (fun i t _ => congrFun tangentMap_id (G.1.edge i t)) fun _ _ _ => rfl
  · simp only [SpaceRibbonGraph.valueWithLoops, dif_neg hd,
      dif_neg (show ¬ Disjoint L'.toFramedLink.image G.1.image from him.symm ▸ hd)]

/-- **The pushed piece read in the window.** Read by a link that sees the two balls, the piece
after the push is carried by a motion beside the unit circle, where the reading of the self-sum
takes it to the image of the pushed piece and its colours make up the value of the piece. -/
theorem exists_pushedReading (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hcore : ∀ i s, σ i (s, 0) ∉ Y.graph.image) (hP : ∃ w ∈ t, Projective w.1)
    {A : AmbientIsotopy} {L' U : SpatialFramedLink} {hap : L'.IsApart U}
    (hn : L'.numComponents = L.numComponents)
    {τ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ' : SphereThree → X.manifold.carrier}
    {σ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → X.manifold.carrier}
    {G : SpaceRibbonGraph r}
    {g : Fin (L'.join U hap).numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hU : U.numComponents = 1 ∧
      (∀ k s, U.curve k s = !₂[Real.cos (2 * π * s), -Real.sin (2 * π * s), 0]) ∧
      ∀ k, U.framingNumber k = 0)
    (hL' : ∀ i s, L'.curve i s = windowMap (A.toFun 1 (L.curve (Fin.cast hn i) s)) ∧
      A.toFun 1 (L.curve (Fin.cast hn i) s) ∈ range boxShell ∧
      3 < ‖A.toFun 1 (L.curve (Fin.cast hn i) s)‖)
    (hLf : ∀ i, L'.framingNumber i = L.framingNumber (Fin.cast hn i))
    (hgl : (L'.join U hap).toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ')
    (hR : X.IsReadBy (L'.join U hap) ψ' G g) (hgI : ∀ i, g i ∉ integralDegrees)
    (hcoreX : ∀ i s, σ' i (s, 0) ∉ X.graph.image)
    {E : CircleTimesSphere → X.manifold.carrier} {m : CircleTimesSphere → CircleTimesSphere}
    (hm : IsIsotopicToIdIn (𝓡 3)
      (shellProj '' {v : EuclideanSpace ℝ (Fin 3) | 3 < ‖v‖ ∧ ‖v‖ < 2 * Real.exp (2 * π)}) m)
    (hψ' : ψ' = (E ∘ m) ∘ flatExterior)
    (hE : ∀ v : EuclideanSpace ℝ (Fin 3), 1 < ‖v‖ → ‖v‖ < 4 * Real.exp (2 * π) →
      v ∉ L.toLink.image → ψ (toSphereThree v) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 ∧
        E (shellProj v) = e (ψ (toSphereThree v)))
    (hσU : ∀ k s, m (stereoProd 1 (-s, 0)) ∉ shellProj '' L.toLink.image ∧
      σ' (Fin.natAdd L'.numComponents k) (s, 0) = E (m (stereoProd 1 (-s, 0))))
    (hA : ∀ v ∈ periodShell,
      A.toFun 1 v ∈ periodShell ∧ m (shellProj (A.toFun 1 v)) = shellProj v)
    {Ω : Fin L'.numComponents → UnrolledWeightModule r →₀ ℂ}
    (hΩ : ∀ i, IsKirbyColour r (g (Fin.castAdd U.numComponents i)) (Ω i)) :
    ∃ G₃ : SpaceRibbonGraph r, Disjoint (L'.join U hap).toLink.image G₃.1.image ∧
      ((RibbonPicture.ofGraph G₃.1).map (ψ' ∘ toSphereThree) :
        RibbonPicture _ _ (𝓡 3) X.manifold.carrier) = C.pushed.map e ∧
      ∀ w, Y.IsCGPInvariant w →
        w = L.normalizedValue r (G₃.valueWithLoops L'.toFramedLink Ω) := by
  set Λ := Real.exp (2 * π) with hΛdef
  have hΛ : 7 < Λ := seven_lt_exp_two_pi
  obtain ⟨hρ, hρ'⟩ := columnRadius_mem 3
  have hflat : ∀ {z : E3}, (toSphereThree z).wCoord ≠ 0 →
      toSphereThree z ∉ (Link.unlink 1).sphereImage := fun hw hm' =>
    hw (sphereImage_unlink_one.subset hm')
  -- the reading of the piece through the push
  set D₀ := C.push.symm
  have hD₀ : IsOrientationPreserving Y.manifold.orientation Y.manifold.orientation D₀ :=
    C.push_positive.symm_diffeomorph
  have hfix : ∀ {y}, y ∉ φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4 → D₀ y = y := fun {y} hy => by
    have e' : C.push y = y := (C.push_rest y
      (fun hm' => hy (.inl (image_mono (closedBall_subset_closedBall
        (by linarith [(columnRadius_mem (203 / 100)).2])) hm')))
      fun hm' => hy (.inr (image_mono (closedBall_subset_closedBall ((div_le_self (by norm_num)
        (by linarith [(columnRadius_mem (37 / 10)).1]))) ) hm'))).self_of_nhds
    exact (C.push.symm_apply_eq).2 e'.symm
  have hg'' := hg.postcomp_diffeomorph D₀ hD₀
  have hper : ∀ i s, 4 < ‖L.curve i s‖ ∧ ‖L.curve i s‖ < Λ :=
    norm_curve_mem (fun w hw => (hk₁ w hw).1) fun w hw => (hk₂ w hw).1
  have hpush : ∀ {y}, D₀ y ∈ Y.graph.image → y ∈ C.pushed.points := fun {y} hy => by
    rw [pushed, RibbonPicture.points_map, RibbonPicture.points_ofGraph]
    exact ⟨_, hy, C.push.apply_symm_apply y⟩
  have hcore'' : ∀ i s, (D₀ ∘ σ i) (s, 0) ∉ Y.graph.image := fun i s hm' => by
    have hoff : σ i (s, 0) ∉ φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4 := by
      rintro (⟨w, hw, e'⟩ | ⟨w, hw, e'⟩)
      · exact hg.core_notMem i s ⟨_, (hk₁ w hw).1, ((hk₁ w hw).2).trans e'⟩
      · exact hg.core_notMem i s ⟨_, (hk₂ w hw).1, ((hk₂ w hw).2).trans e'⟩
    rw [Function.comp_apply, hfix hoff] at hm'
    exact hcore i s hm'
  have h0 : (0 : E3) ∈ closedBall (0 : E3) 4 := mem_closedBall_self (by norm_num)
  have hpole : (D₀ ∘ ψ) SphereThree.northPole ∉ Y.graph.image := fun hm' => by
    have e0 : ψ SphereThree.northPole = φ₂ 0 := by
      rw [← (hk₂ 0 h0).2, periodTurnChart, smul_zero, turnChart_zero]
    rcases C.pushed_cases h hfx (hpush hm') with ⟨v, hv, e'⟩ | ⟨_, ⟨v, hv, rfl⟩, e'⟩ | ⟨-, -, h₂⟩
    · obtain ⟨y, -, rfl⟩ := hv
      refine disjoint_left.1 h.disjoint ⟨_, mem_closedBall_zero_iff.2 ?_, e'⟩ (e0 ▸ ⟨0, h0, rfl⟩)
      rw [Function.comp_apply, norm_boxShell_windowColumn]
      linarith [(columnRadius_mem (y 1)).2]
    · obtain ⟨y, -, rfl⟩ := hv
      have e'' := congrArg norm (h.chart₂.injective (e'.trans e0))
      rw [norm_sphereTurn, Function.comp_apply, norm_boxShell_windowColumn, norm_zero] at e''
      have := (columnRadius_mem (y 1)).1
      rw [div_eq_zero_iff] at e''
      rcases e'' with e'' | e'' <;> linarith
    · exact h₂ ⟨0, mem_closedBall_self
        (div_nonneg (by norm_num) (by linarith [(columnRadius_mem (37 / 10)).1])), e0.symm⟩
  obtain ⟨G₂, g₂, hR₂, hP₂⟩ := exists_isReadBy_picture_of_notMem hg'' hcore'' hpole
  have hG₂L : ∀ z ∈ G₂.1.image, z ∉ L.toLink.image := fun z hz hm' =>
    disjoint_left.1 hR₂.disjoint hm' hz
  have hψd : ∀ z ∈ G₂.1.image, MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) z :=
    fun z hz => (hg.isLocalDiffeomorphAt_comp_toSphereThree (hG₂L z hz)).mdifferentiableAt (by simp)
  have hpts : ∀ z ∈ (RibbonPicture.ofGraph G₂.1).points, z ∈ G₂.1.image := fun z hz => by
    rwa [RibbonPicture.points_ofGraph] at hz
  have hP₂' : (RibbonPicture.ofGraph G₂.1).map (ψ ∘ toSphereThree) = C.pushed := by
    rw [pushed, ← hP₂]
    exact (RibbonPicture.map_map_of_eventuallyEq (RibbonPicture.direction_proj G₂.1)
      (fun z _ => Eventually.of_forall fun v => C.push.apply_symm_apply _)
      (fun z hz => (D₀.mdifferentiable (by simp) _).comp z (hψd z (hpts z hz)))
      fun z _ => C.push.mdifferentiable (by simp) _).symm
  have hG₂p : ∀ z ∈ G₂.1.image, ψ (toSphereThree z) ∈ C.pushed.points := fun z hz => by
    rw [← hP₂', RibbonPicture.points_map, RibbonPicture.points_ofGraph]
    exact mem_image_of_mem (ψ ∘ toSphereThree) hz
  have hb := fun z hz => C.bounds_of_mem_pushed h hfx hg hk₁ hk₂ (hG₂L z hz) (hG₂p z hz)
  -- the south ray
  obtain ⟨k₀⟩ : Nonempty (Fin U.numComponents) := ⟨⟨0, by omega⟩⟩
  have hray : ∀ u : ℝ, m (stereoProd 1 (u, 0)) ∉ shellProj '' L.toLink.image ∧
      E (m (stereoProd 1 (u, 0))) ∉ X.graph.image := fun u => by
    obtain ⟨h1, h2⟩ := hσU k₀ (-u)
    rw [neg_neg] at h1 h2
    exact ⟨h1, h2 ▸ hcoreX _ _⟩
  -- the motion beside the circle
  have hS : IsCompact (L.toLink.image ∪ G₂.1.image) :=
    L.toLink.isCompact_image.union G₂.1.isCompact_image
  obtain ⟨M, hM⟩ := exists_ambientIsotopy_periodWindow hm (c := columnRadius 3 / 2)
    (by linarith) (by linarith) hS
    (fun z hz => by
      rw [mul_div_cancel₀ _ two_ne_zero]
      rcases hz with hz | hz
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
        exact ⟨by linarith [(hper i s).1], by nlinarith [(hper i s).2]⟩
      · exact (hb z hz).1)
    (fun z hz u he => by
      rcases hz with hz | hz
      · exact (hray u).1 (he ▸ mem_image_of_mem _ hz)
      obtain ⟨⟨hlo, hhi⟩, ⟨v, h2, h3, ⟨y, rfl⟩, hv⟩ | hy, -⟩ := hb z hz
      · rw [hv, ← hm.apply_of_notMem (shellProj_notMem_middle h2.le h3)] at he
        exact core_ne_shellProj_boxShell u y (hm.bijective.1 he).symm
      · obtain ⟨hB, hEz⟩ := hE z (by linarith) (by nlinarith) (hG₂L z hz)
        exact (hray u).2 (by rw [← he, hEz, h.exterior.mem_image_iff hB]; exact hy))
    fun z hz hn0 h00 => by
      rcases hz with hz | hz
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
        linarith [(hper i s).2]
      · exact (hb z hz).2.2 hn0 h00
  obtain ⟨N, hNo, hSN, hN⟩ := eventually_nhdsSet_iff_exists.1 hM
  have hML : ∀ i s, L'.curve i s = M.toFun 1 (L.curve (Fin.cast hn i) s) := fun i s => by
    set v := L.curve (Fin.cast hn i) s
    obtain ⟨hw, he⟩ := hN v (hSN (.inl (mem_iUnion.2 ⟨_, s, rfl⟩)))
    obtain ⟨hc, hr, -⟩ := hL' i s
    have hv : v ∈ periodShell :=
      ⟨by linarith [(hper (Fin.cast hn i) s).1], by linarith [(hper (Fin.cast hn i) s).2]⟩
    rw [← (hA v hv).2, ← flatExterior_windowMap hr] at he
    obtain ⟨y, hy⟩ := hr
    refine hc.trans (toSphereThree_injective (isSurgeryGluing_flat.exterior_injective ?_
      (hflat hw) (hm.bijective.1 he).symm))
    rw [← hy, windowMap_boxShell]
    exact fun hm' => boxSpace_notMem_unlink y (toSphereThree_injective.mem_set_image.1 hm')
  obtain ⟨G₃, hG₃, hG₃i, hG₃v⟩ := G₂.exists_moved_valueWithLoops M
  have hUw : ∀ k s, (toSphereThree (U.curve k s)).wCoord = 0 := fun k s => by
    refine sphereImage_unlink_one.subset (mem_image_of_mem _ (mem_iUnion.2
      ⟨⟨0, Nat.zero_lt_one⟩, -s, ?_⟩))
    rw [curve_unlink_one, hU.2.1]
    ext a
    fin_cases a <;> simp [HopfPair.horizontalCircle]
  have hoff : ∀ z ∈ N, z ∉ L.toLink.image → M.toFun 1 z ∉ (L'.join U hap).toLink.image :=
    fun z hz hzL hm' => by
      obtain ⟨a, s, ha⟩ := mem_iUnion.1 hm'
      induction a using Fin.addCases with
      | left i =>
        rw [SpatialFramedLink.join_curve_left, hML] at ha
        exact hzL (mem_iUnion.2 ⟨_, s, M.injective_at 1 ha⟩)
      | right k =>
        rw [SpatialFramedLink.join_curve_right] at ha
        exact (hN z hz).1 (ha ▸ hUw k s)
  have hev : ∀ z ∈ N, z ∉ L.toLink.image → 1 < ‖z‖ → ‖z‖ < 4 * Λ →
      ψ' (toSphereThree (M.toFun 1 z)) = e (ψ (toSphereThree z)) := fun z hz hzL h1 h4 => by
    rw [hψ', Function.comp_apply, Function.comp_apply, (hN z hz).2]
    exact (hE z h1 h4 hzL).2
  refine ⟨G₃, ?_, ?_, fun w hw => ?_⟩
  · rw [hG₃i]
    exact disjoint_right.2 fun _ ⟨z, hz, e'⟩ => e' ▸ hoff z (hSN (.inr hz)) (hG₂L z hz)
  · rw [hG₃, ← hP₂']
    have hMd : MDifferentiable (𝓡 3) (𝓡 3) (M.toFun 1) :=
      (M.smooth_at 1).contMDiff.mdifferentiable (by simp)
    refine (RibbonPicture.map_map_of_eventuallyEq (k := e ∘ ψ ∘ toSphereThree)
      (RibbonPicture.direction_proj G₂.1) (fun z hz => ?_) (fun z _ => hMd z)
      fun z hz => (hgl.isLocalDiffeomorphAt_comp_toSphereThree
        (hoff z (hSN (.inr (hpts z hz))) (hG₂L z (hpts z hz)))).mdifferentiableAt (by simp)).trans
      (RibbonPicture.map_map_of_eventuallyEq (RibbonPicture.direction_proj G₂.1)
        (fun z _ => Eventually.of_forall fun _ => rfl) (fun z hz => hψd z (hpts z hz))
        fun z hz => (h.exterior.isLocalDiffeomorphAt _ (C.pushed_notMem h hfx
          (hG₂p z (hpts z hz)))).mdifferentiableAt (by simp)).symm
    obtain ⟨⟨hlo, hhi⟩, -⟩ := hb z (hpts z hz)
    filter_upwards [hNo.mem_nhds (hSN (.inr (hpts z hz))),
      L.toLink.isCompact_image.isClosed.isOpen_compl.mem_nhds (hG₂L z (hpts z hz)),
      (isOpen_lt continuous_const continuous_norm).mem_nhds (show (1 : ℝ) < ‖z‖ by linarith),
      (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖z‖ < 4 * Λ by nlinarith)]
      with v h1 h2 h3 h4 using hev v h1 h2 h3 h4
  -- the degrees
  let D : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toFun := M.toFun 1
      invFun := M.invFun 1
      left_inv := M.left_inv 1
      right_inv := M.right_inv 1
      contMDiff_toFun := (M.smooth_at 1).contMDiff
      contMDiff_invFun := (M.smooth_inv_at 1).contMDiff }
  have hD : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) D :=
    fun p => M.preservesOrientationAt_toFun 1 p
  set K := G₂.1.image ∪ (D ⁻¹' (G.1.image ∪ U.toLink.image) ∪
    (closedBall (0 : E3) 4 ∪ ({z | Λ ≤ ‖z‖} ∪ Nᶜ)))
  have hK : IsClosed K :=
    G₂.1.isCompact_image.isClosed.union (((G.1.isCompact_image.isClosed.union
      U.toLink.isCompact_image.isClosed).preimage D.continuous).union
        (isClosed_closedBall.union ((isClosed_le continuous_const continuous_norm).union
          hNo.isClosed_compl)))
  have hKL : Disjoint L.toLink.image K := disjoint_left.2 fun z hz hzK => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
    rcases hzK with hzK | (hzK | hzK) | hzK | hzK | hzK
    · exact hG₂L _ hzK hz
    · refine disjoint_left.1 hR.disjoint
        (mem_iUnion.2 ⟨Fin.castAdd U.numComponents (Fin.cast hn.symm i), s, ?_⟩) hzK
      rw [SpatialFramedLink.join_curve_left, hML]
      simp [D]; rfl
    · obtain ⟨k, u, hk⟩ := mem_iUnion.1 hzK
      exact hap (Fin.cast hn.symm i) k s u (by rw [hML, hk]; simp [D]; rfl)
    · linarith [(hper i s).1, mem_closedBall_zero_iff.1 hzK]
    · linarith [(hper i s).2, show Λ ≤ ‖L.curve i s‖ from hzK]
    · exact hzK (hSN (.inl hz))
  obtain ⟨jX, hjX⟩ := exists_exteriorMap hgl hR.disjoint hR.carried
  obtain ⟨jY, hjY⟩ := exists_exteriorMap hg'' hR₂.disjoint hR₂.carried
  have hdeg : ∀ i, g₂ (Fin.cast hn i) = g (Fin.castAdd U.numComponents i) := fun i => by
    obtain ⟨μ, hμ⟩ := hg.tubes.exists_isMeridianLoop_union hK hKL (Fin.cast hn i)
    have ha : range (L.curve (Fin.cast hn i)) ⊆ L.toLink.image :=
      fun z ⟨s, e'⟩ => mem_iUnion.2 ⟨_, s, e'⟩
    obtain ⟨δ, hδ, hδm⟩ := hμ.exists_recast ha (K := L.toLink.image ∪ G₂.1.image)
      subset_union_left (union_subset_union_right _ subset_union_left)
    obtain ⟨δ', hδ', hδm'⟩ := hμ.exists_recast ha
      (K := D ⁻¹' ((L'.join U hap).toLink.image ∪ G.1.image))
      (fun z hz => by
        obtain ⟨i', s, rfl⟩ := mem_iUnion.1 hz
        refine .inl (mem_iUnion.2 ⟨Fin.castAdd U.numComponents (Fin.cast hn.symm i'), s, ?_⟩)
        rw [SpatialFramedLink.join_curve_left, hML]
        simp [D]; rfl)
      (by
        rintro z (hz | hz)
        · obtain ⟨a, s, hz⟩ := mem_iUnion.1 hz
          induction a using Fin.addCases with
          | left i' =>
            rw [SpatialFramedLink.join_curve_left, hML] at hz
            exact .inl (mem_iUnion.2 ⟨_, s, D.injective hz⟩)
          | right k =>
            rw [SpatialFramedLink.join_curve_right] at hz
            exact .inr (.inr (.inl (.inr (mem_iUnion.2 ⟨k, s, hz⟩))))
        · exact .inr (.inr (.inl (.inl hz))))
    let ν : C(Circle, ↥((L'.join U hap).toLink.image ∪ G.1.image)ᶜ) :=
      ⟨fun w => ⟨D (δ' w), (δ' w).2⟩,
        (D.continuous.comp (continuous_subtype_val.comp δ'.continuous)).subtype_mk _⟩
    have hν := hδm'.map D hD (γ' := ν) (a' := (L'.join U hap).curve (Fin.castAdd _ i))
      (image_preimage_eq _ D.surjective)
      (fun s _ => by rw [SpatialFramedLink.join_curve_left, hML]; rfl) fun _ => rfl
    rw [hR₂.degree _ δ (jY.comp δ) hδm fun _ => hjY _,
      hR.degree _ ν (jX.comp ν) hν fun _ => hjX _]
    have key : ∀ w, (jY.comp δ w : Y.manifold.carrier) = ψ (toSphereThree (μ w)) ∧
        (μ w : E3) ∉ L.toLink.image ∧ 4 < ‖(μ w : E3)‖ ∧ ‖(μ w : E3)‖ < Λ ∧ (μ w : E3) ∈ N :=
      fun w => by
        have hzL : (μ w : E3) ∉ L.toLink.image := fun hm' => (μ w).2 (.inl hm')
        have h4 : 4 < ‖(μ w : E3)‖ := not_le.1 fun hle =>
          (μ w).2 (.inr (.inr (.inr (.inl (mem_closedBall_zero_iff.2 hle)))))
        have h5 : ‖(μ w : E3)‖ < Λ := not_le.1 fun hle =>
          (μ w).2 (.inr (.inr (.inr (.inr (.inl hle)))))
        refine ⟨?_, hzL, h4, h5, not_not.1 fun hm' =>
          (μ w).2 (.inr (.inr (.inr (.inr (.inr hm')))))⟩
        show (jY (δ w) : Y.manifold.carrier) = _
        rw [hjY, hδ, Function.comp_apply]
        exact hfix (notMem_balls hg hk₁ hk₂ h4 h5 hzL)
    refine (h.exterior.omega_eq (c := jX.comp ν) (c₀ := jY.comp δ) (fun w => ?_) fun w => ?_).symm
    · obtain ⟨e', hzL, h4, h5, -⟩ := key w
      rw [e']
      exact (hE _ (by linarith) (by linarith) hzL).1
    · obtain ⟨e', hzL, h4, h5, hzN⟩ := key w
      rw [e', ← hev _ hzN hzL (by linarith) (by linarith), ← hδ']
      exact hjX _
  have hproj : G₂.HasProjectiveStrand := by
    obtain ⟨eL, eE, -, hcL, hcE, -⟩ := hR₂.carried
    obtain ⟨P, hPr, hPe⟩ := h.row
    obtain ⟨u, hu, hup⟩ := hP
    obtain ⟨j, rfl⟩ := List.get_of_mem hu
    obtain ⟨d, hd, hc⟩ := hPr.exists_colour j
    obtain ⟨⟨eT, s, -, a, -, hdT⟩, -⟩ :=
      (congrArg RibbonPicture.ribbons hPe).symm.subset ⟨d, hd, rfl⟩
    have hcol : d.colour = Y.graph.strandColour eT :=
      congrArg (fun q : RibbonPoint _ (𝓡 3) Y.manifold.carrier => q.colour) hdT
    rw [← hc, hcol] at hup
    cases eT with
    | inl i => exact ⟨.inl (eL.symm i), by
        simpa [EmbeddedRibbonGraph.strandColour, ← hcL] using hup⟩
    | inr i => exact ⟨.inr (eE.symm i), by
        simpa [EmbeddedRibbonGraph.strandColour, ← hcE] using hup⟩
  rw [IsCGPInvariant.eq_normalizedValue hw hτ hg'' hR₂ (fun i => ?_) hproj
    (Ω := fun i => Ω (Fin.cast hn.symm i)) fun i => ?_, ← hG₃v]
  · exact congrArg (L.normalizedValue r) (valueWithLoops_stage_eq G₃ M hn hML hLf Ω)
  · rw [← notMem_integralDegrees, show i = Fin.cast hn (Fin.cast hn.symm i) by simp, hdeg]
    exact hgI _
  · rw [show g₂ i = g (Fin.castAdd U.numComponents (Fin.cast hn.symm i)) by
      rw [← hdeg]; simp]
    exact hΩ _

end Canon.ColouredTriple.ColumnPushes

end
