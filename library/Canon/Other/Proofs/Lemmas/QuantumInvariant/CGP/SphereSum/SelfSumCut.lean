import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ColumnPictures
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.PushedReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SplitColumn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.StackedGraph
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTrim

/-!
# The cut triple in the column of the self-sum

The two balls of the triple that is cut are pushed into the column across the sphere. So the
value of that triple is the value, with the link of the self-sum, of a graph that is the graph of
the self-sum off the cube of the column and draws there a diagram onto no ends followed by one
from no ends; every graph in space carried onto a sphere that shows the two balls is valued by the
trace of these two.

## Main results

* `Canon.ColouredTriple.IsSelfSum.exists_cutValue`
-/

noncomputable section

open Set Function Metric Filter
open scoped Real Manifold ContDiff Topology CategoryTheory

namespace Canon.ColouredTriple

open CircleSurgery Skein Skein.RibbonTangle UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The stretch of the heights that takes `3 * y - 15 / 2` as new height at time one. -/
private def stretch : AmbientIsotopy where
  toFun u p := !₂[p 0, Real.exp (u * Real.log 3) * p 1 - u * (15 / 2), p 2]
  invFun u p := !₂[p 0, Real.exp (-(u * Real.log 3)) * (p 1 + u * (15 / 2)), p 2]
  smooth := contDiff_euclidean.2 fun j => by fin_cases j <;> simp [Function.uncurry] <;> fun_prop
  smooth_inv := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [Function.uncurry] <;> fun_prop
  left_inv u x := by
    ext j
    fin_cases j <;> simp [← mul_assoc, ← Real.exp_add]
  right_inv u x := by
    ext j
    fin_cases j <;> simp [← mul_assoc, ← Real.exp_add]
  map_zero x := by ext j; fin_cases j <;> simp

private lemma stretch_one : stretch.toFun 1 = axisAffine ![1, 3, 1] !₂[0, -(15 / 2), 0] :=
  funext fun z => PiLp.ext fun i => by
    fin_cases i <;> simp [stretch, Real.exp_log]
    ring

private lemma stretch_preimage (a b : ℝ) :
    stretch.toFun 1 ⁻¹' columnBox a b = columnBox ((a + 15 / 2) / 3) ((b + 15 / 2) / 3) := by
  ext z
  simp [stretch_one, columnBox]
  intros
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

private abbrev pic (G : SpaceRibbonGraph r) :=
  RibbonPicture.ofGraph G.1

/-- **The cut in the column.** Let a link `L` read the piece, seeing the balls in the standard
chart and in the scaled chart of the pole, let `L'` and the circle read the self-sum beside the
circle, and let `G₁` be that reading after coordinates `B` of the column. Then for some diagrams
`d₁` onto no ends and `d₂` from no ends a graph equal to `G₁` off the cube draws `d₁.comp d₂`
there between straight rows, its value with the moved link and Kirby colours is the value of the
piece times the normalisation, and every graph in space that an orientation-preserving
diffeomorphism carries onto a sphere that shows the pictures of the two balls is valued by the
trace of the composite. -/
theorem IsSelfSum.exists_cutValue (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    (hP : ∃ w ∈ t, CategoryTheory.Projective w.1)
    (hY₁ : (RibbonPicture.ofGraph Y.graph).restrict (φ₁ '' closedBall 0 4) = P₁.map φ₁)
    (hY₂ : (RibbonPicture.ofGraph Y.graph).restrict (φ₂ '' closedBall 0 4) = P₂.map φ₂)
    (hd₁ : ∀ q ∈ P₁.ribbons, q.direction.proj = q.framed.proj)
    (hd₂ : ∀ q ∈ P₂.ribbons, q.direction.proj = q.framed.proj)
    (hc₁ : ∀ c ∈ P₁.coupons, ∀ p, ‖c.1 p‖ < 1) (hc₂ : ∀ c ∈ P₂.coupons, ∀ p, ‖c.1 p‖ < 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ s, 0 < deriv f s)
    (hfx : ∀ j, f (Encircled.lane t.length j) = x j)
    {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : SphereThree → Y.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → Y.manifold.carrier}
    (hg : L.toLink.IsSurgeryGluing Y.manifold.orientation τ ψ σ)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hk₁ : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4,
      toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4,
      periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
    (hcore : ∀ i s, σ i (s, 0) ∉ Y.graph.image)
    {A : AmbientIsotopy} {L' U : SpatialFramedLink} {hap : L'.IsApart U}
    (hn : L'.numComponents = L.numComponents)
    {τ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ' : SphereThree → X.manifold.carrier}
    {σ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → X.manifold.carrier}
    {G₀ : SpaceRibbonGraph r}
    {g : Fin (L'.join U hap).numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hU : U.numComponents = 1 ∧
      (∀ k s, U.curve k s = !₂[Real.cos (2 * π * s), -Real.sin (2 * π * s), 0]) ∧
      ∀ k, U.framingNumber k = 0)
    (hL' : ∀ i s, L'.curve i s = windowMap (A.toFun 1 (L.curve (Fin.cast hn i) s)) ∧
      A.toFun 1 (L.curve (Fin.cast hn i) s) ∈ range boxShell ∧
      3 < ‖A.toFun 1 (L.curve (Fin.cast hn i) s)‖)
    (hLf : ∀ i, L'.framingNumber i = L.framingNumber (Fin.cast hn i))
    (hgl : (L'.join U hap).toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ')
    (hR : X.IsReadBy (L'.join U hap) ψ' G₀ g)
    (hGP : (RibbonPicture.ofGraph G₀.1).map (ψ' ∘ toSphereThree) = RibbonPicture.ofGraph X.graph)
    (hgI : ∀ i, g i ∉ integralDegrees) (hcoreX : ∀ i s, σ' i (s, 0) ∉ X.graph.image)
    (hwin : ∀ v ∈ range boxShell, ‖v‖ ≤ 3 → windowMap v ∉ (L'.join U hap).toLink.image ∧
      ψ' (toSphereThree (windowMap v)) = e (φ₁ v))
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
    {B : AmbientIsotopy}
    (hmem : ∀ W' ⊆ columnBox (-2) 5,
      ∀ z ∈ L'.toLink.image ∪ (G₀.1.image ∪ (boxSpace ∘ windowColumn f) '' columnBox 2 4),
        B.toFun 1 z ∈ W' ↔ z ∈ (boxSpace ∘ windowColumn f) '' W')
    (hgerm : ∀ z ∈ L'.toLink.image ∪ (G₀.1.image ∪ (boxSpace ∘ windowColumn f) '' columnBox 2 4),
      z ∈ (boxSpace ∘ windowColumn f) '' columnBox (-2) 5 →
        (boxSpace ∘ windowColumn f) ∘ B.toFun 1 =ᶠ[𝓝 z] id)
    {G₁ : SpaceRibbonGraph r}
    (hG₁ : RibbonPicture.ofGraph G₁.1 = (RibbonPicture.ofGraph G₀.1).map (B.toFun 1))
    (hrow : IsStraightRow (RibbonPicture.ofGraph G₁.1) t (Encircled.lane t.length) (-2) 5)
    {Ω : Fin L'.numComponents → UnrolledWeightModule r →₀ ℂ}
    (hΩ : ∀ i, IsKirbyColour r (g (Fin.castAdd U.numComponents i)) (Ω i))
    (hdisj : Disjoint (L'.stage B 1).toFramedLink.image (columnBox (-2) 5))
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) SphereThree} (hT : T.numEnds = 0)
    (hin : (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
      (P₁.restrict (ball 0 4)).map toSphereThree)
    (hout : (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
      (P₂.restrict (ball 0 4)).map turnChart)
    (ht : rightIdealGeneratedBy (idealGenerator r) (endsObject id t)) :
    ∃ (d₁ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t [])
      (d₂ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) [] t)
      (G₄ : SpaceRibbonGraph r),
      (RibbonPicture.ofGraph G₄.1).restrict (columnBox 2 4)ᶜ =
        (RibbonPicture.ofGraph G₁.1).restrict (columnBox 2 4)ᶜ ∧
      IsDrawing (((RibbonPicture.ofGraph G₄.1).restrict (columnBox 2 4)).map
        (axisAffine (fun _ => 1) !₂[0, -3, 0])) (d₁.comp d₂) ∧
      IsStraightRow (RibbonPicture.ofGraph G₄.1) t (Encircled.lane t.length) (-2) 2 ∧
      IsStraightRow (RibbonPicture.ofGraph G₄.1) t (Encircled.lane t.length) 4 5 ∧
      (∀ w : ℂ, Y.IsCGPInvariant w →
        w = L.normalizedValue r (G₄.valueWithLoops (L'.stage B 1).toFramedLink Ω)) ∧
      ∀ (T' : EmbeddedRibbonGraph (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) (𝓡 3) SphereThree),
        (RibbonPicture.ofGraph T').restrict (toSphereThree '' ball 0 4) =
          (P₁.restrict (ball 0 4)).map toSphereThree →
        (RibbonPicture.ofGraph T').restrict (turnChart '' ball 0 4) =
          (P₂.restrict (ball 0 4)).map turnChart →
        ∀ D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree,
          IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
            D →
          ∀ S : SpaceRibbonGraph r,
            (RibbonPicture.ofGraph S.1).map (D ∘ toSphereThree) = RibbonPicture.ofGraph T' →
              S.value = typicalTrace r (endsObject id t) ht
                (d₁.eval id (fun _ _ g => g) ≫ d₂.eval id fun _ _ g => g) := by
  have : NeZero t.length := ⟨fun h0 => by
    obtain ⟨w, hw, -⟩ := hP
    simp [List.length_eq_zero_iff.1 h0] at hw⟩
  obtain ⟨C⟩ := h.nonempty_columnPushes hf hf' hfx
  obtain ⟨J, hJ⟩ := exists_columnStraightening hf hf'
  obtain ⟨S₀, hS₀₁, hS₀₂, hS₀in, hS₀v⟩ :=
    C.exists_stackedGraph h hfx hY₁ hY₂ hd₁ hd₂ hc₁ hc₂ hT hin hout
  obtain ⟨G₃, hG₃J, hG₃F, hG₃v⟩ := C.exists_pushedReading h hfx hg hk₁ hk₂ hτ hcore hP hn hU hL'
    hLf hgl hR hgI hcoreX hm hψ' hE hσU hA hΩ
  set ξ := boxShell ∘ windowColumn f with hξdef
  set Θ := boxSpace ∘ windowColumn f with hΘdef
  set F := ψ' ∘ toSphereThree with hFdef
  set J' := (L'.join U hap).toLink.image
  have hξpos := isPositiveEmbedding_boxShell_windowColumn hf hf'
  have hρ := fun y => columnRadius_mem y
  have hξn : ∀ z, ‖ξ z‖ = columnRadius (z 1) := fun z => norm_boxShell_windowColumn f z
  have hanti := strictAnti_columnRadius
  have hWξ : ∀ z, windowMap (ξ z) = Θ z := fun z => windowMap_boxShell _
  have hξ3 : ∀ z, ‖ξ z‖ ≤ 3 := fun z => (norm_boxShell_windowColumn_mem f z).2.le
  have hΘJ : ∀ z, Θ z ∉ J' := fun z => hWξ z ▸ (hwin (ξ z) ⟨_, rfl⟩ (hξ3 z)).1
  have hκ : ∀ z, e (φ₁ (ξ z)) = F (Θ z) := fun z => by
    rw [← hWξ z]
    exact (hwin (ξ z) ⟨_, rfl⟩ (hξ3 z)).2.symm
  have hinj := hgl.injOn_comp_toSphereThree
  have hFd : ∀ z ∈ J'ᶜ, Injective (mfderiv (𝓡 3) (𝓡 3) F z) := fun z hz =>
    (bijective_differential (hgl.isLocalDiffeomorphAt_comp_toSphereThree hz) (by simp)).injective
  -- the image of the part off the link
  have hpullF : ∀ H : SpaceRibbonGraph r, Disjoint J' H.1.image → ∀ W : Set E3, W ⊆ J'ᶜ →
      (((pic H).map F : RibbonPicture _ _ (𝓡 3) X.manifold.carrier).restrict (F '' W) =
          ((pic H).restrict W).map F ∧
        ((pic H).map F : RibbonPicture _ _ (𝓡 3) X.manifold.carrier).restrict (F '' W)ᶜ =
          ((pic H).restrict Wᶜ).map F) := fun H hH W hW => by
    have hiff : ∀ z ∈ (pic H).points, (z ∈ F ⁻¹' (F '' W) ↔ z ∈ W) := fun z hz => by
      rw [RibbonPicture.points_ofGraph] at hz
      exact ⟨fun ⟨w, hw, e'⟩ => hinj (hW hw) (disjoint_right.1 hH hz) e' ▸ hw,
        mem_image_of_mem F⟩
    exact ⟨by rw [RibbonPicture.restrict_map, RibbonPicture.restrict_congr _ hiff],
      by rw [RibbonPicture.restrict_map, preimage_compl, RibbonPicture.restrict_congr (pic H)
        (U := (F ⁻¹' (F '' W))ᶜ) (U' := Wᶜ) fun z hz => not_congr (hiff z hz)]⟩
  have hG₀J : Disjoint J' G₀.1.image := hR.disjoint
  have hcoff : ∀ W : Set E3, Θ '' W ⊆ J'ᶜ := fun W => by
    rintro _ ⟨z, -, rfl⟩
    exact hΘJ z
  have himgK : ∀ W : Set E3, e '' (φ₁ '' (ξ '' W)) = F '' (Θ '' W) := fun W => by
    simp only [image_image, hκ]
  -- off the cube the pushed reading is that of the self-sum
  have hoff₃ : (pic G₃).restrict (Θ '' columnBox 2 4)ᶜ =
      (pic G₀).restrict (Θ '' columnBox 2 4)ᶜ := by
    have hsub : ∀ (H : SpaceRibbonGraph r), Disjoint J' H.1.image → ∀ W,
        ((pic H).restrict W).points ⊆ J'ᶜ := fun H hH W z hz => by
      have := RibbonPicture.points_restrict_subset _ _ hz
      rw [RibbonPicture.points_ofGraph] at this
      exact disjoint_right.1 hH this
    refine RibbonPicture.eq_of_map_eq hinj hFd (hsub G₃ hG₃J _) (hsub G₀ hG₀J _)
      (fun d hd => RibbonPicture.direction_proj G₃.1 d hd.1)
      (fun d hd => RibbonPicture.direction_proj G₀.1 d hd.1) ?_
    rw [← (hpullF G₃ hG₃J _ (hcoff _)).2, ← (hpullF G₀ hG₀J _ (hcoff _)).2,
      show (pic G₃).map F = _ from hG₃F, show (pic G₀).map F = _ from hGP, ← himgK]
    exact C.restrict_compl h hfx
  have hFset : ∀ z ∈ (pic G₃).points,
      z ∈ L'.toLink.image ∪ (G₀.1.image ∪ Θ '' columnBox 2 4) := fun z hz => by
    by_cases hm : z ∈ Θ '' columnBox 2 4
    · exact .inr (.inr hm)
    · refine .inr (.inl ?_)
      rw [← RibbonPicture.points_ofGraph]
      exact RibbonPicture.points_restrict_subset _ _
        (hoff₃ ▸ RibbonPicture.mem_points_restrict hz hm)
  -- the moved reading
  obtain ⟨G₅, hG₅, -, hG₅v⟩ := G₃.exists_moved_valueWithLoops B
  have hB : MDifferentiable (𝓡 3) (𝓡 3) (B.toFun 1) :=
    (B.smooth_at 1).contMDiff.mdifferentiable (by simp)
  have hBmem : ∀ W ⊆ columnBox (-2) 5, (pic G₅).restrict W =
      ((pic G₃).restrict (Θ '' W)).map (B.toFun 1) := fun W hW => by
    rw [show pic G₅ = _ from hG₅, RibbonPicture.restrict_map,
      RibbonPicture.restrict_congr (pic G₃) (U := B.toFun 1 ⁻¹' W) (U' := Θ '' W) fun z hz =>
        hmem W hW z (hFset z hz)]
  have hread : ∀ {W : Set E3} {S : SpacePicture _ _}, W ⊆ columnBox (-2) 5 →
      (∀ d ∈ S.ribbons, d.direction.proj = d.framed.proj) →
      S.points ⊆ ξ '' columnBox (-2) 5 →
      ((C.pushed.map e : RibbonPicture _ _ (𝓡 3) X.manifold.carrier)).restrict
          (e '' (φ₁ '' (ξ '' W))) = S.map (e ∘ φ₁) →
      (pic G₅).restrict W = S.map (J.toFun 1) := by
    intro W S hW hSd hSp hS
    have hSr : ∀ v ∈ S.points, v ∈ range boxShell := fun v hv => by
      obtain ⟨z, -, rfl⟩ := hSp hv
      exact ⟨_, rfl⟩
    have hwm : ∀ v ∈ S.points, MDifferentiableAt (𝓡 3) (𝓡 3) windowMap v := fun v hv =>
      (isLocalDiffeomorphAt_windowMap (hSr v hv)).mdifferentiableAt (by simp)
    have h₃ : (pic G₃).restrict (Θ '' W) = S.map windowMap := by
      refine RibbonPicture.eq_of_map_eq hinj hFd (fun z hz => ?_) ?_
        (fun d hd => RibbonPicture.direction_proj G₃.1 d hd.1) ?_ ?_
      · have := RibbonPicture.points_restrict_subset _ _ hz
        rw [RibbonPicture.points_ofGraph] at this
        exact disjoint_right.1 hG₃J this
      · rw [RibbonPicture.points_map]
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨z, -, rfl⟩ := hSp hv
        exact hWξ z ▸ hΘJ z
      · rintro _ ⟨d, hd, rfl⟩
        exact congrArg windowMap (hSd d hd)
      rw [← (hpullF G₃ hG₃J _ (hcoff W)).1, show (pic G₃).map F = _ from hG₃F, ← himgK, hS]
      refine (RibbonPicture.map_map_of_eventuallyEq hSd (fun v hv => ?_) hwm fun v hv => ?_).symm
      · obtain ⟨z, -, rfl⟩ := hSp hv
        filter_upwards [hξpos.1.isOpenMap.range_mem_nhds z] with _ ⟨q, hq⟩
        rw [← hq]
        show F (windowMap (ξ q)) = e (φ₁ (ξ q))
        rw [hWξ, hκ]
      · obtain ⟨z, -, rfl⟩ := hSp hv
        rw [hWξ]
        exact (hgl.isLocalDiffeomorphAt_comp_toSphereThree (hΘJ z)).mdifferentiableAt (by simp)
    rw [hBmem W hW, h₃]
    refine RibbonPicture.map_map_of_eventuallyEq hSd (fun v hv => ?_) hwm fun v _ => hB _
    have hFv : windowMap v ∈ (pic G₃).points := by
      refine RibbonPicture.points_restrict_subset _ (Θ '' W) ?_
      rw [h₃, RibbonPicture.points_map]
      exact mem_image_of_mem _ hv
    obtain ⟨u, hu, rfl⟩ := hSp hv
    have hFu := hFset _ hFv
    rw [hWξ] at hFu
    have hev := hgerm (Θ u) hFu (mem_image_of_mem Θ hu)
    rw [← hWξ u] at hev
    filter_upwards [(isLocalDiffeomorphAt_windowMap (hSr _ hv)).contMDiffAt.continuousAt.eventually
        hev, (hξpos.1.isOpenMap _ isOpen_ball).mem_nhds
      (mem_image_of_mem ξ (columnBox_subset_ball_ten le_rfl le_rfl hu))] with w hw ⟨q, hq, hqw⟩
    subst hqw
    rw [comp_apply, hWξ] at hw
    show B.toFun 1 (windowMap (ξ q)) = J.toFun 1 (ξ q)
    rw [hWξ, show J.toFun 1 (ξ q) = q from hJ q (ball_subset_closedBall hq)]
    exact (isPositiveEmbedding_boxSpace_windowColumn hf hf').1.injective hw
  -- the pictures of the balls in the coordinates of the column
  set QH : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
    P₁.map (J.toFun 1 ∘ C.high.toFun 1) with hQHdef
  set QL : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
    P₁.map (J.toFun 1 ∘ C.low.toFun 1) with hQLdef
  set PU : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
    P₂.map (sphereTurn ∘ C.upper.toFun 1) with hPUdef
  set QU : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
    PU.map (J.toFun 1) with hQUdef
  have hJd : MDifferentiable (𝓡 3) (𝓡 3) (J.toFun 1) :=
    (J.smooth_at 1).contMDiff.mdifferentiable (by simp)
  have hd_of : ∀ {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
      (k : E3 → E3), (∀ q ∈ P.ribbons, q.direction.proj = q.framed.proj) →
      ∀ q ∈ (P.map k : SpacePicture _ _).ribbons, q.direction.proj = q.framed.proj := by
    rintro P k hP' _ ⟨q, hq, rfl⟩
    exact congrArg k (hP' q hq)
  have hP₁m : ∀ A' : AmbientIsotopy, ((P₁.map (A'.toFun 1) : SpacePicture _ _).map (J.toFun 1) :
      SpacePicture _ _) = P₁.map (J.toFun 1 ∘ A'.toFun 1) := fun A' =>
    RibbonPicture.map_map P₁ ((A'.smooth_at 1).contMDiff.mdifferentiable (by simp)) hJd
  have hball : ∀ {W : Set E3}, W ⊆ columnBox (-2) 5 → W ⊆ closedBall 0 10 := fun hW =>
    (hW.trans (columnBox_subset_ball_ten le_rfl le_rfl)).trans ball_subset_closedBall
  have hY₁m : ∀ v ∈ P₁.points, φ₁ v ∈ Y.graph.image := fun v hv => by
    rw [← RibbonPicture.points_ofGraph]
    refine RibbonPicture.points_restrict_subset _ (φ₁ '' closedBall 0 4) ?_
    rw [hY₁, RibbonPicture.points_map]
    exact mem_image_of_mem φ₁ hv
  have hY₂m : ∀ v ∈ P₂.points, φ₂ v ∈ Y.graph.image := fun v hv => by
    rw [← RibbonPicture.points_ofGraph]
    refine RibbonPicture.points_restrict_subset _ (φ₂ '' closedBall 0 4) ?_
    rw [hY₂, RibbonPicture.points_map]
    exact mem_image_of_mem φ₂ hv
  have hopen : ∀ {a b : ℝ}, -2 ≤ a → b ≤ 5 →
      openColumnImage f a b ⊆ ξ '' columnBox (-2) 5 := by
    rintro a b ha hb _ ⟨z, ⟨z0, z2, z1⟩, rfl⟩
    exact mem_image_of_mem ξ ⟨z0.le, z2.le, by linarith [z1.1], by linarith [z1.2]⟩
  have hlowPic : ∀ {a b : ℝ}, 1 ≤ a → b ≤ 3 →
      (pic G₅).restrict (columnBox a b) = QL.restrict (columnBox a b) := fun {a b} ha hb => by
    have hW : columnBox a b ⊆ columnBox (-2) 5 := columnBox_subset (by linarith) (by linarith)
    rw [hQLdef, ← hP₁m, restrict_map_straightening hJ _ (hball hW)]
    refine hread hW (fun d hd => hd_of _ hd₁ d hd.1) ?_
      (C.restrict_below h hfx hY₁ hd₁ hc₁ ?_)
    · rintro v (⟨d, hd, rfl⟩ | hv)
      · exact image_mono hW hd.2
      · obtain ⟨c, ⟨⟨c₀, hc₀, rfl⟩, -⟩, p, rfl⟩ := mem_iUnion₂.1 hv
        exact hopen (by norm_num) (by norm_num) (C.low_mem h hfx ((hc₁ c₀ hc₀ p).le.trans
          (by linarith [(hρ (203 / 100)).1]))
          (hY₁m _ (.inr (mem_iUnion₂.2 ⟨c₀, hc₀, p, rfl⟩))))
    · rintro _ ⟨z, hz, rfl⟩
      rw [hξn]
      exact ⟨hanti.antitone (hz.2.2.2.trans hb), hanti.antitone (ha.trans hz.2.2.1)⟩
  have hupPic : ∀ {a b : ℝ}, 3 ≤ a → b ≤ 5 →
      (pic G₅).restrict (columnBox a b) = QU.restrict (columnBox a b) := fun {a b} ha hb => by
    have hW : columnBox a b ⊆ columnBox (-2) 5 := columnBox_subset (by linarith) (by linarith)
    rw [hQUdef, restrict_map_straightening hJ _ (hball hW)]
    refine hread hW (fun d hd => hd_of _ hd₂ d hd.1) ?_
      (C.restrict_above h hfx hY₂ hd₂ hc₂ ?_)
    · rintro v (⟨d, hd, rfl⟩ | hv)
      · exact image_mono hW hd.2
      · obtain ⟨c, ⟨⟨c₀, hc₀, rfl⟩, -⟩, p, rfl⟩ := mem_iUnion₂.1 hv
        exact hopen (by norm_num) (by norm_num) (C.upper_mem _ ((hc₂ c₀ hc₀ p).le.trans (by
          rw [le_div_iff₀ (by linarith [(hρ (37 / 10)).1])]; linarith [(hρ (37 / 10)).2]))
          (hY₂m _ (.inr (mem_iUnion₂.2 ⟨c₀, hc₀, p, rfl⟩))))
    · rintro _ ⟨z, hz, rfl⟩
      rw [hξn]
      exact ⟨hanti.antitone (hz.2.2.2.trans hb), hanti.antitone (ha.trans hz.2.2.1)⟩
  -- the stacked graph in the coordinates of the column
  obtain ⟨S₅, hS₅iso, hS₅⟩ := S₀.exists_moved_ambient J
  have hS₅H : ∀ {a b : ℝ}, 19 / 5 ≤ a → b ≤ 5 →
      (pic S₅).restrict (columnBox a b) = QH.restrict (columnBox a b) := fun {a b} ha hb => by
    have hW : columnBox a b ⊆ columnBox (-2) 5 := columnBox_subset (by linarith) (by linarith)
    rw [hQHdef, ← hP₁m, show pic S₅ = _ from hS₅, restrict_map_straightening hJ _ (hball hW),
      restrict_map_straightening hJ _ (hball hW), hS₀₁]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff, hξn]
    exact hanti (by linarith [hz.2.2.1])
  have hS₅U : ∀ {a b : ℝ}, -2 ≤ a → b < 43 / 10 →
      (pic S₅).restrict (columnBox a b) = QU.restrict (columnBox a b) := fun {a b} ha hb => by
    have hW : columnBox a b ⊆ columnBox (-2) 5 := columnBox_subset (by linarith) (by linarith)
    rw [hQUdef, show pic S₅ = _ from hS₅, restrict_map_straightening hJ _ (hball hW),
      restrict_map_straightening hJ _ (hball hW), hS₀₂]
    rintro _ ⟨z, hz, rfl⟩
    rw [hξn]
    exact hanti (by linarith [hz.2.2.2])
  -- the rows
  have hrowH : IsStraightRow QH t (Encircled.lane t.length) (19 / 5) (21 / 5) :=
    (C.isStraightRow_high hf hf' hJ h hfx hY₁ hd₁ hc₁).mono (by norm_num) le_rfl
  have hrowS : IsStraightRow (pic S₅) t (Encircled.lane t.length) (19 / 5) (21 / 5) :=
    hrowH.congr (hS₅H le_rfl (by norm_num))
  have hrowHi : IsStraightRow (pic G₅) t (Encircled.lane t.length) (19 / 5) (21 / 5) :=
    hrowS.congr ((hupPic (by norm_num) (by norm_num)).trans
      (hS₅U (by norm_num) (by norm_num)).symm)
  have hrowLo : IsStraightRow (pic G₅) t (Encircled.lane t.length) (8 / 5) (11 / 5) :=
    (C.isStraightRow_low hf hf' hJ h hfx hY₁ hd₁ hc₁).congr (hlowPic (by norm_num) (by norm_num))
  -- the points of the moved reading in the column
  have hwall : ∀ z ∈ (pic G₅).points, ∀ {a b : ℝ}, z ∈ columnBox a b → 1 ≤ a → b ≤ 5 →
      |z 0| < 1 ∧ |z 2| < 1 ∧ (z 1 < 14 / 5 ∨ 16 / 5 < z 1) := by
    intro z hz a b hzc ha hb
    have hz' : z ∈ columnBox (-2) 5 := columnBox_subset (by linarith) hb hzc
    rcases le_total (z 1) 3 with h3 | h3
    · have hm : z ∈ columnBox 1 3 := ⟨hzc.1, hzc.2.1, by linarith [hzc.2.2.1], h3⟩
      obtain ⟨p0, p2, p1⟩ := C.mem_low_points hf hf' hJ h hfx hY₁
        (RibbonPicture.points_restrict_subset _ _
          (hlowPic le_rfl le_rfl ▸ RibbonPicture.mem_points_restrict hz hm)) hz'
      exact ⟨p0, p2, .inl p1⟩
    · have hm : z ∈ columnBox 3 5 := ⟨hzc.1, hzc.2.1, h3, by linarith [hzc.2.2.2]⟩
      have hp := RibbonPicture.points_restrict_subset _ _
        (hupPic le_rfl le_rfl ▸ RibbonPicture.mem_points_restrict hz hm)
      rw [hQUdef, hPUdef, RibbonPicture.points_map, RibbonPicture.points_map, image_image] at hp
      obtain ⟨p0, p2, p1⟩ := C.mem_upper_points hf hf' hJ h hfx hY₂
        (show z ∈ ((P₂.map (J.toFun 1 ∘ sphereTurn ∘ C.upper.toFun 1)) : SpacePicture
          (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).points by
            rw [RibbonPicture.points_map]
            exact hp) hz'
      exact ⟨p0, p2, .inr p1⟩
  -- the stretched graphs
  set s := stretch.toFun 1 with hsdef
  have hsd : MDifferentiable (𝓡 3) (𝓡 3) s :=
    (stretch.smooth_at 1).contMDiff.mdifferentiable (by simp)
  obtain ⟨G, hG, -, hGv⟩ := G₅.exists_moved_valueWithLoops stretch
  have hGW : ∀ a b : ℝ, (pic G).restrict (columnBox a b) =
      ((pic G₅).restrict (columnBox ((a + 15 / 2) / 3) ((b + 15 / 2) / 3))).map s := fun a b => by
    rw [show pic G = _ from hG, RibbonPicture.restrict_map, stretch_preimage]
  obtain ⟨S₆, hS₆iso, hS₆⟩ := S₅.exists_moved_ambient stretch
  obtain ⟨Ts, hTsiso, hTs⟩ := S₆.exists_moved_ambient (AmbientIsotopy.translation !₂[0, -3, 0])
  have htr : (AmbientIsotopy.translation (!₂[0, -3, 0] : E3)).toFun 1 = Skein.heightShift (-3) :=
    funext fun z => PiLp.ext fun i => by
      fin_cases i <;> simp [AmbientIsotopy.translation, Skein.heightShift]
  rw [htr] at hTs
  have hTW : ∀ a b : ℝ, (pic Ts).restrict (columnBox a b) =
      ((((pic S₅).restrict (columnBox ((a + 3 + 15 / 2) / 3) ((b + 3 + 15 / 2) / 3))).map s :
        SpacePicture _ _)).map (Skein.heightShift (-3)) := fun a b => by
    rw [show pic Ts = _ from hTs, RibbonPicture.restrict_map, heightShift_preimage_columnBox,
      show RibbonPicture.ofGraph S₆.1 = _ from hS₆, RibbonPicture.restrict_map, stretch_preimage,
      sub_neg_eq_add,
      sub_neg_eq_add]
  have hlowG : IsStraightRow (pic G) t (Encircled.lane t.length) (-2) (-1 + 1 / 20) := by
    have := hrowLo.map_vertical (show (0 : ℝ) < 3 by norm_num) (-(15 / 2))
    rw [← stretch_one] at this
    exact ((show pic G = _ from hG) ▸ this).mono (by norm_num) (by norm_num)
  have htopG : IsStraightRow (pic G) t (Encircled.lane t.length) (4 - 1 / 20) 5 := by
    have := hrowHi.map_vertical (show (0 : ℝ) < 3 by norm_num) (-(15 / 2))
    rw [← stretch_one] at this
    exact ((show pic G = _ from hG) ▸ this).mono (by norm_num) (by norm_num)
  have hrowT : IsStraightRow (pic Ts) t (Encircled.lane t.length) (1 - 1 / 20) (2 + 1 / 20) := by
    have := (hrowS.map_vertical (show (0 : ℝ) < 3 by norm_num) (-(15 / 2))).map_heightShift (-3)
    rw [← stretch_one] at this
    rw [show pic Ts = _ from hTs, show RibbonPicture.ofGraph S₆.1 = _ from hS₆]
    exact this.mono (by norm_num) (by norm_num)
  have hGin : ∀ z ∈ (pic G).points, z ∈ columnBox (-2) 5 →
      |z 0| < 1 ∧ |z 2| < 1 ∧ (z 1 < 9 / 10 ∨ 21 / 10 < z 1) := by
    intro z hz hzc
    rw [show pic G = _ from hG, RibbonPicture.points_map] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    have hqc : q ∈ columnBox ((-2 + 15 / 2) / 3) ((5 + 15 / 2) / 3) :=
      stretch_preimage (-2) 5 ▸ (show q ∈ s ⁻¹' columnBox (-2) 5 from hzc)
    obtain ⟨p0, p2, p1⟩ := hwall q hq hqc (by norm_num) (by norm_num)
    simp [stretch_one]
    exact ⟨p0, p2, p1.imp (fun h => by linarith) fun h => by linarith⟩
  have hmid : ((pic G).restrict (columnBox 1 2)).points = ∅ := by
    have key : ∀ z ∈ (pic G).points, z ∉ columnBox 1 2 := fun z hz hzc => by
      obtain ⟨-, -, p1 | p1⟩ := hGin z hz (columnBox_subset (by norm_num) (by norm_num) hzc)
      · linarith [hzc.2.2.1]
      · linarith [hzc.2.2.2]
    refine eq_empty_of_forall_notMem ?_
    rintro _ (⟨d, hd, rfl⟩ | hz)
    · exact key _ (.inl ⟨d, hd.1, rfl⟩) hd.2
    · obtain ⟨c, ⟨hc, p, hp⟩, -⟩ := mem_iUnion₂.1 hz
      exact key _ (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩)) hp
  have hT₁ : (pic Ts).restrict (columnBox (-1) 1) =
      ((pic G).restrict (columnBox 2 4)).map (Skein.heightShift (-3)) := by
    rw [hTW, hGW]
    norm_num
    rw [hS₅U (by norm_num) (by norm_num), hupPic (by norm_num) (by norm_num)]
  have hT₂ : (pic Ts).restrict (columnBox 2 4) =
      ((pic G).restrict (columnBox (-1) 1)).map (Skein.heightShift 3) := by
    rw [hTW, hGW]
    norm_num
    have e1 : C.height (25 / 6) = 13 / 6 := by rw [C.height_eq_sub _ (by norm_num)]; norm_num
    have e2 : C.height (29 / 6) = 17 / 6 := by rw [C.height_eq_sub _ (by norm_num)]; norm_num
    rw [hS₅H (by norm_num) (by norm_num), hlowPic (by norm_num) (by norm_num), hQLdef, ← e1, ← e2,
      C.restrict_low_eq hf hf' hJ hd₁ (C.high_coupon_mem hY₁ hc₁) (by norm_num) (by norm_num)
        (by norm_num), ← hQHdef]
    have hsh : ∀ c : ℝ, MDifferentiable (𝓡 3) (𝓡 3) (Skein.heightShift c) := fun c =>
      (contDiff_axisAffine _ _).contMDiff.mdifferentiable (by simp)
    have hhc : MDifferentiable (𝓡 3) (𝓡 3) (heightChange C.height) :=
      (contDiff_heightChange C.contDiff_height).contMDiff.mdifferentiable (by simp)
    rw [RibbonPicture.map_map _ hsd (hsh _), RibbonPicture.map_map _ hhc hsd,
      RibbonPicture.map_map _ (hsd.comp hhc) (hsh _)]
    refine RibbonPicture.map_congr_germ (fun d hd => hd_of _ hd₁ d hd.1) fun z hz => ?_
    have hz1 : 83 / 20 < z 1 := by
      rcases hz with ⟨d, hd, rfl⟩ | hz
      · linarith [hd.2.2.2.1]
      · obtain ⟨c, ⟨⟨c₀, hc₀, rfl⟩, -⟩, p, rfl⟩ := mem_iUnion₂.1 hz
        obtain ⟨u, ⟨u0, u2, u1⟩, hu⟩ := C.high_coupon_mem hY₁ hc₁ c₀ hc₀ p
        show 83 / 20 < J.toFun 1 (C.high.toFun 1 (c₀.1 p)) 1
        rw [← hu, comp_apply, hJ u (hball subset_rfl ⟨u0.le, u2.le, by linarith [u1.1],
          by linarith [u1.2]⟩)]
        linarith [u1.1]
    have hc1 : Continuous fun w : E3 => w 1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    filter_upwards [(isOpen_lt continuous_const hc1).mem_nhds hz1] with w hw
    refine PiLp.ext fun i => ?_
    fin_cases i <;>
      simp [hsdef, stretch_one, Skein.heightShift, heightChange, C.height_eq_sub _ hw.le]
    ring
  have hTin : ∀ z ∈ (pic Ts).points, z ∈ columnBox (-1) 4 ∧ -1 < z 1 ∧ z 1 < 4 := by
    intro z hz
    rw [show pic Ts = _ from hTs, show RibbonPicture.ofGraph S₆.1 = _ from hS₆,
      show RibbonPicture.ofGraph S₅.1 = _ from hS₅,
      RibbonPicture.points_map, RibbonPicture.points_map, RibbonPicture.points_map,
      RibbonPicture.points_ofGraph] at hz
    obtain ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩ := hz
    obtain ⟨u, ⟨u0, u2, u1⟩, rfl⟩ := hS₀in hv
    rw [comp_apply, hJ u (hball subset_rfl ⟨u0.le, u2.le, by linarith [u1.1], by linarith [u1.2]⟩)]
    simp [stretch_one, Skein.heightShift, columnBox]
    refine ⟨⟨u0.le, u2.le, ?_, ?_⟩, ?_, ?_⟩ <;> linarith [u1.1, u1.2]
  set L'' := (L'.stage B 1).stage stretch 1
  have hL'' : Disjoint L''.toFramedLink.image (columnBox (-2) 5) := by
    rw [disjoint_left]
    intro z hz hzc
    rw [SpatialFramedLink.toFramedLink_image_eq] at hz
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hz
    have hq : (L'.stage B 1).curve i u ∈ stretch.toFun 1 ⁻¹' columnBox (-2) 5 := hzc
    rw [stretch_preimage] at hq
    refine disjoint_left.1 hdisj ?_ (columnBox_subset (by norm_num) (by norm_num) hq)
    rw [SpatialFramedLink.toFramedLink_image_eq]
    exact mem_iUnion.2 ⟨i, u, rfl⟩
  obtain ⟨d₁, d₂, ⟨G', hG'off, hG'draw, hG'v⟩, htrace⟩ :=
    SpaceRibbonGraph.exists_splitColumn hP G Ts (show (0 : ℝ) < 1 / 20 by norm_num) hlowG htopG hmid
      (fun z hz hzc => ⟨(hGin z hz hzc).1, (hGin z hz hzc).2.1⟩) hrowT hT₁ hT₂ hTin
      L''.toFramedLink hL''
  obtain ⟨G₄, hG₄, -, hG₄v⟩ := G'.exists_moved_valueWithLoops stretch.symm
  have hsi : MDifferentiable (𝓡 3) (𝓡 3) (stretch.invFun 1) :=
    (stretch.smooth_inv_at 1).contMDiff.mdifferentiable (by simp)
  have hsimg : ∀ W : Set E3, stretch.symm.toFun 1 ⁻¹' W = s '' W := fun W =>
    (image_eq_preimage_of_inverse (stretch.left_inv 1) (stretch.right_inv 1)).symm ▸ rfl
  have hG₄W : ∀ W : Set E3, Disjoint (s '' W) (Skein.heightShift 0 '' modelBox) →
      Disjoint (s '' W) (Skein.heightShift 3 '' modelBox) →
      (pic G₄).restrict W = (pic G₅).restrict W := fun W h₀ h₃ => by
    rw [show pic G₄ = _ from hG₄, RibbonPicture.restrict_map, hsimg,
      show (pic G').restrict _ = _ from hG'off _ h₀ h₃, show RibbonPicture.ofGraph G.1 = _ from hG,
      RibbonPicture.restrict_map, (stretch.injective_at 1).preimage_image,
      RibbonPicture.map_map (g := stretch.toFun 1) (f := stretch.symm.toFun 1) _ hsd hsi,
      show stretch.symm.toFun 1 ∘ stretch.toFun 1 = id from funext (stretch.left_inv 1)]
    refine Prod.ext ?_ ?_ <;> simp [RibbonPicture.map, RibbonPicture.ribbons,
      RibbonPicture.coupons, tangentMap_id, RibbonPoint.framed, RibbonPoint.direction,
      RibbonPoint.colour]
  have hcube : ∀ (k : ℝ) {z : E3}, z ∈ Skein.heightShift k '' modelBox →
      z ∈ columnBox (k - 1) (k + 1) ∧ k - 1 < z 1 ∧ z 1 < k + 1 := by
    rintro k _ ⟨q, hq, rfl⟩
    have h0 := hq 0; have h1 := abs_lt.1 (hq 1); have h2 := hq 2
    simp [Skein.heightShift, columnBox]
    refine ⟨⟨by linarith, by linarith, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hsplit : ∀ W : Set E3, (∀ z ∈ W, |z 0| ≤ 1 → |z 2| ≤ 1 →
      z 1 ≤ 13 / 6 ∨ z 1 ∈ Icc (17 / 6) (19 / 6) ∨ 23 / 6 ≤ z 1) →
      (pic G₄).restrict W = (pic G₅).restrict W := fun W hW => by
    refine hG₄W W ?_ ?_ <;> rw [disjoint_left] <;> rintro _ ⟨z, hz, rfl⟩ hm <;>
      obtain ⟨⟨m0, m2, -⟩, m1, m1'⟩ := hcube _ hm <;>
      simp [hsdef, stretch_one] at m0 m2 m1 m1' <;>
      rcases hW z hz m0 m2 with h' | ⟨h', h''⟩ | h' <;> linarith
  have hoffG₅ : (pic G₅).restrict (columnBox 2 4)ᶜ = (pic G₁).restrict (columnBox 2 4)ᶜ := by
    have hsub : columnBox 2 4 ⊆ columnBox (-2) 5 :=
      columnBox_subset (by norm_num) (by norm_num)
    rw [show pic G₅ = _ from hG₅, show pic G₁ = _ from hG₁, RibbonPicture.restrict_map,
      RibbonPicture.restrict_map, preimage_compl,
      RibbonPicture.restrict_congr (pic G₃) (U := (B.toFun 1 ⁻¹' columnBox 2 4)ᶜ)
        (U' := (Θ '' columnBox 2 4)ᶜ) fun z hz =>
        not_congr (hmem _ hsub z (hFset z hz)),
      RibbonPicture.restrict_congr (pic G₀) (U := (B.toFun 1 ⁻¹' columnBox 2 4)ᶜ)
        (U' := (Θ '' columnBox 2 4)ᶜ) fun z hz =>
        not_congr (hmem _ hsub z (.inr (.inl ((RibbonPicture.points_ofGraph G₀.1) ▸ hz)))), hoff₃]
  have hoff₄ : (pic G₄).restrict (columnBox 2 4)ᶜ = (pic G₁).restrict (columnBox 2 4)ᶜ := by
    refine (hsplit _ fun z hz h0 h2 => ?_).trans hoffG₅
    by_contra hc
    push Not at hc
    exact hz ⟨h0, h2, by linarith [hc.1], by linarith [hc.2.2]⟩
  have hdraw : IsDrawing (((pic G₄).restrict (columnBox 2 4)).map
      (axisAffine (fun _ => 1) !₂[0, -3, 0])) (d₁.comp d₂) := by
    have hpre : s '' columnBox 2 4 = stackSqueeze ⁻¹' columnBox (-1) 1 := by
      rw [stackSqueeze_preimage_columnBox, ← hsimg]
      ext z
      simp [AmbientIsotopy.symm, stretch, columnBox, Real.exp_neg, Real.exp_log]
      intros
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hsh : MDifferentiable (𝓡 3) (𝓡 3) (Skein.heightShift (-3)) :=
      (contDiff_axisAffine _ _).contMDiff.mdifferentiable (by simp)
    rw [show pic G₄ = _ from hG₄, RibbonPicture.restrict_map, hsimg, hpre]
    rw [RibbonPicture.restrict_map, closedBox_eq_columnBox] at hG'draw
    convert hG'draw using 1
    refine (RibbonPicture.map_map _ hsi hsh).trans (congrArg (RibbonPicture.map · _) ?_)
    funext z
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [Skein.heightShift, stretch, stackSqueeze, Real.exp_neg, Real.exp_log]
    ring
  have hrow₂ : IsStraightRow (pic G₄) t (Encircled.lane t.length) (-2) 2 := by
    refine IsStraightRow.of_parts (hrow.mono le_rfl (by norm_num)) hrowLo hoff₄
      (hsplit (columnBox (8 / 5) 2) fun z hz _ _ => .inl (by linarith [hz.2.2.2])) ?_ ?_
    · intro z hz
      by_cases hm : z ∈ columnBox 2 4
      · exact .inr ⟨hz.1, hz.2.1, by linarith [hm.2.2.1], hz.2.2.2⟩
      · exact .inl hm
    · exact fun z hz => columnBox_subset le_rfl (by norm_num) hz.2
  have hrow₄ : IsStraightRow (pic G₄) t (Encircled.lane t.length) 4 5 := by
    refine IsStraightRow.of_parts (hrow.mono (by norm_num) le_rfl) hrowHi hoff₄
      (hsplit (columnBox 4 (21 / 5)) fun z hz _ _ => .inr (.inr (by linarith [hz.2.2.1]))) ?_ ?_
    · intro z hz
      by_cases hm : z ∈ columnBox 2 4
      · exact .inr ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hm.2.2.2]⟩
      · exact .inl hm
    · exact fun z hz => columnBox_subset (by norm_num) le_rfl hz.2
  refine ⟨d₁, d₂, G₄, hoff₄, hdraw, hrow₂, hrow₄, fun w hw => ?_,
    fun T' hin' hout' D hD S hS => ?_⟩
  · rw [hG₃v w hw]
    refine congrArg _ ?_
    have hband : ∀ i, (L'.stage B 1).toFramedLink.band ((Equiv.refl _) i) =
        (L''.stage stretch.symm 1).toFramedLink.band i := fun i => funext fun u => by
      set c := (L'.stage B 1).curve i u
      have hd := (((stretch.smooth_inv_at 1).differentiable (by simp) _).hasFDerivAt.comp c
        ((stretch.smooth_at 1).differentiable (by simp) c).hasFDerivAt).unique
        ((funext (stretch.left_inv 1) : stretch.invFun 1 ∘ stretch.toFun 1 = id) ▸
          hasFDerivAt_id c)
      show (⟨c, (L'.stage B 1).framing i u⟩ : TangentBundle (𝓡 3) E3) =
        ⟨stretch.invFun 1 (stretch.toFun 1 c), fderiv ℝ (stretch.invFun 1) (stretch.toFun 1 c)
          (fderiv ℝ (stretch.toFun 1) c ((L'.stage B 1).framing i u))⟩
      exact Bundle.TotalSpace.ext (stretch.left_inv 1 c).symm
        (heq_of_eq (DFunLike.congr_fun hd ((L'.stage B 1).framing i u)).symm)
    have h5 : G₅.valueWithLoops (L'.stage B 1).toFramedLink Ω =
        G₃.valueWithLoops L'.toFramedLink Ω := hG₅v L' Ω
    have h6 : G.valueWithLoops L''.toFramedLink Ω =
        G₅.valueWithLoops (L'.stage B 1).toFramedLink Ω := hGv (L'.stage B 1) Ω
    have h7 : G₄.valueWithLoops (L''.stage stretch.symm 1).toFramedLink Ω =
        G'.valueWithLoops L''.toFramedLink Ω := hG₄v L'' Ω
    rw [← h5, ← h6, ← hG'v Ω, ← h7]
    exact (SpaceRibbonGraph.valueWithLoops_reindex (G := G₄)
      (L := (L''.stage stretch.symm 1).toFramedLink)
      (L' := (L'.stage B 1).toFramedLink) (Equiv.refl _) hband Ω).symm
  · rw [hS₀v T' hin' hout' D hD S hS, SpaceRibbonGraph.value_eq_value_of_isIsotopic
      (((hS₅iso.trans _ _ _ hS₆iso).trans _ _ _ hTsiso))]
    exact htrace ht

end Canon.ColouredTriple

end
