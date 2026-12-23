import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CubeReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.EncircledCube
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumCollar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.WindowColumn

/-!
# The value of a self-sum

Read beside the unit circle, a self-sum shows in a column across its sphere the radial row as a
straight row, and the circle is moved round the lower part of the column. So there are a meridian
of the circle and a linear form `W` on the endomorphisms of the ends that cross the sphere, so
that whatever graph with class agrees with that of the self-sum off the upper cube of the column,
and shows there the drawing of a diagram, has as its invariant the normalisation times `W` at the
encircling by the Kirby colour of the value of its class on the meridian, followed by the
evaluation of the diagram. Without the circle the same form gives the values with the link alone.

## Main results

* `Canon.CircleSurgery.exists_ambientIsotopy_columnCoordinates`
* `Canon.ColouredTriple.IsSelfSum.exists_columnFunctional`
* `Canon.ColouredTriple.disjoint_window_sphere`
-/

noncomputable section

open CategoryTheory Set Function Metric Filter
open scoped Real Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace CircleSurgery

open Skein (columnBox Encircled.lane)

variable {f : ℝ → ℝ}

private lemma columnBox_subset_ball : columnBox (-2) 5 ⊆ ball (0 : E3) 10 := fun z hz => by
  obtain ⟨h0, h2, h1⟩ := hz
  rw [mem_ball_zero_iff]
  have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sq_abs]
  nlinarith [norm_nonneg z, abs_le.1 h0, abs_le.1 h2, h1.1, h1.2]

/-- **The coordinates of the column.** A motion carries the unit circle run clockwise round the
lower cube of the column and reads the points of a closed set `F` in the column by the
coordinates of the column, if `F` meets the page of the circle on the rays of the row alone. -/
theorem exists_ambientIsotopy_columnCoordinates (hf : ContDiff ℝ ∞ f) (hf' : ∀ s, 0 < deriv f s)
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, f (Encircled.lane n j) = x j)
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F)
    (hpage : ∀ v, ‖v‖ = ‖boxShell (windowColumn f 0)‖ → v ∈ range boxShell → windowMap v ∈ F →
      ∃ (j : Fin n) (s : ℝ), 0 < s ∧ v = s • !₂[x j, -1, 0])
    (hcirc : Disjoint F (Link.unlink 1).image) :
    ∃ B : AmbientIsotopy,
      (∀ u : ℝ, B.toFun 1 !₂[Real.cos (2 * π * u), -Real.sin (2 * π * u), 0] =
        !₂[3 / 4 * Real.cos (2 * π * u), 0, -(3 / 4 * Real.sin (2 * π * u))]) ∧
      (∀ W ⊆ columnBox (-2) 5, ∀ z ∈ F,
        B.toFun 1 z ∈ W ↔ z ∈ (boxSpace ∘ windowColumn f) '' W) ∧
      ∀ z ∈ F, z ∈ (boxSpace ∘ windowColumn f) '' columnBox (-2) 5 →
        (boxSpace ∘ windowColumn f) ∘ B.toFun 1 =ᶠ[𝓝 z] id := by
  have hΘ := isPositiveEmbedding_boxSpace_windowColumn hf hf'
  obtain ⟨Φ, hΦF, hΦC⟩ := exists_ambientIsotopy_windowCircle hf hf' hx hF hpage hcirc
  obtain ⟨H, hH⟩ := exists_ambientIsotopy_eqOn_id hΘ (isCompact_closedBall (0 : E3) 10)
  have hHΘ : ∀ z ∈ columnBox (-2) 5, H.toFun 1 (boxSpace (windowColumn f z)) = z := fun z hz =>
    hH z (ball_subset_closedBall (columnBox_subset_ball hz))
  refine ⟨Φ.trans H, fun u => ?_, fun W hW z hz => ?_, fun z hz hzc => ?_⟩
  · show H.toFun 1 (Φ.toFun 1 _) = _
    rw [hΦC]
    refine hH _ (mem_closedBall_zero_iff.2 ?_)
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
    simp [mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * u)]
  · have e : (Φ.trans H).toFun 1 z = H.toFun 1 z :=
      congrArg (H.toFun 1) (hΦF z hz).self_of_nhds
    rw [e]
    constructor
    · intro hm
      exact ⟨_, hm, H.injective_at 1 (hHΘ _ (hW hm))⟩
    · rintro ⟨u, hu, rfl⟩
      rwa [show H.toFun 1 ((boxSpace ∘ windowColumn f) u) = u from hHΘ u (hW hu)]
  · obtain ⟨u, hu, rfl⟩ := hzc
    filter_upwards [hΦF _ hz, (hΘ.1.isOpenMap _ isOpen_ball).mem_nhds
      (mem_image_of_mem _ (columnBox_subset_ball hu))] with w hw hwB
    obtain ⟨q, hq, rfl⟩ := hwB
    show boxSpace (windowColumn f (H.toFun 1 (Φ.toFun 1 _))) = boxSpace (windowColumn f q)
    rw [hw]
    exact congrArg (fun z => boxSpace (windowColumn f z)) (hH q (ball_subset_closedBall hq))

end CircleSurgery

namespace ColouredTriple

open CircleSurgery Skein Skein.RibbonTangle UnrolledWeightModule

/-- A moved link fills the moved set. -/
private lemma image_stage (L : SpatialFramedLink) (Φ : AmbientIsotopy) :
    (L.stage Φ 1).toFramedLink.image = Φ.toFun 1 '' L.toLink.image := by
  rw [SpatialFramedLink.toFramedLink_image_eq]
  simp only [Link.image, image_iUnion, ← range_comp]
  rfl

/-- The circle run clockwise fills the unit circle. -/
private lemma image_eq_unlink (U : SpatialFramedLink) (hU : U.numComponents = 1)
    (hc : ∀ k s, U.curve k s = !₂[Real.cos (2 * π * s), -Real.sin (2 * π * s), 0]) :
    U.toLink.image = (Link.unlink 1).image := by
  have hcirc : ∀ (j : Fin (Link.unlink 1).numComponents) (s : ℝ), (Link.unlink 1).curve j s =
      !₂[Real.cos (2 * π * s), Real.sin (2 * π * s), 0] := fun j s => by
    ext i
    fin_cases i <;> simp [Link.unlink, Link.unitCircleAt, Fin.fin_one_eq_zero j]
  ext z
  constructor <;> intro hz <;> obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hz
  · exact mem_iUnion.2 ⟨⟨0, Nat.zero_lt_one⟩, -s, by rw [hcirc, hc]; simp⟩
  · exact mem_iUnion.2 ⟨⟨0, hU.symm ▸ Nat.zero_lt_one⟩, -s, by rw [hcirc, hc]; simp⟩

/-- The bands of a moved join are those of the moved parts. -/
private lemma band_stage_join {L U : SpatialFramedLink} (hap : L.IsApart U) (Φ : AmbientIsotopy)
    (i : Fin (L.join U hap).numComponents) :
    ((L.join U hap).stage Φ 1).toFramedLink.band i =
      Sum.elim (U.stage Φ 1).toFramedLink.band (L.stage Φ 1).toFramedLink.band
        ((finSumFinEquiv.symm.trans (Equiv.sumComm _ _)) i) := by
  show _ = Sum.elim _ _ (Equiv.sumComm _ _ (finSumFinEquiv.symm i))
  induction i using Fin.addCases with
  | left i =>
    erw [finSumFinEquiv_symm_apply_castAdd]
    funext s
    show (⟨Φ.toFun 1 ((L.join U hap).curve _ s), fderiv ℝ (Φ.toFun 1) ((L.join U hap).curve _ s)
      ((L.join U hap).framing _ s)⟩ : TangentBundle (𝓡 3) E3) = _
    rw [SpatialFramedLink.join_curve_left, SpatialFramedLink.join_framing_left]
    rfl
  | right k =>
    erw [finSumFinEquiv_symm_apply_natAdd]
    funext s
    show (⟨Φ.toFun 1 ((L.join U hap).curve _ s), fderiv ℝ (Φ.toFun 1) ((L.join U hap).curve _ s)
      ((L.join U hap).framing _ s)⟩ : TangentBundle (𝓡 3) E3) = _
    rw [SpatialFramedLink.join_curve_right, SpatialFramedLink.join_framing_right]
    rfl

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

/-- **The functional of the column.** Let a self-sum be read by a link beside the unit circle and
by that circle, framed zero, and let an end of the row be projective. There are coordinates `B`
of the column, Kirby colours of the degrees on the link and a linear form `W` that gives the
values with the link of the moved graphs that differ from the moved reading only in the upper
cube, and a meridian of the circle: every triple that agrees with the self-sum off the cube, in
graph and in class, and shows there the drawing of a diagram `d`, with the value `a` mod `2` of
the class on the meridian, no integer, has as invariant the normalisation times `W` at the
encircling by the Kirby colour of `a` followed by the evaluation of `d`. -/
theorem IsSelfSum.exists_columnFunctional (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    (hP : ∃ w ∈ t, Projective w.1) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ s, 0 < deriv f s)
    (hfx : ∀ j, f (Encircled.lane t.length j) = x j) {L U : SpatialFramedLink} {hap : L.IsApart U}
    {τ : Fin (L.join U hap).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin (L.join U hap).numComponents → ℝ × ℂ → X.manifold.carrier} {G₀ : SpaceRibbonGraph r}
    {g₀ : Fin (L.join U hap).numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hU : U.numComponents = 1 ∧
      (∀ k s, U.curve k s = !₂[Real.cos (2 * π * s), -Real.sin (2 * π * s), 0]) ∧
      ∀ k, U.framingNumber k = 0)
    (hL : L.toLink.image ⊆ range boxSpace)
    (hτ : (L.join U hap).toLink.HasTubeFramings τ (L.join U hap).framingNumber)
    (hg : (L.join U hap).toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hR : X.IsReadBy (L.join U hap) ψ G₀ g₀)
    (hGP : (RibbonPicture.ofGraph G₀.1).map (ψ ∘ toSphereThree) = RibbonPicture.ofGraph X.graph)
    (hgI : ∀ i, g₀ i ∉ integralDegrees) (hcore : ∀ i s, σ i (s, 0) ∉ X.graph.image)
    (hpole : ψ SphereThree.northPole ∉ X.graph.image)
    (hwin : ∀ v ∈ range boxShell, ‖v‖ ≤ 3 →
      windowMap v ∉ (L.join U hap).toLink.image ∧ ψ (toSphereThree (windowMap v)) = e (φ₁ v))
    (hS : Disjoint (ψ '' (toSphereThree '' (range boxSpace \ (L.join U hap).toLink.image)))
      (e '' (φ₁ '' sphere 0 2))) :
    ∃ (B : AmbientIsotopy) (G₁ : SpaceRibbonGraph r)
      (ΩL : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ)
      (W : (endsObject id t ⟶ endsObject id t) →ₗ[ℂ] ℂ)
      (k : Fin U.numComponents)
      (μ : C(Circle, ↥((L.join U hap).toLink.image ∪
        (G₀.1.image ∪ (boxSpace ∘ windowColumn f) '' columnBox 2 4))ᶜ))
      (γ : C(Circle, ↥X.graph.imageᶜ)),
      (∀ u : ℝ, B.toFun 1 !₂[Real.cos (2 * π * u), -Real.sin (2 * π * u), 0] =
        !₂[3 / 4 * Real.cos (2 * π * u), 0, -(3 / 4 * Real.sin (2 * π * u))]) ∧
      (∀ W' ⊆ columnBox (-2) 5,
        ∀ z ∈ L.toLink.image ∪ (G₀.1.image ∪ (boxSpace ∘ windowColumn f) '' columnBox 2 4),
          B.toFun 1 z ∈ W' ↔ z ∈ (boxSpace ∘ windowColumn f) '' W') ∧
      (∀ z ∈ L.toLink.image ∪ (G₀.1.image ∪ (boxSpace ∘ windowColumn f) '' columnBox 2 4),
        z ∈ (boxSpace ∘ windowColumn f) '' columnBox (-2) 5 →
          (boxSpace ∘ windowColumn f) ∘ B.toFun 1 =ᶠ[𝓝 z] id) ∧
      RibbonPicture.ofGraph G₁.1 = (RibbonPicture.ofGraph G₀.1).map (B.toFun 1) ∧
      IsStraightRow (RibbonPicture.ofGraph G₁.1) t (Encircled.lane t.length) (-2) 5 ∧
      (∀ i, IsKirbyColour r (g₀ (Fin.castAdd U.numComponents i)) (ΩL i)) ∧
      Disjoint (L.stage B 1).toFramedLink.image (columnBox (-2) 5) ∧
      (∀ (G : SpaceRibbonGraph r)
        (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t),
        (RibbonPicture.ofGraph G.1).restrict (columnBox 2 4)ᶜ =
          (RibbonPicture.ofGraph G₁.1).restrict (columnBox 2 4)ᶜ →
        IsDrawing (((RibbonPicture.ofGraph G.1).restrict (columnBox 2 4)).map
          (axisAffine (fun _ => 1) !₂[0, -3, 0])) d →
        IsStraightRow (RibbonPicture.ofGraph G.1) t (Encircled.lane t.length) (-2) 2 →
        IsStraightRow (RibbonPicture.ofGraph G.1) t (Encircled.lane t.length) 4 5 →
        G.valueWithLoops (L.stage B 1).toFramedLink ΩL = W (d.eval id fun _ _ g => g)) ∧
      IsMeridianLoop (standardOrientation 3) ((L.join U hap).toLink.image ∪
          (G₀.1.image ∪ (boxSpace ∘ windowColumn f) '' columnBox 2 4))
        ((L.join U hap).curve (Fin.natAdd L.numComponents k)) univ μ ∧
      (∀ w, (γ w : X.manifold.carrier) = ψ (toSphereThree (μ w))) ∧
      X.omega (loopHomologyClass γ) = g₀ (Fin.natAdd L.numComponents k) ∧
      (∀ w, (γ w : X.manifold.carrier) ∉
        (e ∘ φ₁ ∘ boxShell ∘ windowColumn f) '' columnBox 2 4) ∧
      ∀ (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
          (𝓡 3) X.manifold.carrier) (hT : T.numEnds = 0)
        (θ : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))
        (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t)
        (a : ℂ),
        (RibbonPicture.ofGraph T).restrict ((e ∘ φ₁ ∘ boxShell ∘ windowColumn f ∘
            axisAffine (fun _ => 1) !₂[0, 3, 0]) '' modelBox)ᶜ =
          (RibbonPicture.ofGraph X.graph).restrict ((e ∘ φ₁ ∘ boxShell ∘ windowColumn f ∘
            axisAffine (fun _ => 1) !₂[0, 3, 0]) '' modelBox)ᶜ →
        (∀ (c : C(Circle, ↥X.graph.imageᶜ)) (c' : C(Circle, ↥T.imageᶜ)),
          (∀ u, (c u : X.manifold.carrier) = c' u) →
          (∀ u, (c' u : X.manifold.carrier) ∉
            (e ∘ φ₁ ∘ boxShell ∘ windowColumn f) '' columnBox 2 4 ∪ e '' (φ₁ '' sphere 0 2)) →
          θ (loopHomologyClass c') = X.omega (loopHomologyClass c)) →
        IsDrawing P d →
        (RibbonPicture.ofGraph T).restrict
            ((e ∘ φ₁ ∘ boxShell ∘ windowColumn f) '' columnBox 2 4) =
          P.map (e ∘ φ₁ ∘ boxShell ∘ windowColumn f ∘ axisAffine (fun _ => 1) !₂[0, 3, 0]) →
        (∀ γ' : C(Circle, ↥T.imageᶜ), (∀ w, (γ' w : X.manifold.carrier) = γ w) →
          θ (loopHomologyClass γ') = QuotientAddGroup.mk a) →
        (∀ n : ℤ, a ≠ n) →
        ∀ v : ℂ, IsCGPInvariant ⟨X.manifold, T, hT, θ⟩ v →
          v = (deltaPlus r ^ (L.join U hap).sigmaPos *
              deltaMinus r ^ (L.join U hap).sigmaNeg)⁻¹ *
            W ((kirbyColour r a).sum fun V z => z •
              ((SlicedTangle.encircling true t V).eval id (fun _ _ g => g) ≫
                d.eval id fun _ _ g => g)) := by
  classical
  obtain ⟨hU1, hUc, hUf⟩ := hU
  have hUimg := image_eq_unlink U hU1 hUc
  obtain ⟨P₁, hP₁, hP₁d, hP₁S⟩ := h.exists_restrict_collar
  have hgI' : ∀ i (m : ℤ), g₀ i ≠ QuotientAddGroup.mk (m : ℂ) := fun i =>
    notMem_integralDegrees.1 (hgI i)
  have hJimg : (L.join U hap).toLink.image = L.toLink.image ∪ U.toLink.image :=
    SpatialFramedLink.image_join hap
  set F := ψ ∘ toSphereThree
  set ξ := boxShell ∘ windowColumn f with hξ
  set Θ := boxSpace ∘ windowColumn f with hΘdef
  have hΘ := isPositiveEmbedding_boxSpace_windowColumn hf hf'
  have hξin : ∀ z, ξ z ∈ range boxShell ∧ ‖ξ z‖ ≤ 3 ∧ ξ z ∈ collarShell := fun z => by
    obtain ⟨h2, h3⟩ := norm_boxShell_windowColumn_mem f z
    refine ⟨⟨_, rfl⟩, h3.le, ?_, ?_⟩
    · show 1 < ‖boxShell (windowColumn f z)‖
      linarith
    · show ‖boxShell (windowColumn f z)‖ < 4
      linarith
  have hΘξ : ∀ z, Θ z = windowMap (ξ z) := fun z => (windowMap_boxShell _).symm
  have hΘJ : ∀ z, Θ z ∉ (L.join U hap).toLink.image := fun z =>
    hΘξ z ▸ (hwin _ (hξin z).1 (hξin z).2.1).1
  have hκ : (e ∘ φ₁ ∘ boxShell ∘ windowColumn f) = F ∘ Θ := funext fun z => by
    show e (φ₁ (ξ z)) = F (Θ z)
    rw [hΘξ]
    exact ((hwin _ (hξin z).1 (hξin z).2.1).2).symm
  set sh : E3 → E3 := axisAffine (fun _ => 1) !₂[0, 3, 0] with hsh
  have hκ' : (e ∘ φ₁ ∘ boxShell ∘ windowColumn f ∘ sh) = (F ∘ Θ) ∘ sh := by
    rw [← hκ]; rfl
  have hshapp : ∀ z : E3, sh z = z + !₂[0, 3, 0] := fun z => by
    ext i
    fin_cases i <;> simp [hsh, axisAffine]
  have hFinj : InjOn F (L.join U hap).toLink.imageᶜ := hg.injOn_comp_toSphereThree
  have hFΘi : Injective (F ∘ Θ) := fun a b hab =>
    hΘ.1.injective (hFinj (hΘJ a) (hΘJ b) hab)
  have hΘd : Differentiable ℝ Θ := hΘ.2.1.contDiff.differentiable (by simp)
  have hFd : ∀ z ∉ (L.join U hap).toLink.image, MDifferentiableAt (𝓡 3) (𝓡 3) F z := fun z hz =>
    (hg.isLocalDiffeomorphAt_comp_toSphereThree hz).mdifferentiableAt (by simp)
  have hFdi : ∀ z ∉ (L.join U hap).toLink.image, Injective (mfderiv (𝓡 3) (𝓡 3) F z) := fun z hz =>
    (bijective_differential (hg.isLocalDiffeomorphAt_comp_toSphereThree hz) (by simp)).injective
  have hFΘdi : ∀ z, Injective (mfderiv (𝓡 3) (𝓡 3) (F ∘ Θ) z) := fun z => by
    rw [mfderiv_comp z (hFd _ (hΘJ z)) (hΘd z).mdifferentiableAt]
    exact (hFdi _ (hΘJ z)).comp (hΘ.bijective_mfderiv z).injective
  have hGJ : ∀ {G : SpaceRibbonGraph r}, Disjoint (L.join U hap).toLink.image G.1.image →
      G.1.image ⊆ (L.join U hap).toLink.imageᶜ := fun hd _ hz => disjoint_right.1 hd hz
  -- the fixed set and the motion
  set V : Set E3 := columnBox 2 4
  set K := Θ '' V
  set col : Set E3 := columnBox (-2) 5
  have hVcol : V ⊆ col := columnBox_subset (by norm_num) (by norm_num)
  set F₀ := L.toLink.image ∪ (G₀.1.image ∪ K)
  have hKc : IsCompact K := (isCompact_columnBox _ _).image hΘ.1.continuous
  have hF₀ : IsClosed F₀ := L.toLink.isCompact_image.isClosed.union
    (G₀.1.isCompact_image.isClosed.union hKc.isClosed)
  have hLK : Disjoint (L.join U hap).toLink.image K :=
    disjoint_right.2 fun y ⟨z, _, hz⟩ => hz ▸ hΘJ z
  have hpage : ∀ v, ‖v‖ = ‖ξ 0‖ → v ∈ range boxShell → windowMap v ∈ F₀ →
      ∃ (j : Fin t.length) (s : ℝ), 0 < s ∧ v = s • !₂[x j, -1, 0] := by
    intro v hn hv hm
    have hv3 : ‖v‖ ≤ 3 := hn ▸ (hξin 0).2.1
    obtain ⟨hvJ, hFv⟩ := hwin v hv hv3
    rcases hm with hm | hm | ⟨z, hz, hzv⟩
    · exact absurd (hJimg ▸ .inl hm) hvJ
    · have hvc : v ∈ collarShell := ⟨by linarith [(mem_range_boxShell.1 hv).1], by linarith⟩
      have hres := hP₁S {v} (singleton_subset_iff.2 hvc)
      have hX : e (φ₁ v) ∈ (RibbonPicture.ofGraph X.graph).points := by
        rw [RibbonPicture.points_ofGraph, ← hFv, ← hR.carried.image_eq]
        exact mem_image_of_mem F hm
      obtain ⟨p, hp, hpv⟩ : ∃ p ∈ P₁.ribbons, p.framed.proj = v := by
        rcases hX with ⟨q, hq, hqv⟩ | hX
        · obtain ⟨p, hp, -⟩ := (congrArg RibbonPicture.ribbons hres).subset
            ⟨hq, v, rfl, hqv.symm⟩
          exact ⟨p, hp.1, hp.2⟩
        · obtain ⟨c, hc, u, hu⟩ := mem_iUnion₂.1 hX
          obtain ⟨c', hc', -⟩ := (congrArg RibbonPicture.coupons hres).subset
            ⟨hc, u, v, rfl, hu.symm⟩
          exact absurd hc'.1 (eq_empty_iff_forall_notMem.1 hP₁.coupons c')
      obtain ⟨-, j, s, -, hs, hpe, -⟩ := hP₁.straight p hp
      exact ⟨j, s, hs, hpv.symm.trans hpe⟩
    · rw [hΘξ] at hzv
      rw [← windowMap_injOn (hξin z).1 hv hzv] at hn
      have hn' : ‖boxShell (windowColumn f z)‖ = ‖boxShell (windowColumn f 0)‖ := hn
      rw [norm_boxShell, norm_boxShell, mul_right_inj' two_ne_zero, Real.exp_eq_exp,
        mul_right_inj' (by positivity)] at hn'
      have h1 : z 1 = 0 := by
        simp [windowTime, windowColumn, columnTime, div_left_inj' Real.pi_ne_zero] at hn'
        exact hn'
      linarith [hz.2.2.1]
  have hcirc : Disjoint F₀ (Link.unlink 1).image := by
    rw [← hUimg]
    refine disjoint_left.2 fun y hy hyU => ?_
    rcases hy with hy | hy | hy
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨k, u, hku⟩ := mem_iUnion.1 hyU
      exact hap i k s u hku.symm
    · exact disjoint_left.1 hR.disjoint (hJimg ▸ .inr hyU) hy
    · exact disjoint_left.1 hLK (hJimg ▸ .inr hyU) hy
  obtain ⟨Ψ, hΨC, hmemU, hgerm⟩ :=
    exists_ambientIsotopy_columnCoordinates hf hf' hfx hF₀ hpage hcirc
  set p := Ψ.toFun 1 with hpdef
  -- the loop and the colours of the link
  obtain ⟨μU, hμU⟩ := hg.tubes.exists_isMeridianLoop_union
    (G₀.1.isCompact_image.isClosed.union hKc.isClosed) (hR.disjoint.union_right hLK)
    (Fin.natAdd L.numComponents (⟨0, by omega⟩ : Fin U.numComponents))
  set k₀ : Fin U.numComponents := ⟨0, by omega⟩
  set i₀ := Fin.natAdd L.numComponents k₀
  have hcurveJ : range ((L.join U hap).curve i₀) ⊆ (L.join U hap).toLink.image :=
    fun z hz => mem_iUnion.2 ⟨_, hz⟩
  obtain ⟨μX, hμXv, hμX⟩ := hμU.exists_recast (K := (L.join U hap).toLink.image ∪ G₀.1.image)
    hcurveJ
    subset_union_left (union_subset_union_right _ subset_union_left)
  obtain ⟨j₀, hj₀⟩ := exists_exteriorMap hg hR.disjoint hR.carried
  set γ : C(Circle, ↥X.graph.imageᶜ) := j₀.comp μX
  have hγv : ∀ w, (γ w : X.manifold.carrier) = F (μU w) := fun w => by
    show (j₀ (μX w) : X.manifold.carrier) = _
    rw [hj₀, hμXv]
    rfl
  have hγdeg : g₀ i₀ = X.omega (loopHomologyClass γ) := hR.degree i₀ μX γ hμX fun w => hj₀ _
  choose β hβ using fun i => QuotientAddGroup.mk_surjective (g₀ (Fin.castAdd U.numComponents i))
  set ΩL : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ := fun i => kirbyColour r (β i)
  set C := U.stage Ψ 1
  set L₁ := L.stage Ψ 1
  obtain ⟨G₀'', hG₀'', -, -⟩ := G₀.exists_moved_valueWithLoops Ψ
  have hL₁img : L₁.toFramedLink.image = p '' L.toLink.image := image_stage L Ψ
  have hCimg : C.toFramedLink.image = p '' U.toLink.image := image_stage U Ψ
  have hLcol : Disjoint L₁.toFramedLink.image col := by
    rw [hL₁img]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hm
    obtain ⟨u, -, hu⟩ := (hmemU col subset_rfl z (.inl hz)).1 hm
    refine hΘJ u ?_
    rw [show Θ u = z from hu, hJimg]
    exact .inl hz
  have hCcurve : ∀ i u, C.curve i u =
      !₂[3 / 4 * Real.cos (2 * π * u), 0, -(3 / 4 * Real.sin (2 * π * u))] := fun i u =>
    (congrArg (Ψ.toFun 1) (hUc i u)).trans (hΨC u)
  obtain ⟨W, hW⟩ := SpaceRibbonGraph.exists_linearMap_encircledCube
    (x := Encircled.lane t.length)
    (fun j => (Encircled.abs_lane_lt j).trans (by norm_num)) hP G₀'' C hU1 hCcurve
    (fun i => (U.framingNumber_stage Ψ i).trans (hUf i)) L₁.toFramedLink hLcol ΩL
  set D := deltaPlus r ^ (L.join U hap).sigmaPos * deltaMinus r ^ (L.join U hap).sigmaNeg with hD
  -- pictures seen through the motion
  have hdir : ∀ (S' : SpaceRibbonGraph r) (W' : Set E3),
      ∀ q ∈ ((RibbonPicture.ofGraph S'.1).restrict W').ribbons,
        q.direction.proj = q.framed.proj :=
    fun S' W' q hq => RibbonPicture.direction_proj S'.1 q hq.1
  have hmoved : ∀ {S' S'' : SpaceRibbonGraph r}, S'.1.image ⊆ F₀ →
      RibbonPicture.ofGraph S''.1 = (RibbonPicture.ofGraph S'.1).map p →
      ∀ {W' : Set E3}, W' ⊆ col →
        (RibbonPicture.ofGraph S''.1).restrict W' =
            ((RibbonPicture.ofGraph S'.1).restrict (Θ '' W')).map p ∧
          (RibbonPicture.ofGraph S''.1).restrict W'ᶜ =
            ((RibbonPicture.ofGraph S'.1).restrict (Θ '' W')ᶜ).map p := by
    intro S' S'' hS' he W' hW'
    rw [he, RibbonPicture.restrict_map, RibbonPicture.restrict_map]
    constructor <;> refine congrArg _ (RibbonPicture.restrict_congr _ fun z hz => ?_) <;>
      rw [RibbonPicture.points_ofGraph] at hz
    · exact hmemU W' hW' z (hS' hz)
    · exact not_congr (hmemU W' hW' z (hS' hz))
  have hback : ∀ (S S'' : SpaceRibbonGraph r) (T : EmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier),
      S.1.image ⊆ F₀ → S.1.image ⊆ (L.join U hap).toLink.imageᶜ →
      RibbonPicture.ofGraph S''.1 = (RibbonPicture.ofGraph S.1).map p →
      (RibbonPicture.ofGraph S.1).map F = RibbonPicture.ofGraph T → ∀ {W' : Set E3}, W' ⊆ col →
      (((RibbonPicture.ofGraph S.1).restrict (Θ '' W')).points ⊆ Θ '' col) →
      (((RibbonPicture.ofGraph S''.1).restrict W').map (F ∘ Θ) :
          RibbonPicture _ _ (𝓡 3) X.manifold.carrier) =
        (RibbonPicture.ofGraph T).restrict ((F ∘ Θ) '' W') := by
    intro S S'' T hSF hSJ hS'' hST W' hW' hpts
    set Q := (RibbonPicture.ofGraph S.1).restrict (Θ '' W')
    have hQ : Q.points ⊆ S.1.image := (RibbonPicture.points_restrict_subset _ _).trans
      (RibbonPicture.points_ofGraph S.1).le
    rw [(hmoved hSF hS'' hW').1,
      RibbonPicture.map_map_of_eventuallyEq (g := p) (f := F ∘ Θ) (k := F)
        (hdir S _) (fun z hz => ?_) (fun z _ => ((Ψ.smooth_at 1).differentiable (by simp) z
          ).mdifferentiableAt) fun z _ => ((hFd _ (hΘJ _)).comp _ (hΘd _).mdifferentiableAt),
      ← hST, RibbonPicture.restrict_map]
    · refine congrArg _ (RibbonPicture.restrict_congr _ fun z hz => ?_)
      rw [RibbonPicture.points_ofGraph] at hz
      show z ∈ Θ '' W' ↔ F z ∈ (F ∘ Θ) '' W'
      exact ⟨fun ⟨u, hu, he⟩ => ⟨u, hu, congrArg F he⟩,
        fun ⟨u, hu, he⟩ => ⟨u, hu, hFinj (hΘJ u) (hSJ hz) he⟩⟩
    · exact (hgerm z (hSF (hQ hz)) (hpts hz)).mono fun w hw => congrArg F hw
  -- the rows
  set V₃ : Set E3 := range boxShell ∩ {v | ‖v‖ ≤ 3}
  have hrow : ∀ (S S'' : SpaceRibbonGraph r) (T : EmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier),
      S.1.image ⊆ F₀ → S.1.image ⊆ (L.join U hap).toLink.imageᶜ →
      RibbonPicture.ofGraph S''.1 = (RibbonPicture.ofGraph S.1).map p →
      (RibbonPicture.ofGraph S.1).map F = RibbonPicture.ofGraph T → ∀ a b, columnBox a b ⊆ col →
      (RibbonPicture.ofGraph T).restrict ((F ∘ Θ) '' columnBox a b) =
        (RibbonPicture.ofGraph X.graph).restrict ((F ∘ Θ) '' columnBox a b) →
      IsStraightRow (RibbonPicture.ofGraph S''.1) t (Encircled.lane t.length) a b := by
    intro S S'' T hSF hSJ hS'' hST lo hi hU hag
    set W' := columnBox lo hi
    have hξW : ξ '' W' ⊆ collarShell := fun _ ⟨z, _, hz⟩ => hz ▸ (hξin z).2.2
    have hTX : (RibbonPicture.ofGraph T).restrict ((F ∘ Θ) '' W') =
        (P₁.restrict (ξ '' W')).map (e ∘ φ₁) := by
      rw [hag, ← hκ, show e ∘ φ₁ ∘ boxShell ∘ windowColumn f = (e ∘ φ₁) ∘ ξ from rfl, image_comp]
      exact hP₁S _ hξW
    have hpts : ((RibbonPicture.ofGraph S.1).restrict (Θ '' W')).points ⊆ Θ '' col := by
      rintro z (⟨q, hq, rfl⟩ | hz)
      · exact image_mono hU hq.2
      · obtain ⟨c, ⟨hc, q, u, hu, hq⟩, -⟩ := mem_iUnion₂.1 hz
        have hm : (F ∘ c.1, c.2) ∈
            ((RibbonPicture.ofGraph T).restrict ((F ∘ Θ) '' W')).coupons :=
          ⟨hST ▸ ⟨c, hc, rfl⟩, q, u, hu, congrArg F hq⟩
        rw [hTX] at hm
        obtain ⟨c', ⟨hc', -⟩, -⟩ := hm
        exact absurd hc' (eq_empty_iff_forall_notMem.1 hP₁.coupons c')
    refine hP₁.isStraightRow_windowColumn hf hf' hfx (RibbonPicture.direction_proj S''.1) ?_
    have hξd : Differentiable ℝ ξ :=
      (contDiff_boxShell.comp (contDiff_windowColumn hf)).differentiable (by simp)
    have heφ : ∀ v ∈ collarShell, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e ∘ φ₁) v := fun v hv =>
      (h.chart₁.isLocalDiffeomorph v).comp
        (hg := h.exterior.isLocalDiffeomorphAt _ (h.collar₁ hv))
    refine RibbonPicture.eq_of_map_eq (V := V₃) (f := e ∘ φ₁) (fun v hv w hw hvw => ?_)
      (fun v hv => (bijective_differential (heφ v ⟨by linarith [(mem_range_boxShell.1 hv.1).1],
        by linarith [show ‖v‖ ≤ 3 from hv.2]⟩) (by simp)).injective) ?_ ?_ ?_
      (fun q hq => hP₁d q hq.1) ?_
    · rw [Function.comp_apply, Function.comp_apply, ← (hwin v hv.1 hv.2).2,
        ← (hwin w hw.1 hw.2).2] at hvw
      exact windowMap_injOn hv.1 hw.1 (hFinj (hwin v hv.1 hv.2).1 (hwin w hw.1 hw.2).1 hvw)
    · rw [RibbonPicture.points_map]
      rintro _ ⟨z, -, rfl⟩
      exact ⟨(hξin z).1, (hξin z).2.1⟩
    · rintro z (⟨q, hq, rfl⟩ | hz)
      · obtain ⟨u, -, hu⟩ := hq.2
        show q.framed.proj ∈ V₃
        rw [← hu]
        exact ⟨(hξin u).1, (hξin u).2.1⟩
      · obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hz
        exact absurd hc.1 (eq_empty_iff_forall_notMem.1 hP₁.coupons c)
    · rintro _ ⟨q, hq, rfl⟩
      exact congrArg ξ (RibbonPicture.direction_proj S''.1 q hq.1)
    · rw [← hTX, ← hback S S'' T hSF hSJ hS'' hST hU hpts]
      exact RibbonPicture.map_map_of_eventuallyEq (hdir S'' _)
        (fun z _ => Eventually.of_forall fun w => congrFun hκ w)
        (fun z _ => (hξd z).mdifferentiableAt)
        fun z _ => (heφ _ (hξin z).2.2).mdifferentiableAt (by simp)
  refine ⟨Ψ, G₀'', ΩL, W, k₀, μU, γ, hΨC, hmemU, hgerm, hG₀'', ?_, fun i =>
    ⟨β i, fun m e' => hgI' (Fin.castAdd U.numComponents i) m
      ((hβ i).symm.trans (congrArg QuotientAddGroup.mk e')), hβ i, rfl⟩, hLcol,
    fun S d h₁ h₂ h₃ h₄ => (hW S d h₁ h₂ h₃ h₄).1, hμU, hγv, hγdeg.symm, fun w hw => ?_, ?_⟩
  · exact hrow G₀ G₀'' X.graph (fun z hz => .inr (.inl hz)) (hGJ hR.disjoint) hG₀'' hGP
      (-2) 5 subset_rfl rfl
  · rw [hκ, image_comp, hγv] at hw
    obtain ⟨y, hy, hye⟩ := hw
    exact (μU w).2 (.inr (.inr (hFinj (disjoint_right.1 hLK hy) (fun hm => (μU w).2 (.inl hm))
      hye ▸ hy)))
  intro T hT θ P d a hout hω hPd hshow hγ' ha v hv
  rw [hκ] at hω hshow
  rw [hκ'] at hout hshow
  set X' : ColouredTriple r := ⟨X.manifold, T, hT, θ⟩
  have hshV : sh '' closedBox = V := by
    ext z
    rw [closedBox_eq_columnBox]
    refine ⟨?_, fun hz => ⟨z - !₂[0, 3, 0], ?_, by rw [hshapp, sub_add_cancel]⟩⟩
    · rintro ⟨u, ⟨h0, h2, h1⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩ <;> rw [hshapp] <;> simp [h0, h2]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · obtain ⟨h0, h2, h1⟩ := hz
      exact ⟨by simpa using h0, by simpa using h2, by
        simp; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
  have hmodel : ((F ∘ Θ) ∘ sh) '' modelBox ⊆ F '' K := by
    rw [image_comp, image_comp]
    exact image_mono (image_mono ((image_mono modelBox_subset_closedBox).trans hshV.le))
  have hag : (RibbonPicture.ofGraph T).restrict (F '' K)ᶜ =
      (RibbonPicture.ofGraph X.graph).restrict (F '' K)ᶜ := by
    rw [← RibbonPicture.restrict_restrict _ (compl_subset_compl.2 hmodel), hout,
      RibbonPicture.restrict_restrict _ (compl_subset_compl.2 hmodel)]
  obtain ⟨G, g, hR', hGT, hGout, hGsub, hgL, hgU⟩ := hR.exists_cubeReading hg hGP hcore hpole
    hKc hLK T hT θ hag (S := e '' (φ₁ '' sphere 0 2))
    (fun c c' hcc hc' => hω c c' hcc fun u hu => hc' u
      (hu.imp_left fun hm => by rwa [image_comp] at hm))
  -- the degrees
  have hdegL : ∀ i, g (Fin.castAdd U.numComponents i) = g₀ (Fin.castAdd U.numComponents i) := by
    intro i
    refine hgL _ (range boxSpace)
      (isLocalDiffeomorph_iff.2
        isLocalDiffeomorphAt_boxSpace).isLocalHomeomorph.isOpenMap.isOpen_range
      ?_ (by rw [image_comp]; exact hS)
    rw [SpatialFramedLink.join_curve_left]
    rintro _ ⟨s, rfl⟩
    exact hL (mem_iUnion.2 ⟨i, s, rfl⟩)
  obtain ⟨μ', hμ'v, -⟩ := hμU.exists_recast (K := (L.join U hap).toLink.image ∪ G.1.image) hcurveJ
    subset_union_left (union_subset_union_right _ hGsub)
  obtain ⟨j', hj'⟩ := exists_exteriorMap (X := X') hg hR'.disjoint hR'.carried
  have hγ'v : ∀ w, (((j'.comp μ' : C(Circle, ↥T.imageᶜ)) w) : X.manifold.carrier) =
      F (μU w) := fun w => by
    show (j' (μ' w) : X.manifold.carrier) = _
    rw [hj', hμ'v]
    rfl
  have hdegU : ∀ k, g (Fin.natAdd L.numComponents k) = QuotientAddGroup.mk a := fun k => by
    obtain rfl : k = k₀ := Fin.ext (by have := k.2; omega)
    rw [hgU i₀ μU hμU (j'.comp μ') hγ'v]
    exact hγ' _ fun w => (hγ'v w).trans (hγv w).symm
  set Ω : Fin (L.join U hap).numComponents → UnrolledWeightModule r →₀ ℂ :=
    fun i => Sum.elim ΩL (fun _ => kirbyColour r a) (finSumFinEquiv.symm i) with hΩdef
  have hgen : ∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ) := fun i => by
    induction i using Fin.addCases with
    | left i => rw [hdegL]; exact hgI' _
    | right k =>
      rw [hdegU]
      intro m hm
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hm)
      refine ha (m - 2 * n) ?_
      rw [zsmul_eq_mul] at hn
      push_cast
      linear_combination hn
  have hΩ : ∀ i, IsKirbyColour r (g i) (Ω i) := fun i => by
    induction i using Fin.addCases with
    | left i =>
      rw [hdegL, hΩdef]
      simp only [finSumFinEquiv_symm_apply_castAdd]
      exact ⟨β i, fun m e' => hgI' (Fin.castAdd U.numComponents i) m
        ((hβ i).symm.trans (congrArg QuotientAddGroup.mk e')), hβ i, rfl⟩
    | right k =>
      rw [hdegU, hΩdef]
      simp only [finSumFinEquiv_symm_apply_natAdd]
      exact ⟨a, ha, rfl, rfl⟩
  -- the moved graph
  obtain ⟨G'', hG'', hG''i, hG''v⟩ := G.exists_moved_valueWithLoops Ψ
  have hGF : G.1.image ⊆ F₀ := fun z hz => .inr (hGsub hz)
  have hGVc := hGJ hR'.disjoint
  -- the drawing
  have hshcol : sh '' closedBox ⊆ col := hshV ▸ hVcol
  have hptsV : ((RibbonPicture.ofGraph G.1).restrict (Θ '' V)).points ⊆ Θ '' col := by
    rintro z (⟨q, hq, rfl⟩ | hz)
    · exact image_mono hVcol hq.2
    · obtain ⟨c, hc, q, rfl⟩ := mem_iUnion₂.1 hz
      obtain ⟨q', u, hu, hq'⟩ := hc.2
      have hm : (F ∘ c.1, c.2) ∈
          ((RibbonPicture.ofGraph T).restrict ((F ∘ Θ) '' V)).coupons :=
        ⟨hGT ▸ ⟨c, hc.1, rfl⟩, q', u, hu, congrArg F hq'⟩
      rw [hshow] at hm
      obtain ⟨c', hc', hcc'⟩ := hm
      have hcq : F (c.1 q) = F (Θ (sh (c'.1 q))) := (congrFun (congrArg Prod.fst hcc') q).symm
      refine ⟨_, hshcol (mem_image_of_mem _ (RibbonLinking.points_subset_closedBox hPd
        (.inr (mem_iUnion₂.2 ⟨c', hc', q, rfl⟩)))), ?_⟩
      exact (hFinj (hGVc (RibbonPicture.points_ofGraph G.1 ▸
        .inr (mem_iUnion₂.2 ⟨c, hc.1, q, rfl⟩))) (hΘJ _) hcq).symm
  have hPdir : ∀ q ∈ P.ribbons, q.direction.proj = q.framed.proj := fun q hq => by
    have hm : (tangentMap (𝓡 3) (𝓡 3) ((F ∘ Θ) ∘ sh) q.framed,
        tangentMap (𝓡 3) (𝓡 3) ((F ∘ Θ) ∘ sh) q.direction, q.colour) ∈
        ((RibbonPicture.ofGraph T).restrict ((F ∘ Θ) '' V)).ribbons := hshow ▸ ⟨q, hq, rfl⟩
    have := RibbonPicture.direction_proj T _ hm.1
    exact (hFΘi.comp fun a b hab => by simpa [hshapp] using hab) this
  have hshd : Differentiable ℝ sh := fun z => by
    rw [show sh = fun z => z + !₂[0, 3, 0] from funext hshapp]
    fun_prop
  have hGV : (RibbonPicture.ofGraph G''.1).restrict V = P.map sh := by
    refine RibbonPicture.eq_of_map_eq (V := univ) (f := F ∘ Θ) (hFΘi.injOn)
      (fun z _ => hFΘdi z) (subset_univ _) (subset_univ _) (hdir G'' _) ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact congrArg sh (hPdir q hq)
    · rw [hback G G'' T hGF hGVc hG'' hGT hVcol hptsV, hshow]
      exact (RibbonPicture.map_map_of_eventuallyEq hPdir
        (fun z _ => Eventually.of_forall fun _ => rfl)
        (fun z _ => (hshd z).mdifferentiableAt)
        fun z _ => (hFd _ (hΘJ _)).comp _ (hΘd _).mdifferentiableAt).symm
  have hdraw : IsDrawing (((RibbonPicture.ofGraph G''.1).restrict V).map
      (axisAffine (fun _ => 1) !₂[0, -3, 0])) d := by
    have he : ∀ z : E3, axisAffine (fun _ => 1) !₂[0, -3, 0] (sh z) = z := fun z => by
      ext i
      fin_cases i <;> simp [hshapp, axisAffine]
    have hd' : Differentiable ℝ (axisAffine (fun _ : Fin 3 => (1 : ℝ)) !₂[0, -3, 0]) :=
      (axisScale _).differentiable.add_const _
    rwa [hGV, RibbonPicture.map_map_of_eventuallyEq (g := sh)
      (f := axisAffine (fun _ : Fin 3 => (1 : ℝ)) !₂[0, -3, 0]) (k := id) hPdir
      (fun z _ => Eventually.of_forall he) (fun z _ => (hshd z).mdifferentiableAt)
      (fun z _ => (hd' _).mdifferentiableAt), RibbonPicture.map_id_self]
  have hsplit : ∀ lo hi, hi ≤ 2 ∨ 4 ≤ lo → Disjoint (columnBox lo hi) (sh '' modelBox) :=
    fun lo hi hlh => disjoint_left.2 fun z hz ⟨u, hu, huz⟩ => by
      have h1 := abs_lt.1 (hu 1)
      have hz1 := hz.2.2
      rw [← huz, hshapp] at hz1
      simp at hz1
      rcases hlh with hlh | hlh <;> linarith [hz1.1, hz1.2]
  have hrowT : ∀ lo hi, columnBox lo hi ⊆ col → hi ≤ 2 ∨ 4 ≤ lo →
      IsStraightRow (RibbonPicture.ofGraph G''.1) t (Encircled.lane t.length) lo hi := by
    intro lo hi hU hlh
    refine hrow G G'' T hGF hGVc hG'' hGT lo hi hU ?_
    have hsub : (F ∘ Θ) '' columnBox lo hi ⊆ (((F ∘ Θ) ∘ sh) '' modelBox)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ ⟨u, hu, hue⟩
      exact disjoint_left.1 (hsplit lo hi hlh) hz ⟨u, hu, hFΘi hue⟩
    rw [← RibbonPicture.restrict_restrict _ hsub, hout, RibbonPicture.restrict_restrict _ hsub]
  have hrow₁ := hrowT (-2) 2 (columnBox_subset le_rfl (by norm_num)) (.inl le_rfl)
  have hrow₂ := hrowT 4 5 (columnBox_subset (by norm_num) le_rfl) (.inr le_rfl)
  have hproj : G.HasProjectiveStrand := by
    obtain ⟨w, hwt, hwP⟩ := hP
    obtain ⟨j, rfl⟩ := List.get_of_mem hwt
    obtain ⟨q, hq, hqv⟩ := hrow₁.covered j 0 ⟨by norm_num, by norm_num⟩
    have hcol' := (hrow₁.isEnd ⟨by norm_num, by norm_num⟩ hq hqv).1
    rw [hG''] at hq
    obtain ⟨q', ⟨i, u, hu, s, hs, rfl⟩, rfl⟩ := hq
    exact ⟨i, by rwa [show G.1.strandColour i = _ from hcol']⟩
  -- the value
  have hGdis : ∀ {A : Set E3}, A ⊆ (L.join U hap).toLink.image → Disjoint (p '' A) G''.1.image :=
    fun {A} hA => by
      rw [hG''i]
      exact (disjoint_image_iff (Ψ.injective_at 1)).2 (hR'.disjoint.mono_left hA)
  have h₁ : Disjoint C.toFramedLink.image G''.1.image :=
    hCimg ▸ hGdis (hJimg ▸ subset_union_right)
  have h₂ : Disjoint L₁.toFramedLink.image G''.1.image :=
    hL₁img ▸ hGdis (hJimg ▸ subset_union_left)
  have hband := band_stage_join hap Ψ
  have hGVout : (RibbonPicture.ofGraph G''.1).restrict Vᶜ =
      (RibbonPicture.ofGraph G₀''.1).restrict Vᶜ := by
    rw [(hmoved hGF hG'' hVcol).2,
      (hmoved (fun z hz => .inr (.inl hz)) hG₀'' hVcol).2, hGout]
  have hv' := hv.eq_normalizedValue hτ hg hR' hgen hproj hΩ
  rw [hv', ← hG''v (L.join U hap) Ω, SpatialFramedLink.normalizedValue, div_eq_inv_mul, ← hD]
  refine congrArg (D⁻¹ * ·) ?_
  set E' : Fin (L.join U hap).numComponents ≃ Fin U.numComponents ⊕ Fin L.numComponents :=
    finSumFinEquiv.symm.trans (Equiv.sumComm _ _)
  have hsum := SpaceRibbonGraph.valueWithLoops_eq_sum_single (G := G'')
    (L := ((L.join U hap).stage Ψ 1).toFramedLink) (L₁ := C.toFramedLink) (L₂ := L₁.toFramedLink)
    E' hband hU1 k₀ h₁ h₂ Ω
  have hΩl : Ω (E'.symm (.inl k₀)) = kirbyColour r a := by
    show Sum.elim ΩL _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr k₀))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hΩr : (fun j => Ω (E'.symm (.inr j))) = ΩL := funext fun j => by
    show Sum.elim ΩL _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine hsum.trans ?_
  simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr (congrArg Finsupp.support hΩl) fun V' _ =>
    congrArg₂ (· * ·) (congrArg (fun F' : UnrolledWeightModule r →₀ ℂ => F' V') hΩl)
      ((congrArg (fun ΩR => (G''.withLoops C.toFramedLink (fun _ => V') h₁).valueWithLoops
        L₁.toFramedLink ΩR) hΩr).trans ?_)
  exact (hW G'' d hGVout hdraw hrow₁ hrow₂).2 V' h₁


/-- The window meets the image of the sphere of the cut nowhere. -/
theorem disjoint_window_sphere {L U : SpatialFramedLink} {hap : L.IsApart U}
    {τ : Fin (L.join U hap).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {σ : Fin (L.join U hap).numComponents → ℝ × ℂ → X.manifold.carrier}
    {E : CircleTimesSphere → X.manifold.carrier} {f : CircleTimesSphere → CircleTimesSphere}
    (hg : (L.join U hap).toLink.IsSurgeryGluing X.manifold.orientation τ
      ((E ∘ f) ∘ flatExterior) σ)
    (hf : IsIsotopicToIdIn (𝓡 3)
      (shellProj '' {v : EuclideanSpace ℝ (Fin 3) | 3 < ‖v‖ ∧ ‖v‖ < 2 * Real.exp (2 * π)}) f)
    (hU : U.numComponents = 1)
    (hUc : ∀ k s, U.curve k s = !₂[Real.cos (2 * π * s), -Real.sin (2 * π * s), 0])
    (hL : L.toLink.image ⊆ windowMap '' {v ∈ range boxShell | 3 < ‖v‖})
    (hσ : ∀ k s, σ (Fin.natAdd L.numComponents k) (s, 0) = E (f (stereoProd 1 (-s, 0))))
    (hsphere : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 2 → E (shellProj v) = e (φ₁ v)) :
    Disjoint (((E ∘ f) ∘ flatExterior) ''
        (toSphereThree '' (range boxSpace \ (L.join U hap).toLink.image)))
      (e '' (φ₁ '' sphere 0 2)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨_, ⟨⟨y, rfl⟩, hy⟩, rfl⟩, rfl⟩ ⟨_, ⟨v, hv, rfl⟩, hev⟩
  rw [mem_sphere_zero_iff_norm] at hv
  have hfv : f (shellProj v) = shellProj v :=
    hf.apply_of_notMem (shellProj_notMem_middle hv.ge (by linarith))
  rw [← hsphere v hv, ← hfv] at hev
  have hout : toSphereThree (boxSpace y) ∉ (L.join U hap).toLink.sphereImage := fun hm =>
    hy (toSphereThree_injective.mem_set_image.1 hm)
  rcases isSurgeryGluing_flat.cover (shellProj v) with ⟨q, hq, hqv⟩ | ⟨j, s, hs⟩
  · have hqJ : q ∉ (L.join U hap).toLink.sphereImage := by
      rintro ⟨z, hz, rfl⟩
      rw [SpatialFramedLink.image_join hap] at hz
      rcases hz with hz | hz
      · obtain ⟨w, ⟨hw, hw3⟩, rfl⟩ := hL hz
        rw [flatExterior_windowMap hw] at hqv
        obtain ⟨hw2, hwΛ, -⟩ := mem_range_boxShell.1 hw
        rw [eq_of_shellProj_eq hw2.le hwΛ hv.ge (by linarith [seven_lt_exp_two_pi]) hqv] at hw3
        linarith
      · exact hq ⟨z, image_eq_unlink U hU hUc ▸ hz, rfl⟩
    have hqy : toSphereThree (boxSpace y) = q := hg.exterior_injective hout hqJ
      (hev.symm.trans (congrArg (E ∘ f) hqv.symm))
    rw [← hqy, ← windowMap_boxShell, flatExterior_windowMap (mem_range_self y)] at hqv
    obtain ⟨hn2, hn3, -⟩ := mem_range_boxShell.1 (mem_range_self (f := boxShell) y)
    rw [eq_of_shellProj_eq hn2.le hn3 hv.ge (by linarith [seven_lt_exp_two_pi]) hqv] at hn2
    linarith
  · refine hg.core_notMem (Fin.natAdd L.numComponents ⟨0, hU.symm ▸ one_pos⟩) (-s)
      ⟨toSphereThree (boxSpace y), hout, ?_⟩
    rw [hσ, neg_neg, hs]
    exact hev.symm

end ColouredTriple

end Canon

end
