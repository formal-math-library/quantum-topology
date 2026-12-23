/-
Tests for the spin structures of framings and immersions.
-/
import Canon.Lemmas.Links2.SpinStructure.HalfSquare
import Canon.Manifold.Framing.Sanity
import Canon.Published2.SpinStructure.Framing
import Canon.Published2.SpinStructure.Pullback.Sanity

/-!
# Tests for the spin structures of framings and immersions

* the spin structure of a framing is `1` on the frames of the framing and is the only one; it is
  `-1` on the frames of the framing turned once around;
* homotopic framings have the same spin structure; a framing turned along a map to the circle has
  another one;
* every framing in the sense of `Manifold.IsFraming` gives a framing by frames;
* the spin structure of an immersion is that of the framing by vectors whose images are constant;
* the spin structure of an open subset of a vector space is the restriction of the one of the vector
  space, and the inclusion of the punctured plane and the map `z ↦ z² / 2` have different spin
  structures.
-/

namespace Published2.SpinStructure.FramingSanity

open scoped Manifold
open Manifold Module Published2.OrientedFrames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Manifold.Orientation I M} {s : C(M, OrientedFrameBundle o)} {p₀ : OrientedFrameBundle o}

/-- Property. The spin structure of a framing is the only one that is `1` on the frames of the
framing along every closed curve. -/
theorem eq_ofFraming_iff (hs : ∀ x, projection o (s x) = x) (σ : SpinStructureB o p₀) :
    σ = ofFraming s hs p₀ ↔ ∀ (γ : C(Circle, M)) (g : FundamentalGroup (OrientedFrameBundle o) p₀),
      FundamentalGroup.RepresentsLoop g (s.comp γ) → σ.1 g = 1 := by
  have h1 := (existsUnique_framing s hs p₀).choose_spec
  exact ⟨fun h => h ▸ h1.1, h1.2 σ⟩

/-- Value. The spin structure of a framing is `-1` on the frames of the framing along a closed
curve, turned once around in a plane. -/
theorem ofFraming_apply_turned (hs : ∀ x, projection o (s x) = x) {i j : Fin (finrank ℝ E)}
    (h : i ≠ j) (γ : C(Circle, M)) {ℓ : C(Circle, OrientedFrameBundle o)}
    (hℓ : ∀ z, ℓ z = OrientedFrameBundle.rotationLoop (s (γ z)) i j h z)
    {g : FundamentalGroup (OrientedFrameBundle o) p₀} (hg : FundamentalGroup.RepresentsLoop g ℓ) :
    (ofFraming s hs p₀).1 g = -1 :=
  framing_apply_turned hs ((eq_ofFraming_iff hs _).1 rfl) h γ hℓ hg

/-- Property. Homotopic framings have the same spin structure. -/
theorem ofFraming_eq_of_homotopic {s' : C(M, OrientedFrameBundle o)}
    (hs : ∀ x, projection o (s x) = x) (hs' : ∀ x, projection o (s' x) = x) (h : s.Homotopic s') :
    ofFraming s hs p₀ = ofFraming s' hs' p₀ :=
  (eq_ofFraming_iff hs' _).2 fun γ g hg => (eq_ofFraming_iff hs _).1 rfl γ g
    (hg.of_homotopic (h.symm.comp (.refl γ)))

/-- Non-example. A framing turned in a plane by the angle of a map `u` to the circle has another
spin structure, if `u` runs once around the circle along a closed curve. -/
theorem ofFraming_turnedFraming_ne (hs : ∀ x, projection o (s x) = x) {i j : Fin (finrank ℝ E)}
    (h : i ≠ j) {u : C(M, Circle)} {ℓ : C(Circle, M)} (hu : ∀ z, u (ℓ z) = z) :
    ofFraming (turnedFraming s i j h u) (proj_turnedFraming hs h u) p₀ ≠ ofFraming s hs p₀ := by
  have : PathConnectedSpace (OrientedFrameBundle o) := ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ (s.comp ℓ)
  intro h1
  have h2 :=
    turnedFraming_apply hs h ((eq_ofFraming_iff (proj_turnedFraming hs h u) _).1 rfl) ℓ hu hg
  rw [h1, (eq_ofFraming_iff hs _).1 rfl ℓ g hg] at h2
  exact absurd h2 (by decide)

/-- Link. A framing in the sense of `Manifold.IsFraming`, given by isomorphisms `F x` of `ℝⁿ` with
the tangent spaces, gives at every point the frame of the images of the standard basis, and these
frames form a framing in the sense used here. -/
theorem exists_of_isFraming {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {o : Manifold.Orientation I M} {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x}
    (hF : IsFraming o F) : ∃ s : C(M, OrientedFrameBundle o), (∀ x, projection o (s x) = x) ∧
      ∀ x i, (s x).1.2 i = ⟨x, F x (EuclideanSpace.single
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i) (1 : ℝ))⟩ :=
  ⟨⟨fun x => ⟨_, hF.isOrientedFrame x⟩, Continuous.subtype_mk (continuous_id.prodMk
    (continuous_pi fun _ => hF.continuous_vectorField _)) _⟩, fun _ => rfl, fun _ _ => rfl⟩

section Immersion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {w : _root_.Orientation ℝ V (Fin (finrank ℝ V))} {f : M → V}

/-- Property. The spin structure of an immersion is the pull-back of every spin structure of the
vector space. -/
theorem ofImmersion_eq_pullback (hf : o.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, V) w) f)
    (hc : ContMDiff I 𝓘(ℝ, V) 1 f) (h : finrank ℝ E = finrank ℝ V)
    (τ : SpinStructureB (Manifold.Orientation.ofModel 𝓘(ℝ, V) w) (differential hf hc h p₀)) :
    ofImmersion hf hc h p₀ = pullback hf hc h τ :=
  congrArg (pullback hf hc h) ((existsUnique_vectorSpace _).unique trivial trivial)

/-- Value. The spin structure of an immersion is `1` on a closed curve of frames whose images have
constant vectors. -/
theorem ofImmersion_apply (hf : o.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, V) w) f)
    (hc : ContMDiff I 𝓘(ℝ, V) 1 f) (h : finrank ℝ E = finrank ℝ V)
    {q : OrientedFrameBundle (Manifold.Orientation.ofModel 𝓘(ℝ, V) w)}
    {γ : C(Circle, OrientedFrameBundle o)}
    (hγ : ∀ z i, ((differential hf hc h (γ z)).vec i : V) = q.vec i)
    {g : FundamentalGroup (OrientedFrameBundle o) p₀} (hg : FundamentalGroup.RepresentsLoop g γ) :
    (ofImmersion hf hc h p₀).1 g = 1 := by
  have h1 : (differential hf hc h).comp γ =
      (constantFraming q).comp (((projection _).comp (differential hf hc h)).comp γ) :=
    ContinuousMap.ext fun z => OrientedFrameBundle.ext_vec rfl (hγ z)
  exact apply_constantFraming _ _ (h1 ▸ hg.map (differential hf hc h))

/-- Property. The spin structure of an immersion is the one of a framing by vectors whose images are
constant. -/
theorem ofImmersion_eq_ofFraming (hf : o.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, V) w) f)
    (hc : ContMDiff I 𝓘(ℝ, V) 1 f) (h : finrank ℝ E = finrank ℝ V)
    {q : OrientedFrameBundle (Manifold.Orientation.ofModel 𝓘(ℝ, V) w)}
    (hs : ∀ x, projection o (s x) = x)
    (hq : ∀ x i, ((differential hf hc h (s x)).vec i : V) = q.vec i) :
    ofImmersion hf hc h p₀ = ofFraming s hs p₀ :=
  (eq_ofFraming_iff hs _).2 fun γ _ hg => ofImmersion_apply hf hc h (fun z => hq (γ z)) hg

end Immersion

section Restrict

universe u

/-- Link. The inclusion of a connected open subset of a vector space gives the restriction of the
spin structure of the vector space. -/
theorem ofImmersion_subtypeVal {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {w : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    (U : TopologicalSpace.Opens V) [ConnectedSpace U]
    {p₀ : OrientedFrameBundle
      (ManifoldOrientation.restrict (Manifold.Orientation.ofModel 𝓘(ℝ, V) w) U)}
    (τ : SpinStructureB (Manifold.Orientation.ofModel 𝓘(ℝ, V) w)
      (differential (ManifoldOrientation.preserves_restrict _ U) contMDiff_subtype_val rfl p₀)) :
    ofImmersion (ManifoldOrientation.preserves_restrict _ U) contMDiff_subtype_val rfl p₀ =
      restrict U τ :=
  ofImmersion_eq_pullback _ _ _ τ

end Restrict

/-- Non-example. The spin structure of the punctured plane depends on the immersion in the plane:
the map `z ↦ z² / 2` and the inclusion give different ones. -/
theorem exists_ofImmersion_halfSquare_ne : ∃ w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)), ∀ p₀,
    ofImmersion (preserves_halfSquare w) contMDiff_halfSquare rfl p₀ ≠
      ofImmersion (ManifoldOrientation.preserves_restrict _ _) contMDiff_subtype_val rfl p₀ := by
  obtain ⟨w, q, i, j, hij, hi, hj⟩ := exists_orientation_frame
  refine ⟨w, fun p₀ h => ?_⟩
  obtain ⟨s, hs, hsq⟩ := exists_constantFraming_restrict puncturedPlane q
  have hsq : ∀ x, differential (ManifoldOrientation.preserves_restrict _ _) contMDiff_subtype_val
      rfl (s x) = constantFraming q x := fun x => congrArg (fun c => c x) hsq
  have : PathConnectedSpace (OrientedFrameBundle (ManifoldOrientation.restrict
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane)) :=
    ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ (s.comp unitCircle)
  have h1 : (ofImmersion (ManifoldOrientation.preserves_restrict _ _) contMDiff_subtype_val rfl
      p₀).1 g = 1 := ofImmersion_apply _ _ _ (q := q) (fun z i => by
        rw [ContinuousMap.comp_apply, hsq]; rfl) hg
  have h2 : (ofImmersion (preserves_halfSquare w) contMDiff_halfSquare rfl p₀).1 g = -1 :=
    framing_apply_turned (s := constantFraming q) (fun _ => rfl)
      (fun γ _ hγ => apply_constantFraming _ γ hγ) hij
      ((⟨halfSquare, contMDiff_halfSquare.continuous⟩ : C(puncturedPlane, ℂ)).comp unitCircle)
      (fun z => differential_halfSquare hij hi hj (hsq _)) (hg.map _)
  rw [h, h1] at h2
  exact absurd h2 (by decide)

end Published2.SpinStructure.FramingSanity
