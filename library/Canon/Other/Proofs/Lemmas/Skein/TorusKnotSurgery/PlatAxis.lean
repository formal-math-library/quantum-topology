import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.SkeinFinite
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.PlatFamily
import Canon.Other.Proofs.Lemmas.Skein.MeridianAction.Transport

/-!
# Meridians and a tube about the axis span the skeins of the torus knot complement

The complement of `T(2, 2n + 1)` is that of a plat of one twisted band, whose skein module is
spanned over the meridian by the powers of the loop about the twisted ends. In the model that loop
runs along the great circle that the knot winds twice round, so skeins of any tube about that
circle span over the meridian.

## Main results

* `Canon.TwoStrandTorusKnot.span_pow_map_axisTube_eq_top`
-/

noncomputable section

open Set Function MulOpposite
open scoped Manifold ContDiff Topology

namespace Canon.TwoStrandTorusKnot

open SphereThree
open PlatModel (platSet planeTwist fourPuncturedPlane planarOrientation upperHandlebody endPoints
  collarUnion inclusionHom layerMap layerSpace IsLayer isLayer_collar IsPlaneLoop ovalPoint
  meridianAlgebra handlebodyVacuum markedAction platProjection)
open Skein.FourPuncturedSphere (pairLoop holeLoop)
open SolidTorus (coreComplement coreMeridianAction)

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- A power of the skein of a curve is the class of a link over the curve. -/
lemma exists_mk_eq_skein_pow (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane) (l : ℕ) :
    ∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (fourPuncturedPlane × openUnitInterval),
      (∀ x ∈ L.image, x.1 ∈ γ.range) ∧
        γ.skein planarOrientation R A ^ l = SkeinAlgebra.mk planarOrientation R A L := by
  induction l with
  | zero =>
    refine ⟨FramedLink.emptyLink _ _, fun x hx => ?_, by rw [pow_zero, SkeinAlgebra.one_eq_mk]⟩
    obtain ⟨i, -⟩ := FramedLink.mem_image.1 hx
    exact i.elim0
  | succ l ih =>
    obtain ⟨L, hL, e⟩ := ih
    refine ⟨L.stack γ.flatLift, fun x hx => ?_, ?_⟩
    · rw [FramedLink.stack, FramedLink.image_union, FramedLink.image_map, FramedLink.image_map]
        at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact hL y hy
      · obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hy
        exact ⟨t, rfl⟩
    · rw [pow_succ, e, SimpleClosedCurve.skein, SkeinAlgebra.mk_mul_mk]

/-- A link of the collar over a set of the plane is isotopic into any open set about that set in
the plane at height `0`. -/
lemma exists_isIsotopic_layer {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hCO : ∀ p ∈ C, !₂[p.1, p.2, 0] ∈ O)
    (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (fourPuncturedPlane × openUnitInterval))
    (hL : ∀ x ∈ L.image, (x.1 : ℝ × ℝ) ∈ C) :
    ∃ L' : FramedLink (𝓡 3) upperHandlebody,
      (∀ x ∈ L'.image, (x : EuclideanSpace ℝ (Fin 3)) ∈ O) ∧
      FramedLink.IsIsotopic (L.map (PlatModel.contMDiff_layerMap isLayer_collar)
        (PlatModel.injective_layerMap _)
        (PlatModel.isOrientationPreserving_layerMap _).injective_mfderiv) L' := by
  let Φ : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => !₂[q.1.1, q.1.2, q.2]
  have hΦ : Continuous Φ := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma hC
    (isCompact_singleton (x := (0 : ℝ))) (hO.preimage hΦ) fun q hq => by
      obtain ⟨⟨a, b⟩, z⟩ := q
      obtain ⟨hq, rfl : z = 0⟩ := hq
      exact hCO (a, b) hq
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  set w₀ : ℝ := min (1 / 16) δ
  have hw₀ : 0 < w₀ := lt_min (by norm_num) hδ
  set σ := Real.smoothTransition
  have hly : ∀ s, IsLayer 0 ((1 - σ s) * (1 / 16) + σ s * w₀) := fun s => by
    have h0 : 0 ≤ σ s := Real.smoothTransition.nonneg s
    have h1 : σ s ≤ 1 := Real.smoothTransition.le_one s
    have h2 : w₀ ≤ 1 / 16 := min_le_left _ _
    refine ⟨?_, le_rfl, by nlinarith⟩
    rcases h0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [mul_pos h hw₀]
  have hsm := FramedLink.isSmoothFamily_map L (g := fun s => layerMap (hly s))
    (PlatModel.contMDiff_layerMap_family contDiff_const (by fun_prop) hly)
    (fun s => PlatModel.injective_layerMap _)
    fun s => (PlatModel.isOrientationPreserving_layerMap _).injective_mfderiv
  refine ⟨L.map (PlatModel.contMDiff_layerMap (hly 1)) (PlatModel.injective_layerMap _)
    (PlatModel.isOrientationPreserving_layerMap _).injective_mfderiv, fun x hx => ?_, ?_⟩
  · rw [FramedLink.image_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hlt := (hly 1).height_mem y.2
    have hw : (1 - σ 1) * (1 / 16) + σ 1 * w₀ = w₀ := by simp [σ, Real.smoothTransition.one]
    rw [hw, zero_add] at hlt
    refine huv (show ((y.1 : ℝ × ℝ), 0 + ((1 - σ 1) * (1 / 16) + σ 1 * w₀) * (y.2 : ℝ)) ∈ u ×ˢ v
      from ⟨hu (hL y hy), hball ?_⟩)
    rw [Metric.mem_ball, dist_zero_right]
    rw [zero_add] at hlt
    simp only [hw, zero_add]
    rw [Real.norm_of_nonneg hlt.1.le]
    exact hlt.2.trans_le (min_le_right _ _)
  have h0' : layerMap (hly 0) = layerMap isLayer_collar :=
    funext fun p => Subtype.ext (PiLp.ext fun i => by
      fin_cases i <;> simp [layerMap, layerSpace, σ, Real.smoothTransition.zero])
  refine .trans _ (hsm.member 0) _ (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => ?_)
    hsm.isIsotopic
  funext t
  show tangentMap _ _ (layerMap (hly 0)) (L.band i t) = _
  rw [h0']
  rfl

/-- A power of a curve on the empty skein is a link in any open set about the curve in the plane at
height `0`. -/
lemma exists_collarUnion_skein_pow {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane)
    (hγ : IsCompact (range fun t => (γ t : ℝ × ℝ)))
    (hγO : ∀ t, !₂[(γ t : ℝ × ℝ).1, (γ t : ℝ × ℝ).2, 0] ∈ O) (l : ℕ) :
    ∃ L' : FramedLink (𝓡 3) upperHandlebody,
      (∀ x ∈ L'.image, (x : EuclideanSpace ℝ (Fin 3)) ∈ O) ∧
      collarUnion R A (γ.skein planarOrientation R A ^ l) (handlebodyVacuum R A) =
        SkeinModule.mk _ R A L' := by
  obtain ⟨L, hL, hLe⟩ := exists_mk_eq_skein_pow R A γ l
  obtain ⟨L', hL', hiso⟩ := exists_isIsotopic_layer hO hγ (by rintro _ ⟨t, rfl⟩; exact hγO t) L
    fun x hx => by
      obtain ⟨t, ht⟩ := hL x hx
      exact ⟨t, congrArg Subtype.val ht⟩
  refine ⟨L', hL', ?_⟩
  rw [hLe, PlatModel.collarUnion_handlebodyVacuum]
  exact (SkeinModule.map_mk ..).trans (SkeinModule.mk_eq_mk_of_isIsotopic hiso)

/-- The loop about the twisted ends is a round circle of the four-punctured plane. -/
lemma isPlaneLoop_twistCircle :
    IsPlaneLoop fourPuncturedPlane (ovalPoint (1, 0) (8 / 5, 8 / 5)) := by
  refine PlatModel.isPlaneLoop_oval (by norm_num) fun e ⟨c, d⟩ h => ?_
  rcases sq_eq_one_iff.1 c with c | c <;> rcases sq_eq_one_iff.1 d with d | d <;>
    norm_num [c, d] at h

/-- The powers of the loop about the twisted ends act on the empty skein as those of the circle. -/
lemma meridianAction_pow_pairLoop (l : ℕ) :
    (PlatModel.meridianAction R A (op ((pairLoop 1).skein _ R A)) ^ l) (handlebodyVacuum R A) =
      collarUnion R A (isPlaneLoop_twistCircle.curve.skein planarOrientation R A ^ l)
        (handlebodyVacuum R A) := by
  rw [← map_pow, ← op_pow, PlatModel.meridianAction_apply, PlatModel.markedAction_apply,
    map_pow, PlatModel.inclusionHom_skein _ isPlaneLoop_twistCircle.curve rfl]

/-- A link of the upper handlebody that a diffeomorphism takes into a tube comes from that tube,
read through the diffeomorphism in the complement of the core. -/
lemma exists_map_eq_map_platProjection {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} (hf : f '' endPoints = endPoints)
    {K : Knot} (hK : K.1.image = platSet f) {g : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (hgo : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) g)
    {τ : Circle × ℂ → SphereThree} (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ)
    (hgcore : g '' K.1.sphereImage = range fun z : Circle => τ (z, 0))
    {α : Circle × ℂ → coreComplement τ} (hα : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ α)
    (hαi : Injective α) (hαo : IsOrientationPreserving SolidTorus.orientation
      ((ManifoldOrientation.sphere 3).restrict (coreComplement τ)) α)
    (L : FramedLink (𝓡 3) upperHandlebody) (hL : ∀ x ∈ L.image,
      g (toSphereThree (x : EuclideanSpace ℝ (Fin 3))) ∈ range fun p => (α p : SphereThree)) :
    ∃ x, SkeinModule.map R A hα hαi hαo x =
      SkeinModule.map R A (Knot.contMDiff_toCoreComplement hτ hgcore)
        (Knot.toCoreComplement_injective hτ hgcore)
        (Knot.isOrientationPreserving_toCoreComplement hgo hτ hgcore)
        (platProjection hf hK R A (SkeinModule.mk _ R A L)) := by
  obtain ⟨P, hP⟩ := FramedLink.exists_map_eq_of_image_subset hα hαi
    (fun p => (hαo p).bijective)
    ((L.map (PlatModel.contMDiff_upperInclusion hf hK) (PlatModel.injective_upperInclusion hf hK)
      (PlatModel.isOrientationPreserving_upperInclusion hf hK).injective_mfderiv).map
        (Knot.contMDiff_toCoreComplement hτ hgcore) (Knot.toCoreComplement_injective hτ hgcore)
        (Knot.isOrientationPreserving_toCoreComplement hgo hτ hgcore).injective_mfderiv) (by
      simp only [FramedLink.image_map]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨p, hp⟩ := hL x hx
      exact ⟨p, Subtype.ext hp⟩)
  exact ⟨SkeinModule.mk _ R A P, by
    rw [SkeinModule.map_mk, hP, PlatModel.platProjection, SkeinModule.map_mk, SkeinModule.map_mk]⟩

variable {R A} (n : ℕ) {τ : Circle × ℂ → SphereThree}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation (ManifoldOrientation.sphere 3) τ)
  (hcore : range (fun z : Circle => τ (z, 0)) = knot n)
  {α : Circle × ℂ → coreComplement τ}
  (hα : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ α) (hαi : Injective α)
  (hαo : IsOrientationPreserving SolidTorus.orientation
    ((ManifoldOrientation.sphere 3).restrict (coreComplement τ)) α)
  (haxis : (range fun z : Circle => swapCoords (standardTubeMap (z, 0))) ⊆
    range fun p => (α p : SphereThree))

include hcore haxis in
/-- **Skeins of a tube about the axis span over the meridian.** In the complement of the core of a
tube about the model of `T(2, 2n + 1)`, the skeins of a tube about the great circle that the knot
winds twice round span over the operator of the meridian. -/
theorem span_pow_map_axisTube_eq_top :
    Submodule.span R (range fun jx : ℕ × SkeinModule SolidTorus.orientation R A =>
      (coreMeridianAction hτ hi ho R A ^ jx.1) (SkeinModule.map R A hα hαi hαo jx.2)) = ⊤ := by
  obtain ⟨g, hgo, hgK, hring⟩ := exists_diffeomorph_platSet n
  set f := planeTwist (1, 0) (2 * n + 1)
  have hf : f '' endPoints = endPoints := PlatModel.planeTwist_vertical_image _
  obtain ⟨K, hK⟩ := exists_knot_platSet n
  have hgcore : g '' K.1.sphereImage = range fun z : Circle => τ (z, 0) := by
    rw [hcore, ← hgK, ← hK]
    rfl
  obtain ⟨X', hX'⟩ := K.exists_meridianAction A
  set q := SkeinModule.map R A (Knot.contMDiff_toCoreComplement hτ hgcore)
    (Knot.toCoreComplement_injective hτ hgcore)
    (Knot.isOrientationPreserving_toCoreComplement hgo hτ hgcore)
  set π := q ∘ₗ platProjection hf hK R A
  set X := coreMeridianAction hτ hi ho R A
  have hqX : ∀ x, q (X' x) = X (q x) := fun x => by
    induction x using SkeinModule.induction_on with
    | h0 => simp only [map_zero]
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hmk r L =>
      obtain ⟨U, hU⟩ := Knot.IsSmoothTube.exists_isMeridianExtension
        (Knot.isSmoothTube_symm_comp hτ hi ho hgcore) L
      simp only [map_smul, hX' L U hU]
      exact congrArg (r • ·) (Knot.coreMeridianAction_map_mk hgo hτ hi ho hgcore R A hU).symm
  set T := Submodule.span R (range fun jx : ℕ × SkeinModule SolidTorus.orientation R A =>
      (X ^ jx.1) (SkeinModule.map R A hα hαi hαo jx.2))
  have hTX : ∀ y ∈ T, X y ∈ T := fun y hy => by
    refine (Submodule.span_le (p := T.comap X)).2 ?_ hy
    rintro _ ⟨⟨j, x⟩, rfl⟩
    exact Submodule.subset_span ⟨(j + 1, x), LinearMap.congr_fun (pow_succ' X j) _⟩
  have hπ : Surjective π := (Knot.surjective_map_toCoreComplement hgo hτ hgcore R A).comp
    (PlatModel.surjective_platProjection hf hK R A)
  -- each power of the loop on the empty skein lies in the tube about the axis
  have hO : IsOpen {v | g (toSphereThree v) ∈ range fun p => (α p : SphereThree)} := by
    refine IsOpen.preimage (g.continuous.comp contMDiff_toSphereThree.continuous) ?_
    rw [show (fun p => (α p : SphereThree)) = Subtype.val ∘ α from rfl, range_comp]
    exact (coreComplement τ).2.isOpenMap_subtype_val _
      (isOpen_range_and_contMDiffOn_invFun hα hαi fun p => (hαo p).bijective).1
  have hpow : ∀ l : ℕ, π ((PlatModel.meridianAction R A (op ((pairLoop 1).skein _ R A)) ^ l)
      (handlebodyVacuum R A)) ∈ T := fun l => by
    rw [meridianAction_pow_pairLoop]
    obtain ⟨L, hL, e⟩ := exists_collarUnion_skein_pow R A hO isPlaneLoop_twistCircle.curve
      (isPlaneLoop_twistCircle.periodic.compact_of_continuous one_ne_zero
        isPlaneLoop_twistCircle.smooth.continuous)
      (fun t => haxis (hring _ (by
        simpa [ovalPoint] using Skein.FourPuncturedSphere.ellipsePoint_round (1, 0) (8 / 5) t))) l
    obtain ⟨x, hx⟩ := exists_map_eq_map_platProjection R A hf hK hgo hτ hgcore hα hαi hαo L hL
    refine Submodule.subset_span ⟨(0, x), ?_⟩
    show (X ^ 0) _ = _
    rw [pow_zero, Module.End.one_apply, hx, e]
    rfl
  -- what lands there is stable under the meridians
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨s, rfl⟩ := hπ y
  have hs := (PlatModel.span_pow_vacuum R A).ge (Submodule.mem_top (x := s))
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact hpow l
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul k x _ hx =>
    suffices h : ∀ k ∈ meridianAlgebra R A, ∀ x, π x ∈ T → π (k x) ∈ T from h k k.2 x hx
    clear! k x
    intro k hk
    induction hk using Algebra.adjoin_induction with
    | mem a ha =>
      intro x hx
      have : ∀ i, π (markedAction R A (op ((holeLoop i).skein _ R A)) x) = X (π x) := fun i => by
        simp only [π, LinearMap.comp_apply,
          PlatModel.platProjection_markedAction_holeLoop hf hK X' hX', hqX]
      rcases ha with rfl | rfl <;> rw [this] <;> exact hTX _ hx
    | algebraMap r =>
      intro x hx
      simpa using T.smul_mem r hx
    | add a b _ _ ha hb =>
      intro x hx
      rw [LinearMap.add_apply, map_add]
      exact add_mem (ha x hx) (hb x hx)
    | mul a b _ _ ha hb =>
      intro x hx
      exact ha _ (hb x hx)

end Canon.TwoStrandTorusKnot

end
