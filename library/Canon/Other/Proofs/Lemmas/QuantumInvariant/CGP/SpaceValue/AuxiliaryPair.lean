import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.TurnParity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.AuxiliaryKnot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.AvoidCurves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Loops
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Motion
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Topology.PeriodicLoops
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# An auxiliary knot for two surgeries of the sphere

For two surgeries of the sphere and a graph off their cores there is a knot in space off all of
these, homologous to a given loop in the complement of the graph, that links each core of the
second surgery. Cores through the pole are first moved off it inside a neighbourhood of the pole
that misses the knot, so the linking numbers are read from loops in space.

## Main results

* `Canon.SphereSurgery.exists_auxiliaryKnot`
-/

noncomputable section

open CategoryTheory Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon

open UnrolledWeightModule SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A bijection that moves no point outside part of a set maps the set to itself. -/
private lemma apply_mem_of_fix {F : Type*} {Φ : F → F} (hi : Injective Φ) {K S : Set F}
    (hfix : ∀ x ∉ K, Φ x = x) (hKS : K ⊆ S) {x : F} (hx : x ∈ S) : Φ x ∈ S :=
  by_contra fun hn => hn (by rwa [hi (hfix _ fun h => hn (hKS h))])

/-- A path connected complement stays so in a ball that contains what is removed. -/
private lemma isPathConnected_ball_sdiff {K : Set E3} (hK : IsPathConnected Kᶜ) {R₀ R : ℝ}
    (h₀ : 0 < R₀) (hR : R₀ < R) (hKR : K ⊆ Metric.ball 0 R₀) :
    IsPathConnected (Metric.ball 0 R \ K) := by
  refine isPathConnected_iff.2 ⟨⟨EuclideanSpace.single 0 R₀, ?_, fun h => ?_⟩, fun a ha b hb => ?_⟩
  · simpa [abs_of_pos h₀] using hR
  · simpa [abs_of_pos h₀] using hKR h
  set ρ : ℝ := max R₀ (max ‖a‖ ‖b‖)
  have hρ : 0 < ρ := h₀.trans_le (le_max_left _ _)
  have hρR : ρ < R := max_lt hR (max_lt (mem_ball_zero_iff.1 ha.1) (mem_ball_zero_iff.1 hb.1))
  let r : E3 → E3 := fun x => (ρ / max ρ ‖x‖) • x
  have hr : Continuous r := (continuous_const.div (continuous_const.max continuous_norm)
    fun x => (hρ.trans_le (le_max_left _ _)).ne').smul continuous_id
  have hfix : ∀ x, ‖x‖ ≤ ρ → r x = x := fun x hx => by
    simp [r, max_eq_left hx, hρ.ne']
  obtain ⟨P, hP⟩ := hK.joinedIn a ha.2 b hb.2
  refine ⟨(P.map hr).cast (hfix a ((le_max_left _ _).trans (le_max_right _ _))).symm
    (hfix b ((le_max_right _ _).trans (le_max_right _ _))).symm, fun t => ?_⟩
  show r (P t) ∈ Metric.ball 0 R \ K
  rcases le_total ‖P t‖ ρ with h | h
  · rw [hfix _ h]
    exact ⟨mem_ball_zero_iff.2 (h.trans_lt hρR), hP t⟩
  have hn : ‖r (P t)‖ = ρ := by
    simp only [r, norm_smul, max_eq_right h, Real.norm_eq_abs,
      abs_of_pos (div_pos hρ (hρ.trans_le h))]
    exact div_mul_cancel₀ _ (hρ.trans_le h).ne'
  exact ⟨mem_ball_zero_iff.2 (hn.trans_lt hρR), fun hm =>
    absurd (mem_ball_zero_iff.1 (hKR hm)) (not_lt.2 (hn.symm ▸ le_max_left _ _))⟩

/-- The range of a continuous periodic curve is compact. -/
private lemma isCompact_range_periodic {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y}
    (hf : Continuous f) (hp : Periodic f 1) : IsCompact (range f) :=
  hp.image_Icc one_pos 0 ▸ isCompact_Icc.image hf

/-- A loop off a closed set of the sphere is homologous there to a curve in space that avoids
given closed curves, one of which rests at the pole. -/
private lemma exists_curve_avoiding {Z : Set SphereThree} (hZ : IsClosed Z) {ι : Type*}
    [Countable ι] {κ : ι → ℝ → SphereThree} (hκ : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (κ j))
    (hκc : IsClosed (⋃ j, range (κ j))) (y : C(Circle, ↥Zᶜ)) (j₀ : ι)
    (hj₀ : ∀ s, κ j₀ s = northPole) :
    ∃ (y₁ : ℝ → E3) (yS : C(Circle, ↥Zᶜ)), Continuous y₁ ∧ Periodic y₁ 1 ∧
      (∀ t j s, toSphereThree (y₁ t) ≠ κ j s) ∧
      (∀ t : ℝ, (yS (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (y₁ t)) ∧
      loopHomologyClass y = loopHomologyClass yS := by
  let W₀ : TopologicalSpace.Opens SphereThree := ⟨Zᶜ, hZ.isOpen_compl⟩
  let yW : C(Circle, W₀) := y
  obtain ⟨f, -, F, hf, -, -, -, hFp, hF0, hF1, -⟩ :=
    Skein.exists_smooth_loop_homotopy (I := 𝓡 3) (circlePath.map yW.continuous)
  have hfZ : ∀ t, (f t : SphereThree) ∉ Z := fun t => (f t).2
  have hfs : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t => (f t : SphereThree) :=
    contMDiff_subtype_val.comp hf
  have hfp : Periodic (fun t => (f t : SphereThree)) 1 := fun t => by
    show (f (t + 1) : SphereThree) = f t
    rw [← hF1, hFp, hF1]
  obtain ⟨h, hh, hd⟩ := exists_isIsotopicToIdIn_disjoint_circles hκ hκc
    (γ := fun _ : Unit => fun t => (f t : SphereThree)) (fun _ => hfs) (fun _ => hfp) hZ
    fun _ => disjoint_left.2 <| by rintro _ ⟨t, rfl⟩; exact hfZ t
  have hne : ∀ t j s, h (f t) ≠ κ j s := fun t j s =>
    (hd () j).ne_of_mem ⟨t, rfl⟩ (mem_range_self s)
  have hN : ∀ t, h (f t) ≠ northPole := fun t => hj₀ 0 ▸ hne t j₀ 0
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, K, -, hK, hfix⟩ := hh
  have hmem : ∀ u t, Φ u (f t) ∈ Zᶜ := fun u t =>
    apply_mem_of_fix (Φ u).injective (hfix u) hK (hfZ t)
  have hc : Continuous fun t => h (f t : SphereThree) :=
    hΦ1 ▸ (Φ 1).continuous.comp hfs.continuous
  obtain ⟨yS, hyS⟩ := exists_circleLoop hc (fun t => congrArg h (hfp t))
    fun t => hΦ1 ▸ hmem 1 t
  have hS : ∀ t, toSphereThree (ofSphereThree (h (f t))) = h (f t) := fun t =>
    toSphereThree_ofSphereThree (hN t)
  refine ⟨fun t => ofSphereThree (h (f t)), yS,
    contMDiffOn_ofSphereThree.continuousOn.comp_continuous hc hN,
    fun t => congrArg (ofSphereThree ∘ h) (hfp t), fun t j s => by rw [hS]; exact hne t j s,
    fun t => by rw [hS, hyS], ?_⟩
  obtain ⟨yf, hyf⟩ := exists_circleLoop (S := Zᶜ) hfs.continuous hfp hfZ
  refine (loopHomologyClass_eq_of_periodic (H := fun u t => (F (u, t) : SphereThree))
    (continuous_subtype_val.comp F.continuous) (fun u t => by rw [hFp])
    (fun u _ t => (F (u, t)).2) (fun t => ?_) fun t => by rw [hyf, hF1]).trans
    (loopHomologyClass_eq_of_periodic (H := fun u t => Φ u (f t))
      (hΦ.continuous.comp (continuous_fst.prodMk (hfs.continuous.comp continuous_snd)))
      (fun u t => congrArg (Φ u) (hfp t)) (fun u _ t => hmem u t)
      (fun t => (hyf t).trans (hΦ0 _).symm) fun t => by rw [hyS, ← hΦ1])
  rw [hF0, Path.extend_apply _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]
  show (y _ : SphereThree) = y (Circle.exp (2 * π * Int.fract t))
  rw [Int.fract, show Circle.exp (2 * π * (t - ⌊t⌋)) = Circle.exp (2 * π * t) from
    Circle.exp_eq_exp.2 ⟨-⌊t⌋, by push_cast; ring⟩]

/-- A knot in an open set off a link is moved there off closed curves in the sphere, keeping its
class in the set and its linking numbers with the link. -/
private lemma exists_knot_moved {O : Set E3} (hO : IsOpen O) {ι : Type*} [Countable ι]
    {κ : ι → ℝ → SphereThree} (hκ : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (κ j))
    (hκc : IsClosed (⋃ j, range (κ j))) (M : Link) (U₀ : SpatialFramedLink)
    (hn : U₀.numComponents = 1) (hU₀ : U₀.toLink.image ⊆ O \ M.image) :
    ∃ U : SpatialFramedLink, U.numComponents = 1 ∧ (∀ j t, U.curve j t ∈ O \ M.image) ∧
      (∀ j t, toSphereThree (U.curve j t) ∉ ⋃ k, range (κ k)) ∧
      (∀ j, ∃ (j' : Fin U₀.numComponents) (u₀ : C(Circle, ↥O)),
        (∀ t : ℝ, (u₀ (Circle.exp (2 * π * t)) : E3) = U₀.curve j' t) ∧
        ∀ u : C(Circle, ↥O), (∀ t : ℝ, (u (Circle.exp (2 * π * t)) : E3) = U.curve j t) →
          loopHomologyClass u = loopHomologyClass u₀) ∧
      ∀ j, ∃ j' : Fin U₀.numComponents, ∀ i (h₀ : AreDisjointLoops (U₀.curve j') (M.curve i))
        (h : AreDisjointLoops (M.curve i) (U.curve j)), linkingNumber h₀ = linkingNumber h := by
  have hV : IsOpen (O \ M.image) := hO.sdiff M.isCompact_image.isClosed
  obtain ⟨l', l, hl, hlcov⟩ := exists_curves_cover_preimage_toSphereThree hκ
  obtain ⟨φ, hφ, hφd⟩ := exists_isIsotopicToIdIn_disjoint_curves hl
    (hκc.preimage continuous_toSphereThree) hlcov (γ := U₀.curve) (fun _ => isCompact_Icc)
    (fun _ => convex_Icc 0 1) (fun j => (U₀.smooth j).contMDiff.contMDiffOn)
    isCompact_empty (empty_disjoint _) hV
    fun j => by
      rintro _ ⟨t, -, rfl⟩
      exact hU₀ (mem_iUnion.2 ⟨j, t, rfl⟩)
  obtain ⟨φ', hφ', hφ'φ, -⟩ := hφ.exists_inverse
  have hφs : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 hφ.contMDiff
  have hφ's : ContDiff ℝ ∞ φ' := contMDiff_iff_contDiff.1 hφ'.contMDiff
  obtain ⟨Ψ, hΨ, -, hΨ0, hΨ1, K₂, -, hK₂, hΨfix⟩ := hφ
  have hΨV : ∀ u j t, Ψ u (U₀.curve j t) ∈ O \ M.image := fun u j t =>
    apply_mem_of_fix (Ψ u).injective (hΨfix u) hK₂ (hU₀ (mem_iUnion.2 ⟨j, t, rfl⟩))
  choose v₀ hv₀ using fun j => exists_forall_ne_smul_deriv (hφs.comp (U₀.smooth j))
  have hHc : ∀ j, Continuous (uncurry fun u t => Ψ u (U₀.curve j t)) := fun j =>
    hΨ.continuous.comp (continuous_fst.prodMk ((U₀.smooth j).continuous.comp continuous_snd))
  refine ⟨{ numComponents := U₀.numComponents
            curve := fun j t => φ (U₀.curve j t)
            smooth := fun j => hφs.comp (U₀.smooth j)
            periodic := fun j t => congrArg φ (U₀.periodic j t)
            deriv_ne_zero := fun j t e => U₀.deriv_ne_zero j t <| by
              have h := fderiv_comp_deriv (l := φ') (f := fun t => φ (U₀.curve j t)) t
                (hφ's.differentiable (by simp) _)
                ((hφs.comp (U₀.smooth j)).differentiable (by simp) t)
              rw [e, map_zero] at h
              rwa [show φ' ∘ (fun t => φ (U₀.curve j t)) = U₀.curve j from
                funext fun t => hφ'φ _] at h
            eq_imp := fun i j s t e => U₀.eq_imp i j s t (hφ'φ.injective e)
            framing := fun j _ => v₀ j
            isFraming := fun j => ⟨contDiff_const, fun _ => rfl, fun t c => hv₀ j t c⟩ },
    hn, fun j t => ?_, fun j t => ?_, fun j => ?_, fun j => ⟨j, fun i h₀ h => ?_⟩⟩
  · show φ (U₀.curve j t) ∈ _
    rw [← hΨ1]
    exact hΨV 1 j t
  · obtain ⟨t', ht', e⟩ := (U₀.periodic j).exists_mem_Ico₀ one_pos t
    show toSphereThree (φ (U₀.curve j t)) ∉ _
    rw [e]
    exact disjoint_left.1 hφd
      ⟨_, .inr (mem_iUnion.2 ⟨j, t', Ico_subset_Icc_self ht', rfl⟩), rfl⟩
  · obtain ⟨u₀, hu₀⟩ := exists_circleLoop (U₀.smooth j).continuous (U₀.periodic j)
      fun t => (hU₀ (mem_iUnion.2 ⟨j, t, rfl⟩)).1
    exact ⟨j, u₀, hu₀, fun u hu => (loopHomologyClass_eq_of_periodic (hHc j)
      (fun s t => congrArg (Ψ s) (U₀.periodic j t)) (fun s _ t => (hΨV s j t).1)
      (fun t => (hu₀ t).trans (hΨ0 _).symm) fun t => by rw [hu, hΨ1]).symm⟩
  · rw [← GridPolygon.linkingNumber_eq_of_deformation h₀.symm h (hHc j)
      (fun s => congrArg (Ψ s) (by simpa using U₀.periodic j 0)) (fun t => hΨ0 _)
      (fun t => by rw [hΨ1]) fun s t a e => (hΨV s j t).2 (mem_iUnion.2 ⟨i, a, e⟩),
      linkingNumber_comm]

/-- A class that moves by linking numbers when a knot is added has, on small parallels of a core,
the linking number of a core moved into space by an isotopy off the knot and the graph. -/
private lemma eventually_parallel {X : Type*} [AddCommGroup X] {Z S K : Set SphereThree}
    (P : SphereSurgery) (i : Fin P.link.numComponents) (s : ℝ) {γ₀ δ : ℝ → E3}
    (hl₀ : AreDisjointLoops γ₀ δ) {Φ : ℝ → (SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × SphereThree => Φ p.1 p.2)
    (hΦ0 : ∀ x, Φ 0 x = x) (hfix : ∀ t, ∀ x ∉ K, Φ t x = x) (hK : K ⊆ Sᶜ)
    (hS : IsClosed S) (hZS : Z ⊆ S) {θ : singularHomology 1 ↥Zᶜ →+ X}
    {θ' : singularHomology 1 ↥Sᶜ →+ X} {v : X}
    (hθ' : ∀ (γ₀ : ℝ → E3) (γ : C(Circle, ↥Sᶜ)) (γ' : C(Circle, ↥Zᶜ))
      (h : AreDisjointLoops γ₀ δ),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (γ₀ t)) →
      (∀ w, (γ' w : SphereThree) = γ w) →
      θ' (loopHomologyClass γ) = θ (loopHomologyClass γ') + linkingNumber h • v)
    (hγ₀ : ∀ t, toSphereThree (γ₀ t) = Φ 1 (P.core i (t + s, 0)))
    (hoff : ∀ t, P.core i (t, 0) ∈ Sᶜ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ (γ : C(Circle, ↥Sᶜ)) (γ' : C(Circle, ↥Zᶜ)),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = P.core i (t, z)) →
      (∀ w, (γ' w : SphereThree) = γ w) →
      θ' (loopHomologyClass γ) = θ (loopHomologyClass γ') + linkingNumber hl₀ • v := by
  have hc : Continuous (P.core i) := continuous_iff_continuousAt.2 fun p =>
    (P.gluing.solid_localDiffeomorph i p).contMDiffAt.continuousAt
  obtain ⟨η, hη, hthin⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
      (P := fun z t => P.core i (t, z) ∈ Sᶜ) (x₀ := (0 : ℂ)) fun t _ =>
        ((hc.comp (continuous_snd.prodMk continuous_fst)).continuousAt
          (x := ((0 : ℂ), t))).preimage_mem_nhds (hS.isOpen_compl.mem_nhds (hoff t)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hη)] with z hz
  intro γ γ' hγ hγγ'
  set H : ℝ → ℝ → SphereThree := fun u t => Φ u (P.core i (t + u * s, ((1 - u : ℝ) : ℂ) * z))
  have hHc : Continuous (uncurry H) := hΦ.continuous.comp
    (continuous_fst.prodMk (hc.comp (by fun_prop)))
  have hHp : ∀ u t, H u (t + 1) = H u t := fun u t => by
    simp only [H, add_right_comm t 1, P.gluing.solid_periodic]
  have hHS : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H u t ∈ Sᶜ := fun u hu t => by
    refine apply_mem_of_fix (Φ u).injective (hfix u) hK ?_
    obtain ⟨t', ht', e⟩ := Periodic.exists_mem_Ico₀
      (f := fun a => P.core i (a, ((1 - u : ℝ) : ℂ) * z))
      (fun a => P.gluing.solid_periodic i a _) one_pos (t + u * s)
    rw [e]
    refine hthin (lt_of_le_of_lt ?_ (Metric.mem_ball.1 hz)) t' (Ico_subset_Icc_self ht')
    rw [dist_zero_right, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hu.2])]
    exact mul_le_of_le_one_left (norm_nonneg z) (by linarith [hu.1])
  obtain ⟨γ₁, hγ₁⟩ := exists_circleLoop (f := fun t => H 1 t)
    (hHc.comp (continuous_const.prodMk continuous_id)) (hHp 1) (hHS 1 (by simp))
  let incl : C(↥Sᶜ, ↥Zᶜ) :=
    ⟨fun x => ⟨x, fun h => x.2 (hZS h)⟩, continuous_subtype_val.subtype_mk _⟩
  have hH0 : ∀ t, H 0 t = P.core i (t, z) := fun t => by simp [H, hΦ0]
  have e : loopHomologyClass γ = loopHomologyClass γ₁ :=
    loopHomologyClass_eq_of_periodic hHc hHp hHS (fun t => by rw [hγ, hH0]) hγ₁
  have e' : loopHomologyClass γ' = loopHomologyClass (incl.comp γ₁) :=
    loopHomologyClass_eq_of_periodic (S := Zᶜ) hHc hHp (fun u hu t hm => hHS u hu t (hZS hm))
      (fun t => by rw [hγγ', hγ, hH0]) fun t => hγ₁ t
  rw [e, e', hθ' γ₀ γ₁ (incl.comp γ₁) hl₀ (fun t => ?_) fun w => rfl]
  rw [hγ₁, hγ₀]
  simp [H]

variable {r : ℕ} [r.AtLeastTwo]

/-- For two surgeries of the sphere and a graph off their cores some knot in space off all of them
has the value of a given loop, and adding it with a module of degree `v` changes the values on small
parallels of the cores by multiples of `v`, non-zero ones for the second surgery. -/
theorem SphereSurgery.exists_auxiliaryKnot (A B : SphereSurgery) (G' : SpaceRibbonGraph r)
    (θ : singularHomology 1 ↥G'.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hA : ∀ i t, A.core i (t, 0) ∉ G'.inSphere.image)
    (hB : ∀ i t, B.core i (t, 0) ∉ G'.inSphere.image)
    (y : C(Circle, ↥G'.inSphere.imageᶜ)) :
    ∃ (U : SpatialFramedLink) (hd : Disjoint U.toFramedLink.image G'.1.image),
      U.numComponents = 1 ∧
      (∀ i t j s, A.core i (t, 0) ≠ toSphereThree (U.curve j s)) ∧
      (∀ i t j s, B.core i (t, 0) ≠ toSphereThree (U.curve j s)) ∧
      (∀ j s, toSphereThree (U.curve j s) ≠ A.glue SphereThree.northPole ∧
        toSphereThree (U.curve j s) ≠ B.glue SphereThree.northPole) ∧
      (∀ j (γ : C(Circle, ↥G'.inSphere.imageᶜ)),
        (∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t)) : SphereThree) = toSphereThree (U.curve j t)) →
          θ (loopHomologyClass γ) = θ (loopHomologyClass y)) ∧
      ∃ (nA : Fin A.link.numComponents → ℤ) (nB : Fin B.link.numComponents → ℤ), (∀ i, nB i ≠ 0) ∧
      ∀ (V : UnrolledWeightModule r) (v : ℂ)
        (θ' : singularHomology 1 ↥(G'.withLoops U.toFramedLink (fun _ => V) hd).inSphere.imageᶜ →+
          ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        (∀ (γ₀ : ℝ → EuclideanSpace ℝ (Fin 3))
          (γ : C(Circle, ↥(G'.withLoops U.toFramedLink (fun _ => V) hd).inSphere.imageᶜ))
          (γ' : C(Circle, ↥G'.inSphere.imageᶜ)) (i : Fin U.numComponents)
          (h : AreDisjointLoops γ₀ (U.curve i)),
          (∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t)) : SphereThree) = toSphereThree (γ₀ t)) →
          (∀ w, (γ' w : SphereThree) = γ w) →
          θ' (loopHomologyClass γ) =
            θ (loopHomologyClass γ') + linkingNumber h • QuotientAddGroup.mk v) →
        (∀ i : Fin A.link.numComponents, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
          ∀ (γ : C(Circle, ↥(G'.withLoops U.toFramedLink (fun _ => V) hd).inSphere.imageᶜ))
            (γ' : C(Circle, ↥G'.inSphere.imageᶜ)),
            (∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t)) : SphereThree) = A.core i (t, z)) →
            (∀ w, (γ' w : SphereThree) = γ w) →
            θ' (loopHomologyClass γ) = θ (loopHomologyClass γ') + nA i • QuotientAddGroup.mk v) ∧
        ∀ i : Fin B.link.numComponents, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
          ∀ (γ : C(Circle, ↥(G'.withLoops U.toFramedLink (fun _ => V) hd).inSphere.imageᶜ))
            (γ' : C(Circle, ↥G'.inSphere.imageᶜ)),
            (∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t)) : SphereThree) = B.core i (t, z)) →
            (∀ w, (γ' w : SphereThree) = γ w) →
            θ' (loopHomologyClass γ) = θ (loopHomologyClass γ') + nB i • QuotientAddGroup.mk v := by
  classical
  have hZimg : G'.inSphere.image = toSphereThree '' G'.1.image := EmbeddedRibbonGraph.image_map ..
  have hZc : IsClosed G'.inSphere.image :=
    hZimg ▸ (G'.1.isCompact_image.image continuous_toSphereThree).isClosed
  -- the cores and three points, as closed curves
  let κ : ((Fin A.link.numComponents ⊕ Fin B.link.numComponents) ⊕ Fin 3) → ℝ → SphereThree :=
    Sum.elim (Sum.elim (fun i t => A.core i (t, 0)) fun i t => B.core i (t, 0))
      fun j _ => ![northPole, A.glue northPole, B.glue northPole] j
  have hcore : ∀ (P : SphereSurgery) i,
      ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t => P.core i (t, 0) := fun P i => by
    have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (P.core i) := fun p =>
      (P.gluing.solid_localDiffeomorph i p).contMDiffAt
    exact h.comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hκ : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (κ j) := by
    rintro ((i | i) | j)
    exacts [hcore A i, hcore B i, contMDiff_const]
  have hκp : ∀ j, Periodic (κ j) 1 := by
    rintro ((i | i) | j) t
    exacts [A.gluing.solid_periodic i t 0, B.gluing.solid_periodic i t 0, rfl]
  have hκc : IsClosed (⋃ j, range (κ j)) := isClosed_iUnion_of_finite fun j =>
    (isCompact_range_periodic (hκ j).continuous (hκp j)).isClosed
  -- the loop made smooth and moved off the curves
  obtain ⟨y₁, yS, hy₁c, hy₁p, hy₁κ, hyS, hyclass⟩ :=
    exists_curve_avoiding hZc hκ hκc y (.inr 0) fun _ => rfl
  -- a point of space on each core of the second surgery
  have hbase : ∀ i, ∃ s : ℝ, B.core i (s, 0) ≠ northPole := fun i => by
    by_contra hn
    push Not at hn
    obtain ⟨-, k, hk⟩ := B.gluing.core_eq_imp i i 0 (1 / 2) ((hn 0).trans (hn _).symm)
    have h2 : (2 : ℤ) * k = 1 := by exact_mod_cast (show (2 : ℝ) * k = 1 by linarith)
    omega
  choose sB hsB using hbase
  -- a ball that holds the graph, the loop and those points
  obtain ⟨R₀, hR₀, hball⟩ := ((G'.1.isCompact_image.union
    ((isCompact_range_periodic hy₁c hy₁p).union
    (finite_range fun i => ofSphereThree (B.core i (sB i, 0))).isCompact))
      ).isBounded.subset_ball_lt 0 0
  set R : ℝ := R₀ + 1 with hRdef
  set O : Set E3 := Metric.ball 0 R \ G'.1.image with hOdef
  have hO : IsOpen O := Metric.isOpen_ball.sdiff G'.1.isCompact_image.isClosed
  have hOc : IsPathConnected O := isPathConnected_ball_sdiff G'.1.isPathConnected_compl_image hR₀
    (lt_add_one R₀) (subset_union_left.trans hball)
  set C : Set SphereThree := toSphereThree '' Metric.closedBall 0 R with hCdef
  have hC : IsClosed C :=
    ((isCompact_closedBall _ _).image continuous_toSphereThree).isClosed
  have hOC : ∀ x ∈ O, toSphereThree x ∈ C := fun x hx =>
    mem_image_of_mem _ (Metric.ball_subset_closedBall hx.1)
  have hZC : G'.inSphere.image ⊆ C := hZimg ▸ image_mono fun x hx =>
    Metric.closedBall_subset_closedBall (by linarith)
      (Metric.ball_subset_closedBall (hball (.inl hx)))
  have hOZ : ∀ x ∈ O, toSphereThree x ∈ G'.inSphere.imageᶜ := fun x hx hm => by
    rw [hZimg] at hm
    exact hx.2 (toSphereThree_injective.mem_set_image.1 hm)
  -- an isotopy near the pole takes the cores into space
  obtain ⟨h, hh, hhd⟩ := exists_isIsotopicToIdIn_disjoint_circles
    (k := fun j => κ (Sum.inl j)) (fun j => hκ _)
    (isClosed_iUnion_of_finite fun j =>
      (isCompact_range_periodic (hκ _).continuous (hκp _)).isClosed)
    (γ := fun _ : Unit => fun _ : ℝ => northPole) (fun _ => contMDiff_const) (fun _ _ => rfl) hC
    fun _ => disjoint_left.2 <| by
      rintro _ ⟨t, rfl⟩ ⟨x, -, hx⟩
      exact toSphereThree_ne_northPole x hx
  obtain ⟨g, hg, -, hgh⟩ := hh.exists_inverse
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, K, -, hK, hΦfix⟩ := hg
  have hgN : ∀ j t, g (κ (Sum.inl j) t) ≠ northPole := fun j t e =>
    (hhd () j).ne_of_mem ⟨0, rfl⟩ (mem_range_self t) (show h northPole = κ (Sum.inl j) t by
      rw [← e, hgh])
  have hgC : ∀ x ∈ C, g x = x := fun x hx => hΦ1 ▸ hΦfix 1 x fun h => hK h hx
  have hgC' : ∀ x, g x ∈ C → g x = x := fun x hx => hgh.injective.eq_iff.1 (hgC _ hx)
  -- the cores of the second surgery, moved
  let σ : Fin B.link.numComponents → ℝ × ℂ → E3 := fun i p =>
    ofSphereThree (g (B.core i (p.1 + sB i, p.2)))
  have hσd : ∀ i t, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (fun p => ofSphereThree (g (B.core i p))) (t, 0) := fun i t =>
    ((B.gluing.solid_localDiffeomorph i (t, 0)).comp (K := 𝓡 3) _
      (hΦ1 ▸ (Φ 1).isLocalDiffeomorph _)).comp (K := 𝓡 3) _
      (isLocalDiffeomorphAt_ofSphereThree (hgN (.inr i) t)).1
  let M : Link :=
    { numComponents := B.link.numComponents
      curve := fun i t => σ i (t, 0)
      smooth := fun i => contDiff_iff_contDiffAt.2 fun t =>
        show ContDiffAt ℝ ∞ ((fun p => ofSphereThree (g (B.core i p))) ∘
          fun u : ℝ => (u + sB i, (0 : ℂ))) t from
        (contMDiffAt_iff_contDiffAt.1 (hσd i (t + sB i)).contMDiffAt).comp t
          ((contDiff_id.add contDiff_const).prodMk contDiff_const).contDiffAt
      periodic := fun i t => by
        show σ i (t + 1, 0) = σ i (t, 0)
        simp only [σ, add_right_comm t 1, B.gluing.solid_periodic]
      deriv_ne_zero := fun i t => by
        have hd := hσd i (t + sB i)
        have hc := ((contMDiffAt_iff_contDiffAt.1 hd.contMDiffAt).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt t
          (((hasDerivAt_id t).add_const (sB i)).prodMk (hasDerivAt_const t (0 : ℂ)))
        rw [show (fun u : ℝ => σ i (u, 0)) = (fun p => ofSphereThree (g (B.core i p))) ∘
          fun u : ℝ => (u + sB i, (0 : ℂ)) from rfl]
        erw [hc.deriv]
        intro e
        have hinj := (hd.mfderivToContinuousLinearEquiv (by simp)).injective
        have h10 : ((1 : ℝ), (0 : ℂ)) = 0 := hinj <| by
          refine Eq.trans ?_ (map_zero (hd.mfderivToContinuousLinearEquiv (by simp))).symm
          show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => ofSphereThree (g (B.core i p))) (t + sB i, 0)
            ((1 : ℝ), (0 : ℂ)) = 0
          rw [mfderiv_eq_fderiv]
          exact e
        exact one_ne_zero (congrArg Prod.fst h10)
      eq_imp := fun i j s t e => by
        have e' : g (B.core i (s + sB i, 0)) = g (B.core j (t + sB j, 0)) :=
          (toSphereThree_ofSphereThree (hgN (.inr i) _)).symm.trans
            ((congrArg toSphereThree e).trans (toSphereThree_ofSphereThree (hgN (.inr j) _)))
        obtain ⟨rfl, k, hk⟩ := B.gluing.core_eq_imp i j _ _ (hgh.injective e')
        exact ⟨rfl, k, by linarith⟩ }
  have hMS : ∀ i t, toSphereThree (M.curve i t) = g (B.core i (t + sB i, 0)) := fun i t =>
    toSphereThree_ofSphereThree (hgN (.inr i) _)
  have hM : ∀ i, M.curve i 0 ∈ O := fun i => by
    have hb := hball (.inr (.inr ⟨i, rfl⟩))
    have hx : B.core i (sB i, 0) ∈ C := ⟨_, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) hb), toSphereThree_ofSphereThree (hsB i)⟩
    show ofSphereThree (g (B.core i (0 + sB i, 0))) ∈ O
    rw [zero_add, hgC _ hx]
    refine ⟨Metric.ball_subset_ball (by linarith) hb, fun hm => hB i (sB i) ?_⟩
    rw [hZimg]
    exact ⟨_, hm, toSphereThree_ofSphereThree (hsB i)⟩
  have hy₁O : ∀ t, y₁ t ∈ O := fun t =>
    ⟨Metric.ball_subset_ball (by linarith) (hball (.inr (.inl (mem_range_self t)))), fun hm => by
      refine (hyS t ▸ (yS _).2 : toSphereThree (y₁ t) ∈ G'.inSphere.imageᶜ) ?_
      rw [hZimg]
      exact ⟨_, hm, rfl⟩⟩
  obtain ⟨yO, hyO⟩ := exists_circleLoop hy₁c hy₁p hy₁O
  have hyM : ∀ w, (yO w : E3) ∉ M.image := fun w hw => by
    obtain ⟨θw, rfl⟩ := Circle.exp_surjective w
    obtain ⟨i, t, e⟩ := mem_iUnion.1 hw
    rw [show θw = 2 * π * (θw / (2 * π)) by field_simp, hyO] at e
    have e' : g (B.core i (t + sB i, 0)) = toSphereThree (y₁ (θw / (2 * π))) := by
      rw [← hMS]
      exact congrArg toSphereThree e
    refine hy₁κ _ (.inl (.inr i)) _ (e'.symm.trans (hgC' _ ?_))
    rw [e']
    exact hOC _ (hy₁O _)
  obtain ⟨U₀, hU₀n, hU₀O, hU₀⟩ := exists_knot_linking_ne_zero hO hOc M hM yO hyM
  -- the knot moved off the cores and the points
  obtain ⟨U, hUn, hUV, hUκ, hUcl, hUlink⟩ :=
    exists_knot_moved hO hκ hκc M U₀ hU₀n hU₀O
  have hd : Disjoint U.toFramedLink.image G'.1.image := by
    rw [SpatialFramedLink.toFramedLink_image_eq, disjoint_left]
    intro x hx
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    exact (hUV j t).1.2
  let j₀ : Fin U.numComponents := ⟨0, by omega⟩
  -- a moved core does not meet the knot
  have hUcore : ∀ (j : Fin A.link.numComponents ⊕ Fin B.link.numComponents) t s,
      g (κ (Sum.inl j) t) ≠ toSphereThree (U.curve j₀ s) := fun j t s e =>
    hUκ j₀ s (mem_iUnion.2 ⟨Sum.inl j, t,
      (hgC' _ (e ▸ hOC _ (hUV j₀ s).1)).symm.trans e⟩)
  have hAd : ∀ i, AreDisjointLoops (fun t => ofSphereThree (g (A.core i (t, 0)))) (U.curve j₀) :=
    fun i => by
      refine ⟨(show ContDiff ℝ ∞ _ from contDiff_iff_contDiffAt.2 fun t =>
        contMDiffAt_iff_contDiffAt.1 ?_).of_le (by simp),
        (U.smooth j₀).of_le (by simp), fun t => ?_, U.periodic j₀, fun t s e =>
          hUcore (.inl i) t s ?_⟩
      · show ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (ofSphereThree ∘ g ∘ fun t => A.core i (t, 0)) t
        exact (contMDiffOn_ofSphereThree.contMDiffAt (isOpen_compl_singleton.mem_nhds
          (hgN (.inl i) t))).comp (f := g ∘ fun t => A.core i (t, 0)) t
          ((hΦ1 ▸ (Φ 1).contMDiff).comp (hcore A i) t)
      · show ofSphereThree (g (A.core i (t + 1, 0))) = ofSphereThree (g (A.core i (t, 0)))
        rw [A.gluing.solid_periodic]
      · exact (toSphereThree_ofSphereThree (hgN (.inl i) t)).symm.trans (congrArg toSphereThree e)
  have hBd : ∀ i, AreDisjointLoops (M.curve i) (U.curve j₀) := fun i =>
    ⟨(M.smooth i).of_le (by simp), (U.smooth j₀).of_le (by simp), M.periodic i, U.periodic j₀,
      fun t s e => (hUV j₀ s).2 (mem_iUnion.2 ⟨i, t, e⟩)⟩
  refine ⟨U, hd, hUn, fun i t j s e => hUκ j s (mem_iUnion.2 ⟨.inl (.inl i), t, e⟩),
    fun i t j s e => hUκ j s (mem_iUnion.2 ⟨.inl (.inr i), t, e⟩),
    fun j s => ⟨fun e => hUκ j s (mem_iUnion.2 ⟨.inr 1, 0, e.symm⟩),
      fun e => hUκ j s (mem_iUnion.2 ⟨.inr 2, 0, e.symm⟩)⟩, fun j γ hγ => ?_,
    fun i => linkingNumber (hAd i), fun i => linkingNumber (hBd i), fun i => ?_,
    fun W v θ' hθ' => ?_⟩
  · -- the class of the knot
    obtain ⟨j', u₀, hu₀, hu⟩ := hUcl j
    obtain ⟨u, hu'⟩ := exists_circleLoop (U.smooth j).continuous (U.periodic j)
      fun t => (hUV j t).1
    let ι : C(↥O, ↥G'.inSphere.imageᶜ) := ⟨fun x => ⟨toSphereThree x, hOZ x x.2⟩,
      (continuous_toSphereThree.comp continuous_subtype_val).subtype_mk _⟩
    have hu'' : loopHomologyClass u = loopHomologyClass yO := (hu u hu').trans ((hU₀ j').2 u₀ hu₀)
    have hcongr : ∀ {a : C(Circle, ↥O)} {b : C(Circle, ↥G'.inSphere.imageᶜ)},
        (∀ t : ℝ, (b (Circle.exp (2 * π * t)) : SphereThree) =
          toSphereThree (a (Circle.exp (2 * π * t)))) → b = ι.comp a := fun {a b} h =>
      ContinuousMap.ext fun w => Subtype.ext <| by
        obtain ⟨θw, rfl⟩ := Circle.exp_surjective w
        rw [show θw = 2 * π * (θw / (2 * π)) by field_simp]
        exact h _
    rw [hcongr (a := u) (b := γ) fun t => by rw [hγ, hu'], hyclass,
      hcongr (a := yO) (b := yS) fun t => by rw [hyS, hyO],
      ← singularHomologyMap_loopHomologyClass, ← singularHomologyMap_loopHomologyClass, hu'']
  · -- the linking numbers with the cores of the second surgery
    obtain ⟨j', hj'⟩ := hUlink j₀
    obtain ⟨hl₀, hne⟩ := (hU₀ j').1 i
    show linkingNumber (hBd i) ≠ 0
    rwa [← hj' i hl₀ (hBd i)]
  -- parallels of a core and the moved core
  set S : Set SphereThree := (G'.withLoops U.toFramedLink (fun _ => W) hd).inSphere.image with hSdef
  have hS : S = toSphereThree '' U.toLink.image ∪ G'.inSphere.image := by
    have e : S = toSphereThree '' (G'.withLoops U.toFramedLink (fun _ => W) hd).1.image :=
      EmbeddedRibbonGraph.image_map ..
    rw [e, SpaceRibbonGraph.image_withLoops, SpatialFramedLink.toFramedLink_image_eq, image_union,
      hZimg]
  have hSC : S ⊆ C := hS ▸ union_subset (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    exact hOC _ (hUV j t).1) hZC
  have hSc : IsClosed S :=
    hS ▸ ((U.toLink.isCompact_image.image continuous_toSphereThree).isClosed.union hZc)
  have hZS : G'.inSphere.image ⊆ S := hS ▸ subset_union_right
  have hcoreS : ∀ (j : Fin A.link.numComponents ⊕ Fin B.link.numComponents) t,
      κ (Sum.inl j) t ∈ Sᶜ := by
    rintro j t hm
    rw [hS] at hm
    rcases hm with ⟨x, hx, e⟩ | hm
    · obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hx
      exact hUκ k s (mem_iUnion.2 ⟨Sum.inl j, t, e.symm⟩)
    · rcases j with i | i
      exacts [hA i t hm, hB i t hm]
  exact ⟨fun i => eventually_parallel A i 0 (hAd i) hΦ hΦ0 hΦfix
      (hK.trans (compl_subset_compl.2 hSC)) hSc hZS (fun a b c h => hθ' a b c j₀ h)
      (fun t => by rw [add_zero, hΦ1]; exact toSphereThree_ofSphereThree (hgN (.inl i) t))
      fun t => hcoreS (.inl i) t,
    fun i => eventually_parallel B i (sB i) (hBd i) hΦ hΦ0 hΦfix
      (hK.trans (compl_subset_compl.2 hSC)) hSc hZS (fun a b c h => hθ' a b c j₀ h)
      (fun t => by rw [hΦ1]; exact hMS i t) fun t => hcoreS (.inr i) t⟩

end Canon

end
