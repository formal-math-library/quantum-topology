import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraphCoverCarried
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.OutwardSign
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.SplitClass
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Triple
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Winding
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SplitData

/-!
# The sphere handle of a split graph

A site in the sphere gives, by surgery along the circle round its slots, a triple split at the
union of the surface with the grading sphere, read in space with any degree of the circle.

## Main results

* `Canon.SphereHandle.IsHandleSite.exists_triple`
-/

noncomputable section

open CategoryTheory Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.SphereHandle

open DecoratedSurface (gradingSlots gradingCoordinate gradingSphere)
open SphereCurves (southPole)
open UnrolledWeightModule (projective_highestWeightModule_of_mul)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- A regular zero of a function is a limit of points where it is negative. -/
private lemma mem_closure_neg {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {g : M → ℝ} {q : M} (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g q)
    (h0 : g q = 0) (hreg : differential (𝓡 3) 𝓘(ℝ, ℝ) g q ≠ 0) :
    q ∈ closure {x | g x < 0} := by
  by_contra hn
  refine hreg ?_
  set c := (extChartAt (𝓡 3) q).symm
  have hmin : IsLocalMin g q := by
    refine (isClosed_closure.isOpen_compl.eventually_mem hn).mono fun x hx ↦ ?_
    rw [h0]
    exact not_lt.1 fun hl ↦ hx (subset_closure hl)
  have hx : (extChartAt (𝓡 3) q).symm (extChartAt (𝓡 3) q q) = q := extChartAt_to_inv q
  have hmin' : IsLocalMin (g ∘ c) (extChartAt (𝓡 3) q q) :=
    IsLocalMin.comp_continuous (by rwa [show c (extChartAt (𝓡 3) q q) = q from hx])
      (continuousAt_extChartAt_symm q)
  rw [differential, hg.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    CompTriple.comp_eq, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact hmin'.fderiv_eq_zero

/-- A vector of a strand of a carried graph comes from one of the strand it is carried from. -/
private lemma exists_source_strand {N : ClosedOrientedManifold 3}
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) N.carrier} {G : SpaceRibbonGraph r} {ψ : SphereThree → N.carrier}
    (hstr : T.strandsAlong (𝓡 3) id univ = G.1.strandsAlong (𝓡 3) (ψ ∘ toSphereThree) univ)
    (hψ : ∀ x ∈ G.1.image, MDifferentiableAt (𝓡 3) (𝓡 3) ψ (toSphereThree x))
    {s : T.Strand} {t : ℝ} (ht : t ∈ T.domain s) :
    ∃ (e : G.inSphere.Strand) (t₀ : ℝ), t₀ ∈ G.inSphere.domain e ∧
      G.inSphere.strandColour e = T.strandColour s ∧
      T.curve s t = ψ (G.inSphere.curve e t₀) ∧
      ((T.band s t).2 : E3) = differential (𝓡 3) (𝓡 3) ψ (G.inSphere.curve e t₀)
        (G.inSphere.band e t₀).2 ∧
      ∃ a : ℝ, 0 < a ∧ (T.velocity s t : E3) =
        a • differential (𝓡 3) (𝓡 3) ψ (G.inSphere.curve e t₀) (G.inSphere.velocity e t₀) := by
  obtain ⟨e, t₀, ht₀, -, heq⟩ := hstr.subset ⟨s, t, ht, trivial, rfl⟩
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hcol, hvec, hray⟩ := heq
  have hid : ∀ v : E3, (differential (𝓡 3) (𝓡 3) id (T.curve s t) v : E3) = v := fun v ↦ by
    rw [show differential (𝓡 3) (𝓡 3) id (T.curve s t) =
      mfderiv (𝓡 3) (𝓡 3) id (T.curve s t) from rfl, mfderiv_id]
    rfl
  have hd : ∀ v : E3, (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (G.1.curve e t₀) v : E3) =
      differential (𝓡 3) (𝓡 3) ψ (toSphereThree (G.1.curve e t₀))
        (differential (𝓡 3) (𝓡 3) toSphereThree (G.1.curve e t₀) v) := fun v ↦
    DFunLike.congr_fun (mfderiv_comp (G.1.curve e t₀)
      (hψ _ (.inl (mem_iUnion.2 ⟨e, t₀, ht₀, rfl⟩)))
      (contMDiff_toSphereThree.mdifferentiable (by simp) _)) v
  have hcur : G.inSphere.curve e t₀ = toSphereThree (G.1.curve e t₀) :=
    EmbeddedRibbonGraph.curve_map ..
  have hdom : G.inSphere.domain e = G.1.domain e := by rcases e with i | i <;> rfl
  have hcol' : G.inSphere.strandColour e = G.1.strandColour e := by rcases e with i | i <;> rfl
  have hvel : (G.inSphere.velocity e t₀ : E3) =
      differential (𝓡 3) (𝓡 3) toSphereThree (G.1.curve e t₀) (G.1.velocity e t₀) :=
    EmbeddedRibbonGraph.velocity_map _ _ _ _ e ht₀
  have hband : ((G.inSphere.band e t₀).2 : E3) =
      differential (𝓡 3) (𝓡 3) toSphereThree (G.1.curve e t₀) (G.1.band e t₀).2 :=
    congrArg (fun p : TangentBundle (𝓡 3) SphereThree ↦ (p.2 : E3))
      (EmbeddedRibbonGraph.band_map _ _ _ _ e t₀)
  refine ⟨e, t₀, hdom ▸ ht₀, hcol'.trans hcol.symm,
    (congrArg Bundle.TotalSpace.proj hvec).trans (congrArg ψ hcur.symm), ?_, ?_⟩
  · rw [hband, hcur]
    exact ((hid _).symm.trans
      (congrArg (fun p : TangentBundle (𝓡 3) N.carrier ↦ (p.2 : E3)) hvec)).trans (hd _)
  · obtain ⟨a, ha, hav⟩ := hray.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
    refine ⟨a, ha, ?_⟩
    rw [hvel, hcur]
    exact ((hid _).symm.trans ((one_smul ℝ _).symm.trans hav.symm)).trans
      (congrArg (a • ·) (hd _))

variable {S : DecoratedSurface r} {k : ℤ} {G : SpaceRibbonGraph r}
  {θ : singularHomology 1 ↥G.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {f : SphereThree → ℝ} {e : S.surface.carrier → SphereThree} {Φ : E3 → E3}
  {d : E2 → S.surface.carrier}

/-- Surgery along the circle round the slots of a site gives a triple split at the union of the
surface and the grading sphere, read in space with any given degree of the circle. -/
theorem IsHandleSite.exists_triple (h : IsHandleSite S k G θ f e Φ d)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ (X : ColouredTriple r) (σ : Fin 1 → ℝ × ℂ → X.manifold.carrier)
      (ψ : SphereThree → X.manifold.carrier) (F : X.manifold.carrier → ℝ),
      ConnectedSpace X.manifold.carrier ∧
      (boxKnot h.isLocalDiffeomorph_box h.injective_box).toLink.HasTubeFramings (boxTube Φ)
        (boxKnot h.isLocalDiffeomorph_box h.injective_box).framingNumber ∧
      (boxKnot h.isLocalDiffeomorph_box h.injective_box).toLink.IsSurgeryGluing
        X.manifold.orientation (boxTube Φ) ψ σ ∧
      X.IsReadBy (boxKnot h.isLocalDiffeomorph_box h.injective_box) ψ G (fun _ ↦ g) ∧
      X.graph.couponsAlong id = G.1.couponsAlong (ψ ∘ toSphereThree) ∧
      X.graph.strandsAlong (𝓡 3) id univ =
        G.1.strandsAlong (𝓡 3) (ψ ∘ toSphereThree) univ ∧
      (∀ q ∈ (boxKnot h.isLocalDiffeomorph_box h.injective_box).toLink.sphereImageᶜ,
        SignType.sign (F (ψ q)) = SignType.sign (f q)) ∧
      (∀ y ∉ d '' ball 0 2, levelParam σ ψ (toSphereThree ∘ Φ) e d (Sum.inl y) = ψ (e y)) ∧
      X.IsSplit (S.disjointUnion (gradingSphere r k)) F
        (levelParam σ ψ (toSphereThree ∘ Φ) e d) := by
  have hΦ := h.isLocalDiffeomorph_box
  have hinj := h.injective_box
  let P : E3 → SphereThree := toSphereThree ∘ Φ
  have hP : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ P := fun y ↦ IsLocalDiffeomorphAt.comp
    (K := 𝓡 3) (P := SphereThree) (hΦ y) (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  have hPi : Injective P := toSphereThree_injective.comp hinj
  have hde : IsOpenEmbedding d :=
    IsLocalDiffeomorph.isOpenEmbedding h.isLocalDiffeomorph_disc h.injective_disc
  obtain ⟨N, σ, ψ, hex, hgl⟩ := exists_surgery_boxKnot hΦ hinj
  obtain ⟨f', hf', hfd', hsign, hbox⟩ :=
    exists_boxLevel hP hPi h.contMDiff_fun h.differential_ne_zero h.sign_box
  obtain ⟨F, W, hF, hFψ, hFσ⟩ :=
    exists_handleFunction (o' := N.orientation) hP hPi hf' hbox hex
  have hzero : ∀ q, f' q = 0 ↔ f q = 0 := fun q ↦ by
    rw [← sign_eq_zero_iff, hsign, sign_eq_zero_iff]
  have hfe : ∀ y, f (e y) = 0 := fun y ↦ h.range_param.subset (mem_range_self y)
  have hmd : ∀ q, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f' q := fun q ↦
    hf'.mdifferentiableAt (by simp)
  have her : range e = f' ⁻¹' {0} := by
    rw [h.range_param]
    ext q
    exact (hzero q).symm
  obtain ⟨hps, hpi, hpd, hpr, hpn, hpo⟩ := levelParam_split hPi hf' hfd'
    (fun y ↦ (hsign _).trans (h.sign_box y)) h.contMDiff_param h.injective_param
    h.injective_differential her
    (fun y ↦ IsOutward.of_sign_eq (h.outward y) (h.contMDiff_fun.mdifferentiableAt (by simp))
      (hmd _) (hfe y) (h.differential_ne_zero _ (hfe y)) hsign)
    h.isLocalDiffeomorph_disc h.injective_disc h.oriented_disc h.param_disc hex hF hFψ hFσ
  set L := boxKnot hΦ hinj
  have hcores : tubeCores (fun (_ : Fin 1) p ↦ toSphereThree (Φ (SliceBox.tube p))) =
      L.toLink.sphereImage := tubeCores_boxTube hΦ hinj
  -- the tube misses the graph
  have htube : ∀ p, boxTube Φ 0 p ∉ G.1.image := fun p hp ↦ by
    have hs := norm_le_half_of_mem_slotSet ((h.box_mem_iff _).1 hp)
    obtain ⟨hre, -⟩ := SliceBox.squeeze_re_abs_lt p.2
    have hsq : ‖(!₂[SliceBox.tube p 1, SliceBox.tube p 2] : E2)‖ ^ 2 ≤ (1 / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hs 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp [SliceBox.tube, SliceBox.cylinder, mul_pow] at hsq
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * p.1), (abs_lt.1 hre).1]
  obtain ⟨F₀, hF₀, hμ⟩ := exists_levelWinding hΦ hinj h.contMDiff_fun h.differential_ne_zero
    h.sign_box
  obtain ⟨μ, hμ, hμF⟩ := hμ G.1.image G.1.isCompact_image.isClosed htube
  -- the longitude
  have hlong : ∀ (γ : C(Circle, ↥G.inSphere.imageᶜ)) (γK : C(Circle, ↥L.toLink.sphereImageᶜ)),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) =
        toSphereThree (boxTube Φ 0 (t, 1))) → (∀ w, (γK w : SphereThree) = γ w) →
      θ (loopHomologyClass γ) = 0 ∧ CircleWinding.increment (F₀.comp γK) = 0 := by
    intro γ γK hγ hγK
    set R := 1 + (squeeze (1 / 2) (1 : ℂ)).re
    have hone : (squeeze (1 / 2) (1 : ℂ)).im = 0 ∧ 0 < (squeeze (1 / 2) (1 : ℂ)).re := by
      rw [squeeze_eq (δ := 1 / 2) (by norm_num) (1 : ℂ)]
      constructor <;> simp
    have hone' : (squeeze 2⁻¹ (1 : ℂ)).im = 0 := by simpa using hone.1
    have hR : 1 < R := by simp only [R]; linarith [hone.2]
    let x : Circle → E2 := fun w ↦ R • CircleWinding.unitVector w
    have hx : ∀ w, (γ w : SphereThree) = e (d (x w)) := fun w ↦ by
      obtain ⟨s, hs⟩ : ∃ s : ℝ, Circle.exp (2 * π * s) = w :=
        ⟨Complex.arg (w : ℂ) / (2 * π), by
          rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg w⟩
      rw [← hs, hγ, h.param_disc]
      refine congrArg (toSphereThree ∘ Φ) (PiLp.ext fun i ↦ ?_)
      fin_cases i <;>
        simp [SliceBox.tube, SliceBox.cylinder, slice_apply, x, R, CircleWinding.unitVector,
          Circle.coe_exp, Complex.exp_re, Complex.exp_im, hone', mul_comm]
    have hxn : ∀ w, ‖x w‖ = R := fun w ↦ by
      rw [norm_smul, CircleWinding.norm_unitVector, mul_one,
        Real.norm_of_nonneg (by linarith)]
    have hA : ∀ w, d (x w) ∈ (S.points ∪ d '' closedBall 0 (3 / 4))ᶜ := fun w ↦ by
      rintro (hp | ⟨y, hy, e'⟩)
      · exact h.disc_notMem_points _ hp
      · rw [h.injective_disc e', mem_closedBall_zero_iff, hxn] at hy
        linarith
    have hxc : Continuous x := CircleWinding.continuous_unitVector.const_smul R
    let lA : C(Circle, ↥(S.points ∪ d '' closedBall 0 (3 / 4))ᶜ) :=
      ⟨fun w ↦ ⟨_, hA w⟩, (hde.continuous.comp hxc).subtype_mk _⟩
    let jA : C(↥(S.points ∪ d '' closedBall 0 (3 / 4))ᶜ, ↥G.inSphere.imageᶜ) :=
      ⟨fun y ↦ ⟨e y, h.param_notMem_image (fun hy ↦ y.2 (.inl hy)) fun ⟨x, hx, hy⟩ ↦
        y.2 (.inr ⟨x, mem_closedBall_zero_iff.2 (by linarith [norm_le_half_of_mem_slotSet hx]),
          hy⟩)⟩, (h.contMDiff_param.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let jP : C(↥(S.points ∪ d '' closedBall 0 (3 / 4))ᶜ, S.Punctured) :=
      ⟨fun y ↦ ⟨y, fun hy ↦ y.2 (.inl hy)⟩, continuous_subtype_val.subtype_mk _⟩
    refine ⟨?_, ?_⟩
    · rw [show γ = jA.comp lA from ContinuousMap.ext fun w ↦ Subtype.ext (hx w),
        ← singularHomologyMap_loopHomologyClass, h.omega_outer jA jP (fun y ↦ rfl) (fun y ↦ rfl),
        singularHomologyMap_loopHomologyClass,
        loopHomologyClass_eq_zero_of_homotopic_const (c := ⟨d 0, h.disc_notMem_points 0⟩) ⟨{
          toFun := fun p ↦ ⟨d ((1 - (p.1 : ℝ)) • x p.2), h.disc_notMem_points _⟩
          continuous_toFun := (hde.continuous.comp
            (((continuous_const (y := (1 : ℝ))).sub
              (continuous_subtype_val.comp continuous_fst)).smul
                (hxc.comp continuous_snd))).subtype_mk _
          map_zero_left := fun w ↦ Subtype.ext (by simp; rfl)
          map_one_left := fun w ↦ Subtype.ext (by simp) }⟩, map_zero]
    · rw [CircleWinding.increment_eq_of_homotopic
        (homotopic_const_of_sign_re _ one_ne_zero fun w ↦ ?_), CircleWinding.increment_const]
      rw [one_mul]
      have hval : (γK w : SphereThree) = e (d (x w)) := (hγK w).trans (hx w)
      refine (hF₀ (γK w) (by rw [hval]; exact hfe _)).2.1 fun y hy e' ↦ ?_
      rw [hval, h.param_disc] at e'
      rw [← slice_injective (hPi e'), hxn] at hy
      linarith
  obtain ⟨T, hT, η, hcomp, hread, himg, hcou, hstr, c, key⟩ :=
    exists_handleTriple hΦ hinj h.isCompatible htube F₀ hμ hμF hlong g hex
  have hGimg : G.inSphere.image = toSphereThree '' G.1.image := EmbeddedRibbonGraph.image_map ..
  have hoff : ∀ q ∈ G.inSphere.image, q ∈ L.toLink.sphereImageᶜ := fun q hq hq' ↦ by
    rw [hGimg] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (toSphereThree_injective.mem_set_image.1 hq')
    exact htube (t, 0) hx
  have hval : ∀ q ∈ L.toLink.sphereImageᶜ,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) W q ∧ 0 < W q ∧ F (ψ q) = W q * f' q := fun q hq ↦ by
    obtain ⟨h1, h2, h3⟩ := hFψ q (hcores.symm ▸ hq)
    exact ⟨h1.mdifferentiableAt (by simp), h2, h3⟩
  have hsgn : ∀ q ∈ L.toLink.sphereImageᶜ,
      SignType.sign (F (ψ q)) = SignType.sign (f q) := fun q hq ↦ by
    obtain ⟨-, hW, he⟩ := hval q hq
    rw [he, sign_mul, sign_pos hW, one_mul, hsign]
  have hinjψ : InjOn ψ L.toLink.sphereImageᶜ := hcores ▸ hex.injOn
  have hdψ : ∀ q ∈ L.toLink.sphereImageᶜ, MDifferentiableAt (𝓡 3) (𝓡 3) ψ q := fun q hq ↦
    (hex.isLocalDiffeomorphAt q (hcores.symm ▸ hq)).mdifferentiableAt (by simp)
  -- the parametrisation near the marked points
  have hSout : ∀ y ∉ d '' ball 0 2, surfaceParam σ ψ e d y = ψ (e y) := fun y hy ↦ by
    rw [surfaceParam, if_neg fun e' ↦ hy ⟨0, mem_ball_self two_pos, e'.symm⟩]
    by_cases hr : y ∈ range d
    · obtain ⟨x, rfl⟩ := hr
      rw [surfacePush_apply h.injective_disc, radialMap_of_eq (outerRadius_of_ge (le_trans
        (by norm_num) (not_lt.1 fun hl ↦ hy ⟨x, mem_ball_zero_iff.2 hl, rfl⟩)))]
    · rw [surfacePush_of_notMem hr]
  have hSnear : ∀ a, surfaceParam σ ψ e d =ᶠ[𝓝 (S.point a).proj] ψ ∘ e := fun a ↦ by
    filter_upwards [((isCompact_closedBall (0 : E2) 2).image hde.continuous).isClosed.isOpen_compl
      |>.mem_nhds fun ⟨x, _, e'⟩ ↦ h.disc_notMem_points x ⟨a, e'.symm⟩] with y hy
    exact hSout y fun ⟨x, hx, e'⟩ ↦ hy ⟨x, ball_subset_closedBall hx, e'⟩
  have hBnear : ∀ i, (fun x ↦ sphereParam σ ψ P (SpherePlane.point x)) =ᶠ[
      𝓝 (gradingCoordinate ((gradingSlots k).get i))] fun x ↦ ψ (P (slice x)) := fun i ↦ by
    have hc : ‖gradingCoordinate ((gradingSlots k).get i)‖ < 3 / 4 :=
      (norm_le_half_of_mem_slotSet ⟨i, rfl⟩).trans_lt (by norm_num)
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hc] with x hx
    rw [sphereParam, if_neg (sphere_ne_southPole fun e' ↦ one_add_embedding_ne_zero x
      (by linarith [show SpherePlane.embedding x 2 = -1 from e']))]
    show ψ (P (slice (radialMap innerRadius
      (SpherePlane.projection (SpherePlane.embedding x))))) = _
    rw [SpherePlane.projection_embedding, radialMap_of_eq (innerRadius_of_le hx.le)]
  have hpointL : ∀ a, levelParam σ ψ P e d (Sum.inl (S.point a).proj) = ψ (e (S.point a).proj) :=
    fun a ↦ (hSnear a).eq_of_nhds
  have hpointR : ∀ i, levelParam σ ψ P e d
      (Sum.inr (SpherePlane.point (gradingCoordinate ((gradingSlots k).get i)))) =
        ψ (P (slice (gradingCoordinate ((gradingSlots k).get i)))) := fun i ↦
    (hBnear i).eq_of_nhds
  -- the graph on the level
  have hinter : T.image ∩ F ⁻¹' {0} =
      levelParam σ ψ P e d '' (S.disjointUnion (gradingSphere r k)).points := by
    ext p
    constructor
    · rintro ⟨hp, hp0⟩
      rw [himg] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hq0 : f q = 0 := by
        have := hsgn q (hoff q hq)
        rwa [show F (ψ q) = 0 from hp0, sign_zero, eq_comm, sign_eq_zero_iff] at this
      rcases h.image_inter.subset ⟨hq, hq0⟩ with ⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩
      · exact ⟨Sum.inl (S.point a).proj,
          (S.mem_range_sumPoint (gradingSphere r k) (x := Sum.inl _)).2 ⟨a, rfl⟩, hpointL a⟩
      · exact ⟨Sum.inr _, (S.mem_range_sumPoint (gradingSphere r k) (x := Sum.inr _)).2 ⟨i, rfl⟩,
          hpointR i⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, hpr.subset (mem_range_self x)⟩
      rw [himg]
      have hx' := (S.mem_range_sumPoint (gradingSphere r k)).1 hx
      rcases x with x | x
      · obtain ⟨a, rfl⟩ := hx'
        exact ⟨_, (h.image_inter.symm.subset (.inl ⟨_, ⟨a, rfl⟩, rfl⟩)).1, (hpointL a).symm⟩
      · obtain ⟨i, rfl⟩ := hx'
        exact ⟨_, (h.image_inter.symm.subset (.inr ⟨_, ⟨i, rfl⟩, rfl⟩)).1, (hpointR i).symm⟩
  have hcoupon : ∀ j, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, F (T.coupon j p) ≠ 0 := fun j p hp h0 ↦ by
    obtain ⟨j', hj'⟩ := hcou.subset ⟨j, rfl⟩
    have hp' : ψ (toSphereThree (G.1.coupon j' p)) = T.coupon j p :=
      congrFun (congrArg Prod.snd hj') ⟨p, hp⟩
    have hmem : toSphereThree (G.1.coupon j' p) ∈ G.inSphere.image :=
      hGimg.symm.subset (mem_image_of_mem _ (.inr (mem_iUnion.2 ⟨j', p, hp, rfl⟩)))
    have h1 := hsgn _ (hoff _ hmem)
    rw [hp', h0, sign_zero, eq_comm, sign_eq_zero_iff] at h1
    exact h.coupon_ne_zero j' p hp h1
  -- crossings
  have hsrc : ∀ {s : T.Strand} {t : ℝ}, t ∈ T.domain s → ∀ q ∈ G.inSphere.image,
      T.curve s t = ψ q → ∃ (e₀ : G.inSphere.Strand) (t₀ : ℝ), t₀ ∈ G.inSphere.domain e₀ ∧
        G.inSphere.strandColour e₀ = T.strandColour s ∧ G.inSphere.curve e₀ t₀ = q ∧
        ((T.band s t).2 : E3) = differential (𝓡 3) (𝓡 3) ψ q (G.inSphere.band e₀ t₀).2 ∧
        ∀ κ : ℝ, f q = 0 →
          0 < κ * differential (𝓡 3) 𝓘(ℝ, ℝ) f q (G.inSphere.velocity e₀ t₀) →
          0 < κ * differential (𝓡 3) 𝓘(ℝ, ℝ) F (ψ q) (T.velocity s t) := by
    intro s t ht q hq hcur
    obtain ⟨e₀, t₀, ht₀, hcol, hc, hband, a, ha, hvel⟩ := exists_source_strand hstr
      (fun x hx ↦ hdψ _ (hoff _ (hGimg.symm.subset (mem_image_of_mem _ hx)))) ht
    have hq' : G.inSphere.curve e₀ t₀ = q :=
      hinjψ (hoff _ (.inl (mem_iUnion.2 ⟨e₀, t₀, ht₀, rfl⟩))) (hoff _ hq) (hc.symm.trans hcur)
    refine ⟨e₀, t₀, ht₀, hcol, hq', by rw [hband, hq'], fun κ hq0 hpos ↦ ?_⟩
    rw [hq'] at hvel
    set v : E3 := G.inSphere.velocity e₀ t₀
    obtain ⟨hW, hW0, -⟩ := hval q (hoff q hq)
    have hev : F ∘ ψ =ᶠ[𝓝 q] fun z ↦ W z * f' z :=
      (L.toLink.isClosed_sphereImage.isOpen_compl.eventually_mem (hoff q hq)).mono fun z hz ↦
        (hval z hz).2.2
    have hchain : (differential (𝓡 3) 𝓘(ℝ, ℝ) F (ψ q)).comp (differential (𝓡 3) (𝓡 3) ψ q) =
        W q • differential (𝓡 3) 𝓘(ℝ, ℝ) f' q := by
      rw [← differential_comp (hF.mdifferentiableAt (by simp)) (hdψ q (hoff q hq))]
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F ∘ ψ) q = _
      rw [hev.mfderiv_eq]
      refine ((hW.hasMFDerivAt.mul (hmd q).hasMFDerivAt).mfderiv).trans ?_
      rw [(hzero q).2 hq0]
      refine ContinuousLinearMap.ext fun u ↦ ?_
      show W q * _ + (0 : ℝ) * _ = W q * _
      rw [zero_mul, add_zero]
      rfl
    have hf₁ : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f' q (κ • v) :=
      differential_pos_of_sign_eq (hmd q) (h.contMDiff_fun.mdifferentiableAt (by simp))
        ((hzero q).2 hq0) (hfd' q ((hzero q).2 hq0)) (fun z ↦ (hsign z).symm)
        (by rwa [map_smul, smul_eq_mul])
    rw [map_smul, smul_eq_mul] at hf₁
    rw [hvel, map_smul, ← ContinuousLinearMap.comp_apply, hchain]
    have : 0 < a * W q * (κ * differential (𝓡 3) 𝓘(ℝ, ℝ) f' q v) :=
      mul_pos (mul_pos ha hW0) hf₁
    calc (0 : ℝ) < a * W q * (κ * differential (𝓡 3) 𝓘(ℝ, ℝ) f' q v) := this
      _ = κ * (a * (W q * differential (𝓡 3) 𝓘(ℝ, ℝ) f' q v)) := by ring
      _ = _ := rfl
  have hcross : ∀ i s, ∀ t ∈ T.domain s,
      T.curve s t = levelParam σ ψ P e d ((S.disjointUnion (gradingSphere r k)).point i).proj →
      T.strandColour s = (S.disjointUnion (gradingSphere r k)).colour i ∧
      0 < (if (S.disjointUnion (gradingSphere r k)).sign i then (-1 : ℝ) else 1) *
        differential (𝓡 3) 𝓘(ℝ, ℝ) F
          (levelParam σ ψ P e d ((S.disjointUnion (gradingSphere r k)).point i).proj)
          (T.velocity s t) ∧
      ∃ a : ℝ, 0 < a ∧ ((T.band s t).2 : E3) =
        a • differential (𝓡 2) (𝓡 3) (levelParam σ ψ P e d)
          ((S.disjointUnion (gradingSphere r k)).point i).proj
          ((if (S.disjointUnion (gradingSphere r k)).sign i then (1 : ℝ) else -1) •
            ((S.disjointUnion (gradingSphere r k)).point i).2) := by
    intro i
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    have hmdp : ∀ y, MDifferentiableAt (𝓡 2) (𝓡 3) (levelParam σ ψ P e d) y := fun y ↦
      hps.mdifferentiableAt (by simp)
    rcases i with a | b
    · rw [S.disjointUnion_point_inl,
        show (S.disjointUnion (gradingSphere r k)).sign (finSumFinEquiv (Sum.inl a)) = S.sign a by
          simp [DecoratedSurface.disjointUnion],
        show (S.disjointUnion (gradingSphere r k)).colour (finSumFinEquiv (Sum.inl a)) =
          S.colour a by simp [DecoratedSurface.disjointUnion]]
      intro s t ht hcur
      set p := (S.point a).proj
      replace hcur : T.curve s t = ψ (e p) := hcur.trans (hpointL a)
      show _ ∧ 0 < _ * differential (𝓡 3) 𝓘(ℝ, ℝ) F (levelParam σ ψ P e d (Sum.inl p)) _ ∧ _
      rw [hpointL a]
      have hq : e p ∈ G.inSphere.image :=
        (h.image_inter.symm.subset (.inl ⟨_, ⟨a, rfl⟩, rfl⟩)).1
      obtain ⟨e₀, t₀, ht₀, hcol, hc, hband, hvel⟩ := hsrc ht _ hq hcur
      obtain ⟨h1, h2, a', ha', h3⟩ := h.crossing a e₀ t₀ ht₀ hc
      refine ⟨hcol.symm.trans h1, hvel _ (hfe p) h2, a', ha', ?_⟩
      have hd : (differential (𝓡 2) (𝓡 3) (levelParam σ ψ P e d) (Sum.inl p) : E2 →L[ℝ] E3) =
          (differential (𝓡 3) (𝓡 3) ψ (e p)).comp (differential (𝓡 2) (𝓡 3) e p) := by
        have hc := differential_comp (hmdp _)
          (mdifferentiableAt_inl (I := 𝓡 2) (M' := UnitSphere 2) p)
        rw [differential_inl] at hc
        refine ((hc.trans (ContinuousLinearMap.comp_id _)).symm).trans ?_
        rw [← differential_comp (hdψ _ (hoff _ hq)) (h.contMDiff_param.mdifferentiableAt (by simp))]
        exact (hSnear a).mfderiv_eq
      refine hband.trans ?_
      rw [h3, map_smul]
      exact congrArg (a' • ·) (DFunLike.congr_fun hd _).symm
    · rw [S.disjointUnion_point_inr,
        show (S.disjointUnion (gradingSphere r k)).sign (finSumFinEquiv (Sum.inr b)) =
          (gradingSphere r k).sign b by simp [DecoratedSurface.disjointUnion],
        show (S.disjointUnion (gradingSphere r k)).colour (finSumFinEquiv (Sum.inr b)) =
          (gradingSphere r k).colour b by simp [DecoratedSurface.disjointUnion]]
      intro s t ht hcur
      set x := gradingCoordinate ((gradingSlots k).get b) with hxdef
      have hb : levelParam σ ψ P e d (Sum.inr ((gradingSphere r k).point b).proj) =
          ψ (P (slice x)) := hpointR b
      replace hcur : T.curve s t = ψ (P (slice x)) := hcur.trans hb
      show _ ∧ 0 < _ * differential (𝓡 3) 𝓘(ℝ, ℝ) F
        (levelParam σ ψ P e d (Sum.inr ((gradingSphere r k).point b).proj)) _ ∧ _
      rw [hb]
      have hq : P (slice x) ∈ G.inSphere.image :=
        (h.image_inter.symm.subset (.inr ⟨_, ⟨b, rfl⟩, rfl⟩)).1
      have hq0 : f (P (slice x)) = 0 := by
        rw [show P (slice x) = e (d x) from (h.param_disc x).symm]; exact hfe _
      obtain ⟨e₀, t₀, ht₀, hcol, hc, hband, hvel⟩ := hsrc ht _ hq hcur
      obtain ⟨h1, h2, a', ha', h3⟩ := h.crossing_slot b e₀ t₀ ht₀ hc
      rw [hc] at h2
      refine ⟨hcol.symm.trans h1, hvel _ hq0 h2, a', ha', ?_⟩
      have hd : (differential (𝓡 2) (𝓡 3) (levelParam σ ψ P e d)
            (Sum.inr (SpherePlane.point x)) : E2 →L[ℝ] E3).comp
          (differential (𝓡 2) (𝓡 2) SpherePlane.point x) =
          ((differential (𝓡 3) (𝓡 3) ψ (P (slice x))).comp
            (differential (𝓡 3) (𝓡 3) P (slice x))).comp slice := by
        have hc := differential_comp (hmdp _)
          (mdifferentiableAt_inr (I := 𝓡 2) (M := S.surface.carrier) (SpherePlane.point x))
        rw [differential_inr] at hc
        have hc' := (hc.trans (ContinuousLinearMap.comp_id _)).symm
        rw [show (differential (𝓡 2) (𝓡 3) (levelParam σ ψ P e d)
            (Sum.inr (SpherePlane.point x)) : E2 →L[ℝ] E3) = differential (𝓡 2) (𝓡 3)
              (levelParam σ ψ P e d ∘ Sum.inr) (SpherePlane.point x) from hc']
        rw [← differential_comp ((hmdp _).comp (SpherePlane.point x)
          (mdifferentiableAt_inr (SpherePlane.point x)))
          (SpherePlane.contMDiff_point.mdifferentiableAt (by simp))]
        refine ((hBnear b).mfderiv_eq).trans ?_
        rw [show (fun z ↦ ψ (P (slice z))) = (ψ ∘ P) ∘ slice from rfl]
        refine (mfderiv_comp x ((hdψ _ (hoff _ hq)).comp _ ((hP _).mdifferentiableAt (by simp)))
          slice.differentiableAt.mdifferentiableAt).trans ?_
        rw [mfderiv_eq_fderiv, slice.fderiv]
        exact congrArg (·.comp slice)
          (mfderiv_comp (slice x) (hdψ _ (hoff _ hq)) ((hP _).mdifferentiableAt (by simp)))
      refine hband.trans ?_
      rw [h3, map_smul]
      refine congrArg (a' • ·) ((DFunLike.congr_fun hd _).symm.trans ?_)
      exact congrArg (differential (𝓡 2) (𝓡 3) (levelParam σ ψ P e d)
        (Sum.inr (SpherePlane.point x))) (map_smul _ _ _)
  -- admissibility
  have hadm : ∀ x, F x ≤ 0 → ∃ s, Projective (T.strandColour s) ∧ ∃ t ∈ T.domain s,
      T.curve s t ∈ connectedComponentIn {p | F p ≤ 0} x := by
    intro x hx
    have hdense : Dense (ψ '' L.toLink.sphereImageᶜ) := hgl.dense_image.mono (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, fun ⟨y, hy, e'⟩ ↦ hz (toSphereThree_injective e' ▸ hy), rfl⟩)
    have hnegc : {q | f q < 0} ⊆ L.toLink.sphereImageᶜ := fun q hq hc ↦ by
      rw [← hcores] at hc
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hc
      have h1 := h.sign_box (SliceBox.tube (t, 0))
      rw [show SliceBox.tube (t, 0) 0 = 0 by
        simp [SliceBox.tube, SliceBox.cylinder, squeeze_zero], sign_zero, sign_eq_zero_iff] at h1
      exact (show f _ < 0 from hq).ne h1
    have hneg : {p | F p < 0} ⊆ closure (ψ '' {q | f q < 0}) := by
      refine (hdense.open_subset_closure_inter
        (isOpen_lt hF.continuous continuous_const)).trans (closure_mono ?_)
      rintro _ ⟨hp, q, hq, rfl⟩
      refine ⟨q, ?_, rfl⟩
      have h1 := hsgn q hq
      rw [sign_neg hp, eq_comm, sign_eq_neg_one_iff] at h1
      exact h1
    have hle : {p | F p ≤ 0} ⊆ closure (ψ '' {q | f q < 0}) := fun p hp ↦ by
      rcases (show F p ≤ 0 from hp).lt_or_eq with hp | hp
      · exact hneg hp
      · obtain ⟨y, rfl⟩ := hpr.ge hp
        exact closure_minimal hneg isClosed_closure
          (mem_closure_neg (hF.mdifferentiableAt (by simp)) hp (hpn y))
    have hsub : ψ '' {q | f q < 0} ⊆ {p | F p ≤ 0} := by
      rintro _ ⟨q, hq, rfl⟩
      have h1 := hsgn q (hnegc hq)
      rw [sign_neg (show f q < 0 from hq), sign_eq_neg_one_iff] at h1
      exact h1.le
    have hpre : IsPreconnected {p | F p ≤ 0} := (h.isPreconnected_neg.image ψ fun q hq ↦
      (hdψ q (hnegc hq)).continuousAt.continuousWithinAt).subset_closure hsub hle
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (DecoratedSurface.zero_two_mem_gradingSlots k).1
    set q := finSumFinEquiv (m := S.numPoints) (Sum.inr i)
    obtain ⟨hmem, h0⟩ := hinter.symm.subset ⟨_, ⟨q, rfl⟩, rfl⟩
    rcases hmem with hmem | hmem
    · obtain ⟨s, t, ht, hst⟩ := mem_iUnion.1 hmem
      refine ⟨s, ?_, t, ht, ?_⟩
      · rw [(hcross q s t ht hst).1, show (S.disjointUnion (gradingSphere r k)).colour q =
            UnrolledWeightModule.highestWeightModule r 0 by
          exact (congrArg (Sum.elim S.colour (gradingSphere r k).colour)
            (Equiv.symm_apply_apply finSumFinEquiv (Sum.inr i))).trans
              (congrArg (DecoratedSurface.gradingColour r k) hi)]
        simpa using projective_highestWeightModule_of_mul (r := r) 0 
      · exact hpre.subset_connectedComponentIn hx subset_rfl (show F (T.curve s t) ≤ 0 by
          rw [hst]; exact le_of_eq h0)
    · obtain ⟨j, p, hp, e'⟩ := mem_iUnion.1 hmem
      exact absurd (e'.symm ▸ h0) (hcoupon j p hp)
  -- the class on the level
  have homega : ∀ j : C((S.disjointUnion (gradingSphere r k)).Punctured, ↥T.imageᶜ),
      (∀ y, (j y : N.carrier) = levelParam σ ψ P e d y.1) → ∀ z, η (singularHomologyMap 1 j z) =
        RelativeCohomologyOne.toHomologyHom (S.disjointUnion (gradingSphere r k)).omega z := by
    intro j hj
    let c₀ : C((S.disjointUnion (gradingSphere r k)).Punctured,
        S.surface.carrier ⊕ UnitSphere 2) :=
      ⟨fun y ↦ y.1, (continuous_subtype_val : Continuous
        (Subtype.val : (S.disjointUnion (gradingSphere r k)).Punctured →
          (S.disjointUnion (gradingSphere r k)).surface.carrier))⟩
    let U : Set (S.disjointUnion (gradingSphere r k)).Punctured := c₀ ⁻¹' range Sum.inl
    let V : Set (S.disjointUnion (gradingSphere r k)).Punctured := c₀ ⁻¹' range Sum.inr
    have hU : IsOpen U := isOpen_range_inl.preimage c₀.continuous
    have hV : IsOpen V := isOpen_range_inr.preimage c₀.continuous
    have hdisj : Disjoint U V := disjoint_left.2 fun y ⟨a, ha⟩ ⟨b, hb⟩ ↦
      Sum.inl_ne_inr (ha.trans hb.symm)
    have hcov : ∀ y, y ∈ U ∪ V := fun y ↦ by
      rcases hy : (y.1 : S.surface.carrier ⊕ UnitSphere 2) with a | b
      exacts [.inl ⟨a, hy.symm⟩, .inr ⟨b, hy.symm⟩]
    let w := η.comp (singularHomologyMap 1 j) -
      RelativeCohomologyOne.toHomologyHom (S.disjointUnion (gradingSphere r k)).omega
    intro z
    suffices hw : w z = 0 from sub_eq_zero.1 hw
    have hwU : ∀ x, w (singularHomologyMap 1 (subtypeInclusion U) x) = 0 := fun x ↦ by
      let k₁ : C(U, S.surface.carrier) :=
        ⟨fun y ↦ Sum.elim id (fun _ ↦ d 0) (c₀ y.1),
          (continuous_id.sumElim continuous_const).comp
            (c₀.continuous.comp continuous_subtype_val)⟩
      have hk₁ : ∀ y : U, (y.1).1 = Sum.inl (k₁ y) := fun y ↦ by
        obtain ⟨a, ha⟩ := y.2
        show c₀ y.1 = Sum.inl (Sum.elim id _ (c₀ y.1))
        rw [← ha]
        rfl
      obtain ⟨q₁, hq₁, hq₁v, hmap⟩ := DecoratedSurface.exists_map_omega_inl
        (subtypeInclusion U) (mapsTo_empty _ _) k₁ hk₁
      let jS : C(S.Punctured, ↥T.imageᶜ) := j.comp ⟨fun y ↦ ⟨Sum.inl y.1, fun hm ↦
        y.2 ((S.mem_range_sumPoint (gradingSphere r k) (x := Sum.inl y.1)).1 hm)⟩,
        (continuous_inl.comp continuous_subtype_val).subtype_mk _⟩
      show η (singularHomologyMap 1 j _) - _ = 0
      rw [← singularHomologyMap_comp, ← RelativeCohomologyOne.toHomologyHom_map _
        (mapsTo_empty _ _),
        hmap,
        RelativeCohomologyOne.toHomologyHom_map,
        show j.comp (subtypeInclusion U) = jS.comp q₁ from ContinuousMap.ext fun y ↦
          congrArg j (Subtype.ext ((hk₁ y).trans (congrArg Sum.inl (hq₁v y).symm))),
        singularHomologyMap_comp,
        h.class_surfaceParam F₀ key hF₀ jS (fun y ↦ hj _), sub_self]
    have hwV : ∀ x, w (singularHomologyMap 1 (subtypeInclusion V) x) = 0 := fun x ↦ by
      let k₁ : C(V, UnitSphere 2) :=
        ⟨fun y ↦ Sum.elim (fun _ ↦ southPole) id (c₀ y.1),
          (continuous_const.sumElim continuous_id).comp
            (c₀.continuous.comp continuous_subtype_val)⟩
      have hk₁ : ∀ y : V, (y.1).1 = Sum.inr (k₁ y) := fun y ↦ by
        obtain ⟨a, ha⟩ := y.2
        show c₀ y.1 = Sum.inr (Sum.elim _ id (c₀ y.1))
        rw [← ha]
        rfl
      obtain ⟨q₁, hq₁, hq₁v, hmap⟩ := DecoratedSurface.exists_map_omega_inr
        (S := S) (T := gradingSphere r k) (subtypeInclusion V) (mapsTo_empty _ _) k₁ hk₁
      let jS : C((gradingSphere r k).Punctured, ↥T.imageᶜ) := j.comp ⟨fun y ↦ ⟨Sum.inr y.1,
        fun hm ↦ y.2 ((S.mem_range_sumPoint (gradingSphere r k) (x := Sum.inr y.1)).1 hm)⟩,
        (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩
      show η (singularHomologyMap 1 j _) - _ = 0
      rw [← singularHomologyMap_comp, ← RelativeCohomologyOne.toHomologyHom_map _
        (mapsTo_empty _ _),
        hmap,
        RelativeCohomologyOne.toHomologyHom_map,
        show j.comp (subtypeInclusion V) = jS.comp q₁ from ContinuousMap.ext fun y ↦
          congrArg j (Subtype.ext ((hk₁ y).trans (congrArg Sum.inr (hq₁v y).symm))),
        singularHomologyMap_comp,
        h.class_sphereParam F₀ key hF₀ jS (fun y ↦ hj _), sub_self]
    let s : C((S.disjointUnion (gradingSphere r k)).Punctured, ↥(U ∪ V)) :=
      ⟨fun y ↦ ⟨y, hcov y⟩, continuous_id.subtype_mk _⟩
    have hs : (subtypeInclusion (U ∪ V)).comp s = ContinuousMap.id _ := rfl
    rw [← show singularHomologyMap 1 (ContinuousMap.id _) z = z by
      rw [singularHomologyMap_id],
      ← hs, singularHomologyMap_comp]
    exact map_subtypeInclusion_union_eq_zero hU hV hdisj w hwU hwV _
  exact ⟨⟨N, T, hT, η⟩, σ, ψ, F, hgl.connectedSpace, hasTubeFramings_boxKnot hΦ hinj, hgl, hread,
    hcou, hstr, hsgn, fun y hy ↦ hSout y hy,
    { contMDiff_fun := hF
      contMDiff_param := hps
      injective_param := hpi
      injective_differential := hpd
      range_param := hpr
      differential_ne_zero := hpn
      outward := hpo
      image_inter := hinter
      coupon_ne_zero := hcoupon
      crossing := hcross
      isCompatible := hcomp
      omega_param := homega
      admissible := fun x hx ↦ .inl (hadm x hx) }⟩

end Canon.SphereHandle

end
