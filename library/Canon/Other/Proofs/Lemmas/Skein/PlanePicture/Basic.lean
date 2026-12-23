import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.AmbientExtension
import Canon.Other.Proofs.Lemmas.Skein.FramingParity.LiftedLink
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Ambient
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Pictures in a vertical plane of space

A set of points of the complex line gives framed points of the plane spanned by the first and the
third coordinate, framed by the normal of this plane. A motion of the plane lifts to an ambient
isotopy of space that carries these framed points along exactly and fixes every framed point over
the part of the plane where it rests, so moving curves in the picture keeps the isotopy class of
a framed link, whatever the rest of the link is. Turning the framing by half a turn keeps it too.

## Main results

* `Canon.Skein.PlanePicture.exists_isIsotopic_picture`: curves moved in the picture;
* `Canon.Skein.PlanePicture.exists_isIsotopic_reframe`: framings changed along a segment;
* `Canon.Skein.PlanePicture.exists_isIsotopic_neg`: all framings reversed.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology Matrix

namespace Canon.Skein.PlanePicture

open FrameParity

/-- The normal of the picture plane. -/
def normal : E3 := EuclideanSpace.single 1 1

/-- The point of space over a point of the picture. -/
def spacePoint (w : ℂ) : E3 := !₂[w.re, 0, w.im]

/-- The point of the picture under a point of space. -/
def shadow (p : E3) : ℂ := ⟨p 0, p 2⟩

/-- The framed point of space over a point of the picture. -/
def framedPoint (w : ℂ) : TangentBundle (𝓡 3) E3 := ⟨spacePoint w, normal⟩

@[simp] lemma shadow_spacePoint (w : ℂ) : shadow (spacePoint w) = w := by
  apply Complex.ext <;> simp [shadow, spacePoint]

@[simp] lemma proj_framedPoint (w : ℂ) : (framedPoint w).proj = spacePoint w := rfl

lemma contDiff_shadow : ContDiff ℝ ∞ shadow := by
  refine (Complex.equivRealProdCLM.symm.contDiff.comp (f := fun p : E3 => (p 0, p 2)) ?_)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

lemma continuous_shadow : Continuous shadow := contDiff_shadow.continuous

/-- A map of the picture as a map of space that keeps the coordinate along the normal. -/
def lift (f : ℂ → ℂ) (p : E3) : E3 := !₂[(f (shadow p)).re, p 1, (f (shadow p)).im]

@[simp] lemma shadow_lift (f : ℂ → ℂ) (p : E3) : shadow (lift f p) = f (shadow p) := by
  apply Complex.ext <;> simp [shadow, lift]

lemma lift_spacePoint (f : ℂ → ℂ) (w : ℂ) : lift f (spacePoint w) = spacePoint (f w) := by
  simp [lift, spacePoint, shadow]

lemma lift_lift (f g : ℂ → ℂ) (p : E3) : lift f (lift g p) = lift (f ∘ g) p := by
  simp [lift, shadow]

lemma lift_of_apply_eq {f : ℂ → ℂ} {p : E3} (h : f (shadow p) = shadow p) : lift f p = p := by
  ext k
  simp only [lift, h]
  fin_cases k <;> simp [shadow]

lemma contDiff_lift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℂ → ℂ}
    (hf : ContDiff ℝ ∞ (uncurry f)) : ContDiff ℝ ∞ fun q : X × E3 => lift (f q.1) q.2 := by
  refine contDiff_piLp' 2 fun k => ?_
  have h : ContDiff ℝ ∞ fun q : X × E3 => f q.1 (shadow q.2) :=
    hf.comp (contDiff_fst.prodMk (contDiff_shadow.comp contDiff_snd))
  fin_cases k <;> simp [lift]
  · exact Complex.reCLM.contDiff.comp h
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp h

/-- A motion of the picture as an ambient isotopy of space. -/
def liftIsotopy (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) : AmbientIsotopy where
  toFun s := lift (T.toFun s)
  invFun s := lift (T.invFun s)
  smooth := contDiff_lift (f := T.toFun) (by
    have h := T.contMDiff_toFun
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h)
  smooth_inv := contDiff_lift (f := T.invFun) (by
    have h := T.contMDiff_invFun
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h)
  left_inv s p := by rw [lift_lift]; exact lift_of_apply_eq (T.left_inv s _)
  right_inv s p := by rw [lift_lift]; exact lift_of_apply_eq (T.right_inv s _)
  map_zero p := lift_of_apply_eq (T.zero _)

@[simp] lemma liftIsotopy_toFun (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (s : ℝ) (p : E3) :
    (liftIsotopy T).toFun s p = lift (T.toFun s) p := rfl

/-- The lifted motion carries framed points of the picture along exactly. -/
lemma push_liftIsotopy_framedPoint (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (w : ℂ) :
    SpaceBracket.push (liftIsotopy T) (framedPoint w) = framedPoint (T.toFun 1 w) := by
  refine TotalSpace.ext (lift_spacePoint _ w) (heq_of_eq ?_)
  show (mfderiv (𝓡 3) (𝓡 3) ((liftIsotopy T).toFun 1) (spacePoint w) normal : E3) = normal
  rw [mfderiv_eq_fderiv]
  have h1 : HasDerivAt (fun t : ℝ => spacePoint w + t • normal) normal 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const normal).const_add (spacePoint w)
  have h2 := (((liftIsotopy T).contDiff_toFun 1).differentiable (by simp)
    (spacePoint w + (0 : ℝ) • normal)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : (fun t : ℝ => (liftIsotopy T).toFun 1 (spacePoint w + t • normal)) =
      fun t => spacePoint (T.toFun 1 w) + t • normal := by
    funext t
    have e : shadow (spacePoint w + t • normal) = w := by
      apply Complex.ext <;> simp [shadow, spacePoint, normal]
    ext k
    fin_cases k <;> simp [lift, e] <;> simp [spacePoint, normal]
  have h4 : HasDerivAt (fun t : ℝ => spacePoint (T.toFun 1 w) + t • normal) normal 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const normal).const_add (spacePoint (T.toFun 1 w))
  rw [zero_smul, add_zero] at h2
  rw [comp_def, h3] at h2
  exact h2.unique h4

/-- The lifted motion fixes every framed point over the part of the picture where it rests. -/
lemma push_liftIsotopy_of_notMem {T : LinkMotion 𝓘(ℝ, ℂ) ℂ} {K : Set ℂ} (hK : IsClosed K)
    (hT : ∀ s, ∀ x ∉ K, T.toFun s x = x) {p : TangentBundle (𝓡 3) E3}
    (hp : shadow p.proj ∉ K) : SpaceBracket.push (liftIsotopy T) p = p := by
  have he : (liftIsotopy T).toFun 1 =ᶠ[𝓝 p.proj] id := by
    filter_upwards [(hK.isOpen_compl.preimage continuous_shadow).mem_nhds hp] with x hx
    exact lift_of_apply_eq (hT 1 _ hx)
  refine TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
  show (mfderiv (𝓡 3) (𝓡 3) ((liftIsotopy T).toFun 1) p.proj p.2 : E3) = p.2
  rw [he.mfderiv_eq, mfderiv_id]
  rfl

/-- A motion of the picture moves a link by isotopy, the rest staying put. -/
theorem exists_isIsotopic_motion (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) {K : Set ℂ} (hK : IsClosed K)
    (hT : ∀ s, ∀ x ∉ K, T.toFun s x = x) {R : Set (TangentBundle (𝓡 3) E3)} {S : Set ℂ}
    {L : FramedLink (𝓡 3) E3} (hR : ∀ p ∈ R, shadow p.proj ∉ K)
    (hL : L.support = R ∪ framedPoint '' S) :
    ∃ L' : FramedLink (𝓡 3) E3, L'.support = R ∪ framedPoint '' (T.toFun 1 '' S) ∧
      L.IsIsotopic L' := by
  refine ⟨_, ?_, SpaceBracket.isIsotopic_moved (liftIsotopy T) L⟩
  rw [SpaceBracket.support_moved, hL, image_union, image_image, image_image]
  congr 1
  · exact (image_congr fun p hp => push_liftIsotopy_of_notMem hK hT (hR p hp)).trans (image_id' R)
  · exact image_congr fun w _ => push_liftIsotopy_framedPoint T w

/-- **Curves moved in a picture.** If a family of curves and lines of the picture moves only in a
compact set over which the rest of a link has no point, the end is isotopic to the beginning.
Only the part in a window around that set need belong to the link. -/
theorem exists_isIsotopic_picture {ι : Type*} [Finite ι] {per : ι → ℝ} {c : ι → ℝ → ℝ → ℂ}
    (hc : ∀ i, ContDiff ℝ ∞ (uncurry (c i))) (hsys : ∀ u, IsCurveSystem per fun i => c i u)
    {K₀ K V : Set ℂ} (hK₀ : IsClosed K₀) (hK : IsCompact K) (hsub : K₀ ⊆ interior K)
    (hKV : K ⊆ V) (hmove : ∀ i u v t, c i u t ∉ K₀ → c i v t = c i u t) (u v : ℝ)
    {R : Set (TangentBundle (𝓡 3) E3)} {L : FramedLink (𝓡 3) E3}
    (hR : ∀ p ∈ R, shadow p.proj ∉ K)
    (hL : L.support = R ∪ framedPoint '' ((⋃ i, range (c i u)) ∩ V)) :
    ∃ L' : FramedLink (𝓡 3) E3,
      L'.support = R ∪ framedPoint '' ((⋃ i, range (c i v)) ∩ V) ∧ L.IsIsotopic L' := by
  obtain ⟨T, hT, hTc⟩ := IsCurveSystem.exists_motion hc hsys hK₀ hK hsub hmove u v
  obtain ⟨L', hL', h⟩ := exists_isIsotopic_motion T hK.isClosed hT hR hL
  refine ⟨L', hL'.trans (congrArg (fun X => R ∪ framedPoint '' X) ?_), h⟩
  have hinj : Injective (T.toFun 1) := LeftInverse.injective (T.left_inv 1)
  have hV : T.toFun 1 '' V = V := by
    refine Subset.antisymm ?_ fun x hx => ⟨T.invFun 1 x, ?_, T.right_inv 1 x⟩
    · rintro _ ⟨x, hx, rfl⟩
      by_cases h : x ∈ K
      · by_contra hn
        have := hinj (hT 1 _ fun hk => hn (hKV hk))
        exact hn (by rw [this]; exact hx)
      · rw [hT 1 x h]; exact hx
    · by_contra hn
      have h1 := T.right_inv 1 x
      rw [hT 1 _ fun hk => hn (hKV hk)] at h1
      exact hn (h1.symm ▸ hx)
  rw [image_inter hinj, hV, image_iUnion]
  congr 1
  refine iUnion_congr fun i => ?_
  rw [← range_comp]
  exact congrArg range (funext fun t => hTc i t)

/-- Framings that are joined to others by segments free of tangent vectors give isotopic
links. -/
theorem exists_isIsotopic_reframe (L : FramedLink (𝓡 3) E3) {V : TangentBundle (𝓡 3) E3 → E3}
    (hV : ContDiff ℝ ∞ fun q : E3 × E3 => V ⟨q.1, q.2⟩)
    (hi : ∀ i t, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![tangent L i t, (1 - s) • framing L i t + s • V (L.band i t)]) :
    ∃ L' : FramedLink (𝓡 3) E3,
      L'.support = (fun p => (⟨p.proj, V p⟩ : TangentBundle (𝓡 3) E3)) '' L.support ∧
      L.IsIsotopic L' := by
  let σ := Real.smoothTransition
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle (𝓡 3) E3 := fun i q =>
    ⟨L.curve i q.2, (1 - σ q.1) • framing L i q.2 + σ q.1 • V (L.band i q.2)⟩
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (Φ i) := fun i => by
    have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hc := (contDiff_curve L i).comp (contDiff_snd (E := ℝ) (F := ℝ))
    have hf := (contDiff_framing L i).comp (contDiff_snd (E := ℝ) (F := ℝ))
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
      (hc.prodMk (((contDiff_const.sub hσ).smul hf).add
        (hσ.smul (hV.comp (hc.prodMk hf))))).contMDiff
  have hb : ∀ s, IsFramedLinkBand fun i t => Φ i (s, t) := fun s =>
    ⟨fun i => (hΦ i).comp (contDiff_const.prodMk contDiff_id).contMDiff,
      fun i t => by
        simp only [Φ, periodic_framing L i t, L.isFramedLinkBand.periodic i t]
        exact congrArg (TotalSpace.mk · _) (L.periodic_curve i t),
      fun i j a b h => L.isFramedLinkBand.injective i j a b h,
      fun i t => by
        have e : (curveVelocity (𝓡 3) (fun u => (Φ i (s, u)).proj) t : E3) = tangent L i t :=
          curveVelocity_eq_deriv (L.curve i) t
        exact e ▸ hi i t (σ s) ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩⟩
  refine ⟨⟨L.numComponents, fun i t => Φ i (1, t), hb 1⟩, ?_, .rel _ _
    ⟨Equiv.refl _, fun _ => false, Φ, hΦ, hb, fun i t => ?_, fun i t => by simp⟩⟩
  · simp only [FramedLink.support, image_iUnion, ← range_comp]
    refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
    simp [Φ, σ, FramedLink.curve]
  · refine TotalSpace.ext rfl (heq_of_eq ?_)
    show (1 - σ 0) • framing L i t + σ 0 • V (L.band i t) = framing L i t
    simp [σ]

/-- Reversing all framings gives an isotopic link. -/
theorem exists_isIsotopic_neg (L : FramedLink (𝓡 3) E3) :
    ∃ L' : FramedLink (𝓡 3) E3,
      L'.support = (fun p => (⟨p.proj, -p.2⟩ : TangentBundle (𝓡 3) E3)) '' L.support ∧
      L.IsIsotopic L' := by
  let u : Fin L.numComponents → ℝ → E3 := fun i t =>
    WithLp.toLp 2 ((framing L i t).ofLp ⨯₃ (tangent L i t).ofLp)
  have hu : ∀ i, ContDiff ℝ ∞ (u i) := fun i => by
    have h1 := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (contDiff_framing L i)
    have h2 := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (contDiff_tangent L i)
    refine contDiff_piLp' 2 fun k => ?_
    fin_cases k <;> simp [u, cross_apply]
    · exact ((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))
    · exact ((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))
    · exact ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))
  let θ : ℝ → ℝ := fun s => Real.pi * Real.smoothTransition s
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle (𝓡 3) E3 := fun i q =>
    ⟨L.curve i q.2, Real.cos (θ q.1) • framing L i q.2 + Real.sin (θ q.1) • u i q.2⟩
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (Φ i) := fun i => by
    have hθ : ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 :=
      contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)
    have hc := (contDiff_curve L i).comp (contDiff_snd (E := ℝ) (F := ℝ))
    have hf := (contDiff_framing L i).comp (contDiff_snd (E := ℝ) (F := ℝ))
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
      (hc.prodMk ((hθ.cos.smul hf).add
        (hθ.sin.smul ((hu i).comp contDiff_snd)))).contMDiff
  have htp : ∀ i t, tangent L i (t + 1) = tangent L i t := fun i t => by
    rw [tangent, tangent, ← deriv_comp_add_const]
    exact congrArg (deriv · t) (funext (L.periodic_curve i))
  have hb : ∀ s, IsFramedLinkBand fun i t => Φ i (s, t) := fun s =>
    ⟨fun i => (hΦ i).comp (contDiff_const.prodMk contDiff_id).contMDiff,
      fun i t => by
        simp only [Φ, u, periodic_framing L i t, htp]
        exact congrArg (TotalSpace.mk · _) (L.periodic_curve i t),
      fun i j a b h => L.isFramedLinkBand.injective i j a b h, fun i t => by
        have e : (curveVelocity (𝓡 3) (fun w => (Φ i (s, w)).proj) t : E3) = tangent L i t :=
          curveVelocity_eq_deriv (L.curve i) t
        refine e ▸ LinearIndependent.pair_iff.2 fun a b hab => ?_
        have hli := independent_framing L i t
        set f : Fin 3 → ℝ := (framing L i t).ofLp
        set d : Fin 3 → ℝ := (tangent L i t).ofLp
        have hn : f ⨯₃ d ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.2
          (LinearIndependent.pair_iff.2 fun x y hxy => LinearIndependent.pair_iff.1 hli x y
            (WithLp.ofLp_injective 2 (by simpa [f, d] using hxy)))
        have h' : a • d + b • (Real.cos (θ s) • f + Real.sin (θ s) • f ⨯₃ d) = 0 := by
          have := congrArg WithLp.ofLp hab
          simp only [Φ, u] at this
          exact this
        have h1 := congrArg (fun v => (f ⨯₃ d) ⬝ᵥ v) h'
        simp [dot_cross_self, dot_self_cross, mul_comm,
          dotProduct_comm (f ⨯₃ d)] at h1
        have hbs : b * Real.sin (θ s) = 0 := by
          rcases h1 with h | h | h
          · simp [h]
          · simp [h]
          · exact absurd h hn
        have h2 : a • tangent L i t + (b * Real.cos (θ s)) • framing L i t = 0 := by
          have h3 : a • d + (b * Real.cos (θ s)) • f = 0 := by
            rwa [smul_add, smul_smul, smul_smul, hbs, zero_smul, add_zero] at h'
          exact WithLp.ofLp_injective 2 (by simpa [f, d] using h3)
        obtain ⟨hb', ha⟩ := LinearIndependent.pair_iff.1 hli _ _ ((add_comm _ _).trans h2)
        refine ⟨ha, ?_⟩
        by_contra hb0
        have hc := (mul_eq_zero.1 hb').resolve_left hb0
        have hs := (mul_eq_zero.1 hbs).resolve_left hb0
        simpa [hc, hs] using Real.sin_sq_add_cos_sq (θ s)⟩
  refine ⟨⟨L.numComponents, fun i t => Φ i (1, t), hb 1⟩, ?_, .rel _ _
    ⟨Equiv.refl _, fun _ => false, Φ, hΦ, hb, fun i t => ?_, fun i t => by simp⟩⟩
  · simp only [FramedLink.support, image_iUnion, ← range_comp]
    refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show Real.cos (θ 1) • framing L i t + Real.sin (θ 1) • u i t = -framing L i t
    simp [θ]
  · refine TotalSpace.ext rfl (heq_of_eq ?_)
    show Real.cos (θ 0) • framing L i t + Real.sin (θ 0) • u i t = framing L i t
    simp [θ]

end Canon.Skein.PlanePicture

end
