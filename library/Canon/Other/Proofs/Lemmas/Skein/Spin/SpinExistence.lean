import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Twist.Fields
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.SignTwist
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Skein.Spin.CircleThickening
import Canon.Other.Proofs.Lemmas.Skein.Spin.EmbeddingSign
import Canon.Other.Proofs.Lemmas.Skein.Spin.GraphSignHom
import Canon.Other.Proofs.Lemmas.Skein.Spin.TangentLoops

/-!
# A spin structure from a sign at `F × S¹`

A flip sign of framed links of `F × S¹` that trivial circles keep gives one of the thickened
surface, and the normalised graph sign of loops of vectors is a spin structure, whose values at
the velocities of simple closed curves are minus the signs of their flat lifts.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Function Module Bundle

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

omit [FiniteDimensional ℝ E] in
/-- The velocities of a simple closed curve are a smooth periodic loop of vectors. -/
lemma contMDiff_velocityLift (γ : SimpleClosedCurve I F) :
    ContMDiff 𝓘(ℝ) I.tangent ∞ (fun t => (γ.velocityLift t).1) ∧ Periodic γ.velocityLift 1 := by
  refine ⟨(γ.contMDiff_toFun.contMDiff_tangentMap (m := ∞) (by simp)).comp
    ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ)) (n := ∞)).comp
      (contDiff_id.prodMk (contDiff_const (c := (1 : ℝ)))).contMDiff), fun t => ?_⟩
  refine Subtype.ext (TotalSpace.ext (γ.periodic t) (heq_of_eq ?_))
  have h := curveVelocity_add_intCast (I := I) γ.contMDiff_toFun γ.periodic t 1
  exact (congrArg (fun x : ℝ => (mfderiv 𝓘(ℝ) I γ.toFun (t + x) (1 : ℝ) : E))
    Int.cast_one).symm.trans h

omit [FiniteDimensional ℝ E] in
/-- Two loops of vectors along one curve that are independent at every parameter represent the
same classes. -/
lemma loopRepresents_of_linearIndependent {v₀ : NonzeroTangent I F} {γ : ℝ → F}
    (hγ : Periodic γ 1) {V W : ℝ → NonzeroTangent I F}
    (hV : ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => (V t).1) (hVper : Periodic V 1)
    (hW : ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => (W t).1) (hWper : Periodic W 1)
    (hVp : ∀ t, (V t).1.proj = γ t) (hWp : ∀ t, (W t).1.proj = γ t)
    (hind : ∀ t, LinearIndependent ℝ (![(V t).1.2, (W t).1.2] : Fin 2 → E))
    {g : FundamentalGroup (NonzeroTangent I F) v₀} (hg : LoopRepresents V g) :
    LoopRepresents W g := by
  let a : ℝ → E := fun t => (V t).1.2
  let b : ℝ → E := fun t => (W t).1.2
  have ha : ∀ t, (V t).1 = atPoint I (γ t) (a t) := fun t =>
    TotalSpace.ext (hVp t) (heq_of_eq rfl)
  have hb : ∀ t, (W t).1 = atPoint I (γ t) (b t) := fun t =>
    TotalSpace.ext (hWp t) (heq_of_eq rfl)
  have hb' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun p : ℝ × ℝ => atPoint I (γ p.2) (b p.2) := by
    simpa only [← hb] using! hW.comp contDiff_snd.contMDiff
  have ha' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun p : ℝ × ℝ => atPoint I (γ p.2) (a p.2) := by
    simpa only [← ha] using! hV.comp contDiff_snd.contMDiff
  have hne : ∀ p : ℝ × ℝ,
      Real.cos (π / 2 * p.1) • a p.2 + Real.sin (π / 2 * p.1) • b p.2 ≠ 0 := fun p =>
    cos_smul_add_sin_smul_ne_zero (V := E) (hind p.2) _
  let K : C(ℝ × ℝ, NonzeroTangent I F) :=
    ⟨fun p => ⟨atPoint I (γ p.2) (Real.cos (π / 2 * p.1) • a p.2 + Real.sin (π / 2 * p.1) • b p.2),
        hne p⟩,
      (contMDiff_smul_add_smul (γ := fun p : ℝ × ℝ => γ p.2) ha' hb'
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).contMDiff
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).contMDiff).continuous.subtype_mk
          _⟩
  have hend₀ : (fun t => K (0, t)) = V := funext fun t => Subtype.ext (by
    show atPoint I (γ t) (Real.cos (π / 2 * 0) • a t + Real.sin (π / 2 * 0) • b t) = _
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    exact (ha t).symm)
  have hend₁ : (fun t => K (1, t)) = W := funext fun t => Subtype.ext (by
    show atPoint I (γ t) (Real.cos (π / 2 * 1) • a t + Real.sin (π / 2 * 1) • b t) = _
    simp only [mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul, zero_smul, zero_add]
    exact (hb t).symm)
  refine hend₁ ▸ LoopRepresents.of_homotopy (H := K) (fun s t => Subtype.ext ?_)
    (hend₀.symm ▸ hg)
  show atPoint I (γ (t + 1)) _ = atPoint I (γ t) _
  have e₁ : a (t + 1) = a t :=
    congrArg (fun w : NonzeroTangent I F => (w.1.2 : E)) (hVper t)
  have e₂ : b (t + 1) = b t :=
    congrArg (fun w : NonzeroTangent I F => (w.1.2 : E)) (hWper t)
  simp only [hγ t, e₁, e₂]

omit [FiniteDimensional ℝ E] in
/-- A round circle in a plane chart lifts to a trivial circle of the thickening. -/
theorem exists_flat_unknot {χ : ℝ × ℝ → F}
    (hχe : Topology.IsOpenEmbedding χ) (hχ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ χ)
    (hχb : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I χ q)) :
    ∃ (γ : SimpleClosedCurve I F) (φ : EuclideanSpace ℝ (Fin 3) → F × openUnitInterval),
      (∀ t, γ t = χ (Real.cos (2 * π * t) / 2, Real.sin (2 * π * t) / 2)) ∧
      ContMDiff (𝓡 3) (I.prod 𝓘(ℝ)) ∞ φ ∧ Injective φ ∧
      (∀ p, Injective (mfderiv (𝓡 3) (I.prod 𝓘(ℝ)) φ p)) ∧
      AgreesWith φ (FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)).support unknotModel
        γ.flatLift := by
  set c : ℝ → ℝ × ℝ := fun t => (Real.cos (2 * π * t) / 2, Real.sin (2 * π * t) / 2)
  have hc : ∀ t, HasDerivAt c (-π * Real.sin (2 * π * t), π * Real.cos (2 * π * t)) t := fun t => by
    have h : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    exact ((h.cos.div_const 2).hasFDerivAt.prodMk
      (h.sin.div_const 2).hasFDerivAt).hasDerivAt.congr_deriv (by ext <;> simp <;> ring)
  have hcs : ContDiff ℝ ∞ c := by fun_prop
  have hcinj : ∀ s t, c s = c t → ∃ n : ℤ, t = s + n := fun s t h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [c] at h1 h2
    obtain ⟨k, hk⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub (θ := 2 * π * t)
      (ψ := 2 * π * s)).1 (Real.Angle.cos_sin_inj (by linarith) (by linarith))
    exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩
  let γ : SimpleClosedCurve I F :=
    { toFun := χ ∘ c
      contMDiff_toFun := hχ.comp hcs.contMDiff
      periodic := fun t => congrArg χ (by simp [c, mul_add])
      injective_mod := fun s t h => hcinj s t (hχe.injective h)
      immersion := fun t h => by
        rw [mfderiv_comp t (hχ.mdifferentiableAt (by simp))
          (hc t).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv] at h
        have h0 : fderiv ℝ c t (1 : ℝ) = 0 :=
          (hχb _).1 (h.trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I χ (c t))).symm)
        rw [fderiv_apply_one_eq_deriv, (hc t).deriv] at h0
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
        simp [Real.pi_ne_zero] at h1 h2
        simpa [h1, h2] using Real.sin_sq_add_cos_sq (2 * π * t) }
  set H₂ : ℝ → ℝ := fun z => 1 / 2 + Torus.squashTail (2 * z) / 6
  have hmem : ∀ z, H₂ z ∈ openUnitInterval := fun z => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (Torus.squashTail_abs_lt (2 * z))
    exact ⟨by simp only [H₂]; linarith, by simp only [H₂]; linarith⟩
  have hH : ∀ z, HasDerivAt H₂ (deriv Torus.squashTail (2 * z) / 3) z := fun z =>
    ((((Torus.contDiff_squashTail.differentiable (by simp) _).hasDerivAt.comp z
      ((hasDerivAt_id' z).const_mul 2)).div_const 6).const_add (1 / 2)).congr_deriv (by ring)
  let η : ℝ → openUnitInterval := fun z => ⟨H₂ z, hmem z⟩
  have hη : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ η := (ContMDiff.subtypeVal_comp_iff openUnitInterval η).1
    (contDiff_const.add ((Torus.contDiff_squashTail.comp
      (contDiff_const.mul contDiff_id)).div_const _)).contMDiff
  have hηd : ∀ z (a : ℝ), mfderiv 𝓘(ℝ) 𝓘(ℝ) η z a = a * (deriv Torus.squashTail (2 * z) / 3) := by
    intro z a
    have h := mfderiv_comp z (g := (Subtype.val : openUnitInterval → ℝ)) (f := η)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hη.mdifferentiableAt (by simp))
    rw [Torus.differential_height] at h
    have h' : (mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val ∘ η) z a : ℝ) = mfderiv 𝓘(ℝ) 𝓘(ℝ) η z a :=
      DFunLike.congr_fun h a
    rw [← h', show Subtype.val ∘ η = H₂ from rfl, mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun (hH z).hasFDerivAt.fderiv a).trans (by simp)
  let π₁₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
  let φ : EuclideanSpace ℝ (Fin 3) → F × openUnitInterval := fun p => (χ (π₁₂ p), η (p 2))
  have hχ₁ : ContMDiff (𝓡 3) I ∞ fun p => χ (π₁₂ p) := hχ.comp π₁₂.contDiff.contMDiff
  have hη₂ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun p : EuclideanSpace ℝ (Fin 3) => η (p 2) :=
    hη.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff
  have hφd : ∀ p v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) (I.prod 𝓘(ℝ)) φ p v =
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I χ (π₁₂ p) (π₁₂ v),
        v 2 * (deriv Torus.squashTail (2 * p 2) / 3)) : E × ℝ) := by
    intro p v
    show mfderiv (𝓡 3) (I.prod 𝓘(ℝ))
      (fun p => ((χ ∘ π₁₂) p, (η ∘ EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p)) p v = _
    rw [mfderiv_prodMk (f := χ ∘ π₁₂) (g := η ∘ EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
        (hχ₁.mdifferentiableAt (by simp)) (hη₂.mdifferentiableAt (by simp)),
      mfderiv_comp p (hχ.mdifferentiableAt (by simp)) π₁₂.differentiableAt.mdifferentiableAt,
      mfderiv_comp p (hη.mdifferentiableAt (by simp))
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
    exact Prod.ext rfl (hηd _ _)
  refine ⟨γ, φ, fun t => rfl, hχ₁.prodMk hη₂, fun p p' h => ?_, fun p => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h1' := hχe.injective h1
    have h2' : p 2 = p' 2 := (strictMono_of_deriv_pos fun z => by
      rw [(hH z).deriv]
      have := Torus.deriv_squashTail_pos (2 * z)
      positivity).injective (congrArg Subtype.val h2)
    ext i
    fin_cases i
    · exact congrArg Prod.fst h1'
    · exact congrArg Prod.snd h1'
    · exact h2'
  · intro (v : EuclideanSpace ℝ (Fin 3)) (v' : EuclideanSpace ℝ (Fin 3)) h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (((hφd p v).symm.trans h).trans (hφd p v'))
    have h1' := (hχb _).1 h1
    have h2' : v 2 = v' 2 := mul_right_cancel₀
      (div_pos (Torus.deriv_squashTail_pos _) three_pos).ne' h2
    show @Eq (EuclideanSpace ℝ (Fin 3)) v v'
    ext i
    fin_cases i
    · exact congrArg Prod.fst h1'
    · exact congrArg Prod.snd h1'
    · exact h2'
  · simp [FramedLink.support, FramedLink.emptyLink]
  have hvert : ∀ p : EuclideanSpace ℝ (Fin 3), p 2 = 0 →
      tangentMap (𝓡 3) (I.prod 𝓘(ℝ)) φ ⟨p, vertical⟩ =
        (⟨(χ (π₁₂ p), middleHeight), ((0 : E), (1 : ℝ))⟩ :
          TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval)) := by
    intro p hp
    refine TotalSpace.ext (Prod.ext rfl (Subtype.ext ?_)) (heq_of_eq ?_)
    · show H₂ (p 2) = _
      simp [H₂, hp, middleHeight, Torus.squashTail]
    · refine (hφd p vertical).trans ?_
      have hz : π₁₂ vertical = 0 := by
        ext <;> simp [π₁₂, vertical]
      refine Prod.ext ((congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I χ (π₁₂ p)) hz).trans (map_zero _)) ?_
      show vertical 2 * (deriv Torus.squashTail (2 * p 2) / 3) = 1
      have h := (hasDerivAt_thinStrip_zero (l := 1) one_pos).deriv
      have h' : deriv (thinStrip 1) 0 = 1 / 3 * deriv Torus.squashTail 0 := by
        show deriv (fun y => 1 / 3 * Torus.squashTail (y / 1)) 0 = _
        simp [div_one]
      rw [h'] at h
      simp [vertical, hp]
      linarith
  rw [show (FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)).support = ∅ from
    Set.iUnion_eq_empty.2 fun i => i.elim0, Set.empty_union]
  have hsupp : γ.flatLift.support = Set.range γ.flatBand := by
    ext x
    simp [FramedLink.support, SimpleClosedCurve.flatLift]
  rw [hsupp]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨!₂[(c t).1, (c t).2, 0], ⟨⟨?_, by simp⟩, ?_⟩, ?_⟩
    · simp [c]
      linear_combination (1 / 4 : ℝ) * Real.sin_sq_add_cos_sq (2 * π * t)
    · intro i
      have h1 := Real.abs_cos_le_one (2 * π * t)
      have h2 := Real.abs_sin_le_one (2 * π * t)
      fin_cases i <;> simp [c, abs_div] <;> linarith
    · refine (hvert _ (by simp)).trans ?_
      simp [π₁₂, γ, SimpleClosedCurve.flatBand, equivTangentBundleProd, c]
      rfl
  · rintro ⟨p, ⟨⟨hp, hp2⟩, -⟩, rfl⟩
    have hn : ‖(⟨2 * p 0, 2 * p 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, show (2 * p 0) ^ 2 + (2 * p 1) ^ 2 = 1 by linarith,
        Real.sqrt_one]
    set z : ℂ := ⟨2 * p 0, 2 * p 1⟩
    have hz : z ≠ 0 := fun h => by simp [h] at hn
    refine ⟨Complex.arg z / (2 * π), ?_⟩
    refine Eq.trans ?_ (hvert p hp2).symm
    have h2π : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
    have hc' : c (Complex.arg z / (2 * π)) = π₁₂ p := by
      simp [c, π₁₂, h2π, Complex.cos_arg hz, Complex.sin_arg, hn]
      simp [z]
    exact congrArg (fun q : ℝ × ℝ => (⟨(χ q, middleHeight), ((0 : E), (1 : ℝ))⟩ :
      TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval))) hc'

variable [BoundarylessManifold I F] [T2Space F] [PathConnectedSpace F]
  {o' : ManifoldOrientation (I.prod (𝓡 1)) (F × Circle)}
  {ε : FramedLink (I.prod (𝓡 1)) (F × Circle) → ℤˣ}

omit [PathConnectedSpace F] in
/-- A flip sign at `F × S¹` takes on a flat simple curve minus the normalised graph sign of its
velocities. -/
theorem flipSign_flatLift (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    {v₀ : NonzeroTangent I F}
    (hε : IsFlipSign o' ε) {q : FundamentalGroup (NonzeroTangent I F) v₀ → ℤˣ}
    (hq : ∀ (g) (u : ℝ → NonzeroTangent I F) (hu : IsHorizontalKnot (fun t => (u t).1) id),
      LoopRepresents u g → ε hu.knot = q g)
    (γ : SimpleClosedCurve I F) {g : FundamentalGroup (NonzeroTangent I F) v₀}
    (hg : LoopRepresents γ.velocityLift g) :
    ε (γ.flatLift.map contMDiff_circlePush injective_circlePush injective_mfderiv_circlePush) =
      -(q g * q 1) := by
  obtain ⟨W, hW, hper, hproj, hind⟩ := exists_transverse_field hE o γ.contMDiff_toFun γ.periodic
    fun t => γ.velocityLift t |>.2
  let W' : ℝ → NonzeroTangent I F := fun t => ⟨W t, (hind t).ne_zero 1⟩
  have hper' : Periodic W' 1 := fun t => Subtype.ext (hper t)
  obtain ⟨hv, hvper⟩ := contMDiff_velocityLift γ
  rw [hε.isotopic (isIsotopic_circlePush_flatLift γ hW hper hproj hind)]
  exact flipSign_transverse hE hε hq γ (W := W') hW hper' hproj hind
    (loopRepresents_of_linearIndependent γ.periodic hv hvper (W := W') hW hper' (fun _ => rfl)
      hproj hind hg)

/-- The normalised graph sign of a flip sign at `F × S¹` that trivial circles keep is a spin
structure. -/
theorem exists_spinStructure_graphSign (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    {v₀ : NonzeroTangent I F} (hε : IsFlipSign o' ε)
    (hcirc : ∀ L L', IsTrivialCircleExtension o' L L' → ε L' = ε L)
    {q : FundamentalGroup (NonzeroTangent I F) v₀ → ℤˣ}
    (hq : ∀ (g) (u : ℝ → NonzeroTangent I F) (hu : IsHorizontalKnot (fun t => (u t).1) id),
      LoopRepresents u g → ε hu.knot = q g) :
    ∃ σ : SpinStructure v₀, ∀ g, σ.sign g = q g * q 1 := by
  have hE3 : finrank ℝ (E × EuclideanSpace ℝ (Fin 1)) = 3 := by simp [hE]
  have := NonzeroTangent.pathConnectedSpace (I := I) (F := F) (by rw [hE]; norm_num)
  let σ : FundamentalGroup (NonzeroTangent I F) v₀ →* ℤˣ :=
    MonoidHom.mk' (fun g => q g * q 1) (graphSign_mul hE hε hq)
  let ε' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) → ℤˣ := fun L =>
    ε (L.map contMDiff_circlePush injective_circlePush injective_mfderiv_circlePush)
  have hε' : IsFlipSign (thickeningOrientation o) ε' := hε.comap hE3 _ _ _
  have hcirc' : ∀ L L', IsTrivialCircleExtension (thickeningOrientation o) L L' → ε' L' = ε' L :=
    comap_trivialCircle hcirc hE3 _ _ _
  refine ⟨⟨hE.le, ⟨o⟩, ‹_›, σ, fun w hw g hg => ?_⟩, fun _ => rfl⟩
  refine (Int.units_eq_one_or (σ g)).resolve_left fun h1 => ?_
  obtain ⟨χ, hχe, hχ, hχb, -, -⟩ := exists_plane (I := I) hE v₀.1.proj
  obtain ⟨γ, φ, hγ, hφ, hφi, hφd, hag⟩ := exists_flat_unknot hχe hχ hχb
  obtain ⟨g', hg'⟩ := γ.exists_loopRepresents_velocityLift (v₀ := v₀)
  have hε1 : ε' γ.flatLift = 1 :=
    (eq_of_agreesWith_unknot (o := thickeningOrientation o) hcirc' (by simp [hE]) hφ hφi hφd
      hag).trans (SkeinAlgebra.flipSign_empty hε')
  have hnull : FundamentalGroup.map (NonzeroTangent.proj I F) v₀ g' = 1 := by
    have h := TwicePuncturedDisc.loopRepresents_map (NonzeroTangent.proj I F) rfl hg'
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at h
    let c : ℝ → ℝ × ℝ := fun t => (Real.cos (2 * π * t) / 2, Real.sin (2 * π * t) / 2)
    let G : C(ℝ × ℝ, F) := ⟨fun p => χ ((1 - p.1) • c p.2), hχ.continuous.comp (by fun_prop)⟩
    have e₀ : (fun t => G (0, t)) = (NonzeroTangent.proj I F) ∘ γ.velocityLift :=
      funext fun t => by
        show χ ((1 - 0 : ℝ) • c t) = γ t
        simpa [c] using (hγ t).symm
    have hc1 := LoopRepresents.of_homotopy (H := G)
      (fun s t => by simp [G, c, mul_add]) (e₀.symm ▸ h)
    have e₁ : (fun t => G (1, t)) = fun _ => χ 0 := funext fun t => by simp [G]
    obtain ⟨ℓ, p, hℓ, hgp⟩ := e₁ ▸ hc1
    have hrefl : ℓ = Path.refl _ := Path.ext (funext hℓ)
    refine hgp.trans ?_
    show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.refl _
    simp [hrefl, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  have hone := NonzeroTangent.eq_one_of_map_proj_eq_one v₀ w hw hE σ (fun g₂ hg₂ => by
    obtain ⟨u, hu⟩ := isConj_iff.1 (hg.isConj hg₂)
    rw [← hu, map_mul, map_mul, map_inv, h1, mul_one, mul_inv_cancel]) hnull
  have := (show ε' γ.flatLift = -σ g' from flipSign_flatLift hE o hε hq γ hg').symm.trans hε1
  rw [hone] at this
  exact absurd this (by decide)

/-- **Spin structures from a sign.** A flip sign at `F × S¹` that trivial circles keep gives one
at the thickened surface and a spin structure with minus its values at flat simple curves. -/
theorem exists_flipSign_spinStructure (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (v₀ : NonzeroTangent I F) (hε : IsFlipSign o' ε)
    (hcirc : ∀ L L', IsTrivialCircleExtension o' L L' → ε L' = ε L) :
    ∃ ε' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) → ℤˣ,
      IsFlipSign (thickeningOrientation o) ε' ∧
      (∀ L L', IsTrivialCircleExtension (thickeningOrientation o) L L' → ε' L' = ε' L) ∧
      ∃ σ₀ : SpinStructure v₀,
        ∀ (γ : SimpleClosedCurve I F) (g : FundamentalGroup (NonzeroTangent I F) v₀),
          LoopRepresents γ.velocityLift g → ε' γ.flatLift = -σ₀.sign g := by
  have hE3 : finrank ℝ (E × EuclideanSpace ℝ (Fin 1)) = 3 := by simp [hE]
  obtain ⟨q, hq⟩ := exists_graphSign (v₀ := v₀) ε hε.isotopic
  obtain ⟨σ, hσ⟩ := exists_spinStructure_graphSign hE o hε hcirc hq
  exact ⟨fun L => ε (L.map contMDiff_circlePush injective_circlePush injective_mfderiv_circlePush),
    hε.comap hE3 _ _ _, comap_trivialCircle hcirc hE3 _ _ _, σ, fun γ g hg => by
      rw [hσ]; exact flipSign_flatLift hE o hε hq γ hg⟩

end Canon.Skein

end
