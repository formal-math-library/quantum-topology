import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.CrossingTransition
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnTransport

/-!
# The parity of the half turns of a closed band

Over a window the fibre has a direction, that of the third coordinate, so the angle of a framing
against it is defined without doubling. Hence whether a closed band makes an even or odd number of
half turns is read from the changes of this direction between windows covering its shadow, and
these depend on the shadow alone.
-/

noncomputable section

open Bundle Filter Function Module Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- A lift of the doubled angle of a nonzero vector turns the vector. -/
lemma exp_pi_mul_angleChange_doubledAngle {z : ℝ → ℂ} {a b : ℝ}
    (hz : ContinuousOn z (uIcc a b)) (h0 : ∀ t ∈ uIcc a b, z t ≠ 0) :
    (Circle.exp (Real.pi * angleChange (fun t => doubledAngle (z t)) a b) : ℂ) * (z a / ‖z a‖) =
      z b / ‖z b‖ := by
  classical
  let g : ℝ → Circle := fun t =>
    if h : z t ≠ 0 then ⟨z t / ‖z t‖, by simp [Submonoid.unitSphere, h]⟩ else 1
  have hg : ∀ t ∈ uIcc a b, (g t : ℂ) = z t / ‖z t‖ := fun t ht => by simp [g, h0 t ht]
  have hgc : ContinuousOn g (uIcc a b) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2 ((hz.div
      (Complex.continuous_ofReal.comp_continuousOn hz.norm)
      fun t ht => by simpa using h0 t ht).congr hg)
  obtain ⟨θ, hθ, hl⟩ := exists_circleLift hgc
  have h2 : ∀ t ∈ uIcc a b, Circle.exp (2 * θ t) = doubledAngle (z t) := fun t ht => by
    refine Subtype.ext ?_
    rw [two_mul, Circle.exp_add, Circle.coe_mul, hl t ht, hg t ht, coe_doubledAngle (h0 t ht), sq]
  rw [angleChange_eq (θ := fun t => 2 * θ t) (continuous_const.mul hθ).continuousOn h2,
    ← hg a left_mem_uIcc, ← hg b right_mem_uIcc, ← hl a left_mem_uIcc, ← hl b right_mem_uIcc,
    ← Circle.coe_mul, ← Circle.exp_add]
  congr 2
  field_simp
  ring

/-- Equal phases of two whole numbers of half turns mean equal parity. -/
lemma even_sub_of_exp_pi_eq {m n : ℤ}
    (h : Circle.exp (Real.pi * m) = Circle.exp (Real.pi * n)) : Even (m - n) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have : ((m - n : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
    push_cast
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  exact ⟨k, by rw [Int.cast_inj.1 this]; ring⟩

end Canon.Skein

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FibreWindow

/-- How the third axis of the first window stretches in the coordinates of the second. -/
def stretch (W U : FibreWindow I o p) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ (W.spaceChange U) q Skein.vertical 2

/-- Whether the upward directions of two windows agree over a point of the surface. -/
def fibreSign (W U : FibreWindow I o p) (y : F) : ℝ :=
  if 0 < W.stretch U !₂[(invFun W.base y).1, (invFun W.base y).2, 0] then 1 else -1

/-- The vector, up to positive factors, whose angle is that of the framing against the upward
direction of the window. -/
def bandVector (W : FibreWindow I o p) (w : Skein.TurnForms o) (P : ℝ → TangentBundle J M)
    (t : ℝ) : ℂ :=
  w.turnVector (P t).proj (curveVelocity J (fun u => (P u).proj) t) (P t).2
    (differential (𝓡 3) J W.space (invFun W.space (P t).proj) Skein.vertical)

variable (W U : FibreWindow I o p) (hp : Skein.IsLineFibred I J p) {w : Skein.TurnForms o}
  {P : ℝ → TangentBundle J M} {t : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
include hp in
/-- The third axis of a window runs along the fibres. -/
lemma differential_axis (q : EuclideanSpace ℝ (Fin 3)) :
    differential J I p (W.space q) (differential (𝓡 3) J W.space q Skein.vertical) = 0 := by
  rw [W.differential_space hp, differential, mfderiv_eq_fderiv]
  have h : fderiv ℝ planeProj q Skein.vertical = 0 := by
    rw [show planeProj = ⇑((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) from rfl, ContinuousLinearMap.fderiv]
    simp [Skein.vertical]
  rw [h]
  exact map_zero _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The third axis of a window is not null. -/
lemma differential_axis_ne_zero (q : EuclideanSpace ℝ (Fin 3)) :
    differential (𝓡 3) J W.space q Skein.vertical ≠ 0 := fun h => by
  have : (Skein.vertical : EuclideanSpace ℝ (Fin 3)) = 0 :=
    (W.isPositiveEmbedding.bijective_mfderiv q).1 (h.trans (map_zero _).symm)
  simpa [Skein.vertical] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) this

include hp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Over two windows the third axes differ by the stretch. -/
lemma differential_axis_change {q : EuclideanSpace ℝ (Fin 3)}
    (h : W.base (planeProj q) ∈ range U.base) :
    differential (𝓡 3) J W.space q Skein.vertical =
      W.stretch U q • differential (𝓡 3) J U.space (W.spaceChange U q) Skein.vertical := by
  have hev : U.space ∘ W.spaceChange U =ᶠ[𝓝 q] W.space :=
    (W.isPositiveEmbedding.1.continuous.continuousAt.eventually_mem
      (U.isPositiveEmbedding.1.isOpen_range.mem_nhds ⟨_, space_spaceChange h⟩)).mono
      fun x hx => invFun_eq hx
  have hd : differential (𝓡 3) J W.space q Skein.vertical =
      differential (𝓡 3) J U.space (W.spaceChange U q)
        (fderiv ℝ (W.spaceChange U) q Skein.vertical) := by
    show mfderiv (𝓡 3) J W.space q Skein.vertical = _
    rw [← hev.mfderiv_eq, mfderiv_comp q (U.isPositiveEmbedding.2.1.mdifferentiable (by simp) _)
      ((contDiffAt_spaceChange h).contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  set d := fderiv ℝ (W.spaceChange U) q Skein.vertical
  have h0 : mfderiv 𝓘(ℝ, ℝ × ℝ) I U.base (planeProj (W.spaceChange U q))
      (differential (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj (W.spaceChange U q) d) = 0 := by
    rw [← U.differential_space hp, ← hd]
    have he := W.differential_axis hp q
    rw [← space_spaceChange h] at he
    exact he
  have h1 : planeProj d = 0 := by
    have := (U.isSurfaceWindow.2.2 _).2 (h0.trans (map_zero _).symm)
    rw [differential, mfderiv_eq_fderiv, show planeProj = ⇑((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) from rfl,
      ContinuousLinearMap.fderiv] at this
    exact this
  have h2 : d = d 2 • Skein.vertical := by
    simp only [planeProj, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h1
    ext i
    fin_cases i <;> simp [h1.1, h1.2, Skein.vertical]
  rw [hd, h2, map_smul]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The stretch between windows is not zero where both are defined. -/
lemma stretch_ne_zero {q : EuclideanSpace ℝ (Fin 3)} (h : W.base (planeProj q) ∈ range U.base) :
    W.stretch U q ≠ 0 := fun h0 => W.differential_axis_ne_zero q (by
  rw [W.differential_axis_change U hp h, h0, zero_smul])

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] hp in
/-- The stretch is continuous over the second window. -/
lemma continuousAt_stretch {q : EuclideanSpace ℝ (Fin 3)}
    (h : W.base (planeProj q) ∈ range U.base) : ContinuousAt (W.stretch U) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp
    (((contDiffAt_spaceChange h).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Along a vertical line the stretch keeps its sign. -/
lemma abs_stretch_mul_fibreSign {q : EuclideanSpace ℝ (Fin 3)}
    (h : W.base (planeProj q) ∈ range U.base) :
    |W.stretch U q| * W.fibreSign U (W.base (planeProj q)) = W.stretch U q := by
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => !₂[q 0, q 1, x]
  have hc : ∀ x, W.base (planeProj (c x)) ∈ range U.base := fun x => by
    simpa [c, planeProj] using h
  have hcq : c (q 2) = q := by ext i; fin_cases i <;> simp [c]
  have hcont : Continuous fun x => W.stretch U (c x) := continuous_iff_continuousAt.2 fun x =>
    (W.continuousAt_stretch U (hc x)).comp (by fun_prop : ContinuousAt c x)
  have hsign : ∀ x y, 0 < W.stretch U (c x) → 0 < W.stretch U (c y) := fun x y hx => by
    by_contra hy
    obtain ⟨z, hz⟩ := intermediate_value_univ y x hcont
      (show (0 : ℝ) ∈ Icc (W.stretch U (c y)) (W.stretch U (c x)) from ⟨not_lt.1 hy, hx.le⟩)
    exact W.stretch_ne_zero U hp (hc z) hz
  have hi : invFun W.base (W.base (planeProj q)) = planeProj q :=
    leftInverse_invFun W.isSurfaceWindow.2.1 _
  rw [fibreSign, hi, show !₂[(planeProj q).1, (planeProj q).2, (0 : ℝ)] = c 0 from rfl]
  split_ifs with h0
  · have := hsign 0 (q 2) h0
    rw [hcq] at this
    rw [abs_of_pos this, mul_one]
  · have : ¬0 < W.stretch U q := fun hq => h0 (hsign (q 2) 0 (by rwa [hcq]))
    rw [abs_of_nonpos (not_lt.1 this), mul_neg_one, neg_neg]

omit [IsManifold I ∞ F] in
/-- The sign is constant near each common point of two windows. -/
lemma eventually_fibreSign_eq (hE : finrank ℝ E = 2) {y : F} (hy : y ∈ range W.base)
    (hy' : y ∈ range U.base) : ∀ᶠ z in 𝓝 y, W.fibreSign U z = W.fibreSign U y := by
  let c : F → EuclideanSpace ℝ (Fin 3) := fun z =>
    !₂[(invFun W.base z).1, (invFun W.base z).2, 0]
  have hcy : W.base (planeProj (c y)) = y := by
    rw [show planeProj (c y) = invFun W.base y by simp [c, planeProj]]
    exact invFun_eq hy
  have hinv : ContinuousAt (invFun W.base) y :=
    (W.isSurfaceWindow.contMDiffAt_invFun hE hy).continuousAt
  have hc : ContinuousAt c y := (by fun_prop :
    Continuous fun z : ℝ × ℝ => (!₂[z.1, z.2, 0] : EuclideanSpace ℝ (Fin 3))).continuousAt.comp hinv
  have hs : ContinuousAt (fun z => W.stretch U (c z)) y :=
    (W.continuousAt_stretch U (q := c y) (by rwa [hcy])).comp hc
  have h0 := W.stretch_ne_zero U hp (q := c y) (by rwa [hcy])
  rcases h0.lt_or_gt with hlt | hgt
  · filter_upwards [hs.eventually_lt continuousAt_const hlt] with z hz
    rw [fibreSign, fibreSign, if_neg (not_lt.2 hlt.le), if_neg (not_lt.2 hz.le)]
  · filter_upwards [continuousAt_const.eventually_lt hs hgt] with z hz
    rw [fibreSign, fibreSign, if_pos hgt, if_pos hz]

omit [IsManifold I ∞ F] in
/-- The doubled angle of a band over a window is twice the angle of its vector there. -/
lemma bandTurn_eq_doubledAngle (ht : p (P t).proj ∈ range W.base) :
    Skein.bandTurn I w p P t = Skein.doubledAngle (W.bandVector w P t) := by
  obtain ⟨q, hq, -⟩ := W.exists_space_eq ht
  have hi : invFun W.space (P t).proj = q :=
    (congrArg (invFun W.space) hq.symm).trans
      (leftInverse_invFun W.isPositiveEmbedding.1.injective q)
  have h0 : differential J I p (P t).proj (differential (𝓡 3) J W.space q Skein.vertical) = 0 := by
    rw [← hq]; exact W.differential_axis hp q
  obtain ⟨k, hk⟩ := hp.exists_smul_eq (W.differential_axis_ne_zero q) h0
    (hp.differential_verticalVector (P t).proj)
  have hk0 : k ≠ 0 := fun h => hp.verticalVector_ne_zero (P t).proj (by rw [← hk, h, zero_smul])
  show Skein.doubledAngle (w.turnVector (P t).proj _ (P t).2
    (Skein.verticalVector I J p (P t).proj)) = _
  rw [bandVector, hi, ← hk]
  exact (congrArg Skein.doubledAngle (w.turnVector_smul_fibre _)).trans
    (Skein.doubledAngle_ofReal_mul hk0 _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The vector of a band with moving shadow does not vanish. -/
lemma bandVector_ne_zero (h : Skein.IsShadowBandAt I p P t) (ht : p (P t).proj ∈ range W.base) :
    W.bandVector w P t ≠ 0 := by
  obtain ⟨q, hq, -⟩ := W.exists_space_eq ht
  have hi : invFun W.space (P t).proj = q :=
    (congrArg (invFun W.space) hq.symm).trans
      (leftInverse_invFun W.isPositiveEmbedding.1.injective q)
  have h0 : differential J I p (P t).proj (differential (𝓡 3) J W.space q Skein.vertical) = 0 := by
    rw [← hq]; exact W.differential_axis hp q
  rw [bandVector, hi]
  refine w.turnVector_ne_zero _ (LinearIndependent.pair_iff.2 fun a b hab => ?_) h.band.independent
  have h1 := congrArg (differential J I p (P t).proj) hab
  erw [map_add, map_smul, map_smul, h0, smul_zero, add_zero, map_zero] at h1
  obtain rfl := (smul_eq_zero.1 h1).resolve_right h.shadow
  exact ⟨rfl, (smul_eq_zero.1 (by erw [zero_smul, zero_add] at hab; exact hab)).resolve_right
    (W.differential_axis_ne_zero q)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Over two windows the vectors have the same or opposite directions, by the sign over the
point. -/
lemma bandVector_div_norm (ht : p (P t).proj ∈ range W.base) (ht' : p (P t).proj ∈ range U.base)
    (hne : W.bandVector w P t ≠ 0) :
    W.bandVector w P t / ‖W.bandVector w P t‖ =
      W.fibreSign U (p (P t).proj) * (U.bandVector w P t / ‖U.bandVector w P t‖) := by
  obtain ⟨q, hq, hqb⟩ := W.exists_space_eq ht
  have hi : invFun W.space (P t).proj = q :=
    (congrArg (invFun W.space) hq.symm).trans
      (leftInverse_invFun W.isPositiveEmbedding.1.injective q)
  have h : W.base (planeProj q) ∈ range U.base := by rwa [hqb]
  have hi' : invFun U.space (P t).proj = W.spaceChange U q := by rw [← hq]; rfl
  have hv : W.bandVector w P t = (W.stretch U q : ℂ) * U.bandVector w P t := by
    rw [bandVector, bandVector, hi, hi', W.differential_axis_change U hp h]
    exact w.turnVector_smul_fibre _
  have hs := W.abs_stretch_mul_fibreSign U hp h
  rw [hqb] at hs
  have habs : |W.stretch U q| ≠ 0 := abs_ne_zero.2 (W.stretch_ne_zero U hp h)
  rw [hv] at hne
  have hU : (‖U.bandVector w P t‖ : ℂ) ≠ 0 := by simpa using right_ne_zero_of_mul hne
  have ha : ((|W.stretch U q| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast habs
  rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_mul]
  nth_rw 1 [← hs]
  push_cast
  field_simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] hp in
/-- The vector of a band varies continuously over the window. -/
lemma continuousOn_bandVector {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, Skein.IsShadowBandAt I p P t)
    (ht : ∀ t ∈ uIcc a b, p (P t).proj ∈ range W.base) :
    ContinuousOn (W.bandVector w P) (uIcc a b) := by
  set Q : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun u =>
    tangentMap J (𝓡 3) (invFun W.space) (P u)
  set w' := w.pullback W.isPositiveEmbedding
  have hemb := W.isPositiveEmbedding.1
  have hsm := W.isPositiveEmbedding.2.1
  have hbij := fun q => W.isPositiveEmbedding.bijective_mfderiv q
  intro t₀ ht₀
  have hev : ∀ᶠ u in 𝓝 t₀, (P u).proj ∈ range W.space :=
    (((Bundle.contMDiff_proj (IB := J) (TangentSpace J : M → Type _)) _).comp t₀
      (h t₀ ht₀).band.smooth).continuousAt.eventually_mem
      (hemb.isOpen_range.mem_nhds (W.range_space.symm.subset (ht t₀ ht₀)))
  have hQ : ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞ Q t₀ :=
    (contMDiffAt_tangentMap_invFun hsm hemb hbij hev.self_of_nhds).comp t₀ (h t₀ ht₀).band.smooth
  -- position, velocity and framing in the coordinates are continuous
  have hpos : ContDiffAt ℝ ∞ (fun u => (Q u).proj) t₀ := contMDiffAt_iff_contDiffAt.1
    (((Bundle.contMDiff_proj (IB := 𝓡 3)
      (TangentSpace (𝓡 3) : EuclideanSpace ℝ (Fin 3) → Type _)) _).comp t₀ hQ)
  have hξ : ContinuousAt (fun u => curveVelocity (𝓡 3) (fun x => (Q x).proj) u) t₀ := by
    refine (((hpos.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply
      (continuousAt_const (y := (1 : ℝ)))).congr (.of_forall fun u => ?_)
    show fderiv ℝ (fun x => (Q x).proj) u 1 =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun x => (Q x).proj) u 1
    rw [mfderiv_eq_fderiv]
    rfl
  have hv : ContinuousAt (fun u => ((Q u).2 : EuclideanSpace ℝ (Fin 3))) t₀ :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph (𝓡 3)).continuous).continuousAt.comp
      hQ.continuousAt
  have hg : ∀ {f g : ℝ → EuclideanSpace ℝ (Fin 3)}, ContinuousAt f t₀ → ContinuousAt g t₀ →
      ContinuousAt (fun u => w'.gram (Q u).proj (f u) (g u)) t₀ := fun hf hg =>
    (Skein.continuousAt_gram w' hpos.continuousAt hf hg).congr
      (.of_forall fun u => by simp [tangentCoordChange])
  have hc : ContinuousAt (fun _ : ℝ => Skein.vertical) t₀ := continuousAt_const
  have hne : curveVelocity (𝓡 3) (fun x => (Q x).proj) t₀ ≠ 0 := fun h0 => by
    have hb : IsBandAt Q t₀ := IsBandAt.of_tangentMap hsm hQ ((h t₀ ht₀).band.congr
      (hev.mono fun u hu => tangentMap_invFun_right hsm hemb hbij hu))
    exact hb.independent.ne_zero (0 : Fin 2) h0
  have hz : ContinuousAt (fun u => w'.turnVector (Q u).proj
      (curveVelocity (𝓡 3) (fun x => (Q x).proj) u) (Q u).2 Skein.vertical) t₀ := by
    refine Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (f := fun u =>
      ((_ : ℝ), (_ : ℝ))) (ContinuousAt.prodMk ?_ ?_)
    · exact (((hg hv hc).mul (hg hξ hξ)).sub ((hg hv hξ).mul (hg hξ hc))).div
        (Real.continuous_sqrt.continuousAt.comp (hg hξ hξ))
        (Real.sqrt_pos.2 (w'.gram_pos _ _ hne)).ne'
    · exact (Skein.continuousAt_vol w' hpos.continuousAt hξ hc hv).congr
        (.of_forall fun u => congrArg (w'.vol _)
          (funext fun i => by fin_cases i <;> simp [tangentCoordChange] <;> rfl))
  refine (hz.congr ?_).continuousWithinAt
  filter_upwards [hev.eventually_nhds, (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
    (hQ.of_le (by simp))] with u hu hQu
  have hPQ : P =ᶠ[𝓝 u] fun x => tangentMap (𝓡 3) J W.space (Q x) :=
    hu.mono fun x hx => (tangentMap_invFun_right hsm hemb hbij hx).symm
  have hvel : curveVelocity J (fun x => (P x).proj) u =
      differential (𝓡 3) J W.space (Q u).proj (curveVelocity (𝓡 3) (fun x => (Q x).proj) u) := by
    have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (fun x => (Q x).proj) u :=
      (((Bundle.contMDiff_proj (IB := 𝓡 3) (n := 1)
        (TangentSpace (𝓡 3) : EuclideanSpace ℝ (Fin 3) → Type _)) _).comp u
          hQu).mdifferentiableAt one_ne_zero
    have e : (fun x => (P x).proj) =ᶠ[𝓝 u] W.space ∘ fun x => (Q x).proj :=
      hPQ.fun_comp fun z => z.proj
    unfold curveVelocity
    rw [e.mfderiv_eq, mfderiv_comp u (hsm.mdifferentiableAt (by simp)) hd]
    rfl
  have he : P u = tangentMap (𝓡 3) J W.space (Q u) := hPQ.self_of_nhds
  have hi : invFun W.space (P u).proj = (Q u).proj := rfl
  rw [bandVector, hi, hvel]
  refine (w.turnVector_pullback W.isPositiveEmbedding _ _ _ _).trans ?_
  rw [he]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] hp in
/-- The vector of a closed band has period one. -/
lemma bandVector_periodic (hper : Periodic P 1) (hd : ∀ u, IsBandAt P u) :
    Periodic (W.bandVector w P) 1 := fun u => by
  let c : ℝ → M := fun x => (P x).proj
  have hc : ∀ u, MDifferentiableAt 𝓘(ℝ) J c u := fun u =>
    (((Bundle.contMDiff_proj (IB := J) (TangentSpace J : M → Type _)) _).comp u
      (hd u).smooth).mdifferentiableAt (n := ∞) (by simp)
  have h : (curveVelocity J c (u + 1) : E') = curveVelocity J c u := by
    have he : c = c ∘ fun x => x + (1 : ℝ) := funext fun x => (congrArg (·.proj) (hper x)).symm
    conv_rhs => rw [he, curveVelocity_comp (h := fun x : ℝ => x + 1) (hc _) (by fun_prop)]
    rw [deriv_add_const, deriv_id'', one_smul]
  exact congrArg₂ (fun (z : TangentBundle J M) (ξ : E') => w.turnVector z.proj ξ z.2
    (differential (𝓡 3) J W.space (invFun W.space z.proj) Skein.vertical)) (hper u) h

end FibreWindow

namespace Skein

variable (hp : IsLineFibred I J p) {w : TurnForms o} {P : ℝ → TangentBundle J M}
include hp

/-- Over windows covering its shadow piece by piece, the phase of the half turns of a closed band
is the product of the changes of the upward direction. -/
theorem exp_pi_mul_framingTurn_eq_prod (hper : Periodic P 1) (h : ∀ t, IsShadowBandAt I p P t)
    {N : ℕ} {t : ℕ → ℝ} (ht : Monotone t) (hN : t N = t 0 + 1) {W : ℕ → FibreWindow I o p}
    (hW : W N = W 0) (hcov : ∀ k < N, ∀ u ∈ Icc (t k) (t (k + 1)),
      p (P u).proj ∈ range (W k).base) :
    (Circle.exp (Real.pi * framingTurn I w p P (t 0) (t N)) : ℂ) =
      ∏ k ∈ Finset.range N, ((W k).fibreSign (W (k + 1)) (p (P (t (k + 1))).proj) : ℂ) := by
  set z : ℕ → ℝ → ℂ := fun k u => (W k).bandVector w P u / ‖(W k).bandVector w P u‖
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h0 => by subst h0; linarith
  have hnext : ∀ k < N, p (P (t (k + 1))).proj ∈ range (W (k + 1)).base := fun k hk => by
    rcases (Nat.succ_le_of_lt hk).lt_or_eq with hlt | heq
    · exact hcov _ hlt _ ⟨le_rfl, ht (Nat.le_succ _)⟩
    · change k + 1 = N at heq
      rw [heq, hW, hN, hper]
      exact hcov 0 hN0 _ ⟨le_rfl, ht (Nat.le_succ _)⟩
  have key : ∀ m ≤ N, (Circle.exp (Real.pi * framingTurn I w p P (t 0) (t m)) : ℂ) * z 0 (t 0) =
      (∏ k ∈ Finset.range m, ((W k).fibreSign (W (k + 1)) (p (P (t (k + 1))).proj) : ℂ)) *
        z m (t m) := by
    intro m hm
    induction m with
    | zero => simp [framingTurn]
    | succ m ih =>
      have hmN : m < N := hm
      have hle := ht (Nat.le_succ m)
      rw [← framingTurn_add hp (ht (Nat.zero_le m)) hle fun u _ => h u, mul_add,
        Circle.exp_add, Circle.coe_mul, mul_comm (Circle.exp _ : ℂ), mul_assoc, ih hmN.le,
        Finset.prod_range_succ]
      have hu : ∀ u ∈ uIcc (t m) (t (m + 1)), p (P u).proj ∈ range (W m).base := fun u hu =>
        hcov m hmN u (by rwa [uIcc_of_le hle] at hu)
      have hne : ∀ u ∈ uIcc (t m) (t (m + 1)), (W m).bandVector w P u ≠ 0 := fun u hu' =>
        (W m).bandVector_ne_zero hp (h u) (hu u hu')
      have hstep : (Circle.exp (Real.pi * framingTurn I w p P (t m) (t (m + 1))) : ℂ) *
          z m (t m) = z m (t (m + 1)) := by
        rw [show framingTurn I w p P (t m) (t (m + 1)) = angleChange
          (fun u => doubledAngle ((W m).bandVector w P u)) (t m) (t (m + 1)) from
            angleChange_congr fun u hu' => (W m).bandTurn_eq_doubledAngle hp (hu u hu')]
        exact exp_pi_mul_angleChange_doubledAngle
          ((W m).continuousOn_bandVector (fun u _ => h u) hu) hne
      have hsw : z m (t (m + 1)) = ((W m).fibreSign (W (m + 1)) (p (P (t (m + 1))).proj) : ℂ) *
          z (m + 1) (t (m + 1)) :=
        (W m).bandVector_div_norm (W (m + 1)) hp (hu _ right_mem_uIcc) (hnext m hmN)
          (hne _ right_mem_uIcc)
      rw [mul_left_comm, hstep, hsw, mul_assoc]
  have hz : z N (t N) = z 0 (t 0) := by
    simp only [z, hW, hN, (W 0).bandVector_periodic (w := w) hper (fun u => (h u).band) (t 0)]
  have hz0 : z 0 (t 0) ≠ 0 := by
    have := (W 0).bandVector_ne_zero (w := w) hp (h (t 0))
      (hcov 0 hN0 _ ⟨le_rfl, ht (Nat.le_succ _)⟩)
    simp [z, this]
  have hk := key N le_rfl
  rw [hz] at hk
  exact mul_right_cancel₀ hz0 hk

end Skein

end Canon
