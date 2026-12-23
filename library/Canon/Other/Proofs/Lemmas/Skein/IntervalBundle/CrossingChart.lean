import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.LocalFraming
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Shadow
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Window
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# Boxes at the crossings of a shadow

At a crossing of a regular shadow there are coordinates of a window in which the two branches are
the two strands of the model crossing, and after an isotopy that only changes the framing over
the window the link agrees with the model crossing in the cube.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FibreWindow

variable (W : FibreWindow I o p) (L : FramedLink J M)

/-- The coordinates of a component in a window. -/
def coord (i : Fin L.numComponents) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  invFun W.space (L.curve i t)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The coordinates of a point of a link in the window give back the point. -/
lemma space_coord {i : Fin L.numComponents} {t : ℝ} (h : p (L.curve i t) ∈ range W.base) :
    W.space (W.coord L i t) = L.curve i t :=
  invFun_eq (W.range_space.symm.subset h)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The coordinates along a component have period one. -/
lemma periodic_coord (i : Fin L.numComponents) : Periodic (W.coord L i) 1 := fun t => by
  simp only [coord, L.periodic_curve i t]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The coordinates of a component are smooth where it runs over the window. -/
lemma contDiffAt_coord {i : Fin L.numComponents} {t : ℝ} (h : p (L.curve i t) ∈ range W.base) :
    ContDiffAt ℝ ∞ (W.coord L i) t := by
  have := contMDiffAt_invFun W.isPositiveEmbedding.2.1 W.isPositiveEmbedding.1
    (W.isPositiveEmbedding.bijective_mfderiv (W.coord L i t))
  rw [W.space_coord L h] at this
  exact contMDiffAt_iff_contDiffAt.1 (this.comp t ((L.contMDiff_curve i) t))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The velocity of the shadow in the coordinates of a window. -/
lemma shadowVelocity_eq {i : Fin L.numComponents} {t : ℝ}
    (h : ∀ᶠ u in 𝓝 t, p (L.curve i u) ∈ range W.base) :
    L.shadowVelocity I p i t = mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base (planeProj (W.coord L i t))
      (deriv (fun u => planeProj (W.coord L i u)) t) := by
  have hc : ContDiffAt ℝ ∞ (fun u => planeProj (W.coord L i u)) t :=
    contDiff_planeProj.contDiffAt.comp t (W.contDiffAt_coord L h.self_of_nhds)
  have he : (fun u => p (L.curve i u)) =ᶠ[𝓝 t] W.base ∘ fun u => planeProj (W.coord L i u) :=
    h.mono fun u hu => by
      show p (L.curve i u) = W.base (planeProj (W.coord L i u))
      rw [← W.proj_space, W.space_coord L hu]
  have hm := mfderiv_comp t (W.isSurfaceWindow.1.mdifferentiable (by simp) _)
    (hc.contMDiffAt.mdifferentiableAt (by simp))
  simp only [FramedLink.shadowVelocity, curveVelocity, he.mfderiv_eq, hm]
  have hd := fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun u => planeProj (W.coord L i u)) (x := t)
  refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base _) ?_
  rw [mfderiv_eq_fderiv]
  exact hd

/-- An isotopy changing the framing near one parameter makes it a multiple of the vertical field
of a window there. -/
lemma exists_vertical_framing (hE' : finrank ℝ E' = 3)
    (i : Fin L.numComponents) {s₀ : ℝ} (hs : ∀ᶠ u in 𝓝 s₀, p (L.curve i u) ∈ range W.base)
    (hv : L.shadowVelocity I p i s₀ ≠ 0) {κ η : ℝ} (hκ : κ ≠ 0) (hη : 0 < η) :
    ∃ (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M) (_ : FramedLink.IsSmoothFamily Φ),
      (∀ j q, (Φ j q).proj = L.curve j q.2) ∧ (∀ j t, Φ j (0, t) = L.band j t) ∧
      (∀ j q, (j ≠ i ∨ η < |Real.sin (Real.pi * (q.2 - s₀))|) → Φ j q = L.band j q.2) ∧
      ∃ r > 0, ∀ t, |Real.sin (Real.pi * (t - s₀))| ≤ r → p (L.curve i t) ∈ range W.base →
        Φ i (1, t) = tangentMap (𝓡 3) J W.space ⟨W.coord L i t, κ • Skein.vertical⟩ := by
  set x := L.curve i s₀
  set a := W.coord L i
  set u : EuclideanSpace ℝ (Fin 3) := κ • Skein.vertical
  set V : ℝ → E' := fun t => (Skein.tangentCoord J x (tangentMap (𝓡 3) J W.space ⟨a t, u⟩)).2
  have hxs : x ∈ (extChartAt J x).source := mem_extChartAt_source x
  have ha : ContDiffAt ℝ ∞ a s₀ := W.contDiffAt_coord L hs.self_of_nhds
  have hax : W.space (a s₀) = x := W.space_coord L hs.self_of_nhds
  have hnear : ∀ᶠ t in 𝓝 s₀, p (L.curve i t) ∈ range W.base ∧
      L.curve i t ∈ (extChartAt J x).source :=
    hs.and ((L.contMDiff_curve i).continuous.continuousAt.eventually_mem
      ((isOpen_extChartAt_source x).mem_nhds hxs))
  have hframed : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) J.tangent ∞
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        tangentMap (𝓡 3) J W.space ⟨q.1, q.2⟩) :=
    (W.isPositiveEmbedding.2.1.contMDiff_tangentMap (m := ∞) le_rfl).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞))
  have hV : ∀ᶠ t in 𝓝 s₀, ContDiffAt ℝ ∞ V t := hnear.mono fun t ht =>
    (Skein.contDiffAt_tangentCoord
      (hframed.contMDiffAt.comp (f := fun t => (a t, u)) t
        ((W.contDiffAt_coord L ht.1).prodMk contDiffAt_const).contMDiffAt)
      (by simpa [tangentMap, a, W.space_coord L ht.1] using ht.2)).snd
  set g : EuclideanSpace ℝ (Fin 3) → E' := extChartAt J x ∘ W.space
  have hchart : MDifferentiableAt J 𝓘(ℝ, E') (extChartAt J x) (W.space (a s₀)) := by
    rw [hax]; exact mdifferentiableAt_extChartAt (by simp)
  have hsd : MDifferentiableAt (𝓡 3) J W.space (a s₀) :=
    W.isPositiveEmbedding.2.1.mdifferentiable (by simp) _
  have hgd : fderiv ℝ g (a s₀) =
      (mfderiv J 𝓘(ℝ, E') (extChartAt J x) (W.space (a s₀))).comp
        (mfderiv (𝓡 3) J W.space (a s₀)) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp _ hchart hsd
  have hginj : Injective (fderiv ℝ g (a s₀)) := by
    rw [hgd]
    exact (Skein.injective_mfderiv_extChartAt (by rw [hax]; exact hxs)).comp
      (W.isPositiveEmbedding.bijective_mfderiv _).injective
  have hC : deriv (fun t => extChartAt J x (L.curve i t)) s₀ =
      fderiv ℝ g (a s₀) (deriv a s₀) := by
    have he : (fun t => extChartAt J x (L.curve i t)) =ᶠ[𝓝 s₀] g ∘ a :=
      hs.mono fun t ht => by simp [g, a, W.space_coord L ht]
    have hgdiff : DifferentiableAt ℝ g (a s₀) :=
      mdifferentiableAt_iff_differentiableAt.1 (hchart.comp _ hsd)
    rw [he.deriv_eq]
    exact (hgdiff.hasFDerivAt.comp_hasDerivAt s₀ (ha.differentiableAt (by simp)).hasDerivAt).deriv
  have hVs : V s₀ = fderiv ℝ g (a s₀) u := by rw [hgd]; rfl
  have hind : LinearIndependent ℝ ![deriv a s₀, u] := by
    rw [LinearIndependent.pair_iff]
    intro c d hcd
    have hd : deriv (fun t => planeProj (a t)) s₀ = planeProj (deriv a s₀) :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).hasFDerivAt).comp_hasDerivAt s₀
        (ha.differentiableAt (by simp)).hasDerivAt).deriv
    have hne : planeProj (deriv a s₀) ≠ 0 := fun h0 => hv <|
      (W.shadowVelocity_eq L hs).trans
        ((congrArg _ (hd.trans h0)).trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base _)))
    have hc : c • planeProj (deriv a s₀) = 0 := by
      have h' := congrArg planeProj hcd
      simpa [planeProj, u, Skein.vertical] using h'
    obtain rfl := (smul_eq_zero.1 hc).resolve_right hne
    refine ⟨rfl, ?_⟩
    have h2 := congrArg (· 2) hcd
    simpa [u, Skein.vertical, hκ] using h2
  have hind' : LinearIndependent ℝ
      ![deriv (fun t => extChartAt J x (L.curve i t)) s₀, V s₀] := by
    rw [hC, hVs, show (![fderiv ℝ g (a s₀) (deriv a s₀), fderiv ℝ g (a s₀) u]) =
      fderiv ℝ g (a s₀) ∘ ![deriv a s₀, u] from funext fun j => by fin_cases j <;> rfl]
    exact hind.map' (fderiv ℝ g (a s₀)).toLinearMap (LinearMap.ker_eq_bot.2 hginj)
  obtain ⟨Φ, hΦ, -, hproj, hzero, hout, r, hr, hin⟩ := Skein.exists_framing_near hE' L i hη hxs
    (W := V) (fun t => by simp only [V]; rw [show a (t + 1) = a t from W.periodic_coord L i t]) hV
      hind'
  refine ⟨Φ, hΦ, hproj, hzero, hout, r, hr, fun t ht hpt => ?_⟩
  obtain ⟨hsrc, h2⟩ := hin t ht
  have h1 : (Φ i (1, t)).proj ∈ (extChartAt J x).source := (hproj i (1, t)).symm ▸ hsrc
  have h3 : (tangentMap (𝓡 3) J W.space ⟨a t, u⟩).proj = L.curve i t := W.space_coord L hpt
  rw [← Skein.tangentPoint_tangentCoord h1,
    ← Skein.tangentPoint_tangentCoord (p := tangentMap (𝓡 3) J W.space ⟨a t, u⟩) (x := x)
      (h3 ▸ hsrc)]
  refine congrArg _ (Prod.ext ?_ h2)
  show extChartAt J x (Φ i (1, t)).proj = extChartAt J x (tangentMap (𝓡 3) J W.space ⟨a t, u⟩).proj
  rw [hproj, h3]

end FibreWindow

namespace FramedLink

variable [T2Space M] {L : FramedLink J M} {i j : Fin L.numComponents} {s₀ t₀ : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [FiniteDimensional ℝ E'] in
/-- Near a crossing the shadow only comes from parameters near the two branches. -/
lemma exists_crossing_isolation [T2Space F] (hp : ContMDiff J I ∞ p)
    (hr : L.IsRegularShadow I p) (hne : L.curve i s₀ ≠ L.curve j t₀)
    (he : p (L.curve i s₀) = p (L.curve j t₀)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ U ∈ 𝓝 (p (L.curve i s₀)), ∀ k t, p (L.curve k t) ∈ U →
      (k = i ∧ ∃ m : ℤ, |t + m - s₀| < ρ) ∨ (k = j ∧ ∃ m : ℤ, |t + m - t₀| < ρ) := by
  obtain ⟨S₁, hS₁, hi, h₁⟩ := L.exists_isClosed_remote i s₀ hρ
  obtain ⟨S₂, hS₂, hj, h₂⟩ := L.exists_isClosed_remote j t₀ hρ
  have hC : IsClosed (p '' (L.image ∩ (S₁ ∩ S₂))) :=
    (((isCompact_image L).inter_right (hS₁.inter hS₂)).image hp.continuous).isClosed
  refine ⟨_, hC.isOpen_compl.mem_nhds ?_, fun k t ht => ?_⟩
  · rintro ⟨w, ⟨hw, hw₁, hw₂⟩, hpw⟩
    rcases hr.noTriple _ (L.proj_band_mem_image i s₀) _ (L.proj_band_mem_image j t₀) w hw he
      hpw.symm with h | h | h
    exacts [hne h, hi ((show L.curve i s₀ = w from h) ▸ hw₁),
      hj ((show L.curve j t₀ = w from h) ▸ hw₂)]
  · by_contra hcon
    push Not at hcon
    refine ht ⟨L.curve k t, ⟨L.proj_band_mem_image k t, ?_, ?_⟩, rfl⟩
    · by_contra h
      obtain ⟨hk, m, hm⟩ := h₁ k t h
      exact (hcon.1 hk m).not_gt hm
    · by_contra h
      obtain ⟨hk, m, hm⟩ := h₂ k t h
      exact (hcon.2 hk m).not_gt hm

/-- A crossing of a regular shadow is the crossing of a window, after an isotopy that keeps the
curves and changes framings only over a given neighbourhood of the crossing. -/
theorem exists_crossing_box [T2Space F] (hE : finrank ℝ E = 2) (o : ManifoldOrientation J M)
    {s : F → M} (hps : IsIntervalBundleWithZeroSection I J p s) {L : FramedLink J M}
    (hr : L.IsRegularShadow I p) {x : F} (hx : x ∈ L.shadowCrossings p) {N : Set F}
    (hN : N ∈ 𝓝 x) :
    ∃ (W : FibreWindow I o p) (Ψ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M)
      (hΨ : IsSmoothFamily Ψ) (K : Set (TangentBundle J M)),
      W.base 0 = x ∧ range W.base ⊆ N ∧ L.IsIsotopic (hΨ.member 1) ∧
      (∀ k q, (Ψ k q).proj = L.curve k q.2) ∧ (∀ k t, Ψ k (0, t) = L.band k t) ∧
      (∀ k q, p (L.curve k q.2) ∉ N → Ψ k q = L.band k q.2) ∧
      Skein.AgreesWith W.space K Skein.crossingModel (hΨ.member 1) ∧
      ∀ y ∈ L.image, p y ∈ range W.base → y ∈ W.space '' Skein.crossingModel := by
  have hp : ContMDiff J I ∞ p := hps.1
  obtain ⟨y, hy, z, hz, hyz, hpy, hpz⟩ := hx
  obtain ⟨i₁, a₁, rfl⟩ := mem_image_iff.1 hy
  obtain ⟨j₁, b₁, rfl⟩ := mem_image_iff.1 hz
  obtain ⟨W₀, hW0, hWN⟩ := exists_fibreWindow hE o hps (hpy ▸ hr.isInteriorPoint i₁ a₁) hN
  have hE' : finrank ℝ E' = 3 := by rw [hps.finrank_eq x, hE]
  set A := W₀.coord L
  have hsp : ∀ {k t}, p (L.curve k t) ∈ range W₀.base → W₀.space (A k t) = L.curve k t :=
    fun h => W₀.space_coord L h
  have hx0 : ∀ {k t}, p (L.curve k t) = x →
      p (L.curve k t) ∈ range W₀.base ∧ planeProj (A k t) = 0 := fun {k t} h => by
    have hm : p (L.curve k t) ∈ range W₀.base := ⟨0, hW0.trans h.symm⟩
    exact ⟨hm, W₀.planeProj_eq (by rw [hsp hm, h, hW0])⟩
  -- the branch with the larger third coordinate comes first
  obtain ⟨i, s₀, j, t₀, hi, hj, hlt⟩ : ∃ i s₀ j t₀, p (L.curve i s₀) = x ∧
      p (L.curve j t₀) = x ∧ A j t₀ 2 < A i s₀ 2 := by
    rcases lt_trichotomy (A j₁ b₁ 2) (A i₁ a₁ 2) with h | h | h
    · exact ⟨i₁, a₁, j₁, b₁, hpy, hpz, h⟩
    · refine absurd ?_ hyz
      have h01 : planeProj (A i₁ a₁) = planeProj (A j₁ b₁) := by
        rw [(hx0 hpy).2, (hx0 hpz).2]
      simp only [planeProj, Prod.ext_iff] at h01
      rw [← hsp (hx0 hpy).1, ← hsp (hx0 hpz).1]
      refine congrArg W₀.space ?_
      ext m; fin_cases m
      exacts [h01.1, h01.2, h.symm]
    · exact ⟨j₁, b₁, i₁, a₁, hpz, hpy, h⟩
  have hne : L.curve i s₀ ≠ L.curve j t₀ := fun h =>
    hlt.ne' (by simp only [A, FibreWindow.coord, h])
  set κ := (A i s₀ 2 - A j t₀ 2) / Skein.bend (0 ^ 2)
  have hb0 : 0 < Skein.bend ((0 : ℝ) ^ 2) := Skein.bend_pos (by norm_num)
  have hκ : 0 < κ := div_pos (sub_pos.2 hlt) hb0
  have hκeq : κ * Skein.bend ((0 : ℝ) ^ 2) = A i s₀ 2 - A j t₀ 2 := div_mul_cancel₀ _ hb0.ne'
  -- the two framing changes
  have hbase : ∀ {k t}, p (L.curve k t) = x → ∀ᶠ u in 𝓝 t, p (L.curve k u) ∈ range W₀.base :=
    fun {k t} h => (hp.continuous.comp (L.continuous_curve k)).continuousAt.eventually_mem
      ((W₀.isSurfaceWindow.isOpen_range hE).mem_nhds (hx0 h).1)
  have hfar : ∀ {k t}, p (L.curve k t) = x → ∃ η > 0, ∀ u,
      |Real.sin (Real.pi * (u - t))| ≤ η → p (L.curve k u) ∈ N := by
    intro k t h
    have hper : ∀ (q : ℝ × ℝ) (m : ℤ), p (L.curve k (q.1, q.2 - m).2) ∈ N →
        p (L.curve k q.2) ∈ N := fun q m hq => by
      rwa [show L.curve k q.2 = L.curve k (q.2 - m) by
        simpa using ((L.periodic_curve k).sub_int_mul_eq (x := q.2) m).symm]
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 ((0 : ℝ), t), p (L.curve k q.2) ∈ N :=
      (continuous_snd.tendsto' ((0 : ℝ), t) t rfl).eventually
        ((hp.continuous.comp (L.continuous_curve k)).continuousAt.eventually_mem
          (by rwa [comp_apply, h]))
    obtain ⟨η, hη, hsub⟩ := Skein.exists_periodicSquare_subset
      (Q := fun q : ℝ × ℝ => p (L.curve k q.2) ∈ N) hper hev
    exact ⟨η, hη, fun u hu => hsub (0, u) ⟨by simpa using hη.le, hu⟩⟩
  obtain ⟨η₁, hη₁, hN₁⟩ := hfar hi
  obtain ⟨η₂, hη₂, hN₂⟩ := hfar hj
  obtain ⟨D, hD, hsep⟩ : ∃ D > 0, i = j → D ≤ |Real.sin (Real.pi * (t₀ - s₀))| := by
    by_cases hij : i = j
    · refine ⟨_, abs_pos.2 fun h => hne ?_, fun _ => le_rfl⟩
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
      have : t₀ = s₀ + n * 1 := by
        have := mul_left_cancel₀ Real.pi_ne_zero ((mul_comm _ _).trans hn)
        linarith
      rw [hij, this]
      exact ((L.periodic_curve j).int_mul n s₀).symm
    · exact ⟨1, one_pos, fun h => absurd h hij⟩
  set η := min (min η₁ η₂) (D / 3)
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (by positivity)
  have hvne : ∀ {k t}, L.shadowVelocity I p k t ≠ 0 := hr.immersed _ _
  obtain ⟨Φ₁, hΦ₁, hc₁, hz₁, ho₁, r₁, hr₁, hin₁⟩ := W₀.exists_vertical_framing L hE' i
    (hbase hi) hvne hκ.ne' hη
  obtain ⟨Φ₂, hΦ₂, hc₂, hz₂, ho₂, r₂, hr₂, hin₂⟩ := W₀.exists_vertical_framing L hE' j
    (hbase hj) hvne hκ.ne' hη
  have happart : ∀ {t}, i = j → |Real.sin (Real.pi * (t - s₀))| ≤ η →
      η < |Real.sin (Real.pi * (t - t₀))| := fun {t} hij h => by
    have h3 : |Real.sin (Real.pi * (t₀ - s₀))| ≤
        |Real.sin (Real.pi * (t - s₀))| + |Real.sin (Real.pi * (t - t₀))| := by
      rw [show Real.pi * (t₀ - s₀) = Real.pi * (t - s₀) - Real.pi * (t - t₀) by ring, Real.sin_sub]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      exacts [mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _),
        mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)]
    have := hsep hij
    linarith [min_le_right (min η₁ η₂) (D / 3)]
  have hopen : ∀ c : ℝ, IsOpen {u | η < |Real.sin (Real.pi * (u - c))|} := fun c =>
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨Ψ, hΨ, hproj, hΨ₁, hΨ₂⟩ := Skein.exists_combined_family hΦ₁ hΦ₂ hc₁ hc₂ fun k t => by
    by_cases hki : k = i
    · rcases lt_or_ge η |Real.sin (Real.pi * (t - s₀))| with h | h
      · exact .inl (Filter.Eventually.mono ((hopen s₀).mem_nhds h)
          fun u hu s => ho₁ k (s, u) (.inr hu))
      by_cases hkj : k = j
      · exact .inr (Filter.Eventually.mono ((hopen t₀).mem_nhds (happart (hki.symm.trans hkj) h))
          fun u hu s => ho₂ k (s, u) (.inr hu))
      · exact .inr (.of_forall fun u s => ho₂ k (s, u) (.inl hkj))
    · exact .inl (.of_forall fun u s => ho₁ k (s, u) (.inl hki))
  have hzero : ∀ k t, Ψ k (0, t) = L.band k t := fun k t => by
    by_cases h : ∀ s', Φ₁ k (s', t) = L.band k t
    · rw [hΨ₂ k 0 t h, hz₂]
    · have h' : k = i ∧ |Real.sin (Real.pi * (t - s₀))| ≤ η := by
        by_contra hn
        rw [not_and_or, not_le] at hn
        exact h fun s' => ho₁ k (s', t) hn
      rw [hΨ₁ k 0 t fun s' => ho₂ k (s', t) ?_, hz₁]
      by_cases hkj : k = j
      exacts [.inr (happart (h'.1.symm.trans hkj) h'.2), .inl hkj]
  -- the coordinates of the window
  set α : ℝ → ℝ × ℝ := fun u => planeProj (A i u) with hα
  set β : ℝ → ℝ × ℝ := fun u => planeProj (A j u) with hβ
  have hcoord : ∀ {k u}, p (L.curve k u) ∈ range W₀.base →
      ContDiffAt ℝ ∞ (fun v => planeProj (A k v)) u := fun h =>
    contDiff_planeProj.contDiffAt.comp _ (W₀.contDiffAt_coord L h)
  set det : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun v w => v.1 * w.2 - v.2 * w.1
  set d₀ := det (deriv α s₀) (deriv β t₀)
  have hd₀ : d₀ ≠ 0 := by
    intro h0
    have hli := hr.transverse i j s₀ t₀ (hi.trans hj.symm) hne
    rw [W₀.shadowVelocity_eq L (hbase hi), W₀.shadowVelocity_eq L (hbase hj),
      (hx0 hi).2, (hx0 hj).2] at hli
    have hli' : LinearIndependent ℝ ![deriv α s₀, deriv β t₀] := by
      let L₀ : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I W₀.base 0
      refine LinearIndependent.of_comp L₀.toLinearMap ?_
      rw [show L₀.toLinearMap ∘ ![deriv α s₀, deriv β t₀] = ![L₀ (deriv α s₀), L₀ (deriv β t₀)]
        from funext fun m => by fin_cases m <;> rfl]
      exact hli
    rw [LinearIndependent.pair_iff] at hli'
    have h1 := (hli' (deriv β t₀).2 (-(deriv α s₀).2) (Prod.ext (by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]; linarith)
      (by simp [mul_comm]))).2
    have h2 := (hli' (deriv β t₀).1 (-(deriv α s₀).1) (Prod.ext (by simp [mul_comm]) (by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]; linarith))).2
    simpa using (hli' 1 0 (by simp [Prod.ext (x := deriv α s₀) (y := 0) (by simpa using h2)
      (by simpa using h1)])).1
  set G : ℝ × ℝ → ℝ × ℝ := fun q => α q.1 + β q.2
  have hG0 : G (s₀, t₀) = 0 := by simp [G, α, β, (hx0 hi).2, (hx0 hj).2]
  have hGd : ∀ {q : ℝ × ℝ}, p (L.curve i q.1) ∈ range W₀.base →
      p (L.curve j q.2) ∈ range W₀.base →
      ContDiffAt ℝ ∞ G q ∧ ∀ v, fderiv ℝ G q v = v.1 • deriv α q.1 + v.2 • deriv β q.2 := by
    intro q h₁ h₂
    refine ⟨((hcoord h₁).comp q contDiffAt_fst).add ((hcoord h₂).comp q contDiffAt_snd),
      fun v => ?_⟩
    have h := (((hcoord h₁).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp
      (f := fun q : ℝ × ℝ => q.1) q hasFDerivAt_fst).add
      (((hcoord h₂).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp
      (f := fun q : ℝ × ℝ => q.2) q hasFDerivAt_snd)
    rw [show fderiv ℝ G q = _ from h.fderiv]
    rfl
  have hinjG : ∀ {q : ℝ × ℝ} {g : ℝ × ℝ →L[ℝ] ℝ × ℝ},
      (∀ v, g v = v.1 • deriv α q.1 + v.2 • deriv β q.2) →
      det (deriv α q.1) (deriv β q.2) ≠ 0 → Injective g := by
    intro q g hg hdet
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hg, Prod.ext_iff] at hv
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at hv
    have e1 : v.1 * det (deriv α q.1) (deriv β q.2) = 0 := by
      linear_combination (deriv β q.2).2 * hv.1 - (deriv β q.2).1 * hv.2
    have e2 : v.2 * det (deriv α q.1) (deriv β q.2) = 0 := by
      linear_combination (deriv α q.1).1 * hv.2 - (deriv α q.1).2 * hv.1
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_right hdet) ((mul_eq_zero.1 e2).resolve_right hdet)
  have hGbij : Bijective (fderiv ℝ G (s₀, t₀)) :=
    ⟨hinjG (hGd (hx0 hi).1 (hx0 hj).1).2 hd₀, LinearMap.surjective_of_injective
      (f := (fderiv ℝ G (s₀, t₀)).toLinearMap) (hinjG (hGd (hx0 hi).1 (hx0 hj).1).2 hd₀)⟩
  obtain ⟨U, hU, hUinj⟩ := Skein.exists_injOn_of_bijective_fderiv (p := (s₀, t₀))
    (hGd (hx0 hi).1 (hx0 hj).1).1 hGbij
  set r := min (min r₁ r₂) η
  have hrpos : 0 < r := lt_min (lt_min hr₁ hr₂) hη
  have hgood : ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, t₀), q ∈ U ∧ p (L.curve i q.1) ∈ range W₀.base ∧
      p (L.curve j q.2) ∈ range W₀.base ∧ det (deriv α q.1) (deriv β q.2) ≠ 0 ∧
      |Real.sin (Real.pi * (q.1 - s₀))| ≤ r ∧ |Real.sin (Real.pi * (q.2 - t₀))| ≤ r := by
    have hs : Tendsto Prod.fst (𝓝 (s₀, t₀)) (𝓝 s₀) := continuous_fst.tendsto' _ _ rfl
    have ht : Tendsto Prod.snd (𝓝 (s₀, t₀)) (𝓝 t₀) := continuous_snd.tendsto' _ _ rfl
    have hαc : ContinuousAt (deriv α) s₀ :=
      ((hcoord (hx0 hi).1).derivWithin (m := 0) (by simp)).continuousAt
    have hβc : ContinuousAt (deriv β) t₀ :=
      ((hcoord (hx0 hj).1).derivWithin (m := 0) (by simp)).continuousAt
    have hdc : ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, t₀), det (deriv α q.1) (deriv β q.2) ≠ 0 := by
      have h1 := hαc.tendsto.comp hs
      have h2 := hβc.tendsto.comp ht
      exact (((h1.fst_nhds).mul h2.snd_nhds).sub (h1.snd_nhds.mul h2.fst_nhds)).eventually_ne hd₀
    have hsin : ∀ c : ℝ, ∀ᶠ u in 𝓝 c, |Real.sin (Real.pi * (u - c))| ≤ r := fun c =>
      (((by fun_prop : Continuous fun u => |Real.sin (Real.pi * (u - c))|).tendsto' c 0
        (by simp)).eventually (eventually_le_nhds hrpos))
    filter_upwards [hU, hs.eventually (hbase hi), ht.eventually (hbase hj), hdc,
      hs.eventually (hsin s₀), ht.eventually (hsin t₀)] with q a b c d e f using ⟨a, b, c, d, e, f⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hgood
  obtain ⟨V, hV, hiso⟩ := exists_crossing_isolation hp hr hne (hi.trans hj.symm) hρ
  rw [hi] at hV
  have hV' : ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, t₀), W₀.base (G q) ∈ V :=
    (W₀.isSurfaceWindow.1.continuous.continuousAt.comp
      ((hGd (hx0 hi).1 (hx0 hj).1).1.continuousAt)).eventually_mem
      (by rwa [comp_apply, hG0, hW0])
  obtain ⟨ρ', hρ', hball'⟩ := Metric.eventually_nhds_iff.1 hV'
  set m := min ρ ρ'
  have hm : 0 < m := lt_min hρ hρ'
  set δ := m / (3 * (|d₀| + 1))
  have hδ : 0 < δ := by positivity
  set σ : ℝ → ℝ := fun u => s₀ + δ * Skein.Torus.squash u with hσ
  set τ : ℝ → ℝ := fun w => t₀ + δ * d₀ * Skein.Torus.squash w with hτ
  have hsmall : ∀ z : ℝ × ℝ, dist (σ z.1, τ z.2) (s₀, t₀) < m := fun z => by
    have h3 : δ * (3 * (|d₀| + 1)) = m := div_mul_cancel₀ _ (by positivity)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [hσ, hτ, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
    have h1 := Skein.Torus.squash_abs_lt z.1
    have h2 := Skein.Torus.squash_abs_lt z.2
    refine max_lt ?_ ?_
    · nlinarith [mul_lt_mul_of_pos_left h1 hδ, mul_nonneg hδ.le (abs_nonneg d₀)]
    · nlinarith [mul_le_mul_of_nonneg_left h2.le (mul_nonneg hδ.le (abs_nonneg d₀))]
  have hrect : ∀ z : ℝ × ℝ, _ := fun z => hball ((hsmall z).trans_le (min_le_left _ _))
  set P : ℝ × ℝ → ℝ × ℝ := fun z => G (σ z.1, τ z.2) with hP
  set h : ℝ × ℝ → ℝ := fun z =>
    A i (σ z.1) 2 - κ * Skein.bend (z.1 ^ 2) + (A j (τ z.2) 2 - A j t₀ 2) with hh
  have hσd : ContDiff ℝ ∞ σ := contDiff_const.add (contDiff_const.mul Skein.Torus.contDiff_squash)
  have hτd : ContDiff ℝ ∞ τ := contDiff_const.add (contDiff_const.mul Skein.Torus.contDiff_squash)
  have hστ : ContDiff ℝ ∞ fun z : ℝ × ℝ => (σ z.1, τ z.2) :=
    (hσd.comp contDiff_fst).prodMk (hτd.comp contDiff_snd)
  have hPsm : ContDiff ℝ ∞ P := contDiff_iff_contDiffAt.2 fun z =>
    (hGd (hrect z).2.1 (hrect z).2.2.1).1.comp z hστ.contDiffAt
  have hhsm : ContDiff ℝ ∞ h := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    have h2 : ∀ {k u}, p (L.curve k u) ∈ range W₀.base → ContDiffAt ℝ ∞ (fun v => A k v 2) u :=
      fun hu => (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp _
        (W₀.contDiffAt_coord L hu)
    refine (((h2 (hrect z).2.1).comp z (hσd.comp contDiff_fst).contDiffAt).sub
      (contDiffAt_const.mul ((Skein.contDiff_bend.comp (contDiff_fst.pow 2)).contDiffAt))).add
      (((h2 (hrect z).2.2.1).comp z (hτd.comp contDiff_snd).contDiffAt).sub contDiffAt_const)
  have hσder : ∀ u, HasDerivAt σ (δ * deriv Skein.Torus.squash u) u := fun u =>
    ((Skein.Torus.contDiff_squash.differentiable (by simp) u).hasDerivAt.const_mul δ).const_add s₀
  have hτder : ∀ w, HasDerivAt τ (δ * d₀ * deriv Skein.Torus.squash w) w := fun w =>
    ((Skein.Torus.contDiff_squash.differentiable (by simp) w).hasDerivAt.const_mul
      (δ * d₀)).const_add t₀
  have hPd : ∀ z v, fderiv ℝ P z v =
      (δ * deriv Skein.Torus.squash z.1 * v.1) • deriv α (σ z.1) +
        (δ * d₀ * deriv Skein.Torus.squash z.2 * v.2) • deriv β (τ z.2) := fun z v => by
    have hd := ((hσder z.1).hasFDerivAt.comp (f := fun q : ℝ × ℝ => q.1) z hasFDerivAt_fst).prodMk
      ((hτder z.2).hasFDerivAt.comp (f := fun q : ℝ × ℝ => q.2) z hasFDerivAt_snd)
    have hG' := hGd (hrect z).2.1 (hrect z).2.2.1
    rw [show fderiv ℝ P z = _ from
      ((hG'.1.differentiableAt (by simp)).hasFDerivAt.comp z hd).fderiv]
    simp only [ContinuousLinearMap.comp_apply, hG'.2]
    simp [mul_comm]
  have hσ0 : σ 0 = s₀ := by simp [hσ, Skein.Torus.squash_eq_self]
  have hτ0 : τ 0 = t₀ := by simp [hτ, Skein.Torus.squash_eq_self]
  obtain ⟨W, hWb, hWs⟩ := W₀.exists_reparam (P := P) (h := h) (κ := κ) hPsm
    (fun z w e => by
      have := hUinj (hrect z).1 (hrect w).1 e
      simp only [hσ, hτ, Prod.ext_iff, add_right_inj, mul_right_inj' hδ.ne',
        mul_right_inj' (mul_ne_zero hδ.ne' hd₀)] at this
      exact Prod.ext (Skein.Torus.squash_injective this.1) (Skein.Torus.squash_injective this.2))
    (fun z => by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [hPd, ← (hGd (hrect z).2.1 (hrect z).2.2.1).2 (_, _)] at hv
      have h0 := (injective_iff_map_eq_zero _).1
        (hinjG (hGd (hrect z).2.1 (hrect z).2.2.1).2 (hrect z).2.2.2.1) _ hv
      simp [Prod.ext_iff, hδ.ne', hd₀, (Skein.Torus.deriv_squash_pos _).ne'] at h0
      exact Prod.ext h0.1 h0.2)
    (by
      simp only [hPd, Prod.fst_zero, Prod.snd_zero, hσ0, hτ0,
        Skein.Torus.deriv_squash_eq_one (x := 0) (by simp), Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have : 0 < δ * δ * (d₀ * d₀) := mul_pos (mul_pos hδ hδ) (mul_self_pos.2 hd₀)
      calc (0 : ℝ) < δ * δ * (d₀ * d₀) := this
        _ = _ := by simp only [d₀, det]; ring)
    hhsm hκ
  have hWspace : ∀ q, W.space q = W₀.space (verticalShear P h κ q) := congrFun hWs
  have hax₁ : ∀ u, W.space !₂[u, 0, Skein.bend (u ^ 2)] = L.curve i (σ u) := fun u => by
    rw [hWspace, ← hsp (hrect (u, 0)).2.1]
    refine congrArg W₀.space ?_
    have e : P (u, 0) = planeProj (A i (σ u)) := by
      simp [hP, G, α, β, hτ0, (hx0 hj).2]
    ext k; fin_cases k
    · simpa [verticalShear, planeProj] using congrArg Prod.fst e
    · simpa [verticalShear, planeProj] using congrArg Prod.snd e
    · simp [verticalShear, planeProj, hh, hτ0]
  have hax₂ : ∀ w, W.space !₂[0, w, 0] = L.curve j (τ w) := fun w => by
    rw [hWspace, ← hsp (hrect (0, w)).2.2.1]
    refine congrArg W₀.space ?_
    have e : P (0, w) = planeProj (A j (τ w)) := by
      simp [hP, G, α, β, hσ0, (hx0 hi).2]
    ext k; fin_cases k
    · simpa [verticalShear, planeProj] using congrArg Prod.fst e
    · simpa [verticalShear, planeProj] using congrArg Prod.snd e
    · simp [verticalShear, planeProj, hh, hσ0]
      rw [zero_pow two_ne_zero] at hκeq
      linarith
  have hWrange : range W.base ⊆ V ∩ range W₀.base := by
    rw [hWb]
    rintro _ ⟨z, rfl⟩
    exact ⟨hball' ((hsmall z).trans_le (min_le_right _ _)), mem_range_self _⟩
  have hshift : ∀ (k : Fin L.numComponents) (t : ℝ) (n : ℤ),
      L.curve k (t + n) = L.curve k t :=
    fun k t n => by simpa using (L.periodic_curve k).int_mul n t
  have hsinshift : ∀ {t c : ℝ} (n : ℤ),
      |Real.sin (Real.pi * (t + n - c))| = |Real.sin (Real.pi * (t - c))| := fun {t c} n => by
    rw [show Real.pi * (t + n - c) = Real.pi * (t - c) + n * Real.pi by ring,
      Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  -- a point of the link over the window is on one of the axes, near the right parameter
  have hover : ∀ k t, p (L.curve k t) ∈ range W.base →
      ((∃ u, L.curve k t = W.space !₂[u, 0, Skein.bend (u ^ 2)]) ∧ k = i ∧
        |Real.sin (Real.pi * (t - s₀))| ≤ r) ∨
      ((∃ w, L.curve k t = W.space !₂[0, w, 0]) ∧ k = j ∧
        |Real.sin (Real.pi * (t - t₀))| ≤ r) := by
    intro k t hk
    obtain ⟨z, hz⟩ := hk
    rw [hWb] at hz
    have hW₀k : p (L.curve k t) ∈ range W₀.base := ⟨_, hz⟩
    have hG : planeProj (A k t) = P z := W₀.planeProj_eq (by rw [hsp hW₀k]; exact hz.symm)
    rcases hiso k t (hWrange (hWb ▸ ⟨z, hz⟩)).1 with ⟨rfl, n, hn⟩ | ⟨rfl, n, hn⟩
    · have hd : dist (t + n, t₀) (s₀, t₀) < ρ := by simpa [Prod.dist_eq, Real.dist_eq, hρ] using hn
      obtain ⟨hmU, -, -, -, hsin, -⟩ := hball hd
      refine .inl ⟨⟨z.1, ?_⟩, rfl, by rwa [hsinshift] at hsin⟩
      have he : G (t + n, t₀) = P z := by
        simp only [G, β, (hx0 hj).2, add_zero, hα]
        rw [show A k (t + n) = A k t by simp only [A, FibreWindow.coord, hshift]]
        exact hG
      rw [hax₁, ← show t + n = σ z.1 from congrArg Prod.fst (hUinj hmU (hrect z).1 he), hshift]
    · have hd : dist (s₀, t + n) (s₀, t₀) < ρ := by simpa [Prod.dist_eq, Real.dist_eq, hρ] using hn
      obtain ⟨hmU, -, -, -, -, hsin⟩ := hball hd
      refine .inr ⟨⟨z.2, ?_⟩, rfl, by rwa [hsinshift] at hsin⟩
      have he : G (s₀, t + n) = P z := by
        simp only [G, α, (hx0 hi).2, zero_add, hβ]
        rw [show A k (t + n) = A k t by simp only [A, FibreWindow.coord, hshift]]
        exact hG
      rw [hax₂, ← show t + n = τ z.2 from congrArg Prod.snd (hUinj hmU (hrect z).1 he), hshift]
  have haxes : ∀ u : ℝ,
      (!₂[u, 0, Skein.bend (u ^ 2)] : EuclideanSpace ℝ (Fin 3)) ∈ Skein.crossingModel ∧
      (!₂[0, u, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Skein.crossingModel := fun u =>
    ⟨.inl ⟨by simp, by simp⟩, .inr ⟨by simp, by simp⟩⟩
  -- the framing of the new link over the window
  have hframe : ∀ k t q, L.curve k t = W.space q →
      Ψ k (1, t) = tangentMap (𝓡 3) J W.space ⟨q, Skein.vertical⟩ := by
    intro k t q hq
    have hk : p (L.curve k t) ∈ range W.base := ⟨planeProj q, by rw [hq, W.proj_space]⟩
    have hk₀ := (hWrange hk).2
    have hAq : A k t = verticalShear P h κ q :=
      W₀.isPositiveEmbedding.1.injective (by rw [hsp hk₀, hq, hWspace])
    have hle : r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ η := ⟨(min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
    have hval : Ψ k (1, t) =
        tangentMap (𝓡 3) J W₀.space ⟨A k t, κ • Skein.vertical⟩ := by
      rcases hover k t hk with ⟨-, rfl, hs⟩ | ⟨-, rfl, hs⟩
      · rw [hΨ₁ k 1 t fun s' => ho₂ k (s', t) ?_, hin₁ t (hs.trans hle.1) hk₀]
        by_cases hkj : k = j
        exacts [.inr (happart hkj (hs.trans hle.2.2)), .inl hkj]
      · rw [hΨ₂ k 1 t fun s' => ho₁ k (s', t) ?_, hin₂ t (hs.trans hle.2.1) hk₀]
        by_cases hki : k = i
        · refine .inr (lt_of_not_ge fun h' => ?_)
          exact (happart hki.symm h').not_ge (hs.trans hle.2.2)
        · exact .inl hki
    rw [hval, hWs, tangentMap_comp_at _
      (W₀.isPositiveEmbedding.2.1.mdifferentiable (by simp) _)
      ((contDiff_verticalShear hPsm hhsm).contMDiff.mdifferentiable (n := ∞) (by simp) _)]
    refine congrArg _ (TotalSpace.ext hAq (heq_of_eq ?_))
    show κ • Skein.vertical = mfderiv (𝓡 3) (𝓡 3) (verticalShear P h κ) q Skein.vertical
    rw [mfderiv_eq_fderiv]
    refine Eq.trans ?_ (fderiv_verticalShear_apply hPsm hhsm q Skein.vertical).symm
    ext a
    fin_cases a <;> simp [Skein.vertical, planeProj, Prod.mk_zero_zero]
  refine ⟨W, Ψ, hΨ, (hΨ.member 1).support \ TotalSpace.proj ⁻¹' (W.space '' Skein.modelBox), ?_,
    hWrange.trans (fun y hy => hWN hy.2), ?_, hproj, hzero, fun k q hq => ?_, ⟨?_, ?_⟩,
    fun y hy hpy => ?_⟩
  · rw [hWb, comp_apply, show P 0 = G (σ 0, τ 0) from rfl, hσ0, hτ0, hG0, hW0]
  · exact .trans _ (hΨ.member 0) _
      (isIsotopic_of_band_eq (Equiv.refl _) fun k => funext (hzero k)) hΨ.isIsotopic
  · obtain ⟨s', t'⟩ := q
    have h1 : ∀ s, Φ₁ k (s, t') = L.band k t' := fun s => ho₁ k _ <| by
      by_contra hn
      rw [not_or, not_not, not_lt] at hn
      obtain ⟨rfl, hn⟩ := hn
      exact hq (hN₁ t' (hn.trans ((min_le_left _ _).trans (min_le_left _ _))))
    rw [hΨ₂ k s' t' h1]
    refine ho₂ k _ ?_
    by_contra hn
    rw [not_or, not_not, not_lt] at hn
    obtain ⟨rfl, hn⟩ := hn
    exact hq (hN₂ t' (hn.trans ((min_le_left _ _).trans (min_le_right _ _))))
  · exact Set.disjoint_left.2 fun a ⟨b, hb, e⟩ ha => hb.2 (e ▸ ha :)
  · refine Subset.antisymm (fun a ha => ?_) (union_subset sdiff_subset ?_)
    · by_cases hb : a.proj ∈ W.space '' Skein.modelBox
      · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 ha
        obtain ⟨q, hq, e⟩ := hb
        have hq' : L.curve k t = W.space q := (hproj k (1, t)).symm.trans e.symm
        refine .inr ⟨q, ⟨?_, hq⟩, (hframe k t q hq').symm⟩
        rcases hover k t ⟨planeProj q, by rw [hq', W.proj_space]⟩ with ⟨⟨u, hu⟩, -⟩ | ⟨⟨w, hw⟩, -⟩
        · rw [W.isPositiveEmbedding.1.injective (hq'.symm.trans hu)]; exact (haxes u).1
        · rw [W.isPositiveEmbedding.1.injective (hq'.symm.trans hw)]; exact (haxes w).2
      · exact .inl ⟨ha, hb⟩
    · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
      rcases hq with ⟨h1, h2⟩ | ⟨h0, h2⟩
      · refine mem_iUnion.2 ⟨i, σ (q 0), hframe i _ q ?_⟩
        rw [← hax₁]; congr 1; ext a; fin_cases a <;> simp [h1, h2]
      · refine mem_iUnion.2 ⟨j, τ (q 1), hframe j _ q ?_⟩
        rw [← hax₂]; congr 1; ext a; fin_cases a <;> simp [h0, h2]
  · obtain ⟨k, t, rfl⟩ := mem_image_iff.1 hy
    rcases hover k t hpy with ⟨⟨u, hu⟩, -⟩ | ⟨⟨w, hw⟩, -⟩
    exacts [⟨_, (haxes u).1, hu.symm⟩, ⟨_, (haxes w).2, hw.symm⟩]

end FramedLink

end Canon
