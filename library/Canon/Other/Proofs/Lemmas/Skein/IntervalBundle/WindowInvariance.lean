import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BracketEvaluation
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscCollar
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscInvariance
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.SpokedFraming
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.WindowMove

/-!
# Invariance under window moves

A window move is an isotopy over a disc of a window at which, after a change of the coordinates
and of the framing near the circle, the link has spokes. A function with the laws of the bracket
therefore does not change in it.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FramedLink

omit [FiniteDimensional ℝ E'] [T2Space M] in
/-- A family moving the link over a closed set and a change of its framing away from an open
neighbourhood of that set are one family. -/
lemma IsSmoothFamily.exists_merged {L : FramedLink J M}
    {Φ Ψ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M} (hΦ : IsSmoothFamily Φ)
    (hΨ : IsSmoothFamily Ψ) {U C : Set M} (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (hc : ∀ i q, (Ψ i q).proj = L.curve i q.2)
    (hUΨ : ∀ i q, L.curve i q.2 ∈ U → Ψ i q = L.band i q.2)
    (hCΦ : ∀ i q, L.curve i q.2 ∉ C → Φ i q = L.band i q.2) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∃ (G : Fin L.numComponents → ℝ × ℝ → TangentBundle J M) (_ : IsSmoothFamily G),
      (∀ i a t, L.curve i t ∈ U → G i (a, t) = Φ i (f a, t)) ∧
      (∀ i a t, L.curve i t ∉ C → G i (a, t) = Ψ i (g a, t)) ∧
      ∀ i a t, (G i (a, t)).proj = (Φ i (f a, t)).proj := by
  classical
  set G : Fin L.numComponents → ℝ × ℝ → TangentBundle J M := fun i q =>
    if L.curve i q.2 ∈ U then Φ i (f q.1, q.2) else Ψ i (g q.1, q.2) with hG
  have e₁ : ∀ i a t, L.curve i t ∈ U → G i (a, t) = Φ i (f a, t) :=
    fun i a t h => if_pos h
  have e₂ : ∀ i a t, L.curve i t ∉ C → G i (a, t) = Ψ i (g a, t) := fun i a t h => by
    by_cases hu : L.curve i t ∈ U
    · rw [e₁ i a t hu, hUΨ i _ hu, hCΦ i _ h]
    · exact if_neg hu
  have e₃ : ∀ i a t, (G i (a, t)).proj = (Φ i (f a, t)).proj := fun i a t => by
    by_cases hu : L.curve i t ∈ U
    · rw [e₁ i a t hu]
    · rw [e₂ i a t fun h => hu (hCU h), hc, hCΦ i _ fun h => hu (hCU h)]
      rfl
  have near : ∀ i t, (∀ᶠ u in 𝓝 t, L.curve i u ∈ U) ∨ ∀ᶠ u in 𝓝 t, L.curve i u ∉ C := by
    intro i t
    have hcont := (L.contMDiff_curve i).continuous.continuousAt (x := t)
    by_cases hu : L.curve i t ∈ U
    · exact .inl (hcont.eventually_mem (hU.mem_nhds hu))
    · exact .inr (hcont.eventually_mem (hC.isOpen_compl.mem_nhds fun h => hu (hCU h)))
  refine ⟨G, ⟨fun i q => ?_, fun a => ⟨fun i t => ?_, fun i t => ?_, fun i j u v h => ?_,
    fun i t => ?_⟩⟩, e₁, e₂, e₃⟩
  · rcases near i q.2 with h | h
    · exact (((hΦ.1 i).comp ((hf.comp contDiff_fst).prodMk contDiff_snd).contMDiff) q
        ).congr_of_eventuallyEq ((continuousAt_snd.eventually h).mono fun x hx => e₁ i _ _ hx)
    · exact (((hΨ.1 i).comp ((hg.comp contDiff_fst).prodMk contDiff_snd).contMDiff) q
        ).congr_of_eventuallyEq ((continuousAt_snd.eventually h).mono fun x hx => e₂ i _ _ hx)
  · rcases near i t with h | h
    · exact ((hΦ.2 (f a)).smooth i t).congr_of_eventuallyEq (h.mono fun u hu => e₁ i a u hu)
    · exact ((hΨ.2 (g a)).smooth i t).congr_of_eventuallyEq (h.mono fun u hu => e₂ i a u hu)
  · simp only [hG, (L.periodic_curve i) t, (hΦ.2 (f a)).periodic i t, (hΨ.2 (g a)).periodic i t]
  · exact (hΦ.2 (f a)).injective i j u v (by simpa only [e₃] using h)
  · rcases near i t with h | h
    · rw [funext fun u => e₃ i a u, e₁ i a t h.self_of_nhds]
      exact (hΦ.2 (f a)).independent i t
    · have he : (fun u => (G i (a, u)).proj) =ᶠ[𝓝 t] fun u => (Ψ i (g a, u)).proj :=
        h.mono fun u hu => congrArg TotalSpace.proj (e₂ i a u hu)
      rw [e₂ i a t h.self_of_nhds]
      simp only [curveVelocity, he.mfderiv_eq]
      exact (hΨ.2 (g a)).independent i t

end FramedLink

namespace FibreWindow

variable {W : FibreWindow I o p} {c c' r : ℝ} {Θ : Set (ℝ × ℝ)} {T : FramedLink J M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- Shells grow with their width. -/
lemma shell_subset_shell (h : c' ≤ c) : shell c' ⊆ shell c := fun _ hq =>
  ⟨(Real.exp_le_exp.2 (by linarith)).trans_lt hq.1,
    hq.2.trans_le (Real.exp_le_exp.2 (by linarith))⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- Spokes in a shell are spokes in a narrower one. -/
lemma HasSpokes.mono (h : W.HasSpokes c Θ T) (h0 : 0 < c') (hle : c' ≤ c) :
    W.HasSpokes c' Θ T :=
  ⟨h0, h.unit, fun z hz => h.mem_iff z (shell_subset_shell hle hz)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- In the shell the points of a link with spokes are on the spokes. -/
lemma HasSpokes.exists_eq_spokePoint (h : W.HasSpokes c Θ T) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ shell c) (hm : W.space q ∈ T.image) :
    ∃ θ ∈ Θ, ∃ τ, q = (spokePoint θ τ).proj := by
  obtain ⟨ζ, hζ, e⟩ := hm
  have hback := tangentMap_invFun_right W.isPositiveEmbedding.2.1 W.isPositiveEmbedding.1
    W.bijective_mfderiv_space (z := ζ) ⟨q, e.symm⟩
  have hq' : (tangentMap J (𝓡 3) (invFun W.space) ζ).proj = q := by
    show invFun W.space ζ.proj = q
    rw [e, leftInverse_invFun W.isPositiveEmbedding.1.injective q]
  obtain ⟨θ, hθ, τ, hτ⟩ := (h.mem_iff _ (hq'.symm ▸ hq)).1 (hback.symm ▸ hζ)
  exact ⟨θ, hθ, τ, hq'.symm.trans (congrArg TotalSpace.proj hτ)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- No crossing lies over a shell of spokes. -/
theorem HasSpokes.isState (h : W.HasSpokes c Θ T) {L₀ : FramedLink J M}
    (hr : Real.exp (-(2 * c)) < r ^ 2) (hreg : T.IsRegularShadow I p)
    (ha : W.AgreesOutside r L₀ T) : W.IsState r L₀ T := by
  refine ⟨hreg, ha, ?_⟩
  rintro x ⟨y, hy, y', hy', hne, hpy, hpy'⟩ ⟨z, hz, rfl⟩
  by_contra hout
  have hz' : r ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := not_lt.1 fun hlt => hout ⟨z, hlt, rfl⟩
  have hc : (1 : ℝ) < Real.exp (2 * c) := Real.one_lt_exp_iff.2 (by linarith [h.pos])
  have key : ∀ y ∈ T.image, p y = W.base z → W.space !₂[z.1, z.2, 0] = y := by
    intro y hy hpy
    obtain ⟨q, rfl, -⟩ := W.exists_space_eq ⟨z, hpy.symm⟩
    have hqz : planeProj q = z := W.planeProj_eq hpy
    have hd : axisDistSq q = z.1 ^ 2 + z.2 ^ 2 := by rw [← hqz]; rfl
    obtain ⟨θ, hθ, τ, e⟩ := h.exists_eq_spokePoint
      ⟨hd ▸ hr.trans_le hz', hd ▸ lt_of_le_of_lt hz hc⟩ hy
    refine congrArg W.space ?_
    subst hqz e
    ext i
    fin_cases i <;> simp [planeProj, spokePoint]
  exact hne ((key y hy hpy).symm.trans (key y' hy' hpy'))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- A link with spokes runs monotonely through their shell. -/
theorem HasSpokes.isCollared (h : W.HasSpokes c Θ T) (hΘ : Θ.Finite)
    (him : ∀ i t, T.shadowVelocity I p i t ≠ 0) (hr : Real.exp (-(2 * c)) ≤ r ^ 2) :
    W.IsCollared r T := by
  intro i t ht htr
  have hc : (1 : ℝ) < Real.exp (2 * c) := Real.one_lt_exp_iff.2 (by linarith [h.pos])
  have hpt : p (T.curve i t) ∈ range W.base := W.proj_mem_range_of_mem_tube ht
  set a := W.coord T i
  have hat : W.space (a t) = T.curve i t := W.space_coord T hpt
  have ha : ContDiffAt ℝ ∞ a t := W.contDiffAt_coord T hpt
  have hshell : a t ∈ shell c := by
    refine ⟨hr.trans_lt (not_le.1 fun hle => htr ⟨a t, hle, hat⟩), ?_⟩
    obtain ⟨q, hq, e⟩ := ht
    rw [← hat] at e
    rw [← W.isPositiveEmbedding.1.injective e]
    exact lt_of_le_of_lt (by simpa using hq) hc
  have hopen : IsOpen (shell c) :=
    (isOpen_lt continuous_const contDiff_axisDistSq.continuous).inter
      (isOpen_lt contDiff_axisDistSq.continuous continuous_const)
  have hev : ∀ᶠ u in 𝓝 t, ∃ θ ∈ Θ, ∃ τ, a u = (spokePoint θ τ).proj := by
    have hpr : ∀ᶠ u in 𝓝 t, T.curve i u ∈ range W.space :=
      (T.contMDiff_curve i).continuous.continuousAt.eventually_mem
        (W.isPositiveEmbedding.1.isOpen_range.mem_nhds ⟨_, hat⟩)
    filter_upwards [ha.continuousAt.eventually_mem (hopen.mem_nhds hshell), hpr] with u hu hu'
    exact h.exists_eq_spokePoint hu (by
      rw [show W.space (a u) = T.curve i u from invFun_eq hu']
      exact FramedLink.mem_image_iff.2 ⟨i, u, rfl⟩)
  -- the direction of the spoke is locally constant
  set D : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun q =>
    (Real.sqrt (axisDistSq q))⁻¹ • planeProj q
  have hD : ∀ {θ : ℝ × ℝ}, θ ∈ Θ → ∀ τ, D (spokePoint θ τ).proj = θ := fun {θ} hθ τ => by
    simp only [D, axisDistSq_spokePoint (h.unit θ hθ)]
    rw [show Real.exp (2 * τ) = Real.exp τ * Real.exp τ by rw [← Real.exp_add]; ring_nf,
      Real.sqrt_mul_self (Real.exp_pos τ).le]
    ext <;> simp [planeProj, spokePoint]
  obtain ⟨θ, hθ, τ, he⟩ := hev.self_of_nhds
  have hDc : ContinuousAt (fun u => D (a u)) t := by
    refine ((((contDiff_axisDistSq.continuous.continuousAt.comp ha.continuousAt).sqrt).inv₀ ?_)
      ).smul (contDiff_planeProj.continuous.continuousAt.comp ha.continuousAt)
    simp [he, axisDistSq_spokePoint (h.unit θ hθ), (Real.exp_pos _).le, Real.exp_ne_zero]
  have hev' : ∀ᶠ u in 𝓝 t, ∃ τ, a u = (spokePoint θ τ).proj := by
    filter_upwards [hev, hDc.eventually_mem ((hΘ.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      (show D (a t) ∉ Θ \ {θ} by simp [he, hD hθ]))] with u hu hu'
    obtain ⟨θ', hθ', τ', e⟩ := hu
    obtain rfl : θ' = θ := by_contra fun hne => hu' ⟨(e ▸ hD hθ' τ').symm ▸ hθ', by
      rw [e, hD hθ' τ']; exact hne⟩
    exact ⟨τ', e⟩
  set g : ℝ → ℝ := fun u => θ.1 * a u 0 + θ.2 * a u 1
  have hg : DifferentiableAt ℝ g t :=
    ((((contDiff_piLp 2).1 contDiff_id 0).contDiffAt.comp t ha).differentiableAt (by simp)
      |>.const_mul _).add ((((contDiff_piLp 2).1 contDiff_id 1).contDiffAt.comp t
        ha).differentiableAt (by simp) |>.const_mul _)
  have hge : ∀ᶠ u in 𝓝 t, planeProj (a u) = g u • θ ∧ axisDistSq (a u) = g u ^ 2 := by
    filter_upwards [hev'] with u ⟨τ, hu⟩
    have hgu : g u = Real.exp τ := by
      simp only [g, hu, spokePoint]
      simp
      linear_combination Real.exp τ * h.unit θ hθ
    rw [hgu, hu, axisDistSq_spokePoint (h.unit θ hθ)]
    refine ⟨by ext <;> simp [planeProj, spokePoint], ?_⟩
    rw [← Real.exp_nat_mul]; norm_num
  have hg0 : g t ≠ 0 := fun h0 => by
    have := hge.self_of_nhds.2
    rw [h0, he, axisDistSq_spokePoint (h.unit θ hθ)] at this
    simp at this
  have hg1 : deriv g t ≠ 0 := fun h0 => him i t <| by
    have hwin : ∀ᶠ u in 𝓝 t, p (T.curve i u) ∈ range W.base :=
      ((T.contMDiff_curve i).continuous.continuousAt.eventually_mem
        (W.isPositiveEmbedding.1.isOpen_range.mem_nhds ⟨_, hat⟩)).mono fun u ⟨q, hq⟩ =>
          ⟨planeProj q, by rw [← hq, W.proj_space]⟩
    have he : (fun u => planeProj (a u)) =ᶠ[𝓝 t] fun u => g u • θ := hge.mono fun u hu => hu.1
    have hd : deriv (fun u => planeProj (a u)) t = 0 := by
      rw [he.deriv_eq, deriv_smul_const hg, h0, zero_smul]
    exact (W.shadowVelocity_eq T hwin).trans ((congrArg _ hd).trans (map_zero _))
  have he : (fun u => axisDistSq (a u)) =ᶠ[𝓝 t] fun u => g u ^ 2 := hge.mono fun u hu => hu.2
  rw [he.deriv_eq,
    deriv_fun_pow hg]
  simp [hg0, hg1]

end FibreWindow

namespace FramedLink

/-- A function with the laws of the bracket over the discs of one window that only depends on
the points and on the half turns of two links does not tell them apart when an isotopy moves one
to the other over a compact part of that window. -/
theorem eq_of_isotopy_over_window (hE : finrank ℝ E = 2) {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s) (w : TurnForms o)
    {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G] [Module R G] {A : Rˣ}
    {ψ : FramedLink J M → G} (W : FibreWindow I o p) {K : Set F} (hK : IsCompact K)
    (hKW : K ⊆ range W.base) {L L' : FramedLink J M}
    (hdisc : ∀ (V : FibreWindow I o p) (r : ℝ) (L₀ : FramedLink J M),
      range V.base = range W.base → L₀.image = L.image → r ^ 2 < 1 → V.IsCollared r L₀ →
      V.IsDiscEvaluation r L₀ w A ψ)
    (himage : ∀ T T' : FramedLink J M, T'.image = L.image ∨ T'.image = L'.image →
      T.image = T'.image → T'.IsRegularShadow I p →
      halfTurns I w p T = halfTurns I w p T' → ψ T = ψ T')
    (hL : L.IsRegularShadow I p) (hL' : L'.IsRegularShadow I p)
    {Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M} (hΦ : IsSmoothFamily Φ)
    (hΦ0 : ∀ i t, Φ i (0, t) = L.band i t) (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (hΦ1 : ∀ i t, Φ i (1, t) = L'.band (e i) t)
    (hcases : ∀ i t, (∀ a, Φ i (a, t) = L.band i t) ∨ ∀ a, p (Φ i (a, t)).proj ∈ K) :
    ψ L = ψ L' := by
  have hp := hps.1
  obtain ⟨V, c, Θ, hVW, hc, hΘ, hunit, hKV, hrad⟩ :=
    W.exists_radial_window hE hps.1 hK hKW hL
  obtain ⟨c', Ψ, hΨ, hc', hΨ0, hΨc, hΨU, hsp⟩ :=
    V.exists_spoked_framing (by rw [hps.finrank_eq (W.base 0), hE]) hp.continuous hL hc
      hΘ hunit hrad
  set U := V.openTube (Real.exp (-c))
  set C := p ⁻¹' K
  have hCU : C ⊆ U := fun y hy => FibreWindow.mem_openTube_of_mem_openDisc (hKV hy)
  have hC : IsClosed C := hK.isClosed.preimage hp.continuous
  have hCΦ : ∀ i q, L.curve i q.2 ∉ C → Φ i q = L.band i q.2 := fun i q hn =>
    (hcases i q.2).elim (fun hr => hr q.1) fun hm =>
      absurd (by simpa [C, FramedLink.curve, hΦ0] using hm 0) hn
  -- links with the same curves joined by a family
  have key : ∀ (X T : FramedLink J M) (e : Fin X.numComponents ≃ Fin T.numComponents)
      {G : Fin X.numComponents → ℝ × ℝ → TangentBundle J M}, IsSmoothFamily G →
      T.IsRegularShadow I p → T.image = L.image ∨ T.image = L'.image →
      (∀ i q, (G i q).proj = T.curve (e i) q.2) →
      (∀ i t, G i (0, t) = X.band i t) → (∀ i t, G i (1, t) = T.band (e i) t) → ψ X = ψ T := by
    intro X T e G hG hT hmem hproj h0 h1
    have hcurve : ∀ i, X.curve i = T.curve (e i) := fun i => funext fun t => by
      simp only [FramedLink.curve, ← h0, hproj]
    have himg : X.image = T.image := Set.ext fun y => by
      simp only [mem_image_iff, hcurve]
      exact ⟨fun ⟨i, t, h⟩ => ⟨_, t, h⟩, fun ⟨j, t, h⟩ => ⟨e.symm j, t, by simpa using h⟩⟩
    refine himage X T hmem himg hT
      (halfTurns_eq_of_family hps.isLineFibred e (fun _ => false) hG.1 hG.2 (fun s _ i t => ?_)
        h0 h1)
    rw [shadowVelocity, show (⟨_, _, hG.2 s⟩ : FramedLink J M).curve i = T.curve (e i) from
      funext fun u => hproj i (s, u)]
    exact hT.immersed (e i) t
  set L₁ := hΨ.member 1
  have hL₁c : ∀ i, L₁.curve i = L.curve i := fun i => funext fun t => hΨc i (1, t)
  have hL₁img : L₁.image = L.image := Set.ext fun y => by
    simp only [mem_image_iff, hL₁c]; rfl
  have hL₁ : L₁.IsRegularShadow I p := hL.of_image_eq hp hL₁img
  have hone : ψ L = ψ L₁ := key L L₁ (Equiv.refl _) hΨ hL₁ (.inl hL₁img)
    (fun i q => (hΨc i q).trans (congrFun (hL₁c i) q.2).symm) hΨ0 fun i t => rfl
  obtain ⟨Γ, hΓ, hΓU, hΓC, hΓproj⟩ := hΦ.exists_merged hΨ
    (V.isOpen_openTube _) hC hCU hΨc hΨU hCΦ (f := id) (g := fun _ => 1) contDiff_id
    contDiff_const
  obtain ⟨Γ', hΓ', hΓ'U, hΓ'C, hΓ'proj⟩ := hΦ.exists_merged hΨ
    (V.isOpen_openTube _) hC hCU hΨc hΨU hCΦ (f := fun _ => 1) (g := fun a => 1 - a)
    contDiff_const (contDiff_const.sub contDiff_id)
  set L₂ := hΓ.member 1
  have hL₂c : ∀ i, L₂.curve i = L'.curve (e i) := fun i => funext fun t =>
    (hΓproj i 1 t).trans (congrArg TotalSpace.proj (hΦ1 i t))
  have htwo : ψ L₂ = ψ L' := by
    refine key L₂ L' e hΓ' hL' (.inr rfl) (fun i q => ?_) (fun i t => ?_)
      fun (i : Fin L.numComponents) t => ?_
    · exact (hΓ'proj i q.1 q.2).trans (congrArg TotalSpace.proj (hΦ1 i q.2))
    · show _ = Γ i (1, t)
      by_cases hu : L.curve i t ∈ U
      · rw [hΓ'U i _ t hu, hΓU i _ t hu]; rfl
      · have hn := fun h => hu (hCU h)
        rw [hΓ'C i _ t hn, hΓC i _ t hn, sub_zero]
    · by_cases hu : L.curve i t ∈ U
      · exact (hΓ'U i 1 t hu).trans (hΦ1 i t)
      · have hn := fun h => hu (hCU h)
        rw [hΓ'C i _ t hn, sub_self, hΨ0, ← hCΦ i (1, t) hn]
        exact hΦ1 i t
  have hL₂img : L₂.image = L'.image := Set.ext fun y => by
    simp only [mem_image_iff, hL₂c]
    exact ⟨fun ⟨i, t, h⟩ => ⟨_, t, h⟩, fun ⟨j, t, h⟩ => ⟨e.symm j, t, by simpa using h⟩⟩
  have hL₂ : L₂.IsRegularShadow I p := hL'.of_image_eq hp hL₂img
  -- the radii
  set r₀ := Real.exp (-c')
  set r := Real.exp (-(c' / 2))
  have hcpos := hsp.pos
  have hsq : ∀ a : ℝ, Real.exp (-a) ^ 2 = Real.exp (-(2 * a)) := fun a => by
    rw [← Real.exp_nat_mul]; ring_nf
  have hr₀r : r₀ ^ 2 ≤ r ^ 2 := by rw [hsq, hsq, Real.exp_le_exp]; linarith
  have hr1 : r ^ 2 < 1 := by rw [hsq, Real.exp_lt_one_iff]; linarith
  have hrlt : Real.exp (-(2 * c')) < r ^ 2 := by rw [hsq, Real.exp_lt_exp]; linarith
  have hKr₀ : C ⊆ V.openTube r₀ := fun y hy => by
    obtain ⟨q, hq, rfl⟩ := hCU hy
    refine ⟨q, lt_of_lt_of_le (b := Real.exp (-c) ^ 2) hq ?_, rfl⟩
    rw [hsq, hsq, Real.exp_le_exp]
    linarith
  have hΓ0 : ∀ i t, Γ i (0, t) = L₁.band i t := fun i t => by
    by_cases hu : L.curve i t ∈ U
    · rw [hΓU i _ t hu]
      exact (hΦ0 i t).trans (hΨU i (1, t) hu).symm
    · exact hΓC i _ t fun h => hu (hCU h)
  have hstay : ∀ i t, (∀ a, Γ i (a, t) = L₁.band i t) ∨
      ∀ a, (Γ i (a, t)).proj ∈ V.tube r₀ := by
    intro i t
    by_cases hu : L.curve i t ∈ C
    · refine .inr fun a => V.openTube_subset_tube _ (hKr₀ ?_)
      rw [hΓproj]
      rcases hcases i t with hr | hm
      · rw [hr]; exact hu
      · exact hm _
    · exact .inl fun a => hΓC i a t hu
  have hagree : V.AgreesOutside r₀ L₁ L₂ := by
    ext z
    constructor <;> rintro ⟨hz, hn⟩ <;> obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz <;>
      refine ⟨?_, hn⟩
    · rcases hstay i t with hr | hm
      · exact mem_iUnion.2 ⟨i, t, hr 1⟩
      · exact absurd (hΓ0 i t ▸ hm 0) hn
    · rcases hstay i t with hr | hm
      · exact mem_iUnion.2 ⟨i, t, (hr 1).symm⟩
      · exact absurd (hm 1) hn
  have hsp₂ : V.HasSpokes c' Θ L₂ := hsp.of_agreesOutside hagree (hsq c').le
  have hsub : V.tube r₀ ⊆ V.tube r := FibreWindow.tube_mono hr₀r
  have hagree' : V.AgreesOutside r L₁ L₂ := by
    ext z
    exact ⟨fun hz => ⟨(hagree.subset ⟨hz.1, fun h => hz.2 (hsub h)⟩).1, hz.2⟩,
      fun hz => ⟨(hagree.symm.subset ⟨hz.1, fun h => hz.2 (hsub h)⟩).1, hz.2⟩⟩
  have hcol : V.IsCollared r L₁ := hsp.isCollared hΘ hL₁.immersed hrlt.le
  rw [hone, ← htwo]
  exact (FibreWindow.eq_of_isotopy_over_disc hE hps w (Real.exp_pos _).ne'
    (hsq (c' / 2)).le hcol
    (hsp.mono (half_pos hcpos) (by linarith)) (hdisc V r L₁ hVW hL₁img hr1 hcol)
    (hsp.isState hrlt hL₁ rfl) (hsp₂.isState hrlt hL₂ hagree') hΓ hΓ0
    (fun i t => (hstay i t).imp_right fun hm a => hsub (hm a)) rfl).symm

variable {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G] [Module R G] {A : Rˣ}
  {w : TurnForms o} {b : FramedLink J M → G} (hE : finrank ℝ E = 2) {s : F → M}
  (hps : IsIntervalBundleWithZeroSection I J p s) {L L' : FramedLink J M}
include hE hps

/-- The bracket of a base on an open set does not change in moves inside a window in that set. -/
theorem IsBracketBaseOn.bracketOn_eq_of_isWindowMoveWith {O : Set F}
    (hb : IsBracketBaseOn I A w p O b) (hO : IsOpen O) (W : FibreWindow I o p)
    (hWO : range W.base ⊆ O) (hL : L.IsRegularShadow I p ∧ L.shadowCrossings p ⊆ O)
    (hL' : L'.IsRegularShadow I p ∧ L'.shadowCrossings p ⊆ O) (h : IsWindowMoveWith W L L') :
    bracketOn I A w p O b L = bracketOn I A w p O b L' := by
  obtain ⟨K, Φ, e, hK, hKW, hΦ, hΦ0, hΦ1, -, hcases⟩ := h
  refine eq_of_isotopy_over_window (A := A) hE hps w W hK hKW (fun V r L₀ hVW himg hr hc => ?_)
    (fun T T' hmem himg hT ht => ?_) hL.1 hL'.1 hΦ hΦ0 e hΦ1 hcases
  · refine hb.isDiscEvaluation hO hE hps hr hc (hVW.subset.trans hWO) ?_
    rw [shadowCrossings, himg]
    exact hL.2
  · refine hb.bracketOn_eq_of_image_eq hE hps hO hT ?_ himg ht
    rw [shadowCrossings]
    rcases hmem with hm | hm <;> rw [hm]
    exacts [hL.2, hL'.2]

/-- The bracket of a base does not change in window moves. -/
theorem IsBracketBase.bracket_eq_of_isWindowMove (hb : IsBracketBase I A w p b)
    (hL : L.IsRegularShadow I p) (hL' : L'.IsRegularShadow I p)
    (h : IsWindowMove I o p L L') : bracket I A w p b L = bracket I A w p b L' :=
  let ⟨W, hW⟩ := h
  hb.bracketOn_eq_of_isWindowMoveWith hE hps isOpen_univ W (subset_univ _)
    ⟨hL, subset_univ _⟩ ⟨hL', subset_univ _⟩ hW

end FramedLink

end Canon

end
