import Canon.Other.Proofs.Lemmas.Skein.Homotopy.EmbeddedFamily
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Shadow

/-!
# Regular shadows are stable

In a smooth family of framed links, the members near one with a regular shadow are framed links
with regular shadows.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {U : Set Θ} {θ₀ : Θ}

omit [FiniteDimensional ℝ E] in
/-- A velocity that does not vanish does not vanish nearby. -/
private lemma eventually_ne_zero {g : Θ × ℝ → TangentBundle I F} (hU : IsOpen U)
    (hg : ContMDiffOn 𝓘(ℝ, Θ × ℝ) I.tangent ∞ g (U ×ˢ univ)) (h0 : θ₀ ∈ U) {t₀ : ℝ}
    (h : curveVelocity I (fun u => (g (θ₀, u)).proj) t₀ ≠ 0) :
    ∀ᶠ q in 𝓝 (θ₀, t₀), curveVelocity I (fun u => (g (q.1, u)).proj) q.2 ≠ 0 := by
  set x := (g (θ₀, t₀)).proj
  have hq₀ : (θ₀, t₀) ∈ U ×ˢ (univ : Set ℝ) := ⟨h0, trivial⟩
  have hS : ∀ q ∈ U ×ˢ (univ : Set ℝ), ContMDiffAt 𝓘(ℝ, Θ × ℝ) I.tangent ∞ g q := fun q hq =>
    hg.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
  have hx₀ : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hv : ∀ q ∈ U ×ˢ (univ : Set ℝ), (g q).proj ∈ (extChartAt I x).source →
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) (g q).proj
          (curveVelocity I (fun u => (g (q.1, u)).proj) q.2) =
        fderiv ℝ (fun r => (Skein.tangentCoord I x (g r)).1) q (0, 1) := fun q hq hx =>
    Skein.mfderiv_extChartAt_curveVelocity_comp (γ := fun u => (q.1, u)) (r := q.2) (hS q hq)
      (Skein.hasDerivAt_slice q.1 q.2) hx
  filter_upwards [(hU.prod isOpen_univ).mem_nhds hq₀,
    (Skein.contMDiffAt_proj_comp (hS _ hq₀)).continuousAt.eventually_mem
      ((isOpen_extChartAt_source x).mem_nhds hx₀),
    (Skein.continuousAt_timeDeriv (hS _ hq₀) hx₀).eventually_mem
      (isOpen_compl_singleton.mem_nhds (show _ ≠ (0 : E) from fun e => h
        (Skein.injective_mfderiv_extChartAt hx₀
          (((hv _ hq₀ hx₀).trans e).trans (map_zero _).symm))))]
    with q hq hx hne e
  exact hne (by rw [mem_singleton_iff, ← hv q hq hx, e, map_zero]; rfl)

omit [FiniteDimensional ℝ E] in
/-- Transversal velocities at a common point stay transversal at common points nearby. -/
private lemma eventually_transverse {g g' : Θ × ℝ → TangentBundle I F} (hU : IsOpen U)
    (hg : ContMDiffOn 𝓘(ℝ, Θ × ℝ) I.tangent ∞ g (U ×ˢ univ))
    (hg' : ContMDiffOn 𝓘(ℝ, Θ × ℝ) I.tangent ∞ g' (U ×ˢ univ)) (h0 : θ₀ ∈ U) {s t : ℝ}
    (he : (g (θ₀, s)).proj = (g' (θ₀, t)).proj)
    (h : LinearIndependent ℝ (![curveVelocity I (fun u => (g (θ₀, u)).proj) s,
      curveVelocity I (fun u => (g' (θ₀, u)).proj) t] : Fin 2 → E)) :
    ∀ᶠ q : Θ × ℝ × ℝ in 𝓝 (θ₀, s, t), (g (q.1, q.2.1)).proj = (g' (q.1, q.2.2)).proj →
      LinearIndependent ℝ (![curveVelocity I (fun u => (g (q.1, u)).proj) q.2.1,
        curveVelocity I (fun u => (g' (q.1, u)).proj) q.2.2] : Fin 2 → E) := by
  set x := (g (θ₀, s)).proj with hxdef
  have hS : ∀ {f : Θ × ℝ → TangentBundle I F}, ContMDiffOn 𝓘(ℝ, Θ × ℝ) I.tangent ∞ f (U ×ˢ univ) →
      ∀ {θ : Θ} (r : ℝ), θ ∈ U → ContMDiffAt 𝓘(ℝ, Θ × ℝ) I.tangent ∞ f (θ, r) :=
    fun hf θ r hθ => hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hθ, trivial⟩)
  have hv : ∀ {f : Θ × ℝ → TangentBundle I F}, ContMDiffOn 𝓘(ℝ, Θ × ℝ) I.tangent ∞ f (U ×ˢ univ) →
      ∀ {θ : Θ} {r : ℝ}, θ ∈ U → (f (θ, r)).proj ∈ (extChartAt I x).source →
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) (f (θ, r)).proj
          (curveVelocity I (fun u => (f (θ, u)).proj) r) =
        fderiv ℝ (fun q => (Skein.tangentCoord I x (f q)).1) (θ, r) (0, 1) :=
    fun hf θ r hθ hx => Skein.mfderiv_extChartAt_curveVelocity_comp (γ := fun u => (θ, u))
      (hS hf r hθ) (Skein.hasDerivAt_slice θ r) hx
  have hcoord : ∀ {θ : Θ} {a b : ℝ}, θ ∈ U → (g (θ, a)).proj = (g' (θ, b)).proj →
      (g (θ, a)).proj ∈ (extChartAt I x).source →
      (LinearIndependent ℝ (![curveVelocity I (fun u => (g (θ, u)).proj) a,
          curveVelocity I (fun u => (g' (θ, u)).proj) b] : Fin 2 → E) ↔
        LinearIndependent ℝ ![fderiv ℝ (fun q => (Skein.tangentCoord I x (g q)).1) (θ, a) (0, 1),
          fderiv ℝ (fun q => (Skein.tangentCoord I x (g' q)).1) (θ, b) (0, 1)]) := by
    intro θ a b hθ e hx
    have hx' : (g' (θ, b)).proj ∈ (extChartAt I x).source := e ▸ hx
    rw [← hv hg hθ hx, ← hv hg' hθ hx']
    rw [← e]
    exact (Skein.linearIndependent_extChartAt_pair_iff hx _ _).symm
  have hx₀ : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hx₀' : (g' (θ₀, t)).proj ∈ (extChartAt I x).source := he ▸ hx₀
  have h1 : Continuous fun q : Θ × ℝ × ℝ => (q.1, q.2.1) := by fun_prop
  have h2 : Continuous fun q : Θ × ℝ × ℝ => (q.1, q.2.2) := by fun_prop
  have hc : ContinuousAt (fun q : Θ × ℝ × ℝ =>
      (![fderiv ℝ (fun r => (Skein.tangentCoord I x (g r)).1) (q.1, q.2.1) (0, 1),
        fderiv ℝ (fun r => (Skein.tangentCoord I x (g' r)).1) (q.1, q.2.2) (0, 1)] : Fin 2 → E))
      (θ₀, s, t) := by
    refine continuousAt_pi.2 fun j => ?_
    fin_cases j
    · exact (Skein.continuousAt_timeDeriv (hS hg s h0) hx₀).comp_of_eq h1.continuousAt rfl
    · exact (Skein.continuousAt_timeDeriv (hS hg' t h0) hx₀').comp_of_eq h2.continuousAt rfl
  filter_upwards [continuous_fst.continuousAt.eventually_mem (hU.mem_nhds h0),
    ((Skein.contMDiffAt_proj_comp (hS hg s h0)).continuousAt.comp_of_eq
      h1.continuousAt rfl).eventually_mem ((isOpen_extChartAt_source x).mem_nhds hx₀),
    hc.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds ((hcoord h0 he hx₀).1 h))]
    with q hq hx hli e using (hcoord hq e hx).2 hli

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The velocity of a shadow does not change by a period. -/
private lemma shadowVelocity_fract {p : M → F} (hp : ContMDiff J I ∞ p) (L : FramedLink J M)
    (i : Fin L.numComponents) (t : ℝ) :
    L.shadowVelocity I p i (Int.fract t) = L.shadowVelocity I p i t := by
  have he : (fun u => p (L.curve i u)) = (fun u => p (L.curve i u)) ∘ fun u => u - ⌊t⌋ :=
    funext fun u => congrArg p
      (by simpa using ((L.periodic_curve i).sub_int_mul_eq (x := u) ⌊t⌋).symm)
  have hd : MDifferentiableAt 𝓘(ℝ) I (fun u => p (L.curve i u)) (t - ⌊t⌋) :=
    ((hp.comp (L.contMDiff_curve i)) _).mdifferentiableAt (by simp)
  show curveVelocity I _ (t - ⌊t⌋) = curveVelocity I _ t
  conv_rhs => rw [he, curveVelocity_comp (h := fun u : ℝ => u - ⌊t⌋) hd (by fun_prop)]
  rw [deriv_sub_const, deriv_id'', one_smul]

variable [T2Space F] [FiniteDimensional ℝ E'] [T2Space M] {p : M → F} {n : ℕ}
  {G : Fin n → Θ × ℝ → TangentBundle J M}

/-- The members of a smooth family near one with a regular shadow are framed links with regular
shadows. -/
theorem eventually_isRegularShadow (hp : ContMDiff J I ∞ p) (hU : IsOpen U)
    (hG : ∀ i, ContMDiffOn 𝓘(ℝ, Θ × ℝ) J.tangent ∞ (G i) (U ×ˢ univ))
    (hper : ∀ i, ∀ θ ∈ U, Periodic (fun t => G i (θ, t)) 1) (h0 : θ₀ ∈ U)
    (hband : IsFramedLinkBand fun i t => G i (θ₀, t))
    (h : (⟨n, _, hband⟩ : FramedLink J M).IsRegularShadow I p) :
    ∀ᶠ θ in 𝓝 θ₀, ∃ hb : IsFramedLinkBand fun i t => G i (θ, t),
      (⟨n, _, hb⟩ : FramedLink J M).IsRegularShadow I p := by
  set g : Fin n → Θ × ℝ → TangentBundle I F := fun i q => tangentMap J I p (G i q) with hgdef
  have hg : ∀ i, ContMDiffOn 𝓘(ℝ, Θ × ℝ) I.tangent ∞ (g i) (U ×ˢ univ) := fun i =>
    (hp.contMDiff_tangentMap le_rfl).comp_contMDiffOn (hG i)
  have hgper : ∀ i, ∀ θ ∈ U, Periodic (fun t => g i (θ, t)) 1 := fun i θ hθ t =>
    congrArg (tangentMap J I p) (hper i θ hθ t)
  have hc : ∀ (l : Fin n) (r : ℝ), ContinuousAt (fun q => (g l q).proj) (θ₀, r) := fun l r =>
    (Skein.contMDiffAt_proj_comp ((hg l).contMDiffAt ((hU.prod isOpen_univ).mem_nhds
      ⟨h0, trivial⟩))).continuousAt
  have hsep : ∀ (i j : Fin n) (s t : ℝ), (g i (θ₀, s)).proj ≠ (g j (θ₀, t)).proj →
      ∀ᶠ q : Θ × ℝ × ℝ in 𝓝 (θ₀, s, t), (g i (q.1, q.2.1)).proj ≠ (g j (q.1, q.2.2)).proj :=
    fun i j s t hne => by
      have h2 : ContinuousAt (fun q : Θ × ℝ × ℝ =>
          ((g i (q.1, q.2.1)).proj, (g j (q.1, q.2.2)).proj)) (θ₀, s, t) :=
        ((hc i s).comp_of_eq (f := fun q : Θ × ℝ × ℝ => (q.1, q.2.1)) (by fun_prop) rfl).prodMk
          ((hc j t).comp_of_eq (f := fun q : Θ × ℝ × ℝ => (q.1, q.2.2)) (by fun_prop) rfl)
      filter_upwards [h2.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds hne)]
        with q hq e using hq e
  -- two parameters with one point keep one point where they have one shadow
  have hsame : ∀ (i j : Fin n) (s t : ℝ), (G i (θ₀, s)).proj = (G j (θ₀, t)).proj →
      ∀ᶠ q : Θ × ℝ × ℝ in 𝓝 (θ₀, s, t), (g i (q.1, q.2.1)).proj = (g j (q.1, q.2.2)).proj →
        (G i (q.1, q.2.1)).proj = (G j (q.1, q.2.2)).proj := by
    intro i j s t e
    obtain ⟨rfl, k, rfl⟩ := hband.injective i j s t e
    filter_upwards [Skein.eventually_eq_add_int hU (hg i) (hgper i) h0 (h.immersed i s) k,
      continuous_fst.continuousAt.eventually_mem (hU.mem_nhds h0)] with q hq hqU e'
    have := (hper i q.1 hqU).int_mul k q.2.1
    rw [mul_one] at this
    rw [hq e', this]
  have hint : ∀ᶠ θ in 𝓝 θ₀, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, I.IsInteriorPoint (g i (θ, t)).proj ∧
      curveVelocity I (fun u => (g i (θ, u)).proj) t ≠ 0 :=
    eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      ((hc i t).eventually_mem
        ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds (h.isInteriorPoint i t))).and
        (eventually_ne_zero hU (hg i) h0 (h.immersed i t))
  have htrans : ∀ᶠ θ in 𝓝 θ₀, ∀ i j, ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (g i (θ, a.1)).proj = (g j (θ, a.2)).proj → (G i (θ, a.1)).proj ≠ (G j (θ, a.2)).proj →
      LinearIndependent ℝ (![curveVelocity I (fun u => (g i (θ, u)).proj) a.1,
        curveVelocity I (fun u => (g j (θ, u)).proj) a.2] : Fin 2 → E) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
    rintro ⟨s, t⟩ -
    by_cases he : (g i (θ₀, s)).proj = (g j (θ₀, t)).proj
    · by_cases hne : (G i (θ₀, s)).proj = (G j (θ₀, t)).proj
      · exact (hsame i j s t hne).mono fun q hq e hne' => absurd (hq e) hne'
      · exact (eventually_transverse hU (hg i) (hg j) h0 he
          (h.transverse i j s t he hne)).mono fun q hq e _ => hq e
    · exact (hsep i j s t he).mono fun q hq e => absurd e hq
  have htriple : ∀ᶠ θ in 𝓝 θ₀, ∀ i j k, ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (g i (θ, a.1)).proj = (g j (θ, a.2.1)).proj → (g i (θ, a.1)).proj = (g k (θ, a.2.2)).proj →
      (G i (θ, a.1)).proj = (G j (θ, a.2.1)).proj ∨ (G i (θ, a.1)).proj = (G k (θ, a.2.2)).proj ∨
        (G j (θ, a.2.1)).proj = (G k (θ, a.2.2)).proj := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
        ?_
    rintro ⟨r, s, t⟩ -
    have h12 : Tendsto (fun q : Θ × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.1)) (𝓝 (θ₀, r, s, t))
        (𝓝 (θ₀, r, s)) := Continuous.tendsto' (by fun_prop) _ _ rfl
    have h13 : Tendsto (fun q : Θ × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.2)) (𝓝 (θ₀, r, s, t))
        (𝓝 (θ₀, r, t)) := Continuous.tendsto' (by fun_prop) _ _ rfl
    have h23 : Tendsto (fun q : Θ × ℝ × ℝ × ℝ => (q.1, q.2.2.1, q.2.2.2)) (𝓝 (θ₀, r, s, t))
        (𝓝 (θ₀, s, t)) := Continuous.tendsto' (by fun_prop) _ _ rfl
    by_cases e12 : (g i (θ₀, r)).proj = (g j (θ₀, s)).proj
    swap
    · exact (h12.eventually (hsep i j r s e12)).mono fun q hq e => absurd e hq
    by_cases e13 : (g i (θ₀, r)).proj = (g k (θ₀, t)).proj
    swap
    · exact (h13.eventually (hsep i k r t e13)).mono fun q hq _ e => absurd e hq
    rcases h.noTriple _ (mem_image_iff.2 ⟨i, r, rfl⟩) _ (mem_image_iff.2 ⟨j, s, rfl⟩) _
      (mem_image_iff.2 ⟨k, t, rfl⟩) e12 e13 with e | e | e
    · exact (h12.eventually (hsame i j r s e)).mono fun q hq e _ => .inl (hq e)
    · exact (h13.eventually (hsame i k r t e)).mono fun q hq _ e => .inr (.inl (hq e))
    · exact (h23.eventually (hsame j k s t e)).mono fun q hq e e' =>
        .inr (.inr (hq (e.symm.trans e')))
  filter_upwards [Skein.eventually_isFramedLinkBand hU hG hper h0 hband, hint, htrans, htriple]
    with θ hb hint htrans htriple
  refine ⟨hb, ?_⟩
  set L : FramedLink J M := ⟨n, _, hb⟩
  have hmem : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hfr : ∀ (i : Fin n) (t : ℝ), L.curve i (Int.fract t) = L.curve i t := fun i t => by
    have := (L.periodic_curve i).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at this
    exact this
  refine ⟨fun i t => ?_, fun i t => ?_, fun i j s t e hne => ?_, ?_⟩
  · exact hfr i t ▸ (hint i _ (hmem t)).1
  · exact shadowVelocity_fract hp L i t ▸ (hint i _ (hmem t)).2
  · rw [← shadowVelocity_fract hp L i s, ← shadowVelocity_fract hp L j t]
    refine htrans i j (_, _) ⟨hmem s, hmem t⟩ ?_ ?_
    · show p (L.curve i (Int.fract s)) = p (L.curve j (Int.fract t))
      rw [hfr, hfr, e]
    · show L.curve i (Int.fract s) ≠ L.curve j (Int.fract t)
      rwa [hfr, hfr]
  · intro y hy z hz w hw
    obtain ⟨i, r, rfl⟩ := mem_image_iff.1 hy
    obtain ⟨j, s, rfl⟩ := mem_image_iff.1 hz
    obtain ⟨k, t, rfl⟩ := mem_image_iff.1 hw
    intro e12 e13
    have := htriple i j k (_, _, _) ⟨hmem r, hmem s, hmem t⟩
      (show p (L.curve i (Int.fract r)) = p (L.curve j (Int.fract s)) by rwa [hfr, hfr])
      (show p (L.curve i (Int.fract r)) = p (L.curve k (Int.fract t)) by rwa [hfr, hfr])
    rw [← hfr i r, ← hfr j s, ← hfr k t]
    exact this

end Canon.FramedLink
