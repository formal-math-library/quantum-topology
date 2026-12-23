import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartBox
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.LocalReparam
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shadows of framed links on a surface

The shadow of a link in `M` along `p : M → F` is regular when it lies in the interior of `F`, is
immersed, and has transversal double points only. Its crossings are then finite in number, and
regularity at a parameter only depends on the link near the point there.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M]

variable (I) in
/-- The velocity of the shadow of a component. -/
def shadowVelocity (L : FramedLink J M) (p : M → F) (i : Fin L.numComponents) (t : ℝ) : E :=
  curveVelocity I (fun u => p (L.curve i u)) t

variable (I) in
/-- The shadow of the link lies in the interior of the surface, is immersed, and has transversal
double points only. -/
structure IsRegularShadow (L : FramedLink J M) (p : M → F) : Prop where
  isInteriorPoint : ∀ i t, I.IsInteriorPoint (p (L.curve i t))
  immersed : ∀ i t, L.shadowVelocity I p i t ≠ 0
  transverse : ∀ i j s t, p (L.curve i s) = p (L.curve j t) → L.curve i s ≠ L.curve j t →
    LinearIndependent ℝ ![L.shadowVelocity I p i s, L.shadowVelocity I p j t]
  noTriple : ∀ y ∈ L.image, ∀ z ∈ L.image, ∀ w ∈ L.image,
    p y = p z → p y = p w → y = z ∨ y = w ∨ z = w

/-- The points of the surface under two points of the link. -/
def shadowCrossings (L : FramedLink J M) (p : M → F) : Set F :=
  {x | ∃ y ∈ L.image, ∃ z ∈ L.image, y ≠ z ∧ p y = x ∧ p z = x}

/-- The points of a link are the points of its components. -/
lemma mem_image_iff {L : FramedLink J M} {y : M} : y ∈ L.image ↔ ∃ i t, L.curve i t = y := by
  constructor
  · rintro ⟨_, hz, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    exact ⟨i, t, rfl⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩

variable [T2Space M] {p : M → F} (hp : ContMDiff J I ∞ p)
include hp

/-- Where a link runs inside another, its shadow moves parallel to that of the other. -/
theorem exists_shadowVelocity_smul {L L' : FramedLink J M} {i : Fin L'.numComponents} {t : ℝ}
    (h : ∀ᶠ u in 𝓝 t, L'.curve i u ∈ L.image) :
    ∃ j s, L.curve j s = L'.curve i t ∧
      ∃ c : ℝ, c ≠ 0 ∧ L'.shadowVelocity I p i t = c • L.shadowVelocity I p j s := by
  obtain ⟨j, u, hu, hu', he⟩ :=
    L.exists_local_reparam ((L'.contMDiff_curve i) t) (L'.curveVelocity_ne_zero i t) h
  refine ⟨j, u t, he.self_of_nhds, deriv u t, hu', ?_⟩
  have heq : (fun x => p (L'.curve i x)) =ᶠ[𝓝 t] (fun x => p (L.curve j x)) ∘ u :=
    he.mono fun x hx => by simp [hx]
  refine Eq.trans ?_ (curveVelocity_comp (γ := fun x => p (L.curve j x)) (h := u)
    (((hp.comp (L.contMDiff_curve j)) _).mdifferentiableAt (by simp))
    (hu.differentiableAt (by simp)))
  simp only [shadowVelocity, curveVelocity, heq.mfderiv_eq]
  rfl

/-- A link of points of a link with regular shadow has regular shadow. -/
theorem IsRegularShadow.of_image_subset {L L' : FramedLink J M} (h : L.IsRegularShadow I p)
    (himg : L'.image ⊆ L.image) : L'.IsRegularShadow I p := by
  have hmem : ∀ i t, L'.curve i t ∈ L.image := fun i t => himg (mem_image_iff.2 ⟨i, t, rfl⟩)
  choose j s hs c hc hv using fun i t => exists_shadowVelocity_smul (I := I) hp (L := L) (L' := L')
    (i := i) (t := t) (Filter.Eventually.of_forall fun u => hmem i u)
  refine ⟨fun i t => hs i t ▸ h.isInteriorPoint _ _, fun i t => ?_, fun i k u t e hne => ?_,
    fun y hy z hz w hw => h.noTriple y (himg hy) z (himg hz) w (himg hw)⟩
  · rw [hv i t]
    exact smul_ne_zero (hc i t) (h.immersed _ _)
  · have hli := h.transverse (j i u) (j k t) (s i u) (s k t) (by rw [hs, hs]; exact e)
      (by rw [hs, hs]; exact hne)
    rw [hv i u, hv k t]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [smul_smul, smul_smul] at hab
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli _ _ hab
    exact ⟨(mul_eq_zero.1 h1).resolve_right (hc i u), (mul_eq_zero.1 h2).resolve_right (hc k t)⟩

variable [IsManifold I ∞ F] [FiniteDimensional ℝ E]

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- An immersed shadow meets itself near a parameter only at that parameter. -/
lemma eventually_eq_of_shadow_eq {L : FramedLink J M} (i : Fin L.numComponents) {t : ℝ}
    (h : L.shadowVelocity I p i t ≠ 0) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (t, t), p (L.curve i q.1) = p (L.curve i q.2) → q.1 = q.2 := by
  obtain ⟨ψ, -, hψ⟩ := exists_contMDiffAt_leftInverse (γ := fun u => p (L.curve i u))
    (hp.comp (L.contMDiff_curve i)) h
  rw [nhds_prod_eq]
  filter_upwards [hψ.prod_mk hψ] with q hq e
  rw [← hq.1, ← hq.2, e]

omit [T2Space M] in
/-- Near a transversal double point of the shadow there is no other. -/
lemma eventually_eq_of_transverse (hE : Module.finrank ℝ E = 2) {L : FramedLink J M}
    (i j : Fin L.numComponents) {s t : ℝ} (he : p (L.curve i s) = p (L.curve j t))
    (h : LinearIndependent ℝ ![L.shadowVelocity I p i s, L.shadowVelocity I p j t]) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), p (L.curve i q.1) = p (L.curve j q.2) → q = (s, t) := by
  set b := p (L.curve i s)
  set X : ℝ → E := fun u => extChartAt I b (p (L.curve i u))
  set Y : ℝ → E := fun u => extChartAt I b (p (L.curve j u))
  have hb : p (L.curve i s) ∈ (extChartAt I b).source := mem_extChartAt_source b
  have hb' : p (L.curve j t) ∈ (extChartAt I b).source := he ▸ hb
  have hX : ContDiffAt ℝ ∞ X s := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])).comp s
      ((hp.comp (L.contMDiff_curve i)) s))
  have hY : ContDiffAt ℝ ∞ Y t := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])).comp t
      ((hp.comp (L.contMDiff_curve j)) t))
  set f : ℝ × ℝ → E := fun q => X q.1 - Y q.2 with hfdef
  have hf : ContDiffAt ℝ ∞ f (s, t) :=
    (hX.comp (s, t) contDiffAt_fst).sub (hY.comp (s, t) contDiffAt_snd)
  have hd : ∀ v : ℝ × ℝ, fderiv ℝ f (s, t) v = v.1 • deriv X s - v.2 • deriv Y t := fun v => by
    have hX' : HasDerivAt X (deriv X s) s := (hX.differentiableAt (by simp)).hasDerivAt
    have hY' : HasDerivAt Y (deriv Y t) t := (hY.differentiableAt (by simp)).hasDerivAt
    have h1 := (hX'.hasFDerivAt.comp (f := fun q : ℝ × ℝ => q.1) (s, t) hasFDerivAt_fst).sub
      (hY'.hasFDerivAt.comp (f := fun q : ℝ × ℝ => q.2) (s, t) hasFDerivAt_snd)
    rw [show fderiv ℝ f (s, t) = _ from h1.fderiv]
    rfl
  let D : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I b) b
  have hvel : ∀ k u (hk : p (L.curve k u) = b),
      deriv (fun x => extChartAt I b (p (L.curve k x))) u = D (L.shadowVelocity I p k u) := by
    intro k u hk
    have := (Skein.mfderiv_extChartAt_curveVelocity (x := b) (γ := fun x => p (L.curve k x))
      (((hp.comp (L.contMDiff_curve k)) u).mdifferentiableAt (by simp))
      (by rw [hk]; exact hb : p (L.curve k u) ∈ (extChartAt I b).source)).symm
    rw [hk] at this
    exact this
  have hli : LinearIndependent ℝ ![deriv X s, deriv Y t] := by
    rw [show deriv X s = _ from hvel i s rfl, show deriv Y t = _ from hvel j t he.symm]
    exact (Skein.linearIndependent_extChartAt_pair_iff hb _ _).2 h
  have hinj : Injective (fderiv ℝ f (s, t)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hd, sub_eq_add_neg, ← neg_smul] at hv
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli _ _ hv
    exact Prod.ext h1 (neg_eq_zero.1 h2)
  obtain ⟨U, hU, hUinj⟩ := Skein.exists_injOn_of_bijective_fderiv hf
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ f (s, t)).toLinearMap) (by simp [hE])).1 hinj⟩
  filter_upwards [hU] with q hq e
  refine hUinj hq (mem_of_mem_nhds hU) ?_
  simp [f, X, Y, e, b, he]

omit [T2Space M] in
/-- A regular shadow has finitely many crossings. -/
theorem finite_shadowCrossings [T2Space F] (hE : Module.finrank ℝ E = 2) {L : FramedLink J M}
    (h : L.IsRegularShadow I p) : (L.shadowCrossings p).Finite := by
  have hfin : ∀ i j : Fin L.numComponents, {q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 |
      p (L.curve i q.1) = p (L.curve j q.2) ∧ L.curve i q.1 ≠ L.curve j q.2}.Finite := by
    intro i j
    suffices hloc : ∀ q : ℝ × ℝ, ∀ᶠ r in 𝓝 q, p (L.curve i r.1) = p (L.curve j r.2) ∧
        L.curve i r.1 ≠ L.curve j r.2 → r = q by
      obtain ⟨T, -, hT⟩ := (isCompact_Icc.prod isCompact_Icc).elim_nhds_subcover _
        fun q (_ : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => hloc q
      refine T.finite_toSet.subset fun r hr => ?_
      obtain ⟨q, hq, hrq⟩ := mem_iUnion₂.1 (hT hr.1)
      exact (hrq hr.2).symm ▸ hq
    intro q
    by_cases he : p (L.curve i q.1) = p (L.curve j q.2)
    · by_cases hne : L.curve i q.1 = L.curve j q.2
      · obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective i j q.1 q.2 hne
        have hsh : Continuous fun r : ℝ × ℝ => (r.1, r.2 - k) := by fun_prop
        filter_upwards [(hsh.tendsto' q (q.1, q.1) (by rw [hk]; simp)).eventually
          (eventually_eq_of_shadow_eq hp i (h.immersed i q.1))] with r hr hr'
        have hper : L.curve i (r.2 - k) = L.curve i r.2 := by
          simpa using (L.periodic_curve i).sub_int_mul_eq (x := r.2) k
        refine absurd ?_ hr'.2
        rw [← hper, hr (by simpa [hper] using hr'.1)]
      · exact (eventually_eq_of_transverse hp hE i j he (h.transverse i j _ _ he hne)).mono
          fun r hr hr' => hr hr'.1
    · have hc : Continuous fun r : ℝ × ℝ => (p (L.curve i r.1), p (L.curve j r.2)) :=
        ((hp.continuous.comp ((L.contMDiff_curve i).continuous.comp continuous_fst)).prodMk
          (hp.continuous.comp ((L.contMDiff_curve j).continuous.comp continuous_snd)))
      filter_upwards [hc.continuousAt.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds he)]
        with r hr hr' using absurd hr'.1 hr
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    (hfin i j).image fun q => p (L.curve i q.1)).subset ?_
  rintro x ⟨y, hy, z, hz, hne, rfl, e⟩
  obtain ⟨i, s, rfl⟩ := mem_image_iff.1 hy
  obtain ⟨j, t, rfl⟩ := mem_image_iff.1 hz
  obtain ⟨s', hs', hs⟩ := (L.periodic_curve i).exists_mem_Ico₀ one_pos s
  obtain ⟨t', ht', ht⟩ := (L.periodic_curve j).exists_mem_Ico₀ one_pos t
  rw [hs, ht] at e hne
  exact mem_iUnion₂.2 ⟨i, j, (s', t'), ⟨⟨Ico_subset_Icc_self hs', Ico_subset_Icc_self ht'⟩,
    e.symm, hne⟩, (congrArg p hs).symm⟩

end Canon.FramedLink
