import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Interior
import Canon.Other.Proofs.Lemmas.Skein.GenericProjection.Existence
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Fragmentation
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.RestingPerturbation
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ShadowStable

/-!
# Invariants of links with regular shadows descend to isotopy classes

In an interval bundle over a surface every framed link is isotopic to one with a regular shadow.
A function of such links that does not change in window moves, nor when the components are
renumbered or reversed, is a function of the isotopy class: an isotopy is perturbed until the
finitely many links of a fragmentation of it have regular shadows, and at both ends the
perturbation is undone one box at a time, which keeps the shadows regular.
-/

noncomputable section

open Set Filter Function Bundle Topology MeasureTheory
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

omit [IsManifold I ∞ F] in
/-- Over a window the projection has differentials onto the plane. -/
theorem FibreWindow.surjective_mfderiv (W : FibreWindow I o p) (hE : Module.finrank ℝ E = 2)
    (hp : ContMDiff J I ∞ p) {y : M} (hy : p y ∈ range W.base) :
    Surjective (mfderiv J I p y) := by
  obtain ⟨q, rfl, -⟩ := W.exists_space_eq hy
  have h1 : mfderiv (𝓡 3) I (p ∘ W.space) q =
      (mfderiv J I p (W.space q)).comp (mfderiv (𝓡 3) J W.space q) :=
    mfderiv_comp q (hp.mdifferentiable (by simp) _)
      (W.isPositiveEmbedding.2.1.mdifferentiable (by simp) _)
  have h2 : mfderiv (𝓡 3) I (p ∘ W.space) q =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base (planeProj q)).comp (fderiv ℝ planeProj q) := by
    rw [show p ∘ W.space = W.base ∘ planeProj from funext W.proj_space,
      mfderiv_comp q (W.isSurfaceWindow.1.mdifferentiable (by simp) _)
        (contDiff_planeProj.contMDiff.mdifferentiable (n := ∞) (by simp) _), mfderiv_eq_fderiv]
    rfl
  intro v
  obtain ⟨a, ha⟩ := (W.isSurfaceWindow.bijective_mfderiv hE (planeProj q)).2 v
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  have h3 : fderiv ℝ planeProj q = P := by
    rw [show planeProj = ⇑P from rfl, P.fderiv]
  refine ⟨mfderiv (𝓡 3) J W.space q !₂[a.1, a.2, 0], ?_⟩
  refine ((DFunLike.congr_fun (h1.symm.trans h2) _)).trans ?_
  show mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base (planeProj q) (fderiv ℝ planeProj q !₂[a.1, a.2, 0]) = v
  rw [h3, show P !₂[a.1, a.2, 0] = a by simp [P]; exact Prod.mk.eta]
  exact ha

namespace FramedLink

omit [FiniteDimensional ℝ E'] in
/-- Equal bands give the same link. -/
private lemma mk_congr {n : ℕ} {b b' : Fin n → ℝ → TangentBundle J M} (e : b = b')
    (h : IsFramedLinkBand b) (h' : IsFramedLinkBand b') :
    (⟨n, b, h⟩ : FramedLink J M) = ⟨n, b', h'⟩ := by
  subst e; rfl

variable [T2Space F] [T2Space M] {s : F → M} {α : Type*}

variable (hE : Module.finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s)
include hE hps

omit [T2Space F] in
/-- Every framed link is isotopic to one with a regular shadow. -/
theorem exists_isIsotopic_isRegularShadow (o : ManifoldOrientation J M) (L : FramedLink J M) :
    ∃ L' : FramedLink J M, L.IsIsotopic L' ∧ L'.IsRegularShadow I p := by
  obtain ⟨L', hiso, hreg, -⟩ := exists_isIsotopic_isRegularShadow_of_submersion hE hps.1
    (fun x hx => by
      obtain ⟨W, hW, -⟩ := exists_fibreWindow hE o hps ((hps.isInteriorPoint_iff x).1 hx) univ_mem
      exact W.surjective_mfderiv hE hps.1 ⟨0, hW⟩)
    (fun x hx => (hps.isInteriorPoint_iff x).1 hx) L
  exact ⟨L', hiso, hreg⟩

/-- A function of links with regular shadows and crossings over an open set `U` that does not
change in moves in windows in `U` takes equal values at such ends of a family over interior points
that rests near every parameter whose point starts outside `U`. -/
theorem eq_of_isSmoothFamily_rest {U : Set F} (hU : IsOpen U) (g : FramedLink J M → α)
    (hmove : ∀ W : FibreWindow I o p, range W.base ⊆ U → ∀ L L' : FramedLink J M,
      L.IsRegularShadow I p ∧ L.shadowCrossings p ⊆ U →
      L'.IsRegularShadow I p ∧ L'.shadowCrossings p ⊆ U → IsWindowMoveWith W L L' → g L = g L')
    {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle J M} (hΦ : IsSmoothFamily Φ)
    (hint : ∀ i q, J.IsInteriorPoint (Φ i q).proj)
    (hrest : ∀ i t,
      (∀ a, p (Φ i (a, t)).proj ∈ U) ∨ ∀ᶠ t' in 𝓝 t, ∀ a, Φ i (a, t') = Φ i (0, t'))
    (h0 : (hΦ.member 0).IsRegularShadow I p) (h1 : (hΦ.member 1).IsRegularShadow I p)
    (hc0 : (hΦ.member 0).shadowCrossings p ⊆ U) : g (hΦ.member 0) = g (hΦ.member 1) := by
  classical
  have hp := hps.1
  have hone : ∀ i j s t, p (Φ i (0, s)).proj ∉ U →
      p (Φ i (0, s)).proj = p (Φ j (0, t)).proj → p (Φ j (0, t)).proj ∉ U →
      (Φ i (0, s)).proj = (Φ j (0, t)).proj := fun i j a b ha e _ => by_contra fun hne =>
    ha (hc0 ⟨_, mem_image_iff.2 ⟨i, a, rfl⟩, _, mem_image_iff.2 ⟨j, b, rfl⟩, hne, rfl, e.symm⟩)
  obtain ⟨m, G, r, hG⟩ := exists_isRestingPerturbation hE hps o hU hΦ hint hrest
    (fun i t _ => h0.immersed i t) hone
  let Θ := Fin n → Fin 3 → Fin m → E'
  have hG0 : ∀ a, (fun i t => G i ((a, t), 0)) = fun i t => Φ i (a, t) := fun a =>
    funext₂ fun i t => hG.apply_zero i (a, t)
  -- all crossings of the perturbed members are over `U`
  have hcross : ∀ θ ∈ Metric.ball (0 : Θ) r, ∀ σ : Fin n → ℝ → ℝ,
      (∀ i t, σ i t ∈ Icc (0 : ℝ) 1) →
      ∀ hb : IsFramedLinkBand fun i t => G i ((σ i t, t), θ),
        (⟨n, _, hb⟩ : FramedLink J M).shadowCrossings p ⊆ U := by
    rintro θ hθ σ hσ hb x ⟨y, hy, z, hz, hne, rfl, ez⟩
    obtain ⟨i, a, rfl⟩ := mem_image_iff.1 hy
    obtain ⟨j, b, rfl⟩ := mem_image_iff.1 hz
    refine by_contra fun hout => ?_
    have key : ∀ i a, p (G i ((σ i a, a), θ)).proj ∉ U →
        p (Φ i (0, a)).proj ∉ U ∧ G i ((σ i a, a), θ) = Φ i (0, a) := fun i a h =>
      ⟨hG.mem i _ a (hσ i a) θ hθ h, (hG.rest i a (hG.mem i _ a (hσ i a) θ hθ h)).self_of_nhds _ _⟩
    obtain ⟨ha, ea⟩ := key i a hout
    obtain ⟨hb', eb⟩ := key j b (show p (G j ((σ j b, b), θ)).proj ∉ U from ez ▸ hout)
    simp only [curve, ea, eb] at hne ez
    exact hne (hone i j a b ha ez.symm hb')
  obtain ⟨S, hSfin, hS, -, -, hev⟩ := exists_fragmentation (G := G) (o := o)
    Metric.isOpen_ball (Metric.mem_ball_self hG.radius) hG.smooth hG.periodic
    (fun a _ => hG0 a ▸ hΦ.2 a) hG.interior hp.continuous (fun W => range W.base ⊆ U)
    (fun i q => by
      by_cases h : p (Φ i (0, q.2)).proj ∈ U
      · have hmem : p (G i (q, 0)).proj ∈ U := by
          rw [hG.apply_zero]
          rcases hrest i q.2 with h' | h'
          · exact h' q.1
          · exact (h'.self_of_nhds q.1).symm ▸ h
        obtain ⟨W, hW, hWU⟩ := exists_fibreWindow hE o hps ((hps.isInteriorPoint_iff _).1
          (hG.interior i q 0 (Metric.mem_ball_self hG.radius))) (hU.mem_nhds hmem)
        exact .inr ⟨W, hWU, ⟨0, hW⟩, W.isSurfaceWindow.isOpen_range hE⟩
      · refine .inl ((hG.rest i q.2 h).mono fun t ht a z _ => ?_)
        rw [ht, ht])
  -- the perturbation of a regular end is undone one coordinate at a time
  have hend : ∀ a ∈ Icc (0 : ℝ) 1, (hΦ.member a).IsRegularShadow I p → ∀ᶠ θ in 𝓝 (0 : Θ),
      ∃ hb : IsFramedLinkBand fun i t => G i ((a, t), θ),
        g ⟨n, _, hb⟩ = g (hΦ.member a) := by
    intro a ha01 ha
    let G' : Fin n → Θ × ℝ → TangentBundle J M := fun i x => G i ((a, x.2), x.1)
    have hG's : ∀ i, ContMDiffOn 𝓘(ℝ, Θ × ℝ) J.tangent ∞ (G' i) (Metric.ball 0 r ×ˢ univ) :=
      fun i => (hG.smooth i).comp ((contDiff_const.prodMk contDiff_snd).prodMk
        contDiff_fst).contMDiff.contMDiffOn fun x hx => ⟨trivial, hx.1⟩
    have hb0 : IsFramedLinkBand fun i t => G' i ((0 : Θ), t) := hG0 a ▸ hΦ.2 a
    have e : (⟨n, _, hb0⟩ : FramedLink J M) = hΦ.member a := mk_congr (hG0 a) _ _
    obtain ⟨δ, hδ, hδr⟩ := Metric.eventually_nhds_iff.1 ((eventually_isRegularShadow (G := G') hp
      Metric.isOpen_ball hG's (fun i θ _ => hG.periodic i a θ) (Metric.mem_ball_self hG.radius) hb0
      (e ▸ ha)).and (Metric.ball_mem_nhds 0 hG.radius))
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with θ hθ
    let T : ℕ → Θ := fun k i j l => if (l : ℕ) < k then θ i j l else 0
    have hT : ∀ k, T k ∈ Metric.ball (0 : Θ) δ := fun k => by
      rw [mem_ball_zero_iff] at hθ ⊢
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg θ)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg θ)).2 fun j =>
          (pi_norm_le_iff_of_nonneg (norm_nonneg θ)).2 fun l => ?_) hθ
      simp only [T]
      split_ifs
      · exact (norm_le_pi_norm (θ i j) l).trans
          ((norm_le_pi_norm (θ i) j).trans (norm_le_pi_norm θ i))
      · simp
    have hTm : T m = θ := by funext i j l; simp [T, l.isLt]
    have hT0 : T 0 = 0 := by funext i j l; simp [T]; rfl
    have hmem : ∀ θ' ∈ Metric.ball (0 : Θ) δ, ∃ hb : IsFramedLinkBand fun i t => G' i (θ', t),
        (⟨n, _, hb⟩ : FramedLink J M).IsRegularShadow I p ∧
          (⟨n, _, hb⟩ : FramedLink J M).shadowCrossings p ⊆ U := fun θ' h' =>
      let ⟨⟨hb, hr⟩, hrad⟩ := hδr h'
      ⟨hb, hr, hcross θ' hrad (fun _ _ => a) (fun _ _ => ha01) hb⟩
    have hchain : ∀ k ≤ m, ∀ hb : IsFramedLinkBand fun i t => G' i (T k, t),
        g ⟨n, _, hb⟩ = g (hΦ.member a) := by
      intro k
      induction k with
      | zero =>
        intro _ hb
        rw [← e, mk_congr (by rw [hT0]) hb hb0]
      | succ k ih =>
        intro hk hb
        obtain ⟨hb', hr'⟩ := hmem _ (hT k)
        obtain ⟨hb'', hr''⟩ := hmem _ (hT (k + 1))
        let l : Fin m := ⟨k, hk⟩
        have hagree : ∀ i j, ∀ l' : Fin m, l' ≠ l → T (k + 1) i j l' = T k i j l' :=
          fun i j l' hne => by
            have : (l' : ℕ) ≠ k := fun e => hne (Fin.ext e)
            simp only [T, Nat.lt_succ_iff_lt_or_eq, this, or_false]
        rcases hG.coordinate l with hnone | ⟨W, K, hWU, hK, hKW, hcoord⟩
        · refine Eq.trans (congrArg g (mk_congr (funext₂ fun i t => ?_) _ hb')) (ih (by omega) hb')
          exact hnone i a t ha01 _ _ (hagree i)
        refine (hmove W hWU _ _ hr' hr'' ?_).symm.trans (ih (by omega) hb')
        have hseg : segment ℝ (T k) (T (k + 1)) ⊆ Metric.ball 0 δ :=
          (convex_ball _ _).segment_subset (hT k) (hT (k + 1))
        refine isWindowMove_segment (U := Metric.ball (0 : Θ) δ)
          (fun i => (hG's i).mono (prod_mono (fun x hx => (hδr hx).2) le_rfl))
          (fun θ' h' => (hmem θ' h').1) (fun i t θ' h' => hG.interior _ _ _ (hδr h').2)
          hseg (hT k) (hT (k + 1)) W hK hKW fun i t => ?_
        rcases hcoord i a t ha01 with hsame | hin
        · refine .inl fun θ' h' => hsame _ _ fun j l' hne => ?_
          obtain ⟨u, v, -, -, huv, rfl⟩ := h'
          show u • T k i j l' + v • T (k + 1) i j l' = T k i j l'
          rw [hagree i j l' hne, ← add_smul, huv, one_smul]
        · exact .inr fun θ' h' => hin θ' (hδr (hseg h')).2
    obtain ⟨hb, -⟩ := hmem _ (hT m)
    exact ⟨hTm ▸ hb, (congrArg g (mk_congr (by rw [hTm]) _ hb)).trans (hchain m le_rfl hb)⟩
  let _ : MeasurableSpace Θ := borel Θ
  have : BorelSpace Θ := ⟨rfl⟩
  have hnull : (Measure.addHaar : Measure Θ) (⋃ σ ∈ S, {θ | θ ∈ Metric.ball 0 r ∧
      ∃ h : IsFramedLinkBand fun i t => G i ((σ i t, t), θ),
        ¬(⟨n, _, h⟩ : FramedLink J M).IsRegularShadow I p}) = 0 :=
    (measure_biUnion_null_iff hSfin.countable).2 fun σ hσ =>
      hG.generic σ (fun i => ⟨(hS σ hσ i).1, (hS σ hσ i).2.2⟩) _
  obtain ⟨θ, hθ, hgood⟩ := Skein.exists_mem_notMem_of_null _ isOpen_interior
    ⟨0, mem_interior_iff_mem_nhds.2 (((hev.and (hend 0 ⟨le_rfl, zero_le_one⟩ h0)).and
      (hend 1 ⟨zero_le_one, le_rfl⟩ h1)).and (Metric.ball_mem_nhds 0 hG.radius))⟩ hnull
  obtain ⟨⟨⟨⟨hb, hfrag⟩, hb0, hg0⟩, hb1, hg1⟩, hθr⟩ := interior_subset hθ
  rw [← hg0, ← hg1]
  refine hfrag g (fun L => L.IsRegularShadow I p ∧ L.shadowCrossings p ⊆ U) hmove
    (fun σ hσ => ⟨hb σ hσ, ?_, hcross θ hθr σ (fun i => (hS σ hσ i).2.2) _⟩) hb0 hb1
  by_contra hn
  exact hgood (mem_biUnion hσ ⟨hθr, hb σ hσ, hn⟩)

variable (g : FramedLink J M → α)
  (hmove : ∀ L L' : FramedLink J M, L.IsRegularShadow I p → L'.IsRegularShadow I p →
    IsWindowMove I o p L L' → g L = g L')
include hmove

/-- Ends with regular shadows of a family of framed links have equal values. -/
theorem eq_of_isSmoothFamily {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle J M}
    (hΦ : IsSmoothFamily Φ) (h0 : (hΦ.member 0).IsRegularShadow I p)
    (h1 : (hΦ.member 1).IsRegularShadow I p) : g (hΦ.member 0) = g (hΦ.member 1) := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨi⟩ := hΦ.exists_interior
    (fun i t => (hps.isInteriorPoint_iff _).2 (h0.isInteriorPoint i t))
    fun i t => (hps.isInteriorPoint_iff _).2 (h1.isInteriorPoint i t)
  have e0 : hΦ.member 0 = hΨ.member 0 :=
    mk_congr (funext₂ fun i t => (hΨ0 i t).symm) _ _
  have e1 : hΦ.member 1 = hΨ.member 1 :=
    mk_congr (funext₂ fun i t => (hΨ1 i t).symm) _ _
  rw [e0, e1]
  exact eq_of_isSmoothFamily_rest hE hps isOpen_univ g
    (fun W _ L L' hL hL' h => hmove L L' hL.1 hL'.1 ⟨W, h⟩) hΨ hΨi
    (fun i t => .inl fun _ => trivial) (e0 ▸ h0) (e1 ▸ h1) (subset_univ _)

variable (hperm : ∀ (L L' : FramedLink J M) (e : Fin L.numComponents ≃ Fin L'.numComponents)
  (r : Fin L.numComponents → Bool), L.IsRegularShadow I p →
  (∀ i t, L'.band (e i) (if r i then -t else t) = L.band i t) → g L = g L')
include hperm

/-- Isotopic links with regular shadows have equal values. -/
theorem eq_of_isIsotopic_of_isRegularShadow {L L' : FramedLink J M}
    (h : L.IsRegularShadow I p) (h' : L'.IsRegularShadow I p) (hiso : L.IsIsotopic L') :
    g L = g L' := by
  obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := isIsotopic_iff_isotopyStep.1 hiso
  have hΦ : IsSmoothFamily Φ := ⟨hs, hb⟩
  have e0 : hΦ.member 0 = L := mk_congr (funext₂ h0) _ L.isFramedLinkBand
  have h1' : (hΦ.member 1).IsRegularShadow I p := by
    refine IsRegularShadow.of_image_eq hps.1 h' (Set.ext fun x => ?_)
    simp only [mem_image_iff, curve, IsSmoothFamily.member, h1]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, _, rfl⟩
    · rintro ⟨j, t, rfl⟩
      exact ⟨e.symm j, if r (e.symm j) then -t else t, by cases r (e.symm j) <;> simp⟩
  rw [← e0]
  exact (eq_of_isSmoothFamily hE hps g hmove hΦ (by rwa [e0]) h1').trans
    (hperm _ L' e r h1' fun i t => (h1 i t).symm)

/-- A function of links with regular shadows that does not change in window moves and under
renumbering and reversal is a function of the isotopy class. -/
theorem exists_linkClass_lift :
    ∃ f : LinkClass J M → α, ∀ L, L.IsRegularShadow I p → f (LinkClass.mk L) = g L := by
  classical
  refine ⟨fun c => if h : ∃ L : FramedLink J M, L.IsRegularShadow I p ∧ LinkClass.mk L = c then
    g h.choose else g (FramedLink.emptyLink J M), fun L hL => ?_⟩
  have h : ∃ L' : FramedLink J M, L'.IsRegularShadow I p ∧ LinkClass.mk L' = LinkClass.mk L :=
    ⟨L, hL, rfl⟩
  simp only [dif_pos h]
  exact eq_of_isIsotopic_of_isRegularShadow hE hps g hmove hperm h.choose_spec.1 hL
    (Quotient.exact h.choose_spec.2)

end FramedLink

end Canon
