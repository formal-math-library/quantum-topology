import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Core
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Crossings
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Straight

/-!
# Straightening a ribbon graph in the middle of all slabs

An isotopy inside the core of a graph model makes a closed ribbon graph straight over a short
interval of levels in the middle of every slab.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

namespace Skein.GraphModel

variable {Γ : GraphModel o}

/-- A graph moved by two maps in turn is straight where the graph moved by their composite is. -/
lemma IsStraightOver.of_map_map {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M} {e : Γ.Edge}
    {lo hi ρ : ℝ} {n : ℕ} {f g : M → M} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
    (hfm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x)) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
    (hgi : Injective g) (hgm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) g x))
    (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (g ∘ f)) (hinj : Injective (g ∘ f))
    (himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (g ∘ f) x))
    (h : Γ.IsStraightOver ((T.map hf hfi hfm).map hg hgi hgm) e lo hi n ρ) :
    Γ.IsStraightOver (T.map hs hinj himm) e lo hi n ρ := by
  have hcurve : ∀ (a : T.Strand) s,
      (T.map hs hinj himm).curve a s = ((T.map hf hfi hfm).map hg hgi hgm).curve a s :=
    fun a s => by rcases a with i | i <;> rfl
  have hdg : MDifferentiable (𝓡 3) (𝓡 3) g := hg.mdifferentiable (by simp)
  have hdf : MDifferentiable (𝓡 3) (𝓡 3) f := hf.mdifferentiable (by simp)
  refine ⟨h.coupon_notMem, fun (a : T.Strand) s hs' q hq hq' he => ?_, fun j r hr => ?_⟩
  · obtain ⟨h2, h1, v, b, hvb, hv, hb⟩ :=
      h.exists_place a s hs' q hq hq' ((hcurve a s).symm.trans he)
    refine ⟨h2, h1, v, b, hvb, Eq.trans ?_ hv, Eq.trans ?_ hb⟩
    · refine (T.velocity_map hs hinj himm a hs').trans ?_
      refine Eq.trans ?_ ((T.map hf hfi hfm).velocity_map hg hgi hgm a hs').symm
      rw [mfderiv_comp (T.curve a s) (hdg _) (hdf _)]
      exact congr_arg₂ (fun x w => mfderiv (𝓡 3) (𝓡 3) g x w) (T.curve_map hf hfi hfm a s).symm
        (T.velocity_map hf hfi hfm a hs').symm
    · refine congrArg (fun z => z.2) ((T.band_map hs hinj himm a s).trans ?_)
      refine Eq.trans ?_ ((T.map hf hfi hfm).band_map hg hgi hgm a s).symm
      refine Eq.trans ?_ (congrArg (tangentMap (𝓡 3) (𝓡 3) g) (T.band_map hf hfi hfm a s).symm)
      exact congrFun (tangentMap_comp hdg hdf) _
  · obtain ⟨a, s, hs', has⟩ := h.exists_param j r hr
    exact ⟨a, s, hs', (hcurve a s).trans has⟩

/-- An isotopy inside the core makes a closed graph in the core straight over an interval of
levels in the middle of every slab, at places squeezed by a given factor. -/
theorem exists_isStraightOver [T2Space M] [CompactSpace M]
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M) (hT : T.1.image ⊆ Γ.core) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (h : M → M) (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hi : Injective h)
      (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x)) (t : Γ.Edge → ℝ) (δ : ℝ) (n : Γ.Edge → ℕ),
      IsIsotopicToIdIn (𝓡 3) Γ.core h ∧ 0 < δ ∧ ∀ e, |t e| + δ ≤ 1 / 2 ∧
        Γ.IsStraightOver (T.1.map hs hi hm) e (t e - δ) (t e + δ) (n e) ρ := by
  classical
  obtain ⟨f, hfs, hfi, hfm, t, hf, hreg⟩ := Γ.exists_regularLevels T Γ.isOpen_core fun c =>
    (subset_iUnion (fun c => T.1.coupon c '' Icc (0 : ℝ × ℝ) 1) c).trans
      (subset_union_right.trans hT)
  set S := T.1.map hfs hfi hfm
  have hSc : S.image ⊆ Γ.core := by
    rw [EmbeddedRibbonGraph.image_map]
    exact (image_mono hT).trans hf.mapsTo.image_subset
  have hSR : S.image ⊆ Γ.region := hSc.trans Γ.core_subset_region
  have hcross := fun e =>
    Γ.exists_crossings S hSR e (hreg e).1 (hreg e).2.1 (hreg e).2.2
  choose ι hι c F σ δ₀ hδ₀ hδ₀' hc hF hcinj hcsq hli hσ hcoupon hcov hall using hcross
  have : ∀ e, Fintype (ι e) := fun e => @Fintype.ofFinite _ (hι e)
  set m : Γ.Edge → ℕ := fun e => Fintype.card (ι e)
  set b : ∀ e, ι e → Level.Plane := fun e i => !₂[ρ * lanePlace (m e) (Fintype.equivFin (ι e) i), 0]
  have hb : ∀ e, Injective (b e) := fun e i j hij => by
    have h : lanePlace (m e) (Fintype.equivFin (ι e) i) =
        lanePlace (m e) (Fintype.equivFin (ι e) j) := by
      simpa [b, hρ.ne'] using congrArg (fun z : Level.Plane => z 0) hij
    exact (Fintype.equivFin (ι e)).injective ((lanePlace_strictMono _).injective h)
  have hbsq : ∀ e i, b e i ∈ Level.square := fun e i =>
    ⟨by simpa [b, abs_mul, abs_of_pos hρ] using
        mul_lt_one_of_nonneg_of_lt_one_right hρ1 (abs_nonneg _)
          ((abs_lanePlace_lt (m e) (Fintype.equivFin (ι e) i)).trans
            (by norm_num : (1 : ℝ) / 2 < 1)),
      by simp [b]⟩
  have hmove := fun e => Level.exists_framed_straightening (hδ₀ e) (hc e) (hcinj e) (hcsq e)
    (hb e) (hbsq e) (hF e) (hli e) (hσ e)
  choose g D δ hδ hδ' hD hDsq hgs hgC hg0 hgi hgd hglev hgline using hmove
  set C := fun e => Level.columns (t e - δ₀ e) (t e + δ₀ e) (D e)
  have hCcpt : ∀ e, IsCompact (C e) := fun e => Level.isCompact_columns _ _ (hD e)
  have hCslab : ∀ e, C e ⊆ openSlab := fun e p hp => by
    obtain ⟨h0, hq⟩ := Level.mem_columns.1 hp
    have hq' := hDsq e hq
    obtain ⟨ht1, ht2⟩ := abs_lt.1 (hreg e).1
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_⟩
    · linarith [h0.1, hδ₀' e]
    · linarith [h0.2, hδ₀' e]
    · simpa [Level.across_apply] using hq'.1
    · simpa [Level.across_apply] using hq'.2
  have hclosed : openSlab ⊆ closedSlab := fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  obtain ⟨h, hh, hhC, hhout⟩ := exists_isIsotopicToIdIn_pieces (U := Γ.core)
    Γ.isPositiveEmbedding_tube hgs hCcpt hgC hg0 hgi hgd
    (fun e e' hne => (Γ.disjoint_tube e e' hne).mono
      (image_mono ((hCslab e).trans hclosed)) (image_mono ((hCslab e').trans hclosed)))
    (fun e => (image_mono (hCslab e)).trans
      ((subset_iUnion (fun e => Γ.tube e '' openSlab) e).trans subset_union_right))
  -- on every closed slab the motion is given by its formula
  have hact : ∀ e, ∀ p ∈ closedSlab, h (Γ.tube e p) = Γ.tube e (g e 1 p) := fun e p hp => by
    by_cases hpC : p ∈ C e
    · exact hhC e p hpC
    · rw [hgC e 1 p hpC]
      refine hhout _ fun e' ⟨p', hp', he⟩ => ?_
      by_cases hee : e' = e
      · subst hee
        exact hpC ((Γ.isPositiveEmbedding_tube e').1.injective he ▸ hp')
      · exact Set.disjoint_left.1 (Γ.disjoint_tube e' e hee)
          ⟨p', hclosed (hCslab e' hp'), he⟩ ⟨p, hp, rfl⟩
  -- a point moved to the window comes from the wider window
  have hback : ∀ e, ∀ q ∈ closedSlab, q 0 ∈ Icc (t e - δ e) (t e + δ e) →
      ∀ x, h x = Γ.tube e q →
        ∃ p ∈ closedSlab, x = Γ.tube e p ∧ g e 1 p = q ∧ |p 0 - t e| ≤ 2 * δ e := by
    intro e q hq hq0 x hx
    obtain ⟨p, hp⟩ := surjective_of_eq_id_outside
      ((hgs e).comp (contDiff_const.prodMk contDiff_id)) (hgd e 1) (hCcpt e) (hgC e 1) q
    replace hp : g e 1 p = q := hp
    have hpc : p ∈ closedSlab := by
      by_cases hpC : p ∈ C e
      · exact hclosed (hCslab e hpC)
      · rw [hgC e 1 p hpC] at hp
        rwa [hp]
    refine ⟨p, hpc, hh.bijective.injective (hx.trans ?_), hp, hglev e p ?_⟩
    · rw [hact e p hpc, hp]
    · rw [hp]
      exact abs_le.2 ⟨by linarith [hq0.1], by linarith [hq0.2]⟩
  obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
  have hhm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x) := fun x => by
    rw [← hφ]; exact (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hmain : ∀ e, Γ.IsStraightOver (S.map hh.contMDiff hh.bijective.injective hhm) e
      (t e - δ e) (t e + δ e) (m e) ρ := by
    intro e
    refine ⟨fun k x hx q hq hq0 hxq => ?_, fun (a : S.Strand) s hs q hq hq0 hsq => ?_,
      fun j r hr => ?_⟩
    · obtain ⟨p, hp, hxp, -, hp0⟩ := hback e q hq hq0 _ hxq
      exact hcoupon e k x hx p hp (hp0.trans_lt (hδ' e)) hxp
    · obtain ⟨p, hp, hsp, hgp, hp0⟩ :=
        hback e q hq hq0 _ ((S.curve_map _ _ _ a s).symm.trans hsq)
      obtain ⟨i, hpi, v, hv, hpv, hpF⟩ := hall e a s hs p hp (hp0.trans_lt (hδ' e)) hsp
      have hqr : Level.join (p 0) (b e i) = q := by
        rw [← hgp, ← (hgline e i).1 (p 0) hp0, hpi]
      have hq1 : q 0 = p 0 := by rw [← hqr]; simp [Level.join]
      have hrδ : |p 0 - t e| ≤ δ e := by
        rw [← hq1]
        exact abs_le.2 ⟨by linarith [hq0.1], by linarith [hq0.2]⟩
      obtain ⟨a', ha', ha''⟩ := (hgline e i).2 (p 0) hrδ
      rw [hpi] at ha''
      -- the differential of the motion at the point
      have hg1 : Differentiable ℝ (g e 1) :=
        (((hgs e).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) :)
      have hpo : p ∈ openSlab := Γ.mem_openSlab_of_mem_region hp
        (by
          obtain ⟨h1, h2⟩ := abs_lt.1 (hreg e).1
          obtain ⟨h3, h4⟩ := abs_le.1 hrδ
          refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith [hδ' e, hδ₀' e, hδ e])
        (hSR (.inl (mem_iUnion.2 ⟨a, s, hs, hsp⟩)))
      have hsl : IsOpen openSlab := by
        simp only [openSlab, ofPred_and]
        exact ((isOpen_lt (by fun_prop) continuous_const)).inter
          ((isOpen_lt (by fun_prop) continuous_const).inter
            (isOpen_lt (by fun_prop) continuous_const))
      have hdiff : ∀ w, mfderiv (𝓡 3) (𝓡 3) h (Γ.tube e p)
          (mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) p w) =
          mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q (fderiv ℝ (g e 1) p w) := fun w => by
        have ht : MDifferentiable (𝓡 3) (𝓡 3) (Γ.tube e) :=
          (Γ.isPositiveEmbedding_tube e).2.1.mdifferentiable (by simp)
        have heq : h ∘ Γ.tube e =ᶠ[𝓝 p] Γ.tube e ∘ g e 1 :=
          eventually_of_mem (hsl.mem_nhds hpo) fun y hy => hact e y (hclosed hy)
        have h1 := mfderiv_comp p (hh.contMDiff.mdifferentiable (by simp) (Γ.tube e p)) (ht p)
        rw [heq.mfderiv_eq, mfderiv_comp p (ht _) (hg1 p).mdifferentiableAt,
          mfderiv_eq_fderiv, hgp] at h1
        exact (DFunLike.congr_fun h1 w).symm
      have hline : fderiv ℝ (g e 1) p (Level.join 1 (deriv (c e i) (p 0))) =
          EuclideanSpace.single 0 1 := by
        have hIoo : p 0 ∈ Ioo (t e - δ₀ e) (t e + δ₀ e) := by
          obtain ⟨h3, h4⟩ := abs_le.1 hp0
          constructor <;> linarith [hδ' e]
        have hcd : HasDerivAt (c e i) (deriv (c e i) (p 0)) (p 0) :=
          ((((hc e i).contDiffAt (isOpen_Ioo.mem_nhds hIoo))).differentiableAt (by simp)).hasDerivAt
        have hj := Level.hasDerivAt_join hcd
        have hcon : HasDerivAt (fun r => Level.join r (b e i)) (EuclideanSpace.single 0 1)
            (p 0) := by
          have h := (hasDerivAt_id' (p 0)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
            |>.const_add (Level.join 0 (b e i))
          rw [one_smul] at h
          refine h.congr_of_eventuallyEq (.of_forall fun r => ?_)
          ext k; fin_cases k <;> simp [Level.join]
        refine ((hg1 p).hasFDerivAt.comp_hasDerivAt_of_eq (p 0) hj hpi.symm).unique
          (hcon.congr_of_eventuallyEq ?_)
        filter_upwards [Metric.closedBall_mem_nhds (p 0) (hδ e)] with r hr
        refine (hgline e i).1 r ?_
        rw [Metric.mem_closedBall, Real.dist_eq] at hr
        have := abs_sub_le r (p 0) (t e)
        linarith
      refine ⟨?_, ⟨Fintype.equivFin (ι e) i, ?_⟩, v, a', ?_, ?_, ?_⟩
      · rw [← hqr]; simp [Level.join, b]
      · rw [← hqr]; simp [Level.join, b, m]
      · rcases hσ e i with h1 | h1 <;> rw [h1] at hv ha' <;> nlinarith
      · refine (S.velocity_map _ _ _ a hs).trans ?_
        rw [hpv, hsp]
        refine (hdiff _).trans (congrArg (mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q) ?_)
        exact (map_smul _ _ _).trans (congrArg _ hline)
      · refine (congrArg (fun z : TangentBundle (𝓡 3) M => (z.2 : EuclideanSpace ℝ (Fin 3)))
          (S.band_map _ _ _ a s)).trans ?_
        show mfderiv (𝓡 3) (𝓡 3) h (S.curve a s) (S.band a s).2 = _
        rw [hpF, hsp]
        refine (hdiff _).trans (congrArg (mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q) ?_)
        rw [ha'']
        show (!₂[0, a', 0] : EuclideanSpace ℝ (Fin 3)) = a' • EuclideanSpace.single 1 1
        ext k; fin_cases k <;> simp
    · set i := (Fintype.equivFin (ι e)).symm j
      have hr' : |r - t e| ≤ 2 * δ e :=
        abs_le.2 ⟨by linarith [hr.1, hδ e], by linarith [hr.2, hδ e]⟩
      obtain ⟨a, s, hs, has⟩ := hcov e i r
        ⟨by linarith [hr.1, hδ' e, hδ e], by linarith [hr.2, hδ' e, hδ e]⟩
      refine ⟨a, s, hs, (S.curve_map _ _ _ a s).trans ?_⟩
      rw [has, hact e _ ?_, (hgline e i).1 r hr']
      · congr 1
        ext k; fin_cases k <;> simp [Level.join, b, i, m]
      by_contra hout
      refine hout (hclosed ?_)
      by_cases hC : Level.join r (c e i r) ∈ C e
      · exact hCslab e hC
      · have h := (hgline e i).1 r hr'
        rw [hgC e 1 _ hC] at h
        rw [h]
        refine ⟨?_, ?_, ?_⟩
        · obtain ⟨h1, h2⟩ := abs_lt.1 (hreg e).1
          simp [Level.join, abs_lt]
          constructor <;> linarith [hr.1, hr.2, hδ' e, hδ₀' e, hδ e]
        · simpa [Level.join] using (hbsq e i).1
        · simpa [Level.join] using (hbsq e i).2
  -- one width for all edges
  obtain ⟨η, hη, hηle⟩ : ∃ η > 0, ∀ e, η ≤ δ e := by
    obtain ⟨η, h1, h2⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
      (eventually_all.2 fun e => eventually_le_nhds (hδ e))).and self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1⟩
  obtain ⟨ψ, hψ⟩ := (hh.comp hf).exists_diffeomorph
  have hm' : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (h ∘ f) x) := fun x => by
    rw [← hψ]; exact (ψ.mfderivToContinuousLinearEquiv (by simp) x).injective
  refine ⟨h ∘ f, (hh.comp hf).contMDiff, (hh.comp hf).bijective.injective, hm', t, η, m,
    hh.comp hf, hη, fun e => ⟨?_, ?_⟩⟩
  · linarith [(hreg e).1, hδ' e, hδ₀' e, hηle e, hδ e]
  · exact ((hmain e).mono (by linarith [hηle e]) (by linarith [hηle e])).of_map_map
      hfs hfi hfm hh.contMDiff hh.bijective.injective hhm _ _ _

end Skein.GraphModel

end Canon
