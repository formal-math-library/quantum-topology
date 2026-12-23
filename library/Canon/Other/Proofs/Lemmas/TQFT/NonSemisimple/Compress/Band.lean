import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.NonseparatingBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.ParallelMeridian
import Canon.Other.Proofs.Manifold.Surface.BoundingPair

/-!
# A band to compress along

A component of a decorated surface that is not simply connected and carries a point whose colour
has no integral degree has a band that does not separate it and on whose core the class has no
integral value: pushing the point across a band changes the value on a parallel by the degree.

## Main results

* `Canon.DecoratedSurface.exists_compressionBand`
-/

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Real

namespace Canon

/-- An isotopy inside a set keeps it. -/
private lemma IsIsotopicToIdIn.image_eq {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {U : Set F} {h : F → F}
    (hh : IsIsotopicToIdIn (𝓡 2) U h) : h '' U = U := by
  refine hh.mapsTo.image_subset.antisymm fun y hy => ?_
  obtain ⟨x, rfl⟩ := hh.bijective.2 y
  by_cases hx : x ∈ U
  · exact mem_image_of_mem h hx
  · exact absurd ((hh.apply_of_notMem hx) ▸ hy) hx

/-- An isotopy inside a set carries curves that do not cut it to such curves. -/
private lemma IsIsotopicToIdIn.isPreconnected_diff {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {U A : Set F} {h : F → F}
    (hh : IsIsotopicToIdIn (𝓡 2) U h) (hA : IsPreconnected (U \ A)) :
    IsPreconnected (U \ h '' A) := by
  conv => arg 1; arg 1; rw [← hh.image_eq]
  rw [← image_sdiff hh.bijective.1]
  exact hA.image _ hh.contMDiff.continuous.continuousOn

namespace DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- A component that is not simply connected and has a point of no integral degree has a band
off the points and the base point which does not separate it, with no integral value on the
core. -/
theorem exists_compressionBand (S : DecoratedSurface r) {x : S.surface.carrier}
    {j : Fin S.numPoints} (hj : (S.point j).proj ∈ connectedComponent x)
    (hd : ∀ d, UnrolledWeightModule.weightDegree d (S.colour j) →
      ∀ n : ℤ, d ≠ QuotientAddGroup.mk (n : ℂ))
    (hx : ¬ SimplyConnectedSpace ↥(connectedComponent x)) :
    ∃ e : ℝ × ℝ → S.surface.carrier, IsAnnularBand (𝓡 2) e ∧
      range e ⊆ connectedComponent x \ (S.points ∪ range S.basePoint) ∧
      IsPreconnected (connectedComponent x \ Band.core e) ∧
      ∀ γ : C(Circle, S.Punctured),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : S.surface.carrier) = e (t, 0)) →
          ∀ n : ℤ, RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass γ) ≠
            QuotientAddGroup.mk (n : ℂ) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.surface.carrier
  set C : Set S.surface.carrier := connectedComponent x
  set F : Set S.surface.carrier := S.points ∪ range S.basePoint
  set p := (S.point j).proj
  have hF : F.Finite := (finite_range _).union (finite_range _)
  have hCo : IsOpen C := isOpen_connectedComponent
  have hCp : IsPreconnected C := isPreconnected_connectedComponent
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank]; simp
  -- a band that does not separate the component
  let U : Opens S.surface.carrier := ⟨C, hCo⟩
  let X : ClosedOrientedManifold 2 := S.surface.part U isClosed_connectedComponent
  have : ConnectedSpace X.carrier := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨b₀, hb₀, hb₀s⟩ := X.exists_nonseparating_band hx
  let b : ℝ × ℝ → S.surface.carrier := Subtype.val ∘ b₀
  have hb : IsAnnularBand (𝓡 2) b :=
    { contMDiff := contMDiff_subtype_val.comp hb₀.contMDiff
      periodic := fun t s => congrArg Subtype.val (hb₀.periodic t s)
      injective_mod := fun z w h => hb₀.injective_mod z w (Subtype.val_injective h)
      bijective_mfderiv := fun z => by
        have hd' := (U.isLocalDiffeomorph_val (I := 𝓡 2) (n := (∞ : ℕ∞ω)) (b₀ z))
        rw [mfderiv_comp z (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
          (hb₀.contMDiff.mdifferentiableAt (by simp))]
        exact (bijective_differential hd' (by simp)).comp (hb₀.bijective_mfderiv z) }
  have hbC : range b ⊆ C := range_subset_iff.2 fun z => (b₀ z).2
  have hbs : IsPreconnected (C \ (hb.parallel 0).range) := by
    have himg : Subtype.val '' (range fun t : ℝ => b₀ (t, 0))ᶜ = C \ (hb.parallel 0).range := by
      refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
      · rintro ⟨z, hz, hzy⟩
        refine ⟨hzy ▸ z.2, fun ⟨t, ht⟩ => hz ⟨t, Subtype.ext (ht.trans hzy.symm)⟩⟩
      · exact ⟨⟨y, hy.1⟩, fun ⟨t, ht⟩ => hy.2 ⟨t, congrArg Subtype.val ht⟩, rfl⟩
    exact himg ▸ hb₀s.image (Subtype.val : X.carrier → S.surface.carrier)
      continuous_subtype_val.continuousOn
  -- a parallel off the points, and a band about it
  obtain ⟨s, hs⟩ := (hF.image (bandHeight b)).infinite_compl.nonempty
  have hsF : Disjoint (hb.parallel s).range F := disjoint_left.2 fun y hy hyF =>
    hs ⟨y, hyF, (hb.mem_range_parallel_iff.1 hy).2⟩
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_parallel S.surface.orientation hCo hb hbC 0 s
  have hss : IsPreconnected (C \ (hb.parallel s).range) := by
    have himg : h '' (hb.parallel 0).range = (hb.parallel s).range := by
      show h '' range (hb.parallel 0).toFun = range (hb.parallel s).toFun
      rw [← range_comp]
      exact congrArg range (funext hmove)
    exact himg ▸ hh.isPreconnected_diff hbs
  obtain ⟨e₀, he₀, hcore₀, he₀r⟩ := (hb.parallel s).exists_band_subset S.surface.orientation
    (hCo.sdiff hF.isClosed)
    fun y hy => ⟨hbC (hb.mem_range_parallel_iff.1 hy).1, disjoint_left.1 hsF hy⟩
  -- the point is pushed into the band
  set V : Set S.surface.carrier := (C \ (hb.parallel s).range) \ (F \ {p})
  have hVo : IsOpen V :=
    (hCo.sdiff (hb.parallel s).isCompact_range.isClosed).sdiff (hF.sdiff).isClosed
  have hVc : IsPreconnected V := isPreconnected_diff_finite hrank
    (hCo.sdiff (hb.parallel s).isCompact_range.isClosed) hss hF.sdiff
  have hpF : p ∈ F := Or.inl ⟨j, rfl⟩
  have hpV : p ∈ V :=
    ⟨⟨hj, fun hp => disjoint_left.1 hsF hp hpF⟩, fun hp => hp.2 rfl⟩
  have hq : e₀ (0, 1 / 2) ∈ V := by
    have hq' := he₀r (mem_range_self (0, 1 / 2))
    refine ⟨⟨hq'.1, ?_⟩, fun hp => hq'.2 hp.1⟩
    rintro ⟨t, ht⟩
    have := (he₀.injective_mod (t, 0) (0, 1 / 2) ((hcore₀ t).trans ht)).1
    norm_num at this
  obtain ⟨g, hg, hgq⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hVo hVc hq hpV
  obtain ⟨D, hD⟩ := hg.exists_diffeomorph
  have he₁ : IsAnnularBand (𝓡 2) fun z => g (e₀ z) :=
    he₀.comp_leftInvOn isOpen_univ isOpen_univ (subset_univ _) hg.contMDiff.contMDiffOn
      D.symm.contMDiff.contMDiffOn (mapsTo_univ _ _) fun y _ => by
        rw [← hD]; exact D.symm_apply_apply y
  set e : ℝ × ℝ → S.surface.carrier := fun z => g (e₀ z)
  have heC : range e ⊆ C := range_subset_iff.2 fun z => by
    by_cases hz : e₀ z ∈ V
    · exact (hg.mapsTo hz).1.1
    · show g (e₀ z) ∈ C
      rw [hg.apply_of_notMem hz]
      exact (he₀r (mem_range_self z)).1
  have he0 : ∀ t, e (t, 0) = (hb.parallel s) t := fun t => by
    show g (e₀ (t, 0)) = _
    rw [hcore₀, hg.apply_of_notMem fun hV => hV.1.2 ⟨t, rfl⟩]
  have heF : ∀ z, e z ∈ F ↔ z.2 = 1 / 2 ∧ ∃ m : ℤ, z.1 = m := fun z => by
    refine ⟨fun hz => ?_, fun ⟨h2, m, h1⟩ => ?_⟩
    · by_cases hzp : e z = p
      · obtain ⟨h2, m, hm⟩ := he₀.injective_mod (0, 1 / 2) z (hg.bijective.1 (hgq.trans hzp.symm))
        exact ⟨h2.symm, m, by simpa using hm⟩
      · have hfix : g (e z) = e z := hg.apply_of_notMem fun hV => hV.2 ⟨hz, hzp⟩
        exact absurd (hg.bijective.1 hfix ▸ hz) (he₀r (mem_range_self z)).2
    · have : e₀ z = e₀ (0, 1 / 2) := by
        rw [show z = ((0 : ℝ) + (m : ℤ), 1 / 2) from Prod.ext (by simpa using h1) h2]
        exact he₀.apply_add_int 0 _ m
      show g (e₀ z) ∈ F
      rwa [this, hgq]
  have hep : e (0, 1 / 2) = p := hgq
  have hePts : ∀ z, e z ∈ S.points ↔ z.2 = 1 / 2 ∧ ∃ m : ℤ, z.1 = m := fun z => by
    refine ⟨fun hz => (heF z).1 (Or.inl hz), fun hz => ?_⟩
    rcases (heF z).2 hz with h | ⟨i, hi⟩
    · exact h
    · obtain ⟨h2, m, h1⟩ := hz
      rw [show z = ((0 : ℝ) + (m : ℤ), 1 / 2) from Prod.ext (by simpa using h1) h2,
        he₁.apply_add_int 0 _ m, hep] at hi
      exact absurd hi.symm (S.point_ne_basePoint j i)
  have hoff : ∀ (u : ℝ) (t : ℝ), u = 0 ∨ u = 1 → e (t, u) ∉ F := fun u t hu h => by
    have h' := ((heF _).1 h).1
    rcases hu with rfl | rfl <;> norm_num at h'
  -- one of the two parallels has no integral value
  obtain ⟨a, ha⟩ := exists_circleLoop (S := S.pointsᶜ) (f := fun t => e (t, 1))
    (he₁.contMDiff.continuous.comp (by fun_prop)) (fun t => he₁.periodic t 1)
    fun t h => hoff 1 t (.inr rfl) (Or.inl h)
  obtain ⟨c, hc⟩ := exists_circleLoop (S := S.pointsᶜ) (f := fun t => e (t, 0))
    (he₁.contMDiff.continuous.comp (by fun_prop)) (fun t => he₁.periodic t 0)
    fun t h => hoff 0 t (.inl rfl) (Or.inl h)
  obtain ⟨μ, hμ, hac⟩ := he₁.exists_meridian_between hePts a c ha hc
  rw [hep] at hμ
  set v := RelativeCohomologyOne.toHomologyHom S.omega
  have hμv : ∀ n : ℤ, v (loopHomologyClass μ) ≠ QuotientAddGroup.mk (n : ℂ) := fun n hn => by
    refine hd _ (S.omega_meridian j μ hμ) ((if S.sign j then (-1 : ℤ) else 1) * n) ?_
    rw [hn, ← QuotientAddGroup.mk_zsmul]
    congr 1
    push_cast
    simp
  obtain ⟨u, hu, γ₀, hγ₀, hval⟩ : ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ ∃ γ₀ : C(Circle, S.Punctured),
      (∀ t : ℝ, (γ₀ (Circle.exp (2 * π * t)) : S.surface.carrier) = e (t, u)) ∧
      ∀ n : ℤ, v (loopHomologyClass γ₀) ≠ QuotientAddGroup.mk (n : ℂ) := by
    by_cases h0 : ∀ n : ℤ, v (loopHomologyClass c) ≠ QuotientAddGroup.mk (n : ℂ)
    · exact ⟨0, .inl rfl, c, hc, h0⟩
    refine ⟨1, .inr rfl, a, ha, fun n hn => ?_⟩
    push Not at h0
    obtain ⟨m, hm⟩ := h0
    rcases hac with h | h
    · refine hμv (n - m) ?_
      rw [← h, map_sub, hn, hm, ← QuotientAddGroup.mk_sub, Int.cast_sub]
    · refine hμv (m - n) ?_
      rw [← neg_neg (loopHomologyClass μ), ← h, map_neg, map_sub, hn, hm,
        ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_neg, Int.cast_sub, neg_sub]
  -- a band about it
  obtain ⟨e', he', hcore', he'r⟩ := (he₁.parallel u).exists_band_subset S.surface.orientation
    (hCo.sdiff hF.isClosed) (range_subset_iff.2 fun t => ⟨heC ⟨(t, u), rfl⟩, hoff u t hu⟩)
  refine ⟨e', he', he'r, ?_, fun γ hγ => ?_⟩
  · obtain ⟨k, hk, hk'⟩ := exists_isIsotopicToIdIn_parallel S.surface.orientation hCo he₁ heC 0 u
    have hK : Band.core e' = k '' (hb.parallel s).range := by
      show range (fun t => e' (t, 0)) = k '' range (hb.parallel s).toFun
      rw [← range_comp]
      refine congrArg range (funext fun t => ?_)
      rw [hcore', Function.comp_apply, ← hk' t]
      exact congrArg k (he0 t)
    rw [hK]
    exact hk.isPreconnected_diff hss
  · obtain rfl : γ = γ₀ := ContinuousMap.ext fun w => Subtype.ext (by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
      rw [show θ = 2 * π * (θ / (2 * π)) from (mul_div_cancel₀ _ Real.two_pi_pos.ne').symm, hγ,
        hγ₀, hcore']
      rfl)
    exact hval

end DecoratedSurface

end Canon

end
