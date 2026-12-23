import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RegularLevels
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.HorizontalFraming

/-!
# The pieces of a ribbon graph across a regular level

Near a regular level of a slab, or of any chart, a ribbon graph consists, in the coordinates, of
finitely many graphs over an interval of levels, each of one colour, with the framing as a function
of the level.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

namespace EmbeddedRibbonGraph

variable (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M)

/-- The velocity and the framing of a strand are independent. -/
lemma linearIndependent_velocity (a : T.Strand) {s : ℝ} (hs : s ∈ T.domain a) :
    LinearIndependent ℝ ![T.velocity a s, ((T.band a s).2 : EuclideanSpace ℝ (Fin 3))] := by
  rcases a with i | i
  · have h := T.isFramedLinkBand.independent i s
    rw [curveVelocity] at h
    rw [velocity, show T.domain (.inl i) = univ from rfl, mfderivWithin_univ]
    exact h
  · exact T.independent_edge i s hs

/-- Away from the ends the velocity is the derivative. -/
lemma velocity_of_mem_interior {a : T.Strand} {s : ℝ} (hs : s ∈ interior (T.domain a)) :
    T.velocity a s = mfderiv 𝓘(ℝ) (𝓡 3) (T.curve a) s (1 : ℝ) := by
  rw [velocity, mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)]

/-- Two parameters of a point of the strands differ by a period of one strand. -/
lemma exists_period_of_curve_eq {a a' : T.Strand} {s s' : ℝ} (hs : s ∈ T.domain a)
    (hs' : s' ∈ T.domain a') (h : T.curve a s = T.curve a' s') :
    a = a' ∧ ∃ m, s' = s + m ∧ Periodic (T.band a) m ∧ Periodic (T.velocity a) m ∧
      ∀ u, u + m ∈ interior (T.domain a) ↔ u ∈ interior (T.domain a) := by
  rcases a with i | i <;> rcases a' with j | j
  · obtain ⟨rfl, k, hk⟩ := T.isFramedLinkBand.injective i j s s' h
    have hp : Periodic (T.band (.inl i)) (k : ℝ) := by
      have := ((T.isFramedLinkBand.periodic i).int_mul k)
      rw [mul_one] at this
      exact this
    refine ⟨rfl, k, hk, hp, fun u => ?_, fun u => by simp [domain]⟩
    have hc : (fun x => T.curve (.inl i) (x + k)) = T.curve (.inl i) :=
      funext fun x => congrArg (·.proj) (hp x)
    have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (T.curve (.inl i)) (u + k) :=
      (T.isFramedLinkBand.contMDiff_proj i).mdifferentiableAt (by simp)
    have ht : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => x + k) u
        (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id u).add_const (k : ℝ)).hasMFDerivAt
    have e := hd.hasMFDerivAt.comp u ht
    show mfderivWithin 𝓘(ℝ) (𝓡 3) (T.curve (.inl i)) univ (u + k) (1 : ℝ) =
      mfderivWithin 𝓘(ℝ) (𝓡 3) (T.curve (.inl i)) univ u (1 : ℝ)
    rw [mfderivWithin_univ]
    conv_rhs => rw [← hc]
    exact (DFunLike.congr_fun e.mfderiv (1 : ℝ)).symm
  · exact absurd h (T.loop_ne_edge i j s s' hs')
  · exact absurd h.symm (T.loop_ne_edge j i s' s hs)
  · have e := T.injOn_edge (show (i, s) ∈ _ from hs) (show (j, s') ∈ _ from hs') h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨rfl, 0, by simp, fun u => by simp, fun u => by simp, fun u => by simp⟩

/-- Every point of a strand is reached by a parameter in the unit interval. -/
lemma exists_mem_Icc_curve_eq (a : T.Strand) {s : ℝ} (hs : s ∈ T.domain a) :
    ∃ s₀ ∈ Icc (0 : ℝ) 1, s₀ ∈ T.domain a ∧ T.curve a s₀ = T.curve a s := by
  rcases a with i | i
  · refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, mem_univ _, ?_⟩
    have hp := ((T.isFramedLinkBand.periodic i).int_mul ⌊s⌋).sub_eq s
    rw [mul_one] at hp
    exact congrArg (·.proj) hp
  · exact ⟨s, hs, hs, rfl⟩

/-- Near a point where a strand crosses a level transversally, in coordinates, it is a graph over
an interval of levels. -/
lemma exists_graph_of_crossing [T2Space M] {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hemb : Topology.IsOpenEmbedding φ)
    (hbij : ∀ q, Bijective (mfderiv (𝓡 3) (𝓡 3) φ q)) {a : T.Strand} {s : ℝ}
    (hs : s ∈ interior (T.domain a)) {p : EuclideanSpace ℝ (Fin 3)} (hp : T.curve a s = φ p)
    (hd : deriv (fun u => invFun φ (T.curve a u) 0) s ≠ 0) :
    ∃ (c : ℝ → Skein.Level.Plane) (F : ℝ → EuclideanSpace ℝ (Fin 3)) (σ δ : ℝ) (U : Set ℝ),
      IsOpen U ∧ s ∈ U ∧ 0 < δ ∧ (σ = 1 ∨ σ = -1) ∧
      ContDiffOn ℝ ∞ c (Ioo (p 0 - δ) (p 0 + δ)) ∧ ContDiffOn ℝ ∞ F (Ioo (p 0 - δ) (p 0 + δ)) ∧
      Skein.Level.join (p 0) (c (p 0)) = p ∧
      LinearIndependent ℝ ![Skein.Level.join 1 (deriv c (p 0)), F (p 0)] ∧
      (∀ r ∈ Ioo (p 0 - δ) (p 0 + δ), ∃ u ∈ interior (T.domain a),
        T.curve a u = φ (Skein.Level.join r (c r))) ∧
      ∀ u ∈ U, u ∈ interior (T.domain a) ∧ ∀ q, T.curve a u = φ q →
        q 0 ∈ Ioo (p 0 - δ) (p 0 + δ) ∧ Skein.Level.join (q 0) (c (q 0)) = q ∧
        ∃ v, 0 < σ * v ∧
          T.velocity a u = mfderiv (𝓡 3) (𝓡 3) φ q (v • Skein.Level.join 1 (deriv c (q 0))) ∧
          (T.band a u).2 = mfderiv (𝓡 3) (𝓡 3) φ q (F (q 0)) := by
  set ψ := invFun φ
  have hψ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ (range φ) := fun y hy => by
    obtain ⟨q, rfl⟩ := hy
    exact (contMDiffAt_invFun hφ hemb (hbij q)).contMDiffWithinAt
  have hr := hemb.isOpen_range
  -- the strand in coordinates, with its framing
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => ψ (T.curve a u)
  set W : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => (tangentMap (𝓡 3) (𝓡 3) ψ (T.band a u)).2
  set O : Set ℝ := interior (T.domain a) ∩ T.curve a ⁻¹' range φ
  have hOo : IsOpen O :=
    ContinuousOn.isOpen_inter_preimage
      (fun x hx => (T.contMDiffAt_curve hx).continuousAt.continuousWithinAt) isOpen_interior hr
  have hband : ∀ u ∈ interior (T.domain a), ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞ (T.band a) u := by
    intro u hu
    rcases a with i | i
    · exact T.isFramedLinkBand.smooth i u
    · exact (T.smooth_edge i).contMDiffAt (mem_interior_iff_mem_nhds.1 hu)
  have hback : ∀ b : TangentBundle (𝓡 3) M, b.proj ∈ range φ →
      tangentMap (𝓡 3) (𝓡 3) φ (tangentMap (𝓡 3) (𝓡 3) ψ b) = b := fun b hb => by
    rw [← tangentMap_comp_at b ((hφ _).mdifferentiableAt (by simp))
      (((hψ _ hb).contMDiffAt (hr.mem_nhds hb)).mdifferentiableAt (by simp))]
    have he : φ ∘ ψ =ᶠ[𝓝 b.proj] id :=
      eventually_of_mem (hr.mem_nhds hb) fun y hy => invFun_eq hy
    rw [tangentMap, he.mfderiv_eq, he.self_of_nhds, mfderiv_id]
    rfl
  have hsmooth : ∀ u ∈ O, ContDiffAt ℝ ∞ γ u ∧ ContDiffAt ℝ ∞ W u := fun u hu => by
    have ht : ContMDiffOn (𝓡 3).tangent (𝓡 3).tangent ∞ (tangentMap (𝓡 3) (𝓡 3) ψ)
        (Bundle.TotalSpace.proj ⁻¹' range φ) :=
      (hψ.contMDiffOn_tangentMapWithin le_rfl hr.uniqueMDiffOn).congr fun b hb =>
        (tangentMapWithin_eq_tangentMap (hr.uniqueMDiffWithinAt hb)
          (((hψ _ hb).contMDiffAt (hr.mem_nhds hb)).mdifferentiableAt (by simp))).symm
    have h :=
      ((ht.contMDiffAt ((hr.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
        (show (T.band a u).proj ∈ range φ from hu.2))).comp u (hband u hu.1))
    exact ⟨contMDiffAt_iff_contDiffAt.1
        ((Bundle.contMDiff_proj (IB := 𝓡 3) _).contMDiffAt.comp u h :),
      contMDiffAt_iff_contDiffAt.1
        ((contMDiff_snd_tangentBundle_modelSpace _ (𝓡 3)).contMDiffAt.comp u h :)⟩
  have hvel : ∀ u ∈ O, ∀ q, T.curve a u = φ q → γ u = q ∧
      T.velocity a u = mfderiv (𝓡 3) (𝓡 3) φ q (deriv γ u : EuclideanSpace ℝ (Fin 3)) ∧
      (T.band a u).2 = mfderiv (𝓡 3) (𝓡 3) φ q (W u) := fun u hu q hq => by
    have hγu : γ u = q := by
      show ψ (T.curve a u) = q
      rw [hq]
      exact leftInverse_invFun hemb.injective q
    refine ⟨hγu, ?_, ?_⟩
    · rw [T.velocity_of_mem_interior hu.1]
      have he : T.curve a =ᶠ[𝓝 u] φ ∘ γ :=
        eventually_of_mem (hOo.mem_nhds hu) fun x hx => (invFun_eq hx.2).symm
      rw [he.mfderiv_eq, mfderiv_comp u ((hφ _).mdifferentiableAt (by simp))
        ((contMDiffAt_iff_contDiffAt.2 (hsmooth u hu).1).mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv, hγu]
      rfl
    · have h := hback (T.band a u) hu.2
      subst hγu
      exact (eq_of_heq (Bundle.TotalSpace.mk.inj h).2).symm
  have hsO : s ∈ O := ⟨hs, p, hp.symm⟩
  obtain ⟨hγs, hv1, hv2⟩ := hvel s hsO p hp
  -- the level along the strand, and its inverse
  set f : ℝ → ℝ := fun u => γ u 0
  have hf : ∀ u ∈ O, ContDiffAt ℝ ∞ f u := fun u hu =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp u (hsmooth u hu).1
  set v := deriv f s
  have hv : v ≠ 0 := hd
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 v hv)
  have hL : HasFDerivAt f (L : ℝ →L[ℝ] ℝ) s :=
    ((hf s hsO).differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hv
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set h := (hf s hsO).localInverse hL hn
  have hfs : f s = p 0 := by simp [f, hγs]
  have hhs : h (p 0) = s := by
    rw [← hfs]
    exact (hf s hsO).localInverse_apply_image hL hn
  have hhc : ContDiffAt ℝ ∞ h (p 0) := hfs ▸ (hf s hsO).to_localInverse hL hn
  set σ : ℝ := if 0 < v then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    by_cases hv0 : 0 < v <;> simp [σ, hv0]
  have hσv : 0 < σ * v := by
    by_cases hv0 : 0 < v
    · simp [σ, hv0]
    · simp only [σ, if_neg hv0]
      linarith [lt_of_le_of_ne (not_lt.1 hv0) hv]
  -- a neighbourhood on which everything holds
  have hsd : ∀ᶠ u in 𝓝 s, u ∈ O ∧ 0 < σ * deriv f u ∧ h (f u) = u := by
    have hfO : ContDiffOn ℝ ∞ f O := fun x hx => (hf x hx).contDiffWithinAt
    have hdc : ContinuousAt (deriv f) s :=
      (hfO.continuousOn_deriv_of_isOpen hOo (by simp)).continuousAt (hOo.mem_nhds hsO)
    filter_upwards [hOo.mem_nhds hsO,
      (continuousAt_const.mul hdc).preimage_mem_nhds (Ioi_mem_nhds hσv),
      ((hf s hsO).hasStrictFDerivAt' hL hn).eventually_left_inverse] with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨V, hV, hVo, hsV⟩ := eventually_nhds_iff.1 hsd
  have hrd : ∀ᶠ r in 𝓝 (p 0), ContDiffAt ℝ ∞ h r ∧ h r ∈ V ∧ f (h r) = r := by
    have h3 : ∀ᶠ r in 𝓝 (p 0), f (h r) = r := hfs ▸
      ((hf s hsO).hasStrictFDerivAt' hL hn).eventually_right_inverse
    let e := (hf s hsO).toOpenPartialHomeomorph f hL hn
    filter_upwards [e.open_target.mem_nhds
        (show p 0 ∈ e.target from hfs ▸ (hf s hsO).image_mem_toOpenPartialHomeomorph_target hL hn),
      h3, hhc.continuousAt.preimage_mem_nhds (hVo.mem_nhds (hhs.symm ▸ hsV))] with r h1 h3 h2
    obtain ⟨hrO, hrd, -⟩ := hV _ h2
    exact ⟨e.contDiffAt_symm_deriv (fun h0 : deriv f (h r) = 0 => by simp [h0] at hrd) h1
      ((hf _ hrO).differentiableAt (by simp)).hasDerivAt (hf _ hrO), h2, h3⟩
  obtain ⟨δ, hδ, hδr⟩ := Metric.eventually_nhds_iff.1 hrd
  set J := Ioo (p 0 - δ) (p 0 + δ)
  have hJ : ∀ r ∈ J, ContDiffAt ℝ ∞ h r ∧ h r ∈ V ∧ f (h r) = r := fun r hr => hδr (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  set c : ℝ → Skein.Level.Plane := fun r => Skein.Level.across (γ (h r))
  set F : ℝ → EuclideanSpace ℝ (Fin 3) := fun r => W (h r)
  have hgraph : ∀ r ∈ J, Skein.Level.join r (c r) = γ (h r) := fun r hr => by
    exact (congrArg (fun z => Skein.Level.join z (c r)) (hJ r hr).2.2.symm).trans
      (Skein.Level.join_across _)
  have hcs : ContDiffOn ℝ ∞ c J := fun r hr =>
    (Skein.Level.across.contDiff.contDiffAt.comp r ((hsmooth _ (hV _ (hJ r hr).2.1).1).1.comp r
      (hJ r hr).1)).contDiffWithinAt
  have hFs : ContDiffOn ℝ ∞ F J := fun r hr =>
    ((hsmooth _ (hV _ (hJ r hr).2.1).1).2.comp r (hJ r hr).1).contDiffWithinAt
  -- the tangent of the graph
  have hderiv : ∀ u ∈ V, f u ∈ J → deriv γ u = deriv f u • Skein.Level.join 1 (deriv c (f u)) := by
    intro u hu huJ
    have huO := (hV u hu).1
    have hfd : HasDerivAt f (deriv f u) u := ((hf u huO).differentiableAt (by simp)).hasDerivAt
    have hco : HasDerivAt (γ ∘ h) (deriv (γ ∘ h) (f u)) (f u) :=
      (((hsmooth _ (hV _ (hJ _ huJ).2.1).1).1.comp (f u) (hJ _ huJ).1).differentiableAt
        (by simp)).hasDerivAt
    set w := deriv (γ ∘ h) (f u)
    have hJn : J ∈ 𝓝 (f u) := isOpen_Ioo.mem_nhds huJ
    have hw0 : w 0 = 1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt (f u) hco).unique
        ((hasDerivAt_id (f u)).congr_of_eventuallyEq
          (eventually_of_mem hJn fun r hr => (hJ r hr).2.2))
    have hwc : Skein.Level.across w = deriv c (f u) :=
      ((Skein.Level.across.hasFDerivAt.comp_hasDerivAt (f u) hco).deriv).symm
    have hw : w = Skein.Level.join 1 (deriv c (f u)) := by
      rw [← hwc, ← hw0, Skein.Level.join_across]
    rw [← hw]
    refine ((hco.scomp u hfd).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hVo.mem_nhds hu] with x hx
    show γ x = γ (h (f x))
    rw [(hV x hx).2.2]
  refine ⟨c, F, σ, δ, V ∩ f ⁻¹' J, ?_, ⟨hsV, ?_⟩, hδ, hσ, hcs, hFs, ?_, ?_, fun r hr => ?_,
    fun u hu => ⟨(hV u hu.1).1.1, fun q hq => ?_⟩⟩
  · exact ContinuousOn.isOpen_inter_preimage
      (fun x hx => (hf x (hV x hx).1).continuousAt.continuousWithinAt) hVo isOpen_Ioo
  · show f s ∈ J
    rw [hfs]
    exact ⟨by linarith, by linarith⟩
  · rw [hgraph _ ⟨by linarith, by linarith⟩, hhs, hγs]
  · have hsJ : f s ∈ J := by rw [hfs]; exact ⟨by linarith, by linarith⟩
    have hli := T.linearIndependent_velocity a (interior_subset hs)
    rw [hv1, hv2, hderiv s hsV hsJ, hfs] at hli
    have hli' : LinearIndependent ℝ ![v • Skein.Level.join 1 (deriv c (p 0)), F (p 0)] := by
      refine LinearIndependent.of_comp
        (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
          (mfderiv (𝓡 3) (𝓡 3) φ p).toLinearMap) ?_
      convert hli using 1
      funext k
      fin_cases k
      · rfl
      · show mfderiv (𝓡 3) (𝓡 3) φ p (W (h (p 0))) = _
        rw [hhs]
        rfl
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli' (x / v) y
      (by rw [smul_smul, div_mul_cancel₀ x hv]; exact hxy)
    exact ⟨by simpa [hv] using h1, h2⟩
  · refine ⟨h r, (hV _ (hJ r hr).2.1).1.1, ?_⟩
    rw [hgraph r hr]
    exact (invFun_eq (hV _ (hJ r hr).2.1).1.2).symm
  obtain ⟨hγu, hu1, hu2⟩ := hvel u (hV u hu.1).1 q hq
  have hqf : q 0 = f u := by simp [f, hγu]
  have hhu : h (q 0) = u := by rw [hqf]; exact (hV u hu.1).2.2
  refine ⟨hqf ▸ hu.2, ?_, deriv f u, (hV u hu.1).2.1, ?_, ?_⟩
  · rw [hgraph _ (hqf ▸ hu.2), hhu, hγu]
  · rw [hu1, hderiv u hu.1 hu.2, hqf]
  · rw [hu2]
    show _ = mfderiv (𝓡 3) (𝓡 3) φ q (W (h (q 0)))
    rw [hhu]


/-- Across a regular level of a chart a graph consists, over a compact window of the chart, of
finitely many graphs over an interval of levels, with framings that are functions of the level,
each of one colour and direction, and the coupons stay away. -/
theorem exists_crossings_of_chart [T2Space M] {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hemb : Topology.IsOpenEmbedding φ)
    (hbij : ∀ q, Bijective (mfderiv (𝓡 3) (𝓡 3) φ q)) {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hcs : IsCompact B) {t δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hc : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c p ∉ φ '' {q ∈ B | q 0 = t})
    (hreg : ∀ (a : T.Strand) (x : ℝ), x ∈ T.domain a → T.curve a x ∈ φ '' {q ∈ B | q 0 = t} →
      x ∈ interior (T.domain a) ∧ deriv (fun u => invFun φ (T.curve a u) 0) x ≠ 0) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → ℝ → Skein.Level.Plane)
      (F : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (σ : ι → ℝ) (k : ι → κ) (δ : ℝ), 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ i, ContDiffOn ℝ ∞ (c i) (Ioo (t - δ) (t + δ))) ∧
      (∀ i, ContDiffOn ℝ ∞ (F i) (Ioo (t - δ) (t + δ))) ∧
      Injective (fun i => c i t) ∧ (∀ i, Skein.Level.join t (c i t) ∈ B) ∧
      (∀ i, LinearIndependent ℝ ![Skein.Level.join 1 (deriv (c i) t), F i t]) ∧
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∀ j, ∀ x ∈ Icc (0 : ℝ × ℝ) 1, ∀ q ∈ B, |q 0 - t| < δ → T.coupon j x ≠ φ q) ∧
      (∀ i, ∀ r ∈ Ioo (t - δ) (t + δ), ∃ a, ∃ u ∈ T.domain a,
        T.curve a u = φ (Skein.Level.join r (c i r))) ∧
      ∀ a, ∀ u ∈ T.domain a, ∀ q ∈ B, |q 0 - t| < δ → T.curve a u = φ q →
        ∃ i, Skein.Level.join (q 0) (c i (q 0)) = q ∧ T.strandColour a = k i ∧ ∃ v, 0 < σ i * v ∧
          T.velocity a u =
            mfderiv (𝓡 3) (𝓡 3) φ q (v • Skein.Level.join 1 (deriv (c i) (q 0))) ∧
          (T.band a u).2 = mfderiv (𝓡 3) (𝓡 3) φ q (F i (q 0)) := by
  classical
  -- each crossing
  set K : Set (T.Strand × ℝ) :=
    {z | z.2 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ T.domain z.1 ∧ T.curve z.1 z.2 ∈ φ '' {q ∈ B | q 0 = t}}
  have hlocal : ∀ z ∈ K, z.2 ∈ interior (T.domain z.1) ∧ ∃ p ∈ B, p 0 = t ∧
      T.curve z.1 z.2 = φ p ∧ deriv (fun u => invFun φ (T.curve z.1 u) 0) z.2 ≠ 0 := by
    rintro ⟨a, s⟩ ⟨-, hs, hmem⟩
    obtain ⟨hint, hd⟩ := hreg a s hs hmem
    obtain ⟨p, ⟨hp, hpt⟩, hps⟩ := hmem
    exact ⟨hint, p, hp, hpt, hps.symm, hd⟩
  have hgraph : ∀ z : K, ∃ p ∈ B, p 0 = t ∧ T.curve z.1.1 z.1.2 = φ p := fun z => by
    obtain ⟨-, p, hp, hpt, hps, -⟩ := hlocal z.1 z.2
    exact ⟨p, hp, hpt, hps⟩
  choose pt hpto hptt hpts using hgraph
  -- the crossings are finite in number
  have hfin : ∀ a : T.Strand, {s | (a, s) ∈ K}.Finite := fun a => by
    set A := {s | (a, s) ∈ K}
    have hcurve : ContinuousOn (T.curve a) (T.domain a) := by
      rcases a with i | i
      · exact (T.isFramedLinkBand.contMDiff_proj i).continuous.continuousOn
      · exact ((Bundle.contMDiff_proj (IB := 𝓡 3) (TangentSpace (𝓡 3) : M → Type _))
          |>.comp_contMDiffOn (T.smooth_edge i)).continuousOn
    have hD : IsClosed (T.domain a) := by
      rcases a with i | i
      · exact isClosed_univ
      · exact isClosed_Icc
    have hsl : IsClosed (φ '' {q ∈ B | q 0 = t}) := ((hcs.inter_right
      (isClosed_eq (by fun_prop) continuous_const : IsClosed {p : EuclideanSpace ℝ (Fin 3) |
        p 0 = t})).image hemb.continuous).isClosed
    have hA : IsCompact A := by
      refine isCompact_Icc.of_isClosed_subset ?_ (fun s hs => hs.1)
      exact isClosed_Icc.inter (hcurve.preimage_isClosed_of_isClosed hD hsl)
    have hdisc : IsDiscrete A := by
      refine isDiscrete_iff_nhdsNE.2 fun s hs => ?_
      obtain ⟨hint, p, hp, hpt, hps, hd⟩ := hlocal (a, s) hs
      have hγs : invFun φ (T.curve a s) 0 = t := by
        rw [hps, leftInverse_invFun hemb.injective p, hpt]
      have hev := ((differentiableAt_of_deriv_ne_zero hd).hasDerivAt).eventually_ne hd
        (c := t)
      rw [Filter.inf_principal_eq_bot]
      filter_upwards [hev] with u hu huA
      obtain ⟨-, p', -, hp't, hp's, -⟩ := hlocal (a, u) huA
      exact hu (by show invFun φ (T.curve a u) 0 = t; rw [hp's, leftInverse_invFun hemb.injective,
          hp't])
    exact hA.finite hdisc
  have hKfin : K.Finite := (finite_iUnion fun a => (hfin a).image (Prod.mk a)).subset
    fun z hz => mem_iUnion.2 ⟨z.1, z.2, hz, rfl⟩
  have := hKfin.to_subtype
  -- one crossing for each point
  set ι := ↥(range pt)
  have hrep : ∀ i : ι, ∃ z : K, pt z = i.1 := fun i => i.2
  choose rep hrep using hrep
  have hloc : ∀ i : ι, ∃ (c : ℝ → Skein.Level.Plane) (F : ℝ → EuclideanSpace ℝ (Fin 3)) (σ δ : ℝ)
      (U : Set ℝ), IsOpen U ∧ (rep i).1.2 ∈ U ∧ 0 < δ ∧ (σ = 1 ∨ σ = -1) ∧
      ContDiffOn ℝ ∞ c (Ioo (t - δ) (t + δ)) ∧ ContDiffOn ℝ ∞ F (Ioo (t - δ) (t + δ)) ∧
      Skein.Level.join t (c t) = i.1 ∧ LinearIndependent ℝ ![Skein.Level.join 1 (deriv c t), F t] ∧
      (∀ r ∈ Ioo (t - δ) (t + δ), ∃ u ∈ interior (T.domain (rep i).1.1),
        T.curve (rep i).1.1 u = φ (Skein.Level.join r (c r))) ∧
      ∀ u ∈ U, u ∈ interior (T.domain (rep i).1.1) ∧ ∀ q, T.curve (rep i).1.1 u = φ q →
        q 0 ∈ Ioo (t - δ) (t + δ) ∧ Skein.Level.join (q 0) (c (q 0)) = q ∧
        ∃ v, 0 < σ * v ∧ T.velocity (rep i).1.1 u =
            mfderiv (𝓡 3) (𝓡 3) φ q (v • Skein.Level.join 1 (deriv c (q 0))) ∧
          (T.band (rep i).1.1 u).2 = mfderiv (𝓡 3) (𝓡 3) φ q (F (q 0)) := fun i => by
    obtain ⟨hint, p, -, -, hps, hd⟩ := hlocal _ (rep i).2
    obtain rfl : p = i.1 := by
      rw [← hrep i]
      exact hemb.injective (hps.symm.trans (hpts (rep i)))
    have h := T.exists_graph_of_crossing hφ hemb hbij hint hps hd
    rwa [show i.1 0 = t from hrep i ▸ hptt (rep i)] at h
  choose c F σ δ U hUo hsU hδ hσ hcd hFd hjoin hLI hcov hU using hloc
  -- the neighbourhoods of all crossings
  have hnb : ∀ z : K, ∃ (i : ι) (m : ℝ), ∀ u, u - m ∈ U i → u ∈ interior (T.domain z.1.1) ∧
      T.band z.1.1 u = T.band (rep i).1.1 (u - m) ∧
      T.velocity z.1.1 u = T.velocity (rep i).1.1 (u - m) ∧ z.1.2 - m ∈ U i := fun z => by
    refine ⟨⟨pt z, z, rfl⟩, ?_⟩
    set i : ι := ⟨pt z, z, rfl⟩
    obtain ⟨ha, m, hm, hpb, hpv, hpi⟩ := T.exists_period_of_curve_eq (rep i).2.2.1 z.2.2.1
      (by rw [hpts (rep i), hrep i, hpts z])
    refine ⟨m, fun u hu => ?_⟩
    rw [← ha]
    have hb := hpb (u - m)
    have hv := hpv (u - m)
    rw [sub_add_cancel] at hb hv
    refine ⟨?_, hb, hv, by rw [hm, add_sub_cancel_right]; exact hsU i⟩
    have := (hpi (u - m)).2 ((hU i _ hu).1)
    rwa [sub_add_cancel] at this
  choose idx m hm using hnb
  set O : T.Strand → Set ℝ := fun a => ⋃ z : {z : K // z.1.1 = a}, (· - m z.1) ⁻¹' U (idx z.1)
  have hOo : ∀ a, IsOpen (O a) := fun a =>
    isOpen_iUnion fun z => (hUo _).preimage (by fun_prop)
  have hzmem : ∀ z : K, z.1.2 - m z ∈ U (idx z) := fun z => by
    by_contra hne
    set i : ι := idx z
    exact hne ((hm z ((rep i).1.2 + m z) (by rw [add_sub_cancel_right]; exact hsU i)).2.2.2)
  -- the rest keeps off the level
  set R : Set (EuclideanSpace ℝ (Fin 3)) := B ∩ φ ⁻¹'
    ((⋃ a, T.curve a '' ((Icc (0 : ℝ) 1 ∩ T.domain a) \ O a)) ∪
      ⋃ k, T.coupon k '' Icc (0 : ℝ × ℝ) 1)
  have hR : IsCompact R := by
    refine hcs.inter_right (IsClosed.preimage hemb.continuous ?_)
    refine ((isCompact_iUnion fun a => ?_).union
      (isCompact_iUnion fun k => isCompact_Icc.image (T.smooth_coupon k).continuous)).isClosed
    rcases a with i | i
    · exact ((isCompact_Icc.inter_right isClosed_univ).diff (hOo _)).image
        (T.isFramedLinkBand.contMDiff_proj i).continuous
    · exact ((isCompact_Icc.inter_right isClosed_Icc).diff (hOo _)).image_of_continuousOn
        (((Bundle.contMDiff_proj (IB := 𝓡 3) (TangentSpace (𝓡 3) : M → Type _)).comp_contMDiffOn
          (T.smooth_edge i)).continuousOn.mono fun x hx => hx.1.2)
  have htR : t ∉ (fun p : EuclideanSpace ℝ (Fin 3) => p 0) '' R := by
    rintro ⟨p, ⟨hp, hpR⟩, hpt⟩
    rcases hpR with h | h
    · obtain ⟨a, s, ⟨⟨hs1, hs2⟩, hsO⟩, hsp⟩ := mem_iUnion.1 h
      have hz : (a, s) ∈ K := ⟨hs1, hs2, hsp ▸ ⟨p, ⟨hp, hpt⟩, rfl⟩⟩
      exact hsO (mem_iUnion.2 ⟨⟨⟨(a, s), hz⟩, rfl⟩, hzmem _⟩)
    · obtain ⟨k, x, hx, hxp⟩ := mem_iUnion.1 h
      exact hc k x hx (hxp ▸ ⟨p, ⟨hp, hpt⟩, rfl⟩)
  obtain ⟨ρ, hρ, hρR⟩ := Metric.isOpen_iff.1
    (hR.image (by fun_prop)).isClosed.isOpen_compl t htR
  obtain ⟨η, hη, hη1, hηρ, hηi⟩ : ∃ η > 0, η ≤ δ₀ ∧ η ≤ ρ ∧ ∀ i, η ≤ δ i := by
    have hev : ∀ᶠ η in 𝓝 (0 : ℝ), η ≤ δ₀ ∧ η ≤ ρ ∧ ∀ i, η ≤ δ i :=
      (eventually_le_nhds hδ₀).and ((eventually_le_nhds hρ).and
        (eventually_all.2 fun i => eventually_le_nhds (hδ i)))
    obtain ⟨η, h1, h2⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
      hev).and self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1⟩
  have hsub : ∀ i, Ioo (t - η) (t + η) ⊆ Ioo (t - δ i) (t + δ i) := fun i =>
    Ioo_subset_Ioo (by linarith [hηi i]) (by linarith [hηi i])
  refine ⟨ι, inferInstance, c, F, σ, fun i => T.strandColour (rep i).1.1, η,
    hη, hη1, fun i => (hcd i).mono (hsub i),
    fun i => (hFd i).mono (hsub i), fun i j hij => ?_, fun i => ?_, hLI, hσ,
    fun k x hx q hq hqt hxq => ?_, fun i r hr => ?_, fun a u hu q hq hqt huq => ?_⟩
  · exact Subtype.ext (by rw [← hjoin i, ← hjoin j, show c i t = c j t from hij])
  · obtain ⟨z, hz⟩ := i.2
    rw [hjoin i, ← hz]
    exact hpto z
  · exact hρR (show q 0 ∈ Metric.ball t ρ by rw [Metric.mem_ball, Real.dist_eq]; linarith)
      ⟨q, ⟨hq, .inr (mem_iUnion.2 ⟨k, x, hx, hxq⟩)⟩, rfl⟩
  · obtain ⟨u, hu, h⟩ := hcov i r (hsub i hr)
    exact ⟨_, u, interior_subset hu, h⟩
  obtain ⟨u₀, hu₀I, hu₀d, hu₀⟩ := T.exists_mem_Icc_curve_eq a hu
  obtain ⟨-, p, hpu, hpb, hpv, -⟩ := T.exists_period_of_curve_eq hu₀d hu hu₀
  by_cases hO : u₀ ∈ O a
  · obtain ⟨⟨z, hza⟩, hz⟩ := mem_iUnion.1 hO
    subst hza
    obtain ⟨-, hb, hv, -⟩ := hm z u₀ hz
    have hbu : T.band z.1.1 u = T.band (rep (idx z)).1.1 (u₀ - m z) := by
      rw [hpu, hpb u₀, hb]
    obtain ⟨hrint, hcor⟩ := hU (idx z) (u₀ - m z) hz
    obtain ⟨-, hq1, w, hw, hwv, hwb⟩ := hcor q ((congrArg (·.proj) hbu).symm.trans huq)
    refine ⟨idx z, hq1, ?_, w, hw, ?_, ?_⟩
    · obtain ⟨ha, -⟩ := T.exists_period_of_curve_eq (interior_subset hrint) hu
        (congrArg (·.proj) hbu).symm
      exact congrArg T.strandColour ha.symm
    · rw [hpu, hpv u₀, hv, hwv]
    · rw [hbu, hwb]
  · exact (hρR (show q 0 ∈ Metric.ball t ρ by rw [Metric.mem_ball, Real.dist_eq]; linarith)
      ⟨q, ⟨hq, .inl (mem_iUnion.2 ⟨a, u₀, ⟨⟨hu₀I, hu₀d⟩, hO⟩, hu₀.trans huq⟩)⟩, rfl⟩).elim

end EmbeddedRibbonGraph

namespace Skein.GraphModel

variable {o : ManifoldOrientation (𝓡 3) M} (Γ : GraphModel o)

/-- In the thickening a point of the middle part of a closed slab lies in the open slab. -/
lemma mem_openSlab_of_mem_region {e : Γ.Edge} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedSlab)
    (h0 : |p 0| < 1 / 2) (h : Γ.tube e p ∈ Γ.region) : p ∈ openSlab := by
  rcases h with h | h
  · obtain ⟨v, q, hq, hqp⟩ := mem_iUnion.1 h
    obtain ⟨s, hs, -⟩ :=
      Γ.eq_portMap_of_ball_eq_tube v e q (Metric.ball_subset_closedBall hq) p hp hqp
    exfalso
    rcases s <;> simp [endSign] at hs <;> linarith [abs_lt.1 h0]
  · obtain ⟨e', q, hq, hqp⟩ := mem_iUnion.1 h
    obtain rfl : e' = e := by
      by_contra hne
      exact Set.disjoint_left.1 (Γ.disjoint_tube e' e hne)
        ⟨q, ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩, rfl⟩ (hqp ▸ ⟨p, hp, rfl⟩)
    rwa [← (Γ.isPositiveEmbedding_tube e').1.injective hqp]

/-- Across a regular level of a slab a graph in the thickening consists of finitely many graphs
over an interval of levels, with framings that are functions of the level, and the coupons stay
away. -/
theorem exists_crossings [T2Space M] (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M)
    (hT : T.image ⊆ Γ.region) (e : Γ.Edge) {t : ℝ} (ht : |t| < 1 / 4)
    (hc : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c p ∉ Γ.levelSlice e t)
    (hreg : ∀ (a : T.Strand) (x : ℝ), x ∈ T.domain a → T.curve a x ∈ Γ.levelSlice e t →
      x ∈ interior (T.domain a) ∧ deriv (fun s => Γ.slabLevel e (T.curve a s)) x ≠ 0) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → ℝ → Level.Plane) (F : ι → ℝ → EuclideanSpace ℝ (Fin 3))
      (σ : ι → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧
      (∀ i, ContDiffOn ℝ ∞ (c i) (Ioo (t - δ) (t + δ))) ∧
      (∀ i, ContDiffOn ℝ ∞ (F i) (Ioo (t - δ) (t + δ))) ∧
      Injective (fun i => c i t) ∧ (∀ i, c i t ∈ Level.square) ∧
      (∀ i, LinearIndependent ℝ ![Level.join 1 (deriv (c i) t), F i t]) ∧
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∀ k, ∀ x ∈ Icc (0 : ℝ × ℝ) 1, ∀ q ∈ closedSlab, |q 0 - t| < δ →
        T.coupon k x ≠ Γ.tube e q) ∧
      (∀ i, ∀ r ∈ Ioo (t - δ) (t + δ), ∃ a, ∃ u ∈ T.domain a,
        T.curve a u = Γ.tube e (Level.join r (c i r))) ∧
      ∀ a, ∀ u ∈ T.domain a, ∀ q ∈ closedSlab, |q 0 - t| < δ → T.curve a u = Γ.tube e q →
        ∃ i, Level.join (q 0) (c i (q 0)) = q ∧ ∃ v, 0 < σ i * v ∧
          T.velocity a u =
            mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q (v • Level.join 1 (deriv (c i) (q 0))) ∧
          (T.band a u).2 = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q (F i (q 0)) := by
  have hem := Γ.isPositiveEmbedding_tube e
  have hcs : IsCompact closedSlab := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · simp only [closedSlab, ofPred_and]
      exact (isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 3)).subset
        fun p hp => ?_
      rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg p) (by norm_num),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2), hp.1, hp.2.1, hp.2.2]
  have hopen : ∀ p ∈ {q ∈ closedSlab | q 0 = t}, ∀ a, ∀ x ∈ T.domain a,
      T.curve a x = Γ.tube e p → p ∈ openSlab := fun p hp a x hx hpx =>
    Γ.mem_openSlab_of_mem_region hp.1 (by rw [hp.2]; linarith) (hT (by
      rw [← hpx]; exact .inl (mem_iUnion.2 ⟨a, x, hx, rfl⟩)))
  obtain ⟨ι, hι, c, F, σ, _, δ, hδ, hδ1, hcd, hFd, hinj, hmem, hLI, hσ, hcoupon, hcov, hall⟩ :=
    T.exists_crossings_of_chart hem.2.1 hem.1 hem.bijective_mfderiv hcs
      (show (0 : ℝ) < 1 / 4 by norm_num) hc (fun a x hx hmem => by
        obtain ⟨hint, hd⟩ := hreg a x hx hmem
        obtain ⟨p, hp, hps⟩ := hmem
        refine ⟨hint, fun h0 => hd ?_⟩
        rw [← h0]
        refine Filter.EventuallyEq.deriv_eq ?_
        have hnear : ∀ᶠ u in 𝓝 x, T.curve a u ∈
            Γ.tube e '' {q | q ∈ openSlab ∧ |q 0| < 1 / 2} := by
          have ho : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q ∈ openSlab ∧ |q 0| < 1 / 2} := by
            simp only [openSlab, ofPred_and]
            exact (((isOpen_lt (by fun_prop) continuous_const)).inter
              ((isOpen_lt (by fun_prop) continuous_const).inter
                (isOpen_lt (by fun_prop) continuous_const))).inter
              (isOpen_lt (by fun_prop) continuous_const)
          exact (T.contMDiffAt_curve hint).continuousAt.preimage_mem_nhds
            ((hem.1.isOpenMap _ ho).mem_nhds
              ⟨p, ⟨hopen p hp a x hx hps.symm, by rw [hp.2]; linarith⟩, hps⟩)
        filter_upwards [hnear] with u hu
        obtain ⟨q, ⟨hq, hq0⟩, hqu⟩ := hu
        rw [← hqu, leftInverse_invFun hem.1.injective q,
          Γ.slabLevel_tube e ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩ (by linarith)])
  refine ⟨ι, hι, c, F, σ, δ, hδ, hδ1, hcd, hFd, hinj, fun i => ?_, hLI, hσ, hcoupon, hcov,
    fun a u hu q hq hqt huq => ?_⟩
  · obtain ⟨a, u, hu, hau⟩ := hcov i t ⟨by linarith, by linarith⟩
    have h := hopen _ ⟨hmem i, Level.join_zero t (c i t)⟩ a u hu hau
    exact ⟨by simpa [Level.join] using h.2.1, by simpa [Level.join] using h.2.2⟩
  · obtain ⟨i, h1, -, h2⟩ := hall a u hu q hq hqt huq
    exact ⟨i, h1, h2⟩

end Skein.GraphModel

end Canon
