/-
An inner action off finitely many points fixes the points and preserves orientation.
-/
import Canon.Bridge.Proofs.Manifold.LocalDegreeConj
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.Sense
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.Step

/-!
# Inner actions fix the punctures and preserve orientation

Let a homeomorphism of a closed surface keep a cofinite open part `U` and act on its fundamental
group as an inner automorphism, the sphere with at most two punctures excepted.  If it moved a
puncture `p` to `q`, a small circle round `p` would die on filling `q` alone, which it does not.
It preserves orientation: for positive genus it is isotopic to the identity by the theorem of
Dehn, Nielsen and Baer, and on the sphere a reversed circle round `p` would have square one in the
group of the sphere less `p` and another puncture.

## Main results

* `Surface.ClosedOriented.apply_eq_self_of_inner`: the punctures are fixed.
* `Surface.ClosedOriented.homeomorphPreserves_of_inner`: orientation is preserved.
-/

open Set Filter Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath map fromPath)

noncomputable section

namespace Surface

variable {g : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

omit [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] in
/-- Leaving out one further point of a cofinite open set. -/
theorem exists_opens_insert (U : Opens M) (hU : ((U : Set M)ᶜ).Finite) (p : M) :
    ∃ V : Opens M, (V : Set M) = insert p (U : Set M) :=
  ⟨⟨insert p (U : Set M), by
    rw [← isClosed_compl_iff]
    exact (hU.subset (compl_subset_compl.2 (subset_insert p _))).isClosed⟩, rfl⟩

omit [CompactSpace M] in
/-- A homeomorphism with an inner action off finitely many points fixes these points, except on
the sphere with two of them. -/
theorem ClosedOriented.apply_eq_self_of_inner (Sg : ClosedOriented M g) {f : M ≃ₜ M}
    (U : Opens M) (hU : ((U : Set M)ᶜ).Finite)
    (hgn : g = 0 → 3 ≤ ((U : Set M)ᶜ).ncard) (fU : U ≃ₜ U) (hfU : ∀ x : U, (fU x : M) = f x)
    (hinner : ∀ x, fU.Induces (MonoidHom.id (FundamentalGroup U x)) 1) {p : M} (hp : p ∉ U) :
    f p = p := by
  by_contra hne
  set q := f p
  have hq : q ∉ U := fun h => hp (by
    have h1 := hfU (fU.symm ⟨q, h⟩)
    rw [fU.apply_symm_apply] at h1
    rw [show p = (fU.symm ⟨q, h⟩ : M) from f.injective h1]
    exact (fU.symm ⟨q, h⟩).2)
  obtain ⟨U₁, hU₁⟩ := exists_opens_insert U hU p
  obtain ⟨U₂, hU₂⟩ := exists_opens_insert U hU q
  have hU₂fin : ((U₂ : Set M)ᶜ).Finite :=
    hU.subset (compl_subset_compl.2 (hU₂ ▸ subset_insert q _))
  obtain ⟨V, hV⟩ := exists_opens_insert U₂ hU₂fin p
  have hp₁ : p ∈ U₁ := SetLike.mem_coe.1 (hU₁ ▸ mem_insert p _)
  have hq₂ : q ∈ U₂ := SetLike.mem_coe.1 (hU₂ ▸ mem_insert q _)
  obtain ⟨e, he, he0⟩ := exists_isOpenEmbedding_plane U₁ ⟨p, hp₁⟩
  obtain ⟨e', he', he'0⟩ := exists_isOpenEmbedding_plane U₂ ⟨q, hq₂⟩
  have he0' : (e 0 : M) = p := congrArg Subtype.val he0
  obtain ⟨ρ, hρ, hρE⟩ := Metric.mem_nhds_iff.1
    (((f.continuous.comp (continuous_subtype_val.comp he.continuous)).continuousAt
      (x := 0)).preimage_mem_nhds
        ((U₂.2.isOpenEmbedding_subtypeVal.comp he').isOpen_range.mem_nhds
          ⟨0, show (e' 0 : M) = f (e 0 : M) by rw [he0', he'0]⟩))
  set r := ρ / 2
  have hr : 0 < r := by positivity
  have hru : ∀ z, r • circlePlane z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := fun z => by
    rw [mem_ball_zero_iff, norm_smul, norm_circlePlane, mul_one, Real.norm_of_nonneg hr.le]
    exact half_lt_self hρ
  have hnep : ∀ z, (e (r • circlePlane z) : M) ≠ p := fun z h => by
    have h0 := congrArg norm (he.injective (Subtype.ext (h.trans he0'.symm)))
    rw [norm_smul, norm_circlePlane, norm_zero, mul_one, norm_eq_zero] at h0
    exact hr.ne' h0
  have hcU : ∀ z, (e (r • circlePlane z) : M) ∈ U := fun z =>
    (show (e (r • circlePlane z) : M) ∈ insert p (U : Set M) from
      hU₁ ▸ (e (r • circlePlane z)).2).resolve_left (hnep z)
  let c : C(Circle, U) := ⟨fun z => ⟨(e (r • circlePlane z) : M), hcU z⟩,
    (continuous_subtype_val.comp (he.continuous.comp
      (continuous_circlePlane.const_smul r))).subtype_mk _⟩
  have hUV : ∀ x : U, (x : M) ∈ U₂ := fun x => SetLike.mem_coe.1 (hU₂ ▸ mem_insert_of_mem q x.2)
  let ι : C(U, U₂) := ⟨fun x => ⟨x, hUV x⟩, continuous_subtype_val.subtype_mk _⟩
  set P1 := Circle.powerLoopHom (Multiplicative.ofAdd 1)
  -- the image circle lies in the plane round `q`, so dies when `q` is filled
  let E' := (U₂.2.isOpenEmbedding_subtypeVal.comp he').toOpenPartialHomeomorph
    (fun v => (e' v : M))
  have hw : Continuous fun z => E'.symm (f (e (r • circlePlane z) : M)) :=
    E'.continuousOn_symm.comp_continuous (f.continuous.comp (continuous_subtype_val.comp
      (he.continuous.comp (continuous_circlePlane.const_smul r)))) fun z => by
        obtain ⟨v, hv⟩ := hρE (hru z)
        exact ⟨v, mem_univ v, hv⟩
  let w : C(Circle, EuclideanSpace ℝ (Fin 2)) := ⟨_, hw⟩
  have himage : (ι.comp (fU : C(U, U))).comp c = (⟨e', he'.continuous⟩ : C(_, U₂)).comp w :=
    ContinuousMap.ext fun z => Subtype.ext (by
      obtain ⟨v, hv⟩ := hρE (hru z)
      refine (hfU (c z)).trans ?_
      show f (e (r • circlePlane z) : M) = (e' (E'.symm (f (e (r • circlePlane z) : M))) : M)
      exact (E'.right_inv ⟨v, mem_univ v, hv⟩).symm)
  have key : ∀ a b : C(Circle, U₂), a = b → map a 1 P1 = 1 → map b 1 P1 = 1 := by
    rintro a _ rfl ha
    exact ha
  have himg : map (ι.comp (fU : C(U, U))) (c 1) (map c 1 P1) = 1 := by
    refine (FundamentalGroup.map_comp_apply _ c 1 P1).symm.trans (key _ _ himage.symm ?_)
    refine (FundamentalGroup.map_comp_apply _ w 1 P1).trans ?_
    exact (congrArg (map _ _) (Subsingleton.elim _ 1)).trans (map_one _)
  obtain ⟨l, hl⟩ := hinner (c 1)
  have hγ : map ι (c 1) (map c 1 P1) = 1 := by
    have h : (map c 1 P1) = fundamentalGroupMulEquivOfPath l
        (map (fU : C(U, U)) (c 1) (map c 1 P1)) := hl _
    rw [h, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    exact (congrArg _ ((FundamentalGroup.map_comp_apply ι (fU : C(U, U)) (c 1) _).symm.trans
      himg)).trans (map_one _)
  -- the circle round `p` in the piece with both punctures filled
  have hpU₂ : p ∉ U₂ := fun h =>
    ((show p ∈ insert q (U : Set M) from hU₂ ▸ h).elim (fun e => hne e.symm) hp).elim
  have hpV : p ∈ V := SetLike.mem_coe.1 (hV ▸ mem_insert p _)
  have hVtype := Sg.isOfType.of_finite_compl V
    (hU₂fin.subset (compl_subset_compl.2 (hV ▸ subset_insert p _)))
  have hcard : ((V : Set M)ᶜ).ncard + 2 = ((U : Set M)ᶜ).ncard := by
    have h1 : ((U₂ : Set M)ᶜ) = (U : Set M)ᶜ \ {q} := by rw [hU₂]; ext; simp [and_comm]
    have h2 : ((V : Set M)ᶜ) = (U₂ : Set M)ᶜ \ {p} := by rw [hV]; ext; simp [and_comm]
    have h3 := ncard_sdiff_singleton_add_one (show q ∈ (U : Set M)ᶜ from hq) hU
    have h4 := ncard_sdiff_singleton_add_one (show p ∈ (U₂ : Set M)ᶜ from hpU₂) hU₂fin
    rw [← h1] at h3
    rw [← h2] at h4
    omega
  have hjV : ∀ x : U₁, (x : M) ∈ V := fun x => by
    rcases (show (x : M) ∈ insert p (U : Set M) from hU₁ ▸ x.2) with h | h
    · exact h ▸ hpV
    · exact SetLike.mem_coe.1 (hV ▸ mem_insert_of_mem p (hU₂ ▸ mem_insert_of_mem q h))
  have hD : IsOpenEmbedding fun v : EuclideanSpace ℝ (Fin 2) =>
      (⟨(e (r • v) : M), hjV _⟩ : V) :=
    IsOpenEmbedding.of_comp _ V.2.isOpenEmbedding_subtypeVal
      ((U₁.2.isOpenEmbedding_subtypeVal.comp he).comp
        (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding)
  let p' : V := ⟨p, hpV⟩
  let k : C(U₂, ({p'}ᶜ : Set V)) :=
    ⟨fun x => ⟨⟨x, SetLike.mem_coe.1 (hV ▸ mem_insert_of_mem p x.2)⟩,
      fun h => hpU₂ ((show (x : M) = p from congrArg Subtype.val h) ▸ x.2)⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  refine hVtype.map_circle_ne_one (by omega) hD
    (y := p') (Subtype.ext (show (e (r • (0 : EuclideanSpace ℝ (Fin 2))) : M) = p by
      rw [smul_zero, he0'])) ((k.comp ι).comp c) (fun z => rfl) ?_
  refine (FundamentalGroup.map_comp_apply (k.comp ι) c 1 P1).trans ?_
  rw [FundamentalGroup.map_comp_apply k ι, hγ]
  exact map_one _

/-- A homeomorphism with an inner action off finitely many points preserves orientation, except
on the sphere with at most two of them. -/
theorem ClosedOriented.homeomorphPreserves_of_inner (Sg : ClosedOriented M g) {f : M ≃ₜ M}
    (U : Opens M) (hU : ((U : Set M)ᶜ).Finite)
    (hgn : g = 0 → 3 ≤ ((U : Set M)ᶜ).ncard) (fU : U ≃ₜ U) (hfU : ∀ x : U, (fU x : M) = f x)
    (hinner : ∀ x, fU.Induces (MonoidHom.id (FundamentalGroup U x)) 1) :
    Sg.orientation.HomeomorphPreserves Sg.orientation f := by
  have := Sg.isOfType.connectedSpace
  have := Sg.isOfType.pathConnectedSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨p, hp⟩ : ((U : Set M)ᶜ).Nonempty :=
      nonempty_of_ncard_ne_zero (by have := hgn rfl; omega)
    obtain ⟨s, hs, hsp⟩ := exists_ne_of_one_lt_ncard (show 1 < ((U : Set M)ᶜ).ncard by
      have := hgn rfl; omega) p
    obtain ⟨U₁, hU₁⟩ := exists_opens_insert U hU p
    have hp₁ : p ∈ U₁ := SetLike.mem_coe.1 (hU₁ ▸ mem_insert p _)
    obtain ⟨e, he, he0⟩ := exists_isOpenEmbedding_plane U₁ ⟨p, hp₁⟩
    have hfp : f p = p := Sg.apply_eq_self_of_inner U hU hgn fU hfU hinner hp
    have hmem : ∀ x, x ∈ U₁ ↔ f x ∈ U₁ := by
      have hcase : ∀ x, x ∉ U₁ → f x = x := fun x hx => Sg.apply_eq_self_of_inner U hU hgn fU hfU
        hinner fun h => hx (SetLike.mem_coe.1 (hU₁ ▸ mem_insert_of_mem p h))
      refine fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · by_contra h
        exact h ((f.injective (hcase _ h)).symm ▸ hx)
      · by_contra h
        exact h (hcase x h ▸ hx)
    let f₁ : U₁ ≃ₜ U₁ := f.subtype hmem
    have he0' : (e 0 : M) = p := congrArg Subtype.val he0
    have hf0 : f₁ (e 0) = e 0 := Subtype.ext (show f (e 0 : M) = (e 0 : M) by rw [he0', hfp])
    set E := he.toOpenPartialHomeomorph e
    let G := (E.trans f₁.toOpenPartialHomeomorph).trans E.symm
    have hG0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ G.source :=
      ⟨⟨mem_univ _, trivial⟩, ⟨0, mem_univ _, hf0.symm⟩⟩
    rcases Canon.isOrientationPreservingAt_or_reflection (g := G) hG0 with hgood | hbad
    · -- preserving at `p` in the chart there, so everywhere
      set c := chartAt (EuclideanSpace ℝ (Fin 2)) p
      have heM : IsOpenEmbedding fun v => (e v : M) := U₁.2.isOpenEmbedding_subtypeVal.comp he
      set EM := heM.toOpenPartialHomeomorph fun v => (e v : M)
      have hsrc : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (EM.trans c).source :=
        ⟨mem_univ _, show (e 0 : M) ∈ c.source by rw [he0']; exact mem_chart_source _ p⟩
      have hconj := Bridge.otherPreservingAt_conj hsrc hgood
        (show E.symm (f₁ (e 0)) = 0 by rw [hf0]; exact he.toOpenPartialHomeomorph_left_inv _)
        (by filter_upwards [G.open_source.mem_nhds hG0] with v hv using G.continuousAt hv)
      have hat : Canon.IsTopologicallyOrientationPreservingAt Sg.orientation.toOther
          Sg.orientation.toOther f p := by
        refine ⟨ContinuousLinearEquiv.refl ℝ _, ?_, ?_⟩
        · rw [hfp]
          exact Canon.preservesOrientation_id _
        · rw [Canon.isOrientationPreservingAt_iff] at hconj ⊢
          have hc0 : (EM.trans c) 0 = extChartAt (𝓡 2) p p := by
            show c (e 0 : M) = c p
            rw [he0']
          rw [hc0] at hconj
          refine hconj.congr ?_
          rw [← hc0]
          have hnh : ∀ᶠ v in 𝓝 (c p), v ∈ c.target ∧ c.symm v ∈ range (fun w => (e w : M)) ∧
              f (c.symm v) ∈ range (fun w => (e w : M)) := by
            have hcs : ContinuousAt c.symm (c p) :=
              c.continuousAt_symm (c.map_source (mem_chart_source _ p))
            have hb : range (fun w => (e w : M)) ∈ 𝓝 p :=
              heM.isOpen_range.mem_nhds ⟨0, he0'⟩
            exact Filter.Eventually.and
              (c.open_target.mem_nhds (c.map_source (mem_chart_source _ p)))
              (Filter.Eventually.and
                (hcs.preimage_mem_nhds (by rwa [c.left_inv (mem_chart_source _ p)]))
                ((f.continuous.continuousAt.comp hcs).preimage_mem_nhds
                  (by rwa [comp_apply, c.left_inv (mem_chart_source _ p), hfp])))
          rw [show (EM.trans c) 0 = c p by show c (e 0 : M) = c p; rw [he0']]
          filter_upwards [hnh] with v hv
          obtain ⟨-, ⟨w, hw⟩, ⟨w', hw'⟩⟩ := hv
          have h1 : EM.symm (c.symm v) = w := by
            rw [show c.symm v = (e w : M) from hw.symm]
            exact heM.toOpenPartialHomeomorph_left_inv _
          have h2 : f₁ (e w) = e w' := Subtype.ext (show f (e w : M) = (e w' : M) by
            rw [show (e w : M) = c.symm v from hw]; exact hw'.symm)
          show c (e (E.symm (f₁ (e (EM.symm (c.symm v))))) : M) =
            (ContinuousLinearEquiv.refl ℝ _).symm (extChartAt (𝓡 2) (f p) (f (c.symm v)))
          rw [h1, h2, show E.symm (e w') = w' from he.toOpenPartialHomeomorph_left_inv _, hfp]
          exact congrArg c hw'
      exact (Sg.orientation.homeomorphPreserves_toOther_iff _ f).1
        (Canon.isTopologicallyOrientationPreserving_of_at f.continuous f.injective hat)
    · -- reversed, so the square of the circle round `p` dies off `p` and another puncture
      exfalso
      let V : Opens M := ⟨{s}ᶜ, isClosed_singleton.isOpen_compl⟩
      have hVc : (V : Set M)ᶜ = {s} := compl_compl _
      have hVtype : IsOfType V 0 0 1 := by
        have := Sg.isOfType.of_finite_compl V (hVc ▸ finite_singleton s)
        rwa [hVc, ncard_singleton] at this
      let p' : V := ⟨p, fun h => hsp h.symm⟩
      have : LocallyPathConnectedSpace V := hVtype.locallyPathConnectedSpace
      have hW : IsOfType ({p'}ᶜ : Set V) 0 0 (1 + 1) := hVtype.compl_singleton_of_finite_compl p'
      have hU₁V : ∀ x : U₁, (x : M) ∈ V := fun x h => by
        rcases (show (x : M) ∈ insert p (U : Set M) from hU₁ ▸ x.2) with h' | h'
        · exact hsp ((mem_singleton_iff.1 h).symm.trans h')
        · exact hs ((mem_singleton_iff.1 h) ▸ h')
      let k : C(({e 0}ᶜ : Set U₁), ({p'}ᶜ : Set V)) :=
        ⟨fun x => ⟨⟨x.1.1, hU₁V x.1⟩, fun h => x.2 (Subtype.ext
          ((show (x.1 : M) = p from congrArg Subtype.val h).trans he0'.symm))⟩,
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
      let j : ({e 0}ᶜ : Set U₁) ≃ₜ U :=
        { toFun := fun z => ⟨z.1.1,
            (show (z.1 : M) ∈ insert p (U : Set M) from hU₁ ▸ z.1.2).resolve_left fun h =>
              z.2 (Subtype.ext (h.trans he0'.symm))⟩
          invFun := fun z => ⟨⟨z.1, SetLike.mem_coe.1 (hU₁ ▸ mem_insert_of_mem p z.2)⟩,
            fun h => hp (((congrArg Subtype.val (mem_singleton_iff.1 h)).trans he0' :
              (z : M) = p) ▸ z.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
      let f' := (j.trans fU).trans j.symm
      have hinner' : ∀ z, f'.Induces (MonoidHom.id (FundamentalGroup _ z)) 1 := fun z =>
        (hinner (j z)).push_surjective (k := (j.symm : C(U, _))) (f' := f') (fun a => by simp [f'])
          (FundamentalGroup.map_homeomorph_bijective j.symm _).2
      have hcomm : ∀ (y : ({p'}ᶜ : Set V)) (a b : FundamentalGroup _ y), a * b = b * a := by
        intro y a b
        obtain ⟨F⟩ := hW.nonempty_mulEquiv_freeGroup_of_puncture (by omega) y
        have hgen : ∀ z, ∃ m : ℤ, FreeGroup.of (0 : Fin (2 * 0 + 1)) ^ m = z := fun z => by
          have hz : z ∈ Subgroup.closure (range (FreeGroup.of : Fin (2 * 0 + 1) → _)) := by
            rw [FreeGroup.closure_range_of]
            exact Subgroup.mem_top z
          have hr : range (FreeGroup.of : Fin (2 * 0 + 1) → _) = {FreeGroup.of 0} :=
            eq_singleton_iff_unique_mem.2 ⟨mem_range_self _, by
              rintro _ ⟨i, rfl⟩
              rw [show i = 0 from Fin.ext (by omega)]⟩
          rw [hr, ← Subgroup.zpowers_eq_closure] at hz
          exact Subgroup.mem_zpowers_iff.1 hz
        obtain ⟨m, hm⟩ := hgen (F a)
        obtain ⟨n, hn⟩ := hgen (F b)
        exact F.injective (by rw [map_mul, map_mul, ← hm, ← hn]; exact zpow_mul_comm _ m n)
      obtain ⟨r, hr, hsq⟩ := exists_sq_circle_eq_one_of_reflection he hf0 hbad (f' := f')
        (fun z => Subtype.ext (hfU (j z))) hinner' k hcomm
      obtain ⟨F⟩ := hW.nonempty_mulEquiv_freeGroup_of_puncture (by omega)
        ((k.comp (circleAround he hr)) 1)
      have hone : map (k.comp (circleAround he hr)) 1
          (Circle.powerLoopHom (Multiplicative.ofAdd 1)) = 1 :=
        F.injective (((pow_eq_one_iff_left (n := 2) two_ne_zero).1 (((map_pow F _ 2).symm.trans
          (congrArg F ((pow_two _).trans hsq))).trans (map_one F))).trans (map_one F).symm)
      refine hVtype.map_circle_ne_one (by omega)
        (D := fun v => (⟨(e (r • v) : M), hU₁V _⟩ : V))
        (IsOpenEmbedding.of_comp _ V.2.isOpenEmbedding_subtypeVal
          ((U₁.2.isOpenEmbedding_subtypeVal.comp he).comp
            (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding))
        (y := p') (Subtype.ext (show (e (r • (0 : EuclideanSpace ℝ (Fin 2))) : M) = p by
          rw [smul_zero, he0']))
        (k.comp (circleAround he hr)) (fun z => rfl) hone
  · -- positive genus
    let ι : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    let ι' : C((((U : Set M)ᶜ)ᶜ : Set M), U) :=
      ⟨fun x => ⟨x, not_not.1 x.2⟩, continuous_subtype_val.subtype_mk _⟩
    obtain ⟨hpc, hsurj⟩ := Canon.isPathConnected_compl_finite_and_surjective
      (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ (n := 2) (M := M)
        (Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 2))) hU
      (by rw [Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 2)]; exact subset_univ _)
    obtain ⟨x, hx⟩ := hpc.nonempty
    have hsurj' : Surjective (map ι (ι' ⟨x, hx⟩)) := fun a => by
      obtain ⟨b, rfl⟩ := hsurj ⟨x, hx⟩ a
      exact ⟨map ι' ⟨x, hx⟩ b, (FundamentalGroup.map_comp_apply ι ι' ⟨x, hx⟩ b).symm⟩
    obtain ⟨q, hq⟩ := (hinner (ι' ⟨x, hx⟩)).push_surjective (k := ι) (f' := f)
      (fun a => (hfU a).symm) hsurj'
    have hiso := Sg.isOfType.isotopicThrough_one_of_conj hg f q 1 fun a => by
      rw [map_one]
      exact (hq a).symm
    obtain ⟨K, hK0, -, hK⟩ := Homeomorph.isotopicThrough_iff.1
      (isotopicThrough_homeoGroup_of_top (o := Sg.orientation) hiso)
    obtain ⟨k, hk, hk0⟩ := hK 0
    rw [show f = k from Homeomorph.ext fun x => (hK0 x).symm.trans (hk0 x).symm]
    exact hk.1

end Surface
