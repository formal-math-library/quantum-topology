import Canon.Lemmas.Gauge.KirkKlassen.ExteriorGroup
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeScale
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoresComplement
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SemilocallySimplyConnected

/-!
# Loops of a Dehn surgery on a knot of the 3-sphere

The loops of a Dehn surgery on a knot come from the exterior: they are pushed off the core of the
new solid torus and then radially onto its boundary.  So they come from the complement of the knot
under any map that is the gluing map outside the doubled tube, and with the coefficient `0/1` such
a map kills the parallel on the doubled tube.

## Main results

* `WRT.FigureEightAsymptotics.surjective_map_exterior`
* `WRT.FigureEightAsymptotics.surjective_map_of_eqOn`
* `WRT.FigureEightAsymptotics.map_parallel_homotopic_refl`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold unitInterval

namespace WRT.FigureEightAsymptotics

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M]

/-- The radial push of the meridian discs of the solid torus towards their boundary circles. -/
def discPush (s : I) (x : closedBall (0 : ℂ) 1 × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨((1 - (s : ℝ)) + (s : ℝ) / ‖(x.1 : ℂ)‖) • (x.1 : ℂ), by
    have hw := mem_closedBall_zero_iff.1 x.1.2
    have hs := s.2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg
      (add_nonneg (sub_nonneg.2 hs.2) (div_nonneg hs.1 (norm_nonneg _)))]
    rcases eq_or_ne ‖(x.1 : ℂ)‖ 0 with h | h
    · simp [h]
    · rw [add_mul, div_mul_cancel₀ _ h]
      nlinarith [norm_nonneg (x.1 : ℂ), hs.1, hs.2]⟩, x.2)

/-- The push at time zero is the identity. -/
theorem discPush_zero (x : closedBall (0 : ℂ) 1 × Circle) : discPush 0 x = x :=
  Prod.ext (Subtype.ext (by simp [discPush])) rfl

/-- The push fixes the boundary circles. -/
theorem discPush_of_norm_eq_one (s : I) {x : closedBall (0 : ℂ) 1 × Circle}
    (h : ‖(x.1 : ℂ)‖ = 1) : discPush s x = x :=
  Prod.ext (Subtype.ext (by simp [discPush, h])) rfl

/-- The push keeps the points off the core. -/
theorem discPush_ne_zero (s : I) {x : closedBall (0 : ℂ) 1 × Circle} (h : (x.1 : ℂ) ≠ 0) :
    ((discPush s x).1 : ℂ) ≠ 0 := by
  have hn : 0 < ‖(x.1 : ℂ)‖ := norm_pos_iff.2 h
  refine smul_ne_zero ?_ h
  rcases s.2.1.eq_or_lt with e | e
  · simp [← e]
  · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 s.2.2) (div_pos e hn)).ne'

/-- The push at time one goes to the boundary circles. -/
theorem norm_discPush_one {x : closedBall (0 : ℂ) 1 × Circle} (h : (x.1 : ℂ) ≠ 0) :
    ‖((discPush 1 x).1 : ℂ)‖ = 1 := by
  simp [discPush, norm_ne_zero_iff.2 h]

/-- The exterior of a tube of a knot in the sphere is path connected. -/
theorem pathConnectedSpace_exterior (T : Knot.Tube K) : PathConnectedSpace T.exterior :=
  have := K.pathConnectedSpace_complement_knot
  Function.Surjective.pathConnectedSpace (f := T.exteriorRetraction)
    (fun x => ⟨_, T.exteriorRetraction_exteriorInclusion x⟩) T.exteriorRetraction.continuous

variable [T2Space M] [LocallyPathConnectedSpace M]
  {γ : Fin 1 → closedBall (0 : ℂ) 1 × Circle → M}

/-- **The loops of a Dehn surgery on a knot come from the exterior.** -/
theorem surjective_map_exterior {p q : Fin 1 → ℤ} (j : C(T.exterior, M))
    (h : Manifold3.IsDehnSurgeryVia T p q j γ) (x : T.exterior) :
    Function.Surjective (FundamentalGroup.map j x) := by
  obtain ⟨c, -, hj, hg, -, hcov, hinter, hbd, -⟩ := h
  let τ : Unit → Canon.SolidTorus → M := fun _ z => γ 0 z.swap
  have hτ : ∀ i, IsClosedEmbedding (τ i) := fun _ =>
    (hg 0).comp (Homeomorph.prodComm _ _).isClosedEmbedding
  have hdisj : ∀ i k y z, τ i y = τ k z → i = k := fun i k _ _ _ => Subsingleton.elim i k
  have hU : ∀ z, γ 0 z ∈ Canon.SolidTorusCore.coresCompl τ ↔ (z.1 : ℂ) ≠ 0 := fun z =>
    Canon.SolidTorusCore.mem_coresCompl_iff hτ hdisj () z.swap
  have hun : ∀ m, m ∈ range j ∨ m ∈ range (γ 0) := fun m => by
    rcases hcov.symm.subset (mem_univ m) with hm | hm
    · exact .inl hm
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact .inr (Subsingleton.elim i 0 ▸ hi)
  have hone : ∀ z, γ 0 z ∈ range j → ‖(z.1 : ℂ)‖ = 1 := fun z hz => by
    obtain ⟨y, hy, e⟩ := (hbd 0).symm.subset ((hinter 0).subset ⟨hz, z, rfl⟩)
    exact (hg 0).injective e ▸ hy
  have hjU : ∀ y, j y ∈ Canon.SolidTorusCore.coresCompl τ := fun y hy => by
    obtain ⟨_, w, e⟩ := mem_iUnion.1 hy
    have h1 := hone _ ⟨y, e.symm⟩
    simp [Canon.SolidTorus.core] at h1
  set U := Canon.SolidTorusCore.coresCompl τ
  let e := (hg 0).isEmbedding.toHomeomorph
  classical
  let F : I × U → M := fun z =>
    if h : (z.2 : M) ∈ range (γ 0) then γ 0 (discPush z.1 (e.symm ⟨z.2, h⟩)) else z.2
  have hγe : ∀ {m} (h : m ∈ range (γ 0)), γ 0 (e.symm ⟨m, h⟩) = m := fun h =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, h⟩)
  have hne : ∀ {m : U} (h : (m : M) ∈ range (γ 0)), ((e.symm ⟨m, h⟩).1 : ℂ) ≠ 0 := fun {m} h =>
    (hU _).1 (by rw [hγe h]; exact m.2)
  have hfix : ∀ s (m : U), (m : M) ∈ range j → F (s, m) = m := fun s m hm => by
    by_cases h : (m : M) ∈ range (γ 0)
    · simp only [F, dif_pos h]
      rw [discPush_of_norm_eq_one s (hone _ (by rw [hγe h]; exact hm)), hγe h]
    · exact dif_neg h
  have hF : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set (I × U)) =
      (fun z : I × U => (z.2 : M)) ⁻¹' range j ∪ (fun z : I × U => (z.2 : M)) ⁻¹' range (γ 0) from
        Eq.symm <| eq_univ_of_forall fun z => hun (z : I × U).2.1]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hj.isClosed_range.preimage (by fun_prop))
      ((hg 0).isClosed_range.preimage (by fun_prop))
    · exact (by fun_prop : Continuous fun z : I × U => (z.2 : M)).continuousOn.congr
        fun z hz => hfix z.1 z.2 hz
    · rw [continuousOn_iff_continuous_domRestrict]
      let B := (fun z : I × U => (z.2 : M)) ⁻¹' range (γ 0)
      have hc : Continuous fun z : B => e.symm ⟨(z.1.2 : M), z.2⟩ :=
        e.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      have hpush : Continuous fun z : B => discPush z.1.1 (e.symm ⟨(z.1.2 : M), z.2⟩) := by
        unfold discPush
        fun_prop (disch := exact fun z => norm_ne_zero_iff.2 (hne z.2))
      refine ((hg 0).continuous.comp hpush).congr fun z => ?_
      show _ = F z.1
      have hz : (z.1.2 : M) ∈ range (γ 0) := z.2
      simp only [F, dif_pos hz]
      rfl
  have hFU : ∀ z, F z ∈ U := fun z => by
    by_cases h : (z.2 : M) ∈ range (γ 0)
    · simp only [F, dif_pos h]
      exact (hU _).2 (discPush_ne_zero _ (hne h))
    · simp only [F, dif_neg h]
      exact z.2.2
  have h0 : ∀ m, F (0, m) = m := fun m => by
    by_cases h : (m : M) ∈ range (γ 0)
    · simp only [F, dif_pos h, discPush_zero, hγe]
    · exact dif_neg h
  have h1 : ∀ m, F (1, m) ∈ range j := fun m => by
    by_cases h : (m : M) ∈ range (γ 0)
    · simp only [F, dif_pos h]
      exact image_subset_range _ _
        ((hbd 0).subset ⟨_, norm_discPush_one (hne h), rfl⟩)
    · simp only [F, dif_neg h]
      exact (hun m).resolve_right h
  have hopen : ∀ i, IsOpen (τ i '' Canon.SolidTorus.openPart) := fun i => by
    suffices τ i '' Canon.SolidTorus.openPart = (range j)ᶜ from
      this ▸ hj.isClosed_range.isOpen_compl
    refine Subset.antisymm ?_ fun m hm => ?_
    · rintro _ ⟨z, hz, rfl⟩ hr
      exact (show ‖(z.2 : ℂ)‖ < 1 from hz).ne (hone z.swap hr)
    · obtain ⟨z, rfl⟩ := (hun m).resolve_left hm
      exact ⟨z.swap, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.1.2) fun hz =>
        hm (image_subset_range _ _ ((hbd 0).subset ⟨z, hz, rfl⟩)), rfl⟩
  -- the cores are avoided by a path-connected set
  have := pathConnectedSpace_exterior T
  have : PathConnectedSpace U := by
    refine ⟨⟨⟨j x, hjU x⟩⟩, fun a b => ?_⟩
    have hjoin : ∀ m : U, Joined m ⟨j x, hjU x⟩ := fun m => by
      obtain ⟨y, hy⟩ := h1 m
      refine Joined.trans (y := ⟨j y, hjU y⟩)
        ⟨⟨⟨fun s => ⟨F (s, m), hFU _⟩, (hF.comp (by fun_prop)).subtype_mk _⟩, Subtype.ext (h0 m),
          Subtype.ext hy.symm⟩⟩ ?_
      exact ⟨(PathConnectedSpace.somePath y x).map (j.continuous.subtype_mk hjU)⟩
    exact (hjoin a).trans (hjoin b).symm
  intro g
  obtain ⟨g', hg'⟩ :=
    Canon.SolidTorusCore.surjective_map_coresCompl hτ hdisj hopen ⟨j x, hjU x⟩ g
  induction g' using Quotient.inductionOn with
  | _ a =>
    let E := hj.isEmbedding.toHomeomorph
    have hE : ∀ m (hm : m ∈ range j), j (E.symm ⟨m, hm⟩) = m := fun _ hm =>
      congrArg Subtype.val (E.apply_symm_apply ⟨_, hm⟩)
    have hx : ∀ s, F (s, ⟨j x, hjU x⟩) = j x := fun s => hfix s _ ⟨x, rfl⟩
    let l : Path x x :=
      { toFun := fun t => E.symm ⟨F (1, a t), h1 _⟩
        continuous_toFun := E.symm.continuous.comp
          ((hF.comp (continuous_const.prodMk a.continuous)).subtype_mk _)
        source' := hj.injective (by rw [hE, a.source, hx])
        target' := hj.injective (by rw [hE, a.target, hx]) }
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l), Eq.trans ?_ hg'⟩
    refine (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
      (⟨{ toFun := fun z => F (z.1, a z.2)
          continuous_toFun := hF.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))
          map_zero_left := fun t => h0 (a t)
          map_one_left := fun t => (hE _ (h1 (a t))).symm
          prop' := fun s t ht => ?_ }⟩ :
        (a.map continuous_subtype_val).Homotopic (l.map j.continuous)))).symm
    rcases ht with rfl | rfl <;> simp [hx]

/-- A map of the complement of a knot that is the gluing map outside the doubled tube is onto on
fundamental groups. -/
theorem surjective_map_of_eqOn {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {p q : Fin 1 → ℤ} (h : Manifold3.IsDehnSurgeryVia T p q (fun x : T.exterior => g x) γ)
    (ι : C(K.complement, M))
    (hι : ∀ x : K.complement, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
      T 0 '' (univ ×ˢ ball 0 2) → ι x = g x) (x₀ : K.complement) :
    Function.Surjective (FundamentalGroup.map ι x₀) := by
  have hjc : Continuous fun x : T.exterior => g x := by
    obtain ⟨_, -, hj, -⟩ := h
    exact hj.continuous
  set T' := T.scale 2 two_ne_zero
  have hsub : T'.exterior ⊆ T.exterior := fun x hx hxo => hx <| by
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxo
    refine mem_iUnion.2 ⟨i, (t, ((2 : ℝ) : ℂ)⁻¹ * w), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_two]
      linarith [norm_nonneg w]
    · rw [T.scale_apply, mul_inv_cancel_left₀ (by norm_num)]
  let k : C(T'.exterior, T.exterior) :=
    ⟨fun x => ⟨x, hsub x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let j : C(T.exterior, M) := ⟨_, hjc⟩
  have hιj : ι.comp T'.exteriorInclusion = j.comp k := ContinuousMap.ext fun x => by
    refine hι _ fun hx => x.2 ?_
    obtain ⟨⟨t, w⟩, ⟨-, hw⟩, e⟩ := hx
    refine mem_iUnion.2 ⟨0, (t, ((2 : ℝ) : ℂ)⁻¹ * w), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_two]
      linarith [norm_nonneg w]
    · rw [T.scale_apply, mul_inv_cancel_left₀ (by norm_num), e]
      rfl
  have := pathConnectedSpace_exterior T'
  let y := Classical.arbitrary T'.exterior
  have hk : Function.Bijective (FundamentalGroup.map k y) := by
    have hb := T'.map_exteriorInclusion_bijective y
    rw [show T'.exteriorInclusion = T.exteriorInclusion.comp k from ContinuousMap.ext fun _ => rfl,
      show ⇑(FundamentalGroup.map (T.exteriorInclusion.comp k) y) =
        FundamentalGroup.map T.exteriorInclusion (k y) ∘ FundamentalGroup.map k y from
          funext fun z => FundamentalGroup.map_comp_apply _ _ y z] at hb
    exact (Function.Bijective.of_comp_iff' (T.map_exteriorInclusion_bijective (k y)) _).1 hb
  have hy : Function.Surjective (FundamentalGroup.map ι (T'.exteriorInclusion y)) := by
    have hcomp : ∀ f, f = j.comp k → Function.Surjective (FundamentalGroup.map f y) := by
      rintro f rfl a
      obtain ⟨b, rfl⟩ := surjective_map_exterior j h (k y) a
      obtain ⟨c, rfl⟩ := hk.2 b
      exact ⟨c, FundamentalGroup.map_comp_apply _ _ y c⟩
    intro a
    obtain ⟨c, hc⟩ := hcomp _ hιj a
    exact ⟨_, (FundamentalGroup.map_comp_apply ι _ y c).symm.trans hc⟩
  have := K.pathConnectedSpace_complement_knot
  intro a
  obtain ⟨δ⟩ := PathConnectedSpace.joined (T'.exteriorInclusion y) x₀
  obtain ⟨b, hb⟩ := hy ((FundamentalGroup.fundamentalGroupMulEquivOfPath
    (δ.map ι.continuous)).symm a)
  exact ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath δ b, by
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hb, MulEquiv.apply_symm_apply]⟩

omit [T2Space M] [LocallyPathConnectedSpace M] in
/-- With the coefficient `0/1` a map that is the gluing map outside the doubled tube kills the
parallel on the doubled tube. -/
theorem map_parallel_homotopic_refl {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h : Manifold3.IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) (fun x : T.exterior => g x) γ)
    (ι : C(K.complement, M))
    (hι : ∀ x : K.complement, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
      T 0 '' (univ ×ˢ ball 0 2) → ι x = g x)
    {x₀ : K.complement} (l : Path x₀ x₀)
    (hl : ∀ t : I, (l t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (2 * Real.pi * t, 2)) :
    (l.map ι.continuous).Homotopic (Path.refl _) := by
  obtain ⟨c, hc, hj, hg, -, -, -, -, hmer⟩ := h
  let b : I → closedBall (0 : ℂ) 1 := fun s =>
    ⟨((1 - (s : ℝ) / 2 : ℝ) : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [s.2.2])]
      linarith [s.2.1]⟩
  set T' := T.scale 2 two_ne_zero
  have hval : ∀ (s : I) (z : Circle), Kirby.attachingMap T' 0 (z, b s) =
      T 0 (Complex.arg (z : ℂ), ((2 - s : ℝ) : ℂ)) := fun s z => by
    show T' 0 (Complex.arg (z : ℂ), (b s : ℂ)) = _
    rw [T.scale_apply]
    congr 2
    simp only [b]
    push_cast
    ring
  have hmem : ∀ (z : I × Circle), Kirby.attachingMap T' 0 (z.2, b z.1) ∈ T.exterior := fun z => by
    rw [hval, T.apply_mem_exterior_iff, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [z.1.2.2])]
    linarith [z.1.2.2]
  let out : C(I × Circle, M) := ⟨fun z => g (⟨_, hmem z⟩ : T.exterior).1,
    hj.continuous.comp (Continuous.subtype_mk
      ((Kirby.continuous_attachingMap T' 0).comp (by fun_prop)) _)⟩
  let f₂ : C(Circle, M) := ⟨fun z => out (0, z), by fun_prop⟩
  let disc : C(I × Circle, M) := ⟨fun z => γ 0 (⟨((1 - (z.1 : ℝ) : ℝ) : ℂ) * (z.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by linarith [z.1.2.2])]
      linarith [z.1.2.1]⟩, 1), (hg 0).continuous.comp (by fun_prop)⟩
  have hf : f₂.Nullhomotopic := by
    refine ⟨γ 0 (⟨0, by simp⟩, 1), ContinuousMap.Homotopic.trans
      (g := ⟨fun z => out (1, z), by fun_prop⟩)
      ⟨⟨out, fun _ => rfl, fun _ => rfl⟩⟩
      ⟨⟨disc, fun z => ?_, fun z => congrArg (γ 0) (Prod.ext (Subtype.ext (by simp)) rfl)⟩⟩⟩
    show disc (0, z) = g (Kirby.attachingMap T' 0 (z, b 1))
    have e : (c 0 z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        Kirby.attachingMap T' 0 (z, b 1) := by
      rw [hc, hval, Manifold3.tubeCurve]
      norm_num
    rw [← e]
    refine Eq.trans ?_ (hmer 0 z)
    exact congrArg (γ 0) (Prod.ext (Subtype.ext (by simp [Manifold3.solidTorusMeridian])) rfl)
  let circ : Path (1 : Circle) 1 :=
    { toFun := fun t => Circle.exp (2 * Real.pi * t)
      source' := by simp
      target' := by simp }
  have hpt : ∀ t : I, ι (l t) = f₂ (circ t) := fun t => by
    have e : (l t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        Kirby.attachingMap T' 0 (circ t, b 0) := by
      rw [hval, hl]
      refine Eq.trans ?_ (T.apply_arg_exp 0 _ _).symm
      norm_num
    refine (hι _ ?_).trans (congrArg g e)
    rintro ⟨⟨s, w⟩, ⟨-, hw⟩, hw'⟩
    rw [hl] at hw'
    obtain rfl := T.disc_eq_of_apply_eq hw'
    simp at hw
  have hcast : ι x₀ = f₂ 1 := by simpa using hpt 0
  obtain ⟨H⟩ := hf.path_map_homotopic circ (Path.refl 1)
  exact ⟨(H.pathCast hcast hcast).cast (Path.ext (funext fun t => (hpt t).symm))
    (Path.ext (funext fun _ => hcast.symm))⟩

end WRT.FigureEightAsymptotics

end
