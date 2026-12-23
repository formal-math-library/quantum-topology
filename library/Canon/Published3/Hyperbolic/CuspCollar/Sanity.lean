/-
Tests of the collars of boundary tori at the cusps.
-/
import Canon.Lemmas.Links3.Hyperbolic.CuspLift
import Canon.Lemmas.Links3.Hyperbolic.TruncatedCuspCollar
import Canon.Published3.Hyperbolic.CuspCollar
import Canon.Published3.Hyperbolic.CuspNeighbourhood

/-!
# Tests of the collars at the cusps

* Example: the model of a cusp, truncated along a horospherical torus, with an explicit lift.
* The end at a boundary torus need not be a cusp, and then there is no collar at a cusp.
* The torus of the collar lies in the boundary, and the neighbourhoods of the torus are those of the
  cusp.
* The lift is unique up to a translation.  Along the closed curves of the torus it is translated by
  the points of a lattice.
-/

namespace Published3.CuspCollarTests

open _root_.Hyperbolic _root_.Hyperbolic.TruncatedCusp Filter Set Topology

open scoped Manifold MatrixGroups

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ((𝓡∂ 3).interior M)} {g : SL(2, ℂ)} {hg : S.IsCuspHoroball g} {B : Set M}

/-- The model of a cusp, truncated at the height one, has the collar of its boundary whose tori are
horospherical.  The embedding of the model onto the interior sends the height `t` to `t / (1 + t)`,
so the torus at the height `1 - s` has the lift at the height `1 / s - 1`. -/
theorem exists_truncatedCusp {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂]) :
    ∃ C : CuspCollar (isCuspHoroball_structureOf (h := h) (Homeomorph.refl _))
      ((𝓡∂ 3).boundary (TruncatedCusp w₁ w₂ h)), ∀ (x y : ℝ) (s : Ioo (0 : ℝ) 1),
      C.lift (x, y, s) = UpperHalfSpace.mk (x * w₁ + y * w₂) (1 / s - 1)
        (sub_pos.2 (one_lt_one_div s.2.1 s.2.2)) := by
  refine ⟨{
    toCollar := collar
    torus := boundaryTorus
    lift := collarLift w₁ w₂
    proj_lift := fun x y s => ?_
    exists_forall_lt := exists_forall_lt_collarLift }, fun x y s => rfl⟩
  rw [one_smul]
  exact incl_proj_collarLift x y s

/-- The sequence `1 / (n + 2)` of parameters of a collar. -/
private noncomputable def level (n : ℕ) : Ioo (0 : ℝ) 1 :=
  ⟨1 / (n + 2), by positivity,
    (div_lt_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩

private theorem tendsto_level : Tendsto (fun n => (level n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

/-- The points of a collar tend to the boundary torus. -/
private theorem tendsto_proj_lift (C : CuspCollar hg B) (x y : ℝ) :
    Tendsto (fun n => (S.proj (g • C.lift (x, y, level n)) : M)) atTop
      (𝓝 (C.torus (Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)))) := by
  simp_rw [C.proj_lift]
  refine (C.apply_zero (C.torus (Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)))) ▸
    (C.isOpenEmbedding.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ?_)
  exact tendsto_subtype_rng.2 tendsto_level

/-- The heights of the lifts of the sequence tend to infinity. -/
private theorem eventually_lt (C : CuspCollar hg B) (x y T : ℝ) :
    ∀ᶠ n in atTop, T < (C.lift (x, y, level n)).t := by
  obtain ⟨ε, hε, h⟩ := C.exists_forall_lt T
  exact (tendsto_level.eventually_lt_const hε).mono fun n hn => h x y _ hn

/-- A boundary torus need not be at a cusp: with the hyperbolic structure that is turned round by
the map `t ↦ 1 / t` of the heights, the boundary of the truncated model has no collar at the cusp.
-/
theorem isEmpty_flip {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂]) :
    IsEmpty (CuspCollar (isCuspHoroball_structureOf (flip h))
      ((𝓡∂ 3).boundary (TruncatedCusp w₁ w₂ h))) := by
  refine ⟨fun C => ?_⟩
  have h1 := ((continuous_height (h := h)).comp continuous_val).continuousAt.tendsto.comp
    (tendsto_proj_lift C 0 0)
  have h2 : height h (C.torus (Circle.exp (2 * Real.pi * 0), Circle.exp (2 * Real.pi * 0))).1.val ≤
      1 / 2 := by
    refine le_of_tendsto h1 ((eventually_lt C 0 0 1).mono fun n hn => ?_)
    rw [Function.comp_apply, one_smul]
    refine (height_incl_flip _).trans_le (one_div_le_one_div_of_le two_pos ?_)
    linarith
  rw [(mem_boundary_iff _).1 (C.torus _).2] at h2
  norm_num at h2

/-- The torus lies in the boundary of the manifold. -/
theorem subset_boundary (C : CuspCollar hg B) : B ⊆ (𝓡∂ 3).boundary M := by
  intro b hb
  rw [← ModelWithCorners.compl_interior]
  intro hb'
  obtain ⟨T, hT⟩ := CompleteStructure.exists_disjoint_closure_of_isCuspHoroball hg
    (isCompact_singleton (x := (⟨b, hb'⟩ : (𝓡∂ 3).interior M)))
  obtain ⟨u, hu⟩ := C.torus.surjective ⟨b, hb⟩
  obtain ⟨x, y, rfl⟩ := exists_exp_eq u
  refine disjoint_left.1 hT rfl (mem_closure_of_tendsto (tendsto_subtype_rng.2 ?_)
    ((eventually_lt C x y T).mono fun n hn => ⟨_, ⟨_, hn, rfl⟩, rfl⟩))
  have h := tendsto_proj_lift C x y
  rwa [hu] at h

/-- The lift covers the collar without the boundary torus. -/
private theorem exists_proj_lift_eq (C : CuspCollar hg B) (b : B) (s : Ioo (0 : ℝ) 1) :
    ∃ x y : ℝ, (S.proj (g • C.lift (x, y, s)) : M) = C.toFun (b, ⟨s, s.2.1.le, s.2.2⟩) := by
  obtain ⟨u, rfl⟩ := C.torus.surjective b
  obtain ⟨x, y, rfl⟩ := exists_exp_eq u
  exact ⟨x, y, C.proj_lift x y s⟩

/-- Near the boundary torus the collar lies in a given horoball neighbourhood of the cusp. -/
theorem exists_mem_cuspNeighbourhood (C : CuspCollar hg B) (T : ℝ) :
    ∃ ε > (0 : ℝ), ∀ (b : B) (s : Ioo (0 : ℝ) 1), s < ε →
      C.toFun (b, ⟨s, s.2.1.le, s.2.2⟩) ∈ Subtype.val '' Hyperbolic.cuspNeighbourhood S hg T := by
  obtain ⟨ε, hε, h⟩ := C.exists_forall_lt T
  refine ⟨ε, hε, fun b s hs => ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_proj_lift_eq C b s
  exact ⟨_, ⟨_, ⟨_, h x y s hs, rfl⟩, rfl⟩, hxy⟩

/-- The points of hyperbolic space above a height form a connected set. -/
private theorem isPreconnected_setOf_lt_t (T : ℝ) :
    IsPreconnected {p : UpperHalfSpace | T < p.t} := by
  have e : UpperHalfSpace.coords '' {p | T < p.t} = univ ×ˢ Ioi (max T 0) := by
    ext q
    refine ⟨?_, fun hq => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨trivial, max_lt hp p.t_pos⟩
    · have h := max_lt_iff.1 (mem_Ioi.1 hq.2)
      exact ⟨UpperHalfSpace.mk q.1 q.2 h.2, h.1, rfl⟩
  rw [← UpperHalfSpace.isOpenEmbedding_coords.isInducing.isPreconnected_image, e]
  exact isPreconnected_univ.prod isPreconnected_Ioi

/-- A small horoball neighbourhood of the cusp lies in a given part of the collar near the boundary
torus. -/
theorem exists_cuspNeighbourhood_subset [T2Space M] (C : CuspCollar hg B) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, Subtype.val '' Hyperbolic.cuspNeighbourhood S hg T ⊆ C.toFun '' {p | p.2 < ε} := by
  have hδ : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) one_half_pos
  set δ : Ioo (0 : ℝ) 1 := ⟨min (ε / 2) (1 / 2), hδ, (min_le_right _ _).trans_lt one_half_lt_one⟩
  have hδε : (δ : ℝ) < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  set d : Ico (0 : ℝ) 1 := ⟨δ, δ.2.1.le, δ.2.2⟩
  have : CompactSpace B := C.torus.compactSpace
  have hmem (b : B) : C.toFun (b, d) ∈ (𝓡∂ 3).interior M := by
    obtain ⟨x, y, hxy⟩ := exists_proj_lift_eq C b δ
    exact hxy ▸ Subtype.coe_prop _
  have hcont : Continuous fun b => (⟨C.toFun (b, d), hmem b⟩ : (𝓡∂ 3).interior M) :=
    (C.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  obtain ⟨T, hT⟩ := CompleteStructure.exists_disjoint_closure_of_isCuspHoroball hg
    (isCompact_range hcont)
  have hU : IsOpen (C.toFun '' {p | p.2 < d}) :=
    C.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_snd continuous_const)
  have hV : IsClosed (C.toFun '' {p | p.2 ≤ d}) := by
    refine IsCompact.isClosed (IsCompact.image ?_ C.isOpenEmbedding.continuous)
    have e : {p : B × Ico (0 : ℝ) 1 | p.2 ≤ d} = univ ×ˢ Iic d :=
      ext fun p => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
    have e' : Subtype.val '' Iic d = Icc 0 (δ : ℝ) :=
      ext fun r => ⟨fun ⟨s, hs, hsr⟩ => hsr ▸ ⟨s.2.1, hs⟩,
        fun hr => ⟨⟨r, hr.1, hr.2.trans_lt δ.2.2⟩, hr.2, rfl⟩⟩
    rw [e]
    refine isCompact_univ.prod (Subtype.isCompact_iff.2 ?_)
    rw [e']
    exact isCompact_Icc
  have hN := (((isPreconnected_setOf_lt_t T).image _ (continuous_const_smul g).continuousOn).image _
    S.proj_continuous.continuousOn).image _ continuous_subtype_val.continuousOn
  refine ⟨T, (hN.subset_left_of_subset_union hU hV.isOpen_compl ?_ ?_ ?_).trans
    (image_mono fun p hp => lt_trans hp hδε)⟩
  · exact disjoint_compl_right.mono_left (image_mono fun p (hp : p.2 < d) => hp.le)
  · rintro _ ⟨x, hx, rfl⟩
    by_cases h : (x : M) ∈ C.toFun '' {p | p.2 ≤ d}
    · obtain ⟨⟨b, s⟩, hs, hbs⟩ := h
      obtain h | rfl := lt_or_eq_of_le (show s ≤ d from hs)
      · exact Or.inl ⟨(b, s), h, hbs⟩
      · exact absurd (subset_closure hx) (disjoint_left.1 hT ⟨b, Subtype.ext hbs⟩)
    · exact Or.inr h
  · obtain ⟨n, hn, hn'⟩ :=
      ((eventually_lt C 0 0 T).and (tendsto_level.eventually_lt_const δ.2.1)).exists
    exact ⟨_, ⟨_, ⟨_, ⟨_, hn, rfl⟩, rfl⟩, rfl⟩, _, hn', (C.proj_lift 0 0 (level n)).symm⟩

private instance : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
  Subtype.preconnectedSpace isPreconnected_Ioo

/-- Two lifts of the same collar, with the same coordinates of the torus, differ by a horizontal
translation of hyperbolic space. -/
theorem exists_eq_shift (C D : CuspCollar hg B) (h : C.toCollar = D.toCollar)
    (h' : C.torus = D.torus) : ∃ w : ℂ, ∀ p, D.lift p = UpperHalfSpace.shift w (C.lift p) := by
  obtain ⟨n, hn, hn'⟩ := ((eventually_lt C 0 0 1).and (eventually_lt D 0 0 1)).exists
  refine CompleteStructure.exists_eq_shift_of_isCuspHoroball hg C.lift.continuous D.lift.continuous
    (fun p => Subtype.ext ?_) hn.le hn'.le
  rw [C.proj_lift, D.proj_lift, h, h']

/-- The point of the circle does not change when an integer is added. -/
private theorem exp_add_intCast (x : ℝ) (m : ℤ) :
    Circle.exp (2 * Real.pi * (x + m)) = Circle.exp (2 * Real.pi * x) :=
  Circle.exp_eq_exp.2 ⟨m, by ring⟩

/-- Round the torus the lift is translated. -/
private theorem exists_lift_add (C : CuspCollar hg B) (m n : ℤ) :
    ∃ w : ℂ, ∀ (x y : ℝ) (s : Ioo (0 : ℝ) 1),
      C.lift (x + m, y + n, s) = UpperHalfSpace.shift w (C.lift (x, y, s)) := by
  obtain ⟨k, hk, hk'⟩ := ((eventually_lt C 0 0 1).and (eventually_lt C (0 + m) (0 + n) 1)).exists
  have h (p : ℝ × ℝ × Ioo (0 : ℝ) 1) : S.proj (g • C.lift p) =
      S.proj (g • C.lift (p.1 + m, p.2.1 + n, p.2.2)) :=
    Subtype.ext (by rw [C.proj_lift, C.proj_lift, exp_add_intCast, exp_add_intCast])
  obtain ⟨w, hw⟩ := CompleteStructure.exists_eq_shift_of_isCuspHoroball hg C.lift.continuous
    (C.lift.continuous.comp (by fun_prop)) h hk.le hk'.le
  exact ⟨w, fun x y s => hw (x, y, s)⟩

/-- Every translation in the group of the cusp belongs to a closed curve of the torus. -/
private theorem exists_lift_eq_shift [T2Space M] (C : CuspCollar hg B)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) {u : ℂ}
    (hu : ∀ p, γ (g • p) = g • UpperHalfSpace.shift u p) :
    ∃ (m n : ℤ) (s : Ioo (0 : ℝ) 1),
      C.lift (0 + m, 0 + n, s) = UpperHalfSpace.shift u (C.lift (0, 0, s)) := by
  obtain ⟨T, hT⟩ := exists_cuspNeighbourhood_subset C one_pos
  obtain ⟨k, hk⟩ := (eventually_lt C 0 0 T).exists
  -- the image of a horizontal segment is a closed path in the collar
  set c : unitInterval → UpperHalfSpace :=
    fun r => UpperHalfSpace.shift (r * u) (C.lift (0, 0, level k))
  have hcc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have hc (r : unitInterval) : (S.proj (g • c r) : M) ∈ range C.toFun :=
    image_subset_range _ _ (hT ⟨_, ⟨_, ⟨c r, hk, rfl⟩, rfl⟩, rfl⟩)
  set e := C.isOpenEmbedding.isEmbedding.toHomeomorph
  set q : unitInterval → B × Ico (0 : ℝ) 1 := fun r => e.symm ⟨S.proj (g • c r), hc r⟩
  have hqc : Continuous q := e.symm.continuous.comp (Continuous.subtype_mk
    (continuous_subtype_val.comp (S.proj_continuous.comp ((continuous_const_smul g).comp hcc))) _)
  have hq (r : unitInterval) : C.toFun (q r) = S.proj (g • c r) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨S.proj (g • c r), hc r⟩)
  have hpos (r : unitInterval) : 0 < ((q r).2 : ℝ) := by
    refine lt_of_le_of_ne (q r).2.2.1 fun h0 => ?_
    have e : q r = ((q r).1, ⟨0, le_rfl, C.pos⟩) := Prod.ext rfl (Subtype.ext h0.symm)
    have h1 : C.toFun (q r) = (q r).1 := (congrArg C.toFun e).trans (C.apply_zero _)
    have h2 := subset_boundary C (q r).1.2
    rw [← h1, hq, ← ModelWithCorners.compl_interior] at h2
    exact h2 (Subtype.coe_prop _)
  have hc0 : c 0 = C.lift (0, 0, level k) :=
    UpperHalfSpace.ext (by simp [c, UpperHalfSpace.shift]) rfl
  have hc1 : c 1 = UpperHalfSpace.shift u (C.lift (0, 0, level k)) :=
    UpperHalfSpace.ext (by simp [c, UpperHalfSpace.shift]) rfl
  -- in the coordinates of the torus it is a path from `(0, 0)` to a pair of integers
  have h0 : q 0 = (C.torus (Circle.exp (2 * Real.pi * 0), Circle.exp (2 * Real.pi * 0)),
      ⟨level k, (level k).2.1.le, (level k).2.2⟩) := by
    refine C.isOpenEmbedding.injective ((hq 0).trans (Eq.trans ?_ (C.proj_lift 0 0 (level k))))
    rw [hc0]
  have h1 : q 1 = q 0 := by
    refine C.isOpenEmbedding.injective ((hq 1).trans (Eq.trans ?_ (hq 0).symm))
    rw [hc1, ← hu, S.proj_apply_of_mem hγ, hc0]
  have hlift (f : Circle × Circle → Circle) (hf : Continuous f)
      (hf0 : f (C.torus.symm (q 0).1) = Circle.exp 0) : ∃ x : C(unitInterval, ℝ), x 0 = 0 ∧
        (∀ r, Circle.exp (x r) = f (C.torus.symm (q r).1)) := by
    set z : C(unitInterval, Circle) :=
      ⟨fun r => f (C.torus.symm (q r).1),
        hf.comp (C.torus.symm.continuous.comp (continuous_fst.comp hqc))⟩
    exact ⟨Circle.isCoveringMap_exp.liftPath z 0 hf0,
      Circle.isCoveringMap_exp.liftPath_zero z 0 hf0,
      congrFun (Circle.isCoveringMap_exp.liftPath_lifts z 0 hf0)⟩
  obtain ⟨x, hx0, hx⟩ := hlift Prod.fst continuous_fst
    (by rw [h0, Homeomorph.symm_apply_apply, mul_zero])
  obtain ⟨y, hy0, hy⟩ := hlift Prod.snd continuous_snd
    (by rw [h0, Homeomorph.symm_apply_apply, mul_zero])
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  set F : unitInterval → UpperHalfSpace := fun r =>
    C.lift (x r / (2 * Real.pi), y r / (2 * Real.pi), ⟨(q r).2, hpos r, (q r).2.2.2⟩)
  have hF (r : unitInterval) : (S.proj (g • F r) : M) = C.toFun (q r) := by
    rw [C.proj_lift, mul_div_cancel₀ _ hπ, mul_div_cancel₀ _ hπ, hx, hy, Prod.mk.eta,
      Homeomorph.apply_symm_apply]
  have hFc : Continuous F := by
    refine C.lift.continuous.comp ((x.continuous.div_const _).prodMk
      ((y.continuous.div_const _).prodMk (Continuous.subtype_mk ?_ _)))
    exact continuous_subtype_val.comp (continuous_snd.comp hqc)
  have hF0 : F 0 = c 0 := by
    rw [hc0]
    exact congrArg C.lift (Prod.ext (by rw [hx0, zero_div]) (Prod.ext (by rw [hy0, zero_div])
      (Subtype.ext (congrArg (fun p => (p.2 : ℝ)) h0))))
  have key := congrFun (S.proj_isCoveringMap.eq_of_comp_eq ((continuous_const_smul g).comp hFc)
    ((continuous_const_smul g).comp hcc) (funext fun r => Subtype.ext ((hF r).trans (hq r))) 0
    (congrArg (g • ·) hF0)) 1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (x 1) = Circle.exp (x 0) by rw [hx, hx, h1])
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (y 1) = Circle.exp (y 0) by rw [hy, hy, h1])
  have hm' : 0 + (m : ℝ) = x 1 / (2 * Real.pi) := by
    rw [hm, hx0, zero_add, zero_add, mul_div_cancel_right₀ _ hπ]
  have hn' : 0 + (n : ℝ) = y 1 / (2 * Real.pi) := by
    rw [hn, hy0, zero_add, zero_add, mul_div_cancel_right₀ _ hπ]
  exact ⟨m, n, level k, (congrArg C.lift (Prod.ext hm' (Prod.ext hn' (Subtype.ext
    (congrArg (fun p => (p.2 : ℝ)) (h1.trans h0)).symm)))).trans
      ((MulAction.injective g key).trans hc1)⟩

/-- Along the closed curves of the torus the lift is translated by the points of a lattice.  So the
fundamental group of the torus is the group of the cusp. -/
theorem exists_linearIndependent_lift_add [T2Space M] (C : CuspCollar hg B) :
    ∃ w₁ w₂ : ℂ, LinearIndependent ℝ ![w₁, w₂] ∧
      ∀ (m n : ℤ) (x y : ℝ) (s : Ioo (0 : ℝ) 1),
        C.lift (x + m, y + n, s) = UpperHalfSpace.shift (m * w₁ + n * w₂) (C.lift (x, y, s)) := by
  choose W hW using exists_lift_add C
  have hadd (a b : ℤ × ℤ) : W (a + b).1 (a + b).2 = W a.1 a.2 + W b.1 b.2 := by
    have h := hW b.1 b.2 (0 + a.1) (0 + a.2) (level 0)
    rw [hW a.1 a.2 0 0 (level 0), add_assoc, add_assoc, ← Int.cast_add, ← Int.cast_add] at h
    have h' := congrArg UpperHalfSpace.z ((hW (a + b).1 (a + b).2 0 0 (level 0)).symm.trans h)
    simpa [UpperHalfSpace.shift, add_assoc] using h'
  have hW' (m n : ℤ) : W m n = m * W 1 0 + n * W 0 1 := by
    have h := map_add (AddMonoidHom.mk' (fun a : ℤ × ℤ => W a.1 a.2) hadd) (m • (1, 0)) (n • (0, 1))
    rw [map_zsmul, map_zsmul] at h
    simpa using h
  refine ⟨W 1 0, W 0 1, ?_, fun m n x y s => hW' m n ▸ hW m n x y s⟩
  have hspan {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) {u : ℂ}
      (hu : ∀ p, γ (g • p) = g • UpperHalfSpace.shift u p) :
      u ∈ Submodule.span ℝ (range ![W 1 0, W 0 1]) := by
    obtain ⟨m, n, s, h⟩ := exists_lift_eq_shift C hγ hu
    have h' : u = W m n := by
      have := congrArg UpperHalfSpace.z (h.symm.trans (hW m n 0 0 s))
      simpa [UpperHalfSpace.shift] using this
    rw [h', Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
    exact ⟨m, n, by simp [hW' m n]⟩
  obtain ⟨-, γ₁, γ₂, u₁, u₂, h₁, h₂, hu, hstab⟩ := hg
  have h2 : Fintype.card (Fin 2) = Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ h2
  rw [← hu.span_eq_top_of_card_eq_finrank h2, Submodule.span_le, Matrix.range_cons_cons_empty]
  rintro _ (rfl | rfl)
  · exact hspan ((hstab γ₁).2 (Subgroup.subset_closure (mem_insert _ _))).1 h₁
  · exact hspan ((hstab γ₂).2 (Subgroup.subset_closure (mem_insert_of_mem _ rfl))).1 h₂

end Published3.CuspCollarTests
