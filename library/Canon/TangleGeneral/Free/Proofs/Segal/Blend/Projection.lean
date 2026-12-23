import Canon.TangleGeneral.Free.Proofs.Segal.BlendBound

/-!
# Projections carried along a blend

For a blend between nearby parameters along a weight of one time, the derivative of the retraction
conjugated by the derivative of the blend is a projection onto the blended tangent spaces; it is
injective on the old tangent spaces at the intermediate points, and it depends continuously on the
point.

## Main definitions

* `TangleGeneral.Segal.blendHomeo`: the blend as a change of coordinates.
* `TangleGeneral.Segal.followMap`: the conjugated derivative of the retraction.
* `TangleGeneral.Segal.blendMid`: the intermediate parameter at a point.

## Main results

* `TangleGeneral.Segal.map_followMap`: the projection maps the old tangent space at the
  intermediate point onto its range.
* `TangleGeneral.Segal.exists_mem_fibreDeriv_eq`: blended tangent spaces surject onto later times.
-/

open Set Filter Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace TangleGeneral.Segal

/-- The derivative along the fibres of the inverse of coordinates inverts that of the
coordinates. -/
theorem fibreDeriv_symm_comp {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] {Φ : OpenPartialHomeomorph (E × P) (E × P)}
    (hsnd : ∀ q ∈ Φ.source, (Φ q).2 = q.2)
    (hs : IsSmoothAlongFibres (fun q ↦ (Φ q).1) Φ.source)
    (hs' : IsSmoothAlongFibres (fun q ↦ (Φ.symm q).1) Φ.target) {q : E × P} (hq : q ∈ Φ.source) :
    (fibreDeriv (fun y ↦ (Φ.symm y).1) (Φ q)).comp (fibreDeriv (fun y ↦ (Φ y).1) q) =
      ContinuousLinearMap.id ℝ E := by
  have hΦq : Φ q = ((Φ q).1, q.2) := Prod.ext rfl (hsnd q hq)
  have hB := hs'.hasFDerivAt (hΦq ▸ Φ.map_source hq : ((Φ q).1, q.2) ∈ Φ.target)
  rw [← hΦq] at hB
  refine (HasFDerivAt.comp (g := fun y ↦ (Φ.symm (y, q.2)).1) q.1
    (by simpa [hsnd q hq] using hB) (hs.hasFDerivAt hq)).unique
    ((hasFDerivAt_id q.1).congr_of_eventuallyEq (eventually_of_mem
      ((Φ.open_source.preimage (Continuous.prodMk_left q.2)).mem_nhds hq) fun e he ↦ ?_))
  change (Φ.symm ((Φ (e, q.2)).1, q.2)).1 = e
  rw [show ((Φ (e, q.2)).1, q.2) = Φ (e, q.2) from Prod.ext rfl (hsnd _ he).symm, Φ.left_inv he]

variable {n d : ℕ} {K₀ : Fin d → ℕ} {P : Type} [MetricSpace P]
  {S : Set (((Fin 0 → ℝ) × (Fin d → ℝ)) × P)} {τ : (Fin 0 → ℝ) × (Fin d → ℝ) →L[ℝ] ℝ}
  {U : Set (((Fin 0 → ℝ) × (Fin d → ℝ)) × P)}
  {r : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P → (Fin 0 → ℝ) × (Fin d → ℝ)}
  {G : OpenPartialHomeomorph
    ((((Fin 0 → ℝ) × (Fin d → ℝ)) × ℝ) × (P × P)) ((((Fin 0 → ℝ) × (Fin d → ℝ)) × ℝ) × (P × P))}
  {P' : Type} [TopologicalSpace P']

/-- The blend between `α s` and `β s` with weight `χ` of the time read by `τ`. -/
def blendHomeo (hG : IsBlending S τ U r G) (α β : C(P', P)) (χ : C(ℝ, ℝ)) :
    OpenPartialHomeomorph (((Fin 0 → ℝ) × (Fin d → ℝ)) × P')
      (((Fin 0 → ℝ) × (Fin d → ℝ)) × P') :=
  blendMap hG.apply_eq (fun _ hx ↦ hG.tau_blendPoint hx) α β χ

/-- The derivative of the retraction over the first parameter, conjugated by the derivative of
the blend. -/
def followMap (hG : IsBlending S τ U r G) (α β : C(P', P)) (χ : C(ℝ, ℝ))
    (q : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P') :
    (Fin 0 → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin 0 → ℝ) × (Fin d → ℝ) :=
  (fibreDeriv (fun y ↦ (blendHomeo hG α β χ y).1) q).comp
    ((fibreDeriv r (q.1, α q.2)).comp
      (fibreDeriv (fun y ↦ ((blendHomeo hG α β χ).symm y).1) (blendHomeo hG α β χ q)))

/-- The intermediate parameter at a point, for the weight `χ` of its time. -/
def blendMid (τ : (Fin 0 → ℝ) × (Fin d → ℝ) →L[ℝ] ℝ) (mid : C((P × P) × ℝ, P))
    (α β : C(P', P)) (χ : C(ℝ, ℝ)) (q : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P') : P :=
  mid ((α q.2, β q.2), χ (τ q.1))

variable {hG : IsBlending S τ U r G} {α β : C(P', P)} {χ : C(ℝ, ℝ)}
  {q : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P'}

/-- The blend keeps parameters and moves points by blending. -/
theorem blendHomeo_apply :
    blendHomeo hG α β χ q =
      ((blendPoint r ((q.1, χ (τ q.1)), (α q.2, β q.2))).1, q.2) := by
  change ((G ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1, q.2) = _
  rw [hG.apply_eq]

variable (hχ : ContDiff ℝ ∞ χ) (hq : q ∈ (blendHomeo hG α β χ).source)

include hχ in
/-- The blend and its inverse are smooth along fibres. -/
theorem isSmoothAlongFibres_blendHomeo :
    IsSmoothAlongFibres (fun y ↦ (blendHomeo hG α β χ y).1) (blendHomeo hG α β χ).source ∧
      IsSmoothAlongFibres (fun y ↦ ((blendHomeo hG α β χ).symm y).1)
        (blendHomeo hG α β χ).target :=
  isSmoothAlongFibres_blendMap hχ hG.smooth hG.smooth_symm

include hχ hq in
/-- The derivative of the inverse blend inverts that of the blend. -/
theorem fibreDeriv_symm_blendHomeo (v : (Fin 0 → ℝ) × (Fin d → ℝ)) :
    fibreDeriv (fun y ↦ ((blendHomeo hG α β χ).symm y).1) (blendHomeo hG α β χ q)
      (fibreDeriv (fun y ↦ (blendHomeo hG α β χ y).1) q v) = v :=
  DFunLike.congr_fun (fibreDeriv_symm_comp (fun _ _ ↦ rfl)
    (isSmoothAlongFibres_blendHomeo hχ).1 (isSmoothAlongFibres_blendHomeo hχ).2 hq) v

include hχ hq in
/-- The derivative of the blend at a point, by that of blending. -/
theorem fibreDeriv_blendHomeo (v : (Fin 0 → ℝ) × (Fin d → ℝ)) :
    fibreDeriv (fun y ↦ (blendHomeo hG α β χ y).1) q v =
      (fibreDeriv (blendPoint r) ((q.1, χ (τ q.1)), (α q.2, β q.2))
        (v, deriv χ (τ q.1) * τ v)).1 :=
  hG.fibreDeriv_blendMap hχ hq v

include hχ hq in
/-- The conjugated derivative is a projection onto the blended tangent space. -/
theorem isIdempotentElem_followMap (hqS : (q.1, α q.2) ∈ S) :
    IsIdempotentElem (followMap hG α β χ q) ∧
      LinearMap.range (followMap hG α β χ q).toLinearMap =
        (Submodule.span ℝ (tangentConeAt ℝ {x | (x, α q.2) ∈ S} q.1)).map
          (fibreDeriv (fun y ↦ (blendHomeo hG α β χ y).1) q).toLinearMap := by
  obtain ⟨hidem, hran, -⟩ := fibreDeriv_retraction hG.retraction (hG.mem_domain _ hq).1 hqS
  have hinv := fibreDeriv_symm_blendHomeo hχ hq
  refine ⟨ContinuousLinearMap.ext fun v ↦ ?_, ?_⟩
  · change followMap hG α β χ q (followMap hG α β χ q v) = _
    simp only [followMap, ContinuousLinearMap.comp_apply, hinv]
    exact congrArg _ (DFunLike.congr_fun hidem.eq _)
  · rw [← hran]
    change LinearMap.range ((fibreDeriv _ q).toLinearMap ∘ₗ ((fibreDeriv r _).toLinearMap ∘ₗ
      (fibreDeriv _ _).toLinearMap)) = _
    rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 fun v ↦ ⟨_, hinv v⟩)]

include hχ in
/-- The conjugated derivative depends continuously on the point. -/
theorem continuousOn_followMap :
    ContinuousOn (followMap hG α β χ) (blendHomeo hG α β χ).source := by
  obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_blendHomeo (hG := hG) (α := α) (β := β) hχ
  exact (hs.fibreDeriv (blendHomeo hG α β χ).open_source).continuousOn.clm_comp
    (((hG.retraction.2.1.fibreDeriv hG.retraction.1).continuousOn.comp
      (continuous_fst.prodMk (α.continuous.comp continuous_snd)).continuousOn
      fun x hx ↦ (hG.mem_domain _ hx).1).clm_comp
    ((hs'.fibreDeriv (blendHomeo hG α β χ).open_target).continuousOn.comp
      (blendHomeo hG α β χ).continuousOn fun x hx ↦ (blendHomeo hG α β χ).map_source hx))

variable {C₁ C₂ : Set (Fin d → ℝ)} {lo hi : ∀ j, Fin (K₀ j + 1) → ℝ} {mid : C((P × P) × ℝ, P)}
  {δ : ℝ} (room : IsBlendRoom S r G C₁ C₂ lo hi mid δ) (hqS : (q.1, α q.2) ∈ S)
  (hqC : q.1.2 ∈ C₁) (hd : dist (α q.2) (β q.2) < δ) (hχI : ∀ t, χ t ∈ Icc (0 : ℝ) 1)

include room hqS hqC hd hχI in
/-- Nearby points are in the domain of the blend. -/
theorem mem_source_blendHomeo : q ∈ (blendHomeo hG α β χ).source :=
  room.mem_source _ _ _ hqS hqC hd _ (hχI _)

include room hqS hqC hd hχI hG in
/-- The intermediate point lies on the member over the intermediate parameter. -/
theorem mem_blendMid :
    (r (q.1, blendMid τ mid α β χ q), blendMid τ mid α β χ q) ∈ S ∧
      (q.1, blendMid τ mid α β χ q) ∈ U := by
  have h := room.mem_mid q.1 (α q.2) (β q.2) hqS hqC hd (χ (τ q.1)) (hχI _)
  refine ⟨(hG.blendPoint_of_mem h hqS).2, ?_⟩
  have h' := (hG.mem_domain _ h).2
  rwa [hG.retraction.2.2.2 _ (hG.mem_domain _ h).1 hqS] at h'

include hχ room hqS hqC hd hχI in
/-- The conjugated derivative is injective on the old tangent space at the intermediate point. -/
theorem eq_zero_of_followMap_eq_zero {v : (Fin 0 → ℝ) × (Fin d → ℝ)}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, blendMid τ mid α β χ q) ∈ S}
      (r (q.1, blendMid τ mid α β χ q))))
    (h0 : followMap hG α β χ q v = 0) : v = 0 := by
  have hq : q ∈ (blendHomeo hG α β χ).source := mem_source_blendHomeo room hqS hqC hd hχI
  have hinv := fibreDeriv_symm_blendHomeo hχ hq
  set D := fibreDeriv (fun y ↦ (blendHomeo hG α β χ y).1) q
  set D' := fibreDeriv (fun y ↦ ((blendHomeo hG α β χ).symm y).1) (blendHomeo hG α β χ q)
  set X := ((q.1, χ (τ q.1)), (α q.2, β q.2))
  have h1 : fibreDeriv r (q.1, α q.2) (D' v) = 0 :=
    Function.LeftInverse.injective hinv (h0.trans (map_zero D).symm)
  have hDu : D (D' v) = v :=
    (LinearMap.injective_iff_surjective (f := D'.toLinearMap)).2 (fun w ↦ ⟨D w, hinv w⟩)
      (hinv (D' v))
  have hτu : τ (D' v) = 0 := by
    rw [← (fibreDeriv_retraction hG.retraction (hG.mem_domain _ hq).1 hqS).2.2, h1, map_zero]
  have hA : fibreDeriv (blendPoint r) X (D' v, 0) = (v, 0) := by
    refine Prod.ext ?_ (hG.fibreDeriv_snd hq _)
    conv_rhs => rw [← hDu, fibreDeriv_blendHomeo hχ hq, hτu, mul_zero]
  have hback : fibreDeriv (fun y ↦ (G.symm y).1) (G X) (v, 0) = (D' v, 0) :=
    (congrArg _ hA.symm).trans (hG.fibreDeriv_symm_apply hq (D' v, 0))
  refine room.injOn _ _ _ hqS hqC hd _ (hχI (τ q.1)) hv (Submodule.zero_mem _) ?_
  change fibreDeriv r (q.1, α q.2) (fibreDeriv (fun y ↦ (G.symm y).1) (G X) (v, 0)).1 =
    fibreDeriv r (q.1, α q.2) (fibreDeriv (fun y ↦ (G.symm y).1) (G X) (0, 0)).1
  rw [hback, h1, show (((0 : _), (0 : ℝ)) : ((Fin 0 → ℝ) × (Fin d → ℝ)) × ℝ) = 0 from rfl,
    map_zero, Prod.fst_zero, map_zero]

include hχ room hqS hqC hd hχI in
/-- The conjugated derivative is injective on the old tangent space at the intermediate point and
maps it onto the blended one. -/
theorem map_followMap (hS : IsFibrewiseSubmanifold n S) :
    InjOn (followMap hG α β χ q) (Submodule.span ℝ
        (tangentConeAt ℝ {x | (x, blendMid τ mid α β χ q) ∈ S}
          (r (q.1, blendMid τ mid α β χ q)))) ∧
      (Submodule.span ℝ (tangentConeAt ℝ {x | (x, blendMid τ mid α β χ q) ∈ S}
        (r (q.1, blendMid τ mid α β χ q)))).map (followMap hG α β χ q).toLinearMap =
          LinearMap.range (followMap hG α β χ q).toLinearMap := by
  set T := Submodule.span ℝ (tangentConeAt ℝ {x | (x, blendMid τ mid α β χ q) ∈ S}
    (r (q.1, blendMid τ mid α β χ q)))
  have hinj : InjOn (followMap hG α β χ q) T := fun v hv v' hv' h ↦ sub_eq_zero.1
    (eq_zero_of_followMap_eq_zero hχ room hqS hqC hd hχI (T.sub_mem hv hv')
      (by rw [map_sub, h, sub_self]))
  refine ⟨hinj, Submodule.eq_of_le_of_finrank_eq LinearMap.map_le_range ?_⟩
  have hq : q ∈ (blendHomeo hG α β χ).source := mem_source_blendHomeo room hqS hqC hd hχI
  rw [(isIdempotentElem_followMap hχ hq hqS).2,
    ← (Submodule.equivMapOfInjective _ (Function.LeftInverse.injective
      (fibreDeriv_symm_blendHomeo hχ hq)) _).finrank_eq,
    hS.finrank_span_tangentConeAt (p := (q.1, α q.2)) hqS, ← LinearMap.range_domRestrict]
  refine Eq.trans ?_ (hS.finrank_span_tangentConeAt
    (p := (r (q.1, blendMid τ mid α β χ q), blendMid τ mid α β χ q))
    (mem_blendMid (hG := hG) room hqS hqC hd hχI).1)
  exact LinearMap.finrank_range_of_inj fun x y h ↦ Subtype.ext (hinj x.2 y.2 h)

include hχ room hqS hqC hd hχI in
/-- Over the given intervals the blended tangent spaces surject onto the later times, when `τ`
reads the time in a direction with one interval. -/
theorem exists_mem_fibreDeriv_eq {i : Fin d} (hi0 : K₀ i = 0) (hτ : ∀ v, τ v = v.2 i)
    (hb : ∀ j, (blendHomeo hG α β χ q).1.2 j ∈ Ioo (lo j 0) (hi j (Fin.last _))) {j : Fin d}
    {t : Fin (K₀ j + 1)} (ht : (blendHomeo hG α β χ q).1.2 j ∈ Icc (lo j t) (hi j t))
    (w : Fin d → ℝ) :
    ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, α q.2) ∈ S} q.1),
      ∀ j', j ≤ j' → (fibreDeriv (fun y ↦ (blendHomeo hG α β χ y).1) q v).2 j' = w j' := by
  have hq : q ∈ (blendHomeo hG α β χ).source := mem_source_blendHomeo room hqS hqC hd hχI
  set A := fibreDeriv (blendPoint r) ((q.1, χ (τ q.1)), (α q.2, β q.2))
  rw [blendHomeo_apply] at ht hb
  obtain ⟨j₀, hj₀, hj₀i, t₀, ht₀⟩ : ∃ j₀, j₀ ≤ j ∧ j₀ ≤ i ∧ ∃ t₀,
      (blendPoint r ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.2 j₀ ∈ Icc (lo j₀ t₀) (hi j₀ t₀) := by
    rcases le_total j i with hji | hij
    · exact ⟨j, le_rfl, hji, t, ht⟩
    · refine ⟨i, hij, le_rfl, 0, ?_⟩
      have := hb i
      rw [show Fin.last (K₀ i) = 0 from Fin.ext (by simp [hi0])] at this
      exact Ioo_subset_Icc_self this
  set μ := deriv χ (τ q.1)
  set e := (A (0, 1)).1
  have he : e.2 i = 0 := (hτ e).symm.trans ((hG.tau_fibreDeriv hq _).trans (map_zero τ))
  obtain ⟨v, hv, hvw⟩ := room.surjective _ _ _ hqS hqC hd _ (hχI _) j₀ t₀ ht₀
    fun j' ↦ w j' - μ * w i * e.2 j'
  refine ⟨v, hv, fun j' hj' ↦ ?_⟩
  have hτv : τ v = w i := by
    rw [← hG.tau_fibreDeriv hq (v, 0), hτ]
    refine (hvw i hj₀i).trans ?_
    simp [he]
  rw [fibreDeriv_blendHomeo hχ hq, show ((v, μ * τ v) : ((Fin 0 → ℝ) × (Fin d → ℝ)) × ℝ) =
      (v, (0 : ℝ)) + (μ * w i) • ((0 : (Fin 0 → ℝ) × (Fin d → ℝ)), (1 : ℝ)) by simp [hτv],
    map_add, map_smul]
  change (A (v, 0)).1.2 j' + (μ * w i) * e.2 j' = w j'
  refine (congrArg (· + _) (hvw j' (hj₀.trans hj'))).trans ?_
  exact sub_add_cancel _ _

end TangleGeneral.Segal
