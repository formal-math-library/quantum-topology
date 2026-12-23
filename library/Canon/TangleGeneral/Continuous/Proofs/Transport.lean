import Canon.Bridge.Proofs.HigherBord.Comparison.FramedMember
import Canon.CobordismLow.Structured.Proofs.Continuous.Transport
import Canon.TangleGeneral.Continuous.Proofs.Smoothing.Perturbation
import Canon.TangleGeneral.Continuous.Proofs.Transport.Smoothed

/-!
# Smoothing tuples in given coordinates

Tangles in `ℝ^r × ℝ^(e+n)` must keep their coordinates when they are smoothed: no further
direction is at hand.  A roomy tuple of families with smooth intervals whose points lie in `ℝ^N`
deforms to a smooth one inside `ℝ^N`, with a continuous map back to the tuple and continuous
projections onto the new tangent spaces that are injective on the old ones.  The segment from
such a projection to the identity is injective on the old tangent spaces, so Gauss maps follow.
A condition on the points which is local along the members and open in every continuous family,
such as being a point of a kind of framed function, is kept, and so is a condition on whole
members and their values which is open in every family over a metrisable, locally compact,
locally path connected space that follows the tuple.

## Main results

* `TangleGeneral.Continuous.isSmoothFamilyOn_of_le`: smooth families in fewer coordinates.
* `TangleGeneral.Continuous.exists_tupleTransport_member`: the transport keeping conditions on
  points and on members.
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped ContDiff Topology unitInterval

namespace TangleGeneral.Continuous

variable {n d m l N N' : ℕ} {k : Fin d → ℕ}

/-- A family with points in `ℝ^N` which is smooth in the coordinates of a larger `ℝ^N'` is smooth
in those of `ℝ^N`. -/
theorem isSmoothFamilyOn_of_le (hNN' : N ≤ N') {γ : (Fin l → ℝ) → ExtSimplex l}
    {T : Set (Canon.Bordism.Ambient d × ExtSimplex l)}
    (hS : IsFibrewiseSubmanifold n {x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) |
      paramIncl N (x.1, γ x.2) ∈ T})
    (h : IsSmoothFamilyOn n {x : ((Fin N' → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) |
      paramIncl N' (x.1, γ x.2) ∈ T} univ) :
    IsSmoothFamilyOn n {x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) |
      paramIncl N (x.1, γ x.2) ∈ T} univ := by
  refine isSmoothFamilyOn_of_equations hS fun p hp ↦ ?_
  let ι := (projLinear d N').comp (inclLinear d N)
  have hι : ∀ y : (Fin N → ℝ) × (Fin d → ℝ), ∀ s : ExtSimplex l,
      paramIncl N' (ι y, s) = paramIncl N (y, s) := fun y s ↦ by
    have hincl : paramIncl N (y, s) = (inclLinear d N y, s) := paramIncl_eq _
    have h0 : ∀ j, N' ≤ j → (paramIncl N (y, s)).1.1 j = 0 := fun j hj ↦
      dif_neg (not_lt.2 (hNN'.trans hj))
    rw [hincl] at h0 ⊢
    exact paramIncl_projLinear (p := (inclLinear d N y, s)) h0
  have hinj : Function.Injective ι := fun y y' hy ↦ by
    have h' := (hι y (γ 0)).symm.trans ((congrArg (fun z ↦ paramIncl N' (z, γ 0)) hy).trans
      (hι y' (γ 0)))
    simp only [paramIncl_eq, Prod.mk.injEq, and_true] at h'
    simpa [projLinear_inclLinear] using congrArg (projLinear d N) h'
  have hmem : ∀ q : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ),
      paramIncl N' (ι q.1, γ q.2) ∈ T ↔ paramIncl N (q.1, γ q.2) ∈ T := fun q ↦ by rw [hι]
  obtain ⟨c, f, W, hW, hpW, hc, hf, hsurj, hzero⟩ := h (ι p.1, p.2) ((hmem p).2 hp) (mem_univ _)
  let G : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) → Fin c → ℝ := fun q ↦ f (ι q.1, q.2)
  have hιc : ContDiff ℝ ∞ fun q : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) ↦ (ι q.1, q.2) :=
    (ι.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨Fin c → ℝ, inferInstance, inferInstance, inferInstance, G, _, hW.preimage hιc.continuous,
    hpW, hf.comp hιc.contDiffOn fun _ hq ↦ hq, fun q hq hqS ↦ (hzero _ hq).1 ((hmem q).2 hqS), ?_⟩
  have hf' : HasFDerivAt (fun e ↦ f (e, p.2)) (fibreDeriv f (ι p.1, p.2)) (ι p.1) :=
    (isSmoothAlongFibres_of_contDiffOn hW hf).hasFDerivAt hpW
  have hd : fibreDeriv G p = (fibreDeriv f (ι p.1, p.2)).comp ι :=
    (hf'.comp p.1 ι.hasFDerivAt).fderiv
  set A := fibreDeriv f (ι p.1, p.2)
  have hA : Module.finrank ℝ (LinearMap.ker A.toLinearMap) = n := by
    have := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
    rw [LinearMap.range_eq_top.2 (hsurj _ hpW), finrank_top, Module.finrank_fin_fun] at this
    omega
  let j : LinearMap.ker (fibreDeriv G p).toLinearMap →ₗ[ℝ] LinearMap.ker A.toLinearMap :=
    (ι.toLinearMap.domRestrict _).codRestrict _ fun y ↦ by
      exact (DFunLike.congr_fun hd y.1).symm.trans (show fibreDeriv G p y.1 = 0 from y.2)
  exact (LinearMap.finrank_le_finrank_of_injective (f := j)
    fun y y' hy ↦ Subtype.ext (hinj (congrArg Subtype.val hy))).trans_eq hA

/-- A condition on points and values which is local and open in every family gives one in
coordinates, for values defined near the family by a continuous function. -/
theorem exists_condition_coord {X : Type} [TopologicalSpace X]
    {Good : Set (Canon.Bordism.Ambient d) → Canon.Bordism.Ambient d → X → Prop}
    (hloc : ∀ M U e x, IsOpen U → e ∈ U → (Good (M ∩ U) e x ↔ Good M e x))
    (hopen : ∀ (P : Type) [TopologicalSpace P] (S : Set (((Fin N → ℝ) × (Fin d → ℝ)) × P)),
      IsFibrewiseSubmanifold n S → ∀ u : S → X, Continuous u →
        IsOpen {p : S | Good (inclLinear d N '' {e | (e, p.1.2) ∈ S}) (inclLinear d N p.1.1) (u p)})
    {S Dom : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))} (hDom : IsOpen Dom) (hSDom : S ⊆ Dom)
    {w' : Dom → X} (hw' : Continuous w')
    (hgood : ∀ q (hq : q ∈ S),
      Good (inclLinear d N '' {e | (e, q.2) ∈ S}) (inclLinear d N q.1) (w' ⟨q, hSDom hq⟩)) :
    ∃ GoodC : Set ((Fin N → ℝ) × (Fin d → ℝ)) →
        ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) → Prop,
      (∀ M U q, IsOpen U → q.1 ∈ U → (GoodC (M ∩ U) q ↔ GoodC M q)) ∧
      (∀ (Q : Type) [TopologicalSpace Q] (φ : Q → Fin l → ℝ), Continuous φ →
        ∀ S' : Set (((Fin N → ℝ) × (Fin d → ℝ)) × Q), IsFibrewiseSubmanifold n S' → ∀ p ∈ S',
          GoodC {e | (e, p.2) ∈ S'} (p.1, φ p.2) →
            ∀ᶠ y in 𝓝 p, y ∈ S' → GoodC {e | (e, y.2) ∈ S'} (y.1, φ y.2)) ∧
      (∀ q ∈ S, GoodC {e | (e, q.2) ∈ S} q) ∧
      ∀ M q, GoodC M q → ∃ h : q ∈ Dom,
        Good (inclLinear d N '' M) (inclLinear d N q.1) (w' ⟨q, h⟩) := by
  let GoodC : Set ((Fin N → ℝ) × (Fin d → ℝ)) →
      ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) → Prop := fun M q ↦
    ∃ h : q ∈ Dom, Good (inclLinear d N '' M) (inclLinear d N q.1) (w' ⟨q, h⟩)
  have hlocC : ∀ M U q, IsOpen U → q.1 ∈ U → (GoodC (M ∩ U) q ↔ GoodC M q) :=
    fun M U q hU hqU ↦ exists_congr fun h ↦ by
      rw [← hloc (inclLinear d N '' M) (projLinear d N ⁻¹' U) _ _
        (hU.preimage (projLinear d N).continuous) (by simpa [projLinear_inclLinear] using hqU)]
      have himage : inclLinear d N '' (M ∩ U) = inclLinear d N '' M ∩ projLinear d N ⁻¹' U := by
        ext e
        simp only [mem_image, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨a, ⟨haM, haU⟩, rfl⟩
          exact ⟨⟨a, haM, rfl⟩, (projLinear_inclLinear a).symm ▸ haU⟩
        · rintro ⟨⟨a, haM, rfl⟩, haU⟩
          exact ⟨a, ⟨haM, projLinear_inclLinear a ▸ haU⟩, rfl⟩
      rw [himage]
  refine ⟨GoodC, hlocC, ?_, fun q hq ↦ ⟨hSDom hq, hgood q hq⟩, fun _ _ h ↦ h⟩
  intro Q _ φ hφ S' hS' p hp ⟨hpD, hpG⟩
  have hW₀ : IsOpen {y : ((Fin N → ℝ) × (Fin d → ℝ)) × Q | (y.1, φ y.2) ∈ Dom} :=
    hDom.preimage (continuous_fst.prodMk (hφ.comp continuous_snd))
  let S₀ : Set (((Fin N → ℝ) × (Fin d → ℝ)) × Q) := S' ∩ {y | (y.1, φ y.2) ∈ Dom}
  have hS₀ : IsFibrewiseSubmanifold n S₀ := .of_local fun y hy ↦
    ⟨S', _, hS', hy.1, hW₀, hy.2, fun z hz ↦ and_iff_left hz⟩
  have hu : Continuous fun y : S₀ ↦ w' ⟨(y.1.1, φ y.1.2), y.2.2⟩ := hw'.comp <|
    (continuous_subtype_val.fst.prodMk (hφ.comp continuous_subtype_val.snd)).subtype_mk _
  have hslice : ∀ y : S₀, GoodC {e | (e, y.1.2) ∈ S₀} (y.1.1, φ y.1.2) ↔
      GoodC {e | (e, y.1.2) ∈ S'} (y.1.1, φ y.1.2) := fun y ↦
    hlocC _ {e | (e, φ y.1.2) ∈ Dom} _ (hDom.preimage (Continuous.prodMk_left _)) y.2.2
  have hev := (hopen Q S₀ hS₀ _ hu).mem_nhds (x := ⟨p, hp, hpD⟩)
    ((hslice ⟨p, hp, hpD⟩).2 ⟨hpD, hpG⟩).choose_spec
  rw [mem_nhds_subtype_iff_nhdsWithin, mem_nhdsWithin_iff_eventually] at hev
  filter_upwards [hev, hW₀.mem_nhds hpD] with y hy hyD hyS
  obtain ⟨y', hy', rfl⟩ := hy ⟨hyS, hyD⟩
  exact (hslice y').1 ⟨hyD, hy'⟩

/-- A roomy tuple in `ℝ^N` with smooth intervals, smooth on some faces, deforms inside `ℝ^N` to a
smooth roomy tuple with a continuous map to the tuple and continuous projections onto the tangent
spaces of the deformation that are injective on those of the tuple at the images, both trivial at
the start and over the hyperplanes of the faces.  It keeps a condition on points and their values
which is local and open in every continuous family, and a condition on members and their values
which is open in every family over a metrisable, locally compact, locally path connected space
which follows the tuple with its intervals. -/
theorem exists_tupleTransport_member (G : ParamFamily n d m k (ExtSimplex l))
    (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β))
    (F : Finset (Fin (l + 1))) (hr : IsRoomyFamily G.member)
    (hF : IsSmoothOnFaces n F G.member)
    (hG : ∀ i j, ExtSimplex.IsSmooth (G.grid.lo i j) ∧ ExtSimplex.IsSmooth (G.grid.hi i j))
    {X : Type} [TopologicalSpace X]
    (Good : Set (Canon.Bordism.Ambient d) → Canon.Bordism.Ambient d → X → Prop)
    (hloc : ∀ M U e x, IsOpen U → e ∈ U → (Good (M ∩ U) e x ↔ Good M e x))
    (hopen : ∀ (P : Type) [TopologicalSpace P] (S : Set (((Fin N → ℝ) × (Fin d → ℝ)) × P)),
      IsFibrewiseSubmanifold n S → ∀ u : S → X, Continuous u →
        IsOpen {p : S | Good (inclLinear d N '' {e | (e, p.1.2) ∈ S}) (inclLinear d N p.1.1) (u p)})
    (w : G.total → X) (hw : Continuous w)
    (hgood : ∀ p : G.total, Good (G.member p.1.2).union p.1.1 (w p))
    (MC : ExtSimplex l → FamilyMember d m k → (Canon.Bordism.Ambient d → Option X) → Prop)
    (hMC : ∀ (P : Type) [TopologicalSpace P] [TopologicalSpace.MetrizableSpace P]
      [WeaklyLocallyCompactSpace P] [LocallyPathConnectedSpace P]
      (φ : C(P, ExtSimplex l)) (W : ParamFamily n d m k P), W.grid = G.grid.pull φ →
      (∀ β, IsParamFamilyIn n N W.grid (W.part β)) → ∀ (ρ : C(W.total, G.total))
        (L : W.total → Canon.Bordism.Ambient d →L[ℝ] Canon.Bordism.Ambient d),
      Continuous (fun q : W.total × Canon.Bordism.Ambient d ↦ L q.1 q.2) →
      (∀ p : W.total, IsIdempotentElem (L p) ∧
        LinearMap.range (L p).toLinearMap = paramTangent W.total p.1) →
      (∀ p : W.total, InjOn (L p) (paramTangent G.total (ρ p).1) ∧
        (paramTangent G.total (ρ p).1).map (L p).toLinearMap = paramTangent W.total p.1) →
      (∀ p : W.total, (ρ p).1.2 = φ p.1.2) →
      (∀ p : W.total, Good (W.member p.1.2).union p.1.1 (w (ρ p))) →
        IsOpen {p | MC (φ p) (W.member p) (memberValues W (fun p ↦ w (ρ p)) p)})
    (hMC₀ : ∀ s, MC s (G.member s) (memberValues G w s)) :
    ∃ (W : ParamFamily n d m k (ExtSimplex l × I)) (ρ : C(W.total, G.total))
      (L : W.total → Canon.Bordism.Ambient d →L[ℝ] Canon.Bordism.Ambient d),
      (∀ β, IsParamFamilyIn n N W.grid (W.part β)) ∧
      Continuous (fun q : W.total × Canon.Bordism.Ambient d ↦ L q.1 q.2) ∧
      (∀ p : W.total, IsIdempotentElem (L p) ∧
        LinearMap.range (L p).toLinearMap = paramTangent W.total p.1) ∧
      (∀ p : W.total, Good (W.member p.1.2).union p.1.1 (w (ρ p))) ∧
      (∀ p : W.total, InjOn (L p) (paramTangent G.total (ρ p).1) ∧
        (paramTangent G.total (ρ p).1).map (L p).toLinearMap = paramTangent W.total p.1) ∧
      (∃ p : StablePBordTuple n d m k l, p.toFamily.member = fun s ↦ W.member (s, 1)) ∧
      IsRoomyFamily W.member ∧
      (∀ q, MC q.1 (W.member q) (memberValues W (fun p ↦ w (ρ p)) q)) ∧
      (∀ p : W.total, (ρ p).1.2 = p.1.2.1) ∧
      ∀ (s : ExtSimplex l) (t : I), (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) →
        W.member (s, t) = G.member s ∧ ∀ p : W.total, p.1.2 = (s, t) →
          (ρ p).1 = (p.1.1, s) ∧ EqOn (L p) id (paramTangent G.total (ρ p).1) := by
  obtain ⟨r₀, hsm⟩ := exists_isSmoothFamilyOn_faces hF
  obtain ⟨D⟩ := exists_chartNhds hN hr
  let ch := ExtSimplex.chart l
  obtain ⟨hS, hSB, hcl, -⟩ := chartTotal_facts hN
  obtain ⟨GoodC, hlocC, hopenC, hgoodC, hGoodC⟩ := exists_condition_coord hloc hopen D.isOpen_dom
    D.subset_dom (D.continuous_value hw) (D.good_value hN hgood)
  obtain ⟨Z, P, hZ, hZgood, hZmem⟩ := exists_familySmoothing_member hS
    (isOpen_setOfPred_mem_box G.grid) hSB hcl (isClosed_faceUnion F)
    {ψ | ∃ j ∈ F, ∃ γ : (Fin l → ℝ) → ExtSimplex l, ContDiff ℝ ∞ (fun v ↦ (γ v).1) ∧
      (∀ v, (γ v).1 j = 0) ∧ ψ = ch ∘ γ} (by
        rintro _ ⟨j, hj, γ, hγ, hγj, rfl⟩
        refine ⟨contDiff_pi.2 fun i ↦ (contDiff_apply ℝ ℝ i.succ).comp hγ, ?_⟩
        have h := isSmoothFamilyOn_of_le (le_max_left N r₀)
          ((G.isFibrewiseSubmanifold_total hN).preimage
            (Continuous.subtype_mk hγ.continuous fun v ↦ (γ v).2))
          (hsm _ (le_max_right N r₀) j hj γ hγ hγj)
        convert h using 1
        ext x
        change paramIncl N (x.1, ch.symm (ch (γ x.2))) ∈ G.total ↔
            paramIncl N (x.1, γ x.2) ∈ G.total
        rw [Homeomorph.symm_apply_apply])
    (fun g W' hg ↦ isRelSmooth_faceUnion F fun j hj γ hγ hγj ↦
      hg _ ⟨j, hj, γ, hγ, hγj, rfl⟩) D.isOpen_cond D.mem_cond GoodC hlocC hopenC hgoodC
    (fun M v ↦ MC (ch.symm v) (D.member v M) (D.values w v M))
    (D.isOpen_memberCondition hN Good w MC hMC GoodC hGoodC) fun v ↦ by
      rw [D.member_chartTotal hN, D.values_chartTotal hN]
      exact hMC₀ _
  refine ⟨D.smoothed hZ, D.smoothedBack hZ, D.smoothedProj hZ, D.isParamFamilyIn_smoothed hZ,
    D.continuous_smoothedProj hZ, fun p ↦ (D.smoothedProj_spec hZ hN p).1,
    D.good_smoothed hZ hGoodC hZgood, fun p ↦ (D.smoothedProj_spec hZ hN p).2,
    D.exists_smoothed_one_eq_toFamily hZ hG, D.isRoomyFamily_smoothed hZ hr, fun q ↦ ?_,
    D.smoothedBack_snd hZ, fun s t hst ↦ D.smoothed_of_fixed hZ hN ?_⟩
  · have h := hZmem (ch q.1, q.2)
    rw [D.member_smoothed, D.memberValues_smoothed]
    simpa only [ch, Homeomorph.symm_apply_apply] using h
  · refine hst.imp_right fun ⟨j, hj, hjs⟩ ↦ ⟨j, hj, ?_⟩
    rw [Homeomorph.symm_apply_apply]
    exact hjs

end TangleGeneral.Continuous
