import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Blend
import Canon.TangleGeneral.Continuous.Proofs.Heights
import Canon.TangleGeneral.Excision.Proofs.CutModel
import Canon.TangleGeneral.Free.Proofs.Segal.Blend.Agree
import Canon.TangleGeneral.Free.Proofs.Segal.Blend.Follow

/-!
# One step of blending labelled members along a time

Members of a family of labelled tangles over two nearby parameters are joined, over a smaller
box, by a member which is the first where a weight of the time in a direction is zero and the
second where it is one.  Labels follow the projections onto the new tangent spaces, so they are
the old ones there.

## Main definitions

* `TangleGeneral.Segal.timeTau i`: the time in a direction, on points without heights.
* `TangleGeneral.Segal.segmentMap l`: the points on the segments of a simplex.

## Main results

* `TangleGeneral.Segal.exists_blend`
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral.Continuous TangleGeneral.Excision
open Canon (TopologicalSimplex)
open scoped Topology ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Segal

/-- The time in the direction `i`, on points without heights. -/
def timeTau {d : ℕ} (i : Fin d) : (Fin 0 → ℝ) × (Fin d → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) _)

/-- The point of the segment between two points of a simplex at a fraction cut to `[0, 1]`. -/
def segmentMap (l : ℕ) :
    C((TopologicalSimplex l × TopologicalSimplex l) × ℝ, TopologicalSimplex l) :=
  ⟨fun x ↦ segmentPoint x.1.1 x.1.2 (projIcc 0 1 zero_le_one x.2),
    Continuous.subtype_mk (by fun_prop) _⟩

/-- The segments start and end at their ends and are constant between equal points. -/
theorem segmentMap_apply {l : ℕ} (a b : TopologicalSimplex l) (c : ℝ) :
    segmentMap l ((a, b), 0) = a ∧ segmentMap l ((a, b), 1) = b ∧
      segmentMap l ((a, a), c) = a := by
  refine ⟨?_, ?_, segmentPoint_self a _⟩
  · change segmentPoint a b (projIcc 0 1 zero_le_one 0) = a
    rw [projIcc_left]
    exact segmentPoint_zero a b
  · change segmentPoint a b (projIcc 0 1 zero_le_one 1) = b
    rw [projIcc_right]
    exact segmentPoint_one a b

section Setup

variable {n d : ℕ} {K₀ : Fin d → ℕ} {P : Type} [TopologicalSpace P]

/-- A closed box inside those of a compact family of grids has room around it there. -/
theorem exists_box_room [CompactSpace P] (I : ParamGrid K₀ P)
    (lo hi : ∀ j, Fin (K₀ j + 1) → ℝ)
    (hbox : ∀ s j, I.lo j 0 s < lo j 0 ∧ hi j (Fin.last _) < I.hi j (Fin.last _) s) :
    ∃ C₁ : Set (Fin d → ℝ), IsCompact C₁ ∧
      (univ.pi fun j ↦ Icc (lo j 0) (hi j (Fin.last _))) ⊆ interior C₁ ∧
      ∀ t ∈ C₁, ∀ s, (t, s) ∈ I.box := by
  obtain ⟨ε, hε, h⟩ := (isCompact_univ (X := Fin d × P)).exists_forall_le'
    (f := fun x ↦ min (lo x.1 0 - I.lo x.1 0 x.2) (I.hi x.1 (Fin.last _) x.2 - hi x.1 (Fin.last _)))
    (continuous_prod_of_discrete_left.2 fun j ↦
      Continuous.min (f := fun x ↦ lo j 0 - I.lo j 0 x)
        (g := fun x ↦ I.hi j (Fin.last _) x - hi j (Fin.last _))
        (continuous_const.sub (I.lo j 0).continuous)
        ((I.hi j (Fin.last _)).continuous.sub continuous_const)).continuousOn (a := 0)
    fun x _ ↦ lt_min (sub_pos.2 (hbox x.2 x.1).1) (sub_pos.2 (hbox x.2 x.1).2)
  refine ⟨univ.pi fun j ↦ Icc (lo j 0 - ε / 2) (hi j (Fin.last _) + ε / 2),
    isCompact_univ_pi fun _ ↦ isCompact_Icc, fun t ht ↦ ?_, fun t ht s j ↦ ?_⟩
  · rw [interior_pi_set finite_univ]
    refine fun j hj ↦ ?_
    show t j ∈ interior (Icc _ _)
    rw [interior_Icc]
    exact ⟨by linarith [(ht j hj).1], by linarith [(ht j hj).2]⟩
  · obtain ⟨h₁, h₂⟩ := ht j trivial
    have h₃ := h (j, s) trivial
    exact ⟨by linarith [h₃.trans (min_le_left _ _)], by linarith [h₃.trans (min_le_right _ _)]⟩

variable {I : ParamGrid K₀ P} {M : Set (Canon.Bordism.Ambient d × P)}

/-- The points without heights of a family with times in a compact set inside the boxes form a
compact set. -/
theorem isCompact_timesIn [CompactSpace P] [T2Space P] (hM : IsParamFamilyIn n 0 I M)
    {C : Set (Fin d → ℝ)} (hC : IsCompact C) (hCI : ∀ t ∈ C, ∀ s, (t, s) ∈ I.box) :
    IsCompact {q ∈ paramIncl 0 ⁻¹' M | q.1.2 ∈ C} := by
  have hK := (hM.proper (hC.prod isCompact_univ)
    (fun x hx ↦ hCI x.1 hx.1 x.2 : C ×ˢ univ ⊆ I.box)).image
      (((projLinear d 0).continuous.comp continuous_fst).prodMk continuous_snd)
  convert hK using 1
  refine Set.ext fun q ↦ ⟨fun hq ↦ ⟨paramIncl 0 q, ⟨hq.1, hq.2, trivial⟩, by
    simp [paramIncl_eq, projLinear_inclLinear]⟩, ?_⟩
  rintro ⟨p, ⟨hp, hpC, -⟩, rfl⟩
  refine ⟨?_, hpC⟩
  change paramIncl 0 (projLinear d 0 p.1, p.2) ∈ M
  rwa [paramIncl_projLinear (hM.eq_zero p hp)]

/-- In a family without heights the tangent spaces surject onto the later times over the
intervals. -/
theorem exists_mem_span_eq (hM : IsParamFamilyIn n 0 I M)
    {q : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P} (hq : paramIncl 0 q ∈ M) {j : Fin d}
    {t : Fin (K₀ j + 1)} (ht : q.1.2 j ∈ Icc (I.lo j t q.2) (I.hi j t q.2)) (w : Fin d → ℝ) :
    ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, q.2) ∈ paramIncl 0 ⁻¹' M} q.1),
      ∀ j', j ≤ j' → v.2 j' = w j' := by
  obtain ⟨u, hu, huw⟩ := hM.submersive _ hq j t ht w
  rw [paramTangent_paramIncl hM.eq_zero] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨v, hv, huw⟩

end Setup

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K₀ : Fin (k + n) → ℕ} {l : ℕ}

/-- A family without heights has a blending chart with room for nearby parameters over the boxes
given. -/
theorem exists_blendData {i : Fin (k + n)} (hi : K₀ i = 0)
    {I : ParamGrid K₀ (TopologicalSimplex l)}
    {M : Set (Canon.Bordism.Ambient (k + n) × TopologicalSimplex l)}
    (hM : IsParamFamilyIn n 0 I M) (lo hi' : ∀ j, Fin (K₀ j + 1) → ℝ)
    (hbox : ∀ s j, I.lo j 0 s < lo j 0 ∧ hi' j (Fin.last _) < I.hi j (Fin.last _) s)
    (href : ∀ s j t, ∃ t', I.lo j t' s ≤ lo j t ∧ hi' j t ≤ I.hi j t' s) :
    ∃ U r G C₁ δ, δ > 0 ∧ IsBlending (paramIncl 0 ⁻¹' M) (timeTau i) U r G ∧
      IsBlendRoom (paramIncl 0 ⁻¹' M) r G C₁
        (univ.pi fun j ↦ Icc (lo j 0) (hi' j (Fin.last _))) lo hi' (segmentMap l) δ ∧
      IsCompact {q ∈ paramIncl 0 ⁻¹' M | q.1.2 ∈ C₁} ∧
      (univ.pi fun j ↦ Icc (lo j 0) (hi' j (Fin.last _))) ⊆ C₁ := by
  obtain ⟨C₁, hC₁, hC, hC₁I⟩ := exists_box_room I lo hi' hbox
  have hK := isCompact_timesIn hM hC₁ hC₁I
  have hτ : ∀ q ∈ {q ∈ paramIncl 0 ⁻¹' M | q.1.2 ∈ C₁}, ∃ v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {x | (x, q.2) ∈ paramIncl 0 ⁻¹' M} q.1), timeTau i v ≠ 0 := fun q hq ↦ by
    have hb := hM.mem_box _ hq.1 i
    rw [show Fin.last (K₀ i) = 0 from Fin.ext (by simp [hi])] at hb
    obtain ⟨v, hv, hvw⟩ := exists_mem_span_eq hM hq.1 (t := 0) (Ioo_subset_Icc_self hb) fun _ ↦ 1
    refine ⟨v, hv, ?_⟩
    change v.2 i ≠ 0
    simp [hvw i le_rfl]
  obtain ⟨U, r, hr, hKU⟩ :=
    hM.isFibrewiseSubmanifold.exists_retraction hK (fun q hq ↦ hq.1) (timeTau i) hτ
  obtain ⟨G, hdiag, hdom, hGapply, hGs, hGs'⟩ :=
    exists_blendHomeomorph hr hK (fun q hq ↦ hq.1) hKU
  have hG : IsBlending (paramIncl 0 ⁻¹' M) (timeTau i) U r G := ⟨hr, hdom, hGapply, hGs, hGs'⟩
  obtain ⟨δ, hδ, room⟩ := exists_blendRoom hG hM.isFibrewiseSubmanifold
    (isClosed_set_pi fun j _ ↦ isClosed_Icc) hC hK (fun e a he ht ↦ hdiag (e, a) ⟨he, ht⟩)
    (lo := lo) (hi := hi')
    (fun e a he _ j t ht ↦ by
      obtain ⟨t', ht₁, ht₂⟩ := href a j t
      exact exists_mem_span_eq hM (q := (e, a)) he ⟨ht₁.trans ht.1, ht.2.trans ht₂⟩)
    (segmentMap l) fun a c ↦ (segmentMap_apply a a c).2.2
  exact ⟨U, r, G, C₁, δ, hδ, hG, room, hK, hC.trans interior_subset⟩

section Step

variable {Q : TopologicalSimplex l → TangMember π K₀}
  {M : Set (Canon.Bordism.Ambient (k + n) × TopologicalSimplex l)}
  {i : Fin (k + n)} {U : Set (((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × TopologicalSimplex l)}
  {r : ((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × TopologicalSimplex l →
    (Fin 0 → ℝ) × (Fin (k + n) → ℝ)}
  {G : OpenPartialHomeomorph
    ((((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × ℝ) × (TopologicalSimplex l × TopologicalSimplex l))
    ((((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × ℝ) × (TopologicalSimplex l × TopologicalSimplex l))}
  {hG : IsBlending (paramIncl 0 ⁻¹' M) (timeTau i) U r G}
  {lo hi : ∀ j, Fin (K₀ j + 1) → ℝ} {C₁ : Set (Fin (k + n) → ℝ)} {δ : ℝ}
  (room : IsBlendRoom (paramIncl 0 ⁻¹' M) r G C₁
    (univ.pi fun j ↦ Icc (lo j 0) (hi j (Fin.last _))) lo hi (segmentMap l) δ)
  {P' : Type} [TopologicalSpace P'] {α β : C(P', TopologicalSimplex l)} {χ : C(ℝ, ℝ)}
  (hd : ∀ s, dist (α s) (β s) < δ) (hχI : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hχ : ContDiff ℝ ∞ χ)
  (hi0 : K₀ i = 0) (hS : IsFibrewiseSubmanifold n (paramIncl 0 ⁻¹' M)) {J : ParamGrid K₀ P'}
  (hJ : ∀ j t s, J.lo j t s = lo j t ∧ J.hi j t s = hi j t)

include room hd hχI hJ in
/-- Points blended into the box come from the interior. -/
theorem mem_interior_of_blendHomeo {q : ((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P'}
    (hq : q ∈ Prod.map id α ⁻¹' (paramIncl 0 ⁻¹' M)) (hqC : q.1.2 ∈ C₁)
    (hb : ((blendHomeo hG α β χ q).1.2, (blendHomeo hG α β χ q).2) ∈ J.box) :
    q.1.2 ∈ interior C₁ := by
  refine room.mem_interior q.1 (α q.2) (β q.2) hq hqC (hd _) (χ (timeTau i q.1)) (hχI _)
    fun j _ ↦ ?_
  have h := hb j
  rw [(hJ j 0 _).1, (hJ j _ _).2, blendHomeo_apply] at h
  exact Ioo_subset_Icc_self h

include room hd hχI hχ hi0 hS hJ in
/-- The blended member is a family whose tangent spaces are the ranges of the projections carried
along. -/
theorem isParamFamilyIn_blend [CompactSpace P'] [T2Space P']
    (hK : IsCompact {q ∈ paramIncl 0 ⁻¹' M | q.1.2 ∈ C₁}) :
    IsParamFamilyIn n 0 J
        (movedPiece J (blendHomeo hG α β χ) (Prod.map id α ⁻¹' (paramIncl 0 ⁻¹' M)) C₁) ∧
      ∀ q ∈ Prod.map id α ⁻¹' (paramIncl 0 ⁻¹' M), q.1.2 ∈ C₁ →
        ((blendHomeo hG α β χ q).1.2, (blendHomeo hG α β χ q).2) ∈ J.box →
        IsIdempotentElem (followMap hG α β χ q) ∧
        LinearMap.range (followMap hG α β χ q).toLinearMap = Submodule.span ℝ (tangentConeAt ℝ
          {y | (y, (blendHomeo hG α β χ q).2) ∈ paramIncl 0 ⁻¹' movedPiece J (blendHomeo hG α β χ)
            (Prod.map id α ⁻¹' (paramIncl 0 ⁻¹' M)) C₁} (blendHomeo hG α β χ q).1) := by
  obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_blendHomeo (hG := hG) (α := α) (β := β) hχ
  have hsrc : {q ∈ Prod.map id α ⁻¹' (paramIncl 0 ⁻¹' M) | q.1.2 ∈ C₁} ⊆
      (blendHomeo hG α β χ).source := fun q hq ↦
    mem_source_blendHomeo room hq.1 hq.2 (hd _) hχI
  have hA := hS.preimage α.continuous
  have hint := fun q hq hqC ↦
    mem_interior_of_blendHomeo (hG := hG) room hd hχI (χ := χ) (q := q) hJ hq hqC
  have hinj := fun q hq hqC ↦ Function.LeftInverse.injective
    (fibreDeriv_symm_blendHomeo hχ (hsrc (a := q) ⟨hq, hqC⟩))
  refine ⟨isParamFamilyIn_movedPiece hA (fun _ _ ↦ rfl) hs hs' hsrc hint
    (((hK.image continuous_fst).prod isCompact_univ).of_isClosed_subset
      (hK.isClosed.preimage (continuous_id.prodMap α.continuous) :)
      fun q hq ↦ ⟨⟨_, hq, rfl⟩, trivial⟩) hinj fun q hq hqC hb j t ht w ↦ ?_,
    fun q hq hqC hb ↦ ⟨(isIdempotentElem_followMap hχ (hsrc ⟨hq, hqC⟩) hq).1, ?_⟩⟩
  · refine exists_mem_fibreDeriv_eq hχ room hq hqC (hd _) hχI hi0 (fun _ ↦ rfl)
      (fun j ↦ ?_) (t := t) ?_ w
    · simpa [(hJ j 0 _).1, (hJ j (Fin.last _) _).2] using hb j
    · simpa [(hJ j t _).1, (hJ j t _).2] using ht
  · rw [(isIdempotentElem_followMap hχ (hsrc ⟨hq, hqC⟩) hq).2]
    exact map_fibreDeriv_movedPiece hA (fun _ _ ↦ rfl) hs hs' hsrc hint hq hqC hb (hinj q hq hqC)

include room hd hχI hχ hi0 hS hJ in
/-- The blended members carry labels following the projections. -/
theorem exists_follow_blend [CompactSpace P'] [T2Space P'] (hQ : IsTangFamily Q)
    (hu : ∀ s e, e ∈ (Q s).base.union ↔ (e, s) ∈ M) (hM : ∀ p ∈ M, ∀ j, 0 ≤ j → p.1.1 j = 0)
    (hK : IsCompact {q ∈ paramIncl 0 ⁻¹' M | q.1.2 ∈ C₁}) :
    ∃ u : P' → TangMember π K₀, IsTangFamily u ∧
      (∀ s, (u s).base.lo = (J.lo · · s) ∧ (u s).base.hi = (J.hi · · s)) ∧
      (∀ s e, e ∈ (u s).base.union ↔ (e, s) ∈
        movedPiece J (blendHomeo hG α β χ) (Prod.map id α ⁻¹' (paramIncl 0 ⁻¹' M)) C₁) ∧
      ∀ q ∈ Prod.map id α ⁻¹' (paramIncl 0 ⁻¹' M), q.1.2 ∈ C₁ →
        ((blendHomeo hG α β χ q).1.2, (blendHomeo hG α β χ q).2) ∈ J.box →
        Submodule.span ℝ (tangentConeAt ℝ
          {y | (y, blendMid (timeTau i) (segmentMap l) α β χ q) ∈ paramIncl 0 ⁻¹' M}
          (r (q.1, blendMid (timeTau i) (segmentMap l) α β χ q))) ≤
            LinearMap.range (followMap hG α β χ q).toLinearMap →
        (u (blendHomeo hG α β χ q).2).label (inclLinear (k + n) 0 (blendHomeo hG α β χ q).1) =
          (Q (blendMid (timeTau i) (segmentMap l) α β χ q)).label
            (inclLinear (k + n) 0 (r (q.1, blendMid (timeTau i) (segmentMap l) α β χ q))) := by
  obtain ⟨hM', hLp⟩ := isParamFamilyIn_blend (hG := hG) room hd hχI hχ hi0 hS hJ hK
  have hsrc : {q ∈ Prod.map id α ⁻¹' (paramIncl 0 ⁻¹' M) | q.1.2 ∈ C₁} ⊆
      (blendHomeo hG α β χ).source := fun q hq ↦
    mem_source_blendHomeo room hq.1 hq.2 (hd _) hχI
  have hc : Continuous fun q ↦ blendMid (timeTau i) (segmentMap l) α β χ q :=
    (segmentMap l).continuous.comp (by fun_prop)
  exact exists_follow_movedPiece hQ hu hM hM' hsrc
    (hG.retraction.2.1.continuousOn.comp (continuous_fst.prodMk hc).continuousOn
      fun q hq ↦ (mem_blendMid (hG := hG) room hq.1 hq.2 (hd _) hχI).2)
    hc.continuousOn ((continuousOn_followMap hχ).mono hsrc)
    (fun q hq hqC ↦ (mem_blendMid (hG := hG) room hq hqC (hd _) hχI).1) hLp
    fun q hq hqC ↦ map_followMap hχ room hq hqC (hd _) hχI hS

end Step

/-- **One step of blending.** Nearby maps of parameters are joined by a family over a box inside
that of a family with one interval in a direction, with the weight a function of that time. -/
theorem exists_blend {l : ℕ} {i : Fin (k + n)} (hi : K₀ i = 0)
    {Q : TopologicalSimplex l → TangMember π K₀} (hQ : IsTangFamily Q)
    (lo hi' : ∀ j, Fin (K₀ j + 1) → ℝ) (hlt : ∀ j t, lo j t < hi' j t)
    (hlo : ∀ j, Monotone (lo j)) (hhi : ∀ j, Monotone (hi' j))
    (hbox : ∀ s j, (Q s).base.lo j 0 < lo j 0 ∧
      hi' j (Fin.last _) < (Q s).base.hi j (Fin.last _))
    (href : ∀ s j t, ∃ t', (Q s).base.lo j t' ≤ lo j t ∧ hi' j t ≤ (Q s).base.hi j t') :
    ∃ δ > 0, ∀ {P' : Type} [TopologicalSpace P'] [CompactSpace P'] [T2Space P']
      (α β : C(P', TopologicalSimplex l)), (∀ s, dist (α s) (β s) < δ) →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
      ∃ G : P' → TangMember π K₀, IsTangFamily G ∧
        (∀ s, (G s).base.lo = lo ∧ (G s).base.hi = hi') ∧
        ∀ (s : P') (c : TopologicalSimplex l) (e : Canon.Bordism.Ambient (k + n)),
          e ∈ timesInside lo hi' →
          ((χ (e.2 i) = 0 ∧ c = α s) ∨ (χ (e.2 i) = 1 ∧ c = β s) ∨ (α s = β s ∧ c = α s)) →
            (G s).label e = (Q c).label e := by
  classical
  obtain ⟨F, hF⟩ := hQ.isMemberFamily
  have hu : ∀ s e, e ∈ (Q s).base.union ↔ (e, s) ∈ F.part 0 := fun s e ↦ by
    rw [← congrFun hF s]
    simp [FamilyMember.union, ParamFamily.member]
  obtain ⟨N, hN⟩ := F.exists_forall_isParamFamilyIn
  have hM : IsParamFamilyIn n 0 F.grid (F.part 0) := isParamFamilyIn_zero (hN 0) fun p hp ↦
    hQ.fst_eq_zero p.2 p.1 ((hu p.2 p.1).2 hp)
  simp only [← congrFun hF, ParamFamily.member] at hbox href
  obtain ⟨U, r, G, C₁, δ, hδ, hG, room, hK, hC⟩ := exists_blendData hi hM lo hi' hbox href
  refine ⟨δ, hδ, fun {P'} _ _ _ α β hαβ χ hχ hχI ↦ ?_⟩
  let J : ParamGrid K₀ P' :=
    { lo := fun j t ↦ .const _ (lo j t)
      hi := fun j t ↦ .const _ (hi' j t)
      lo_lt_hi := fun j t _ ↦ hlt j t
      monotone_lo := fun j _ ↦ hlo j
      monotone_hi := fun j _ ↦ hhi j }
  obtain ⟨u, huf, hbase, hunion, hlab⟩ := exists_follow_blend (hG := hG) (χ := ⟨χ, hχ.continuous⟩)
    (α := α) (β := β) (J := J) room hαβ hχI hχ hi hM.isFibrewiseSubmanifold
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) hQ hu hM.eq_zero hK
  refine ⟨u, huf, hbase, fun s a e he ha ↦ ?_⟩
  have hxC : (projLinear (k + n) 0 e).2 ∈ univ.pi fun j ↦ Icc (lo j 0) (hi' j (Fin.last _)) :=
    fun j _ ↦ Ioo_subset_Icc_self (he j)
  by_cases hes : e ∈ (u s).base.union
  · obtain ⟨z, ⟨hb, q, ⟨hq, hqC⟩, rfl⟩, hz⟩ := (hunion s e).1 hes
    rw [paramIncl_eq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    rw [projLinear_inclLinear] at hxC
    obtain ⟨hc, hr, hT⟩ := eq_of_blendHomeo_eq (hG := hG)
      (χ := ⟨χ, hχ.continuous⟩) (a := a) room hαβ hχI ha hχ
      hM.isFibrewiseSubmanifold (fun a b ↦ (segmentMap_apply a b 0).1)
      (fun a b ↦ (segmentMap_apply a b 0).2.1) (fun a c ↦ (segmentMap_apply a a c).2.2) hq hqC
      (q := q) (Prod.mk.eta ..).symm
    have hg := hlab q hq hqC hb (by rw [hc, hr]; exact hT)
    rwa [hc, hr] at hg
  · rw [huf.label_eq_none s e hes, hQ.label_eq_none a e fun h ↦ hes ((hunion s e).2 ?_)]
    have h0 := hM.eq_zero _ ((hu a e).1 h)
    obtain ⟨q, hq, hqC, hqx⟩ := exists_blendHomeo_eq (hG := hG) (χ := ⟨χ, hχ.continuous⟩)
      (x := projLinear (k + n) 0 e) room hαβ hχI ha hC hxC
      (show paramIncl 0 (projLinear (k + n) 0 e, a) ∈ F.part 0 by
        rw [paramIncl_projLinear (p := (e, a)) h0]; exact (hu a e).1 h)
    exact ⟨_, ⟨he, q, ⟨hq, hqC⟩, hqx⟩, paramIncl_projLinear (p := (e, s)) h0⟩

end TangleGeneral.Segal
