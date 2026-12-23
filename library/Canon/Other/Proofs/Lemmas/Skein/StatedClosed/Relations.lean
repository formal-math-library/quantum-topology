import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.ChartChange
import Canon.Other.Proofs.Lemmas.Skein.Stated.ClosedLinkTangle
import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Columns

/-!
# Skein relations of links and of their tangles

A Kauffman triple or an added trivial circle in the thickening of a surface with boundary becomes,
after an isotopy, a Kauffman triple or trivial loop in a column of tangles without arcs.
Conversely the links of such tangles in a column are related in space.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- A positive embedding pushed by an inward family is a positive embedding. -/
lemma IsPositiveEmbedding.comp_inwardFamily (hφ : IsPositiveEmbedding o φ) {g : ℝ → M → M}
    (hg : IsInwardFamily I g) : IsPositiveEmbedding o (g 1 ∘ φ) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞
      fun q : ℝ × EuclideanSpace ℝ (Fin 3) => g q.1 (φ q.2) :=
    hg.contMDiff.comp (contMDiff_fst.prodMk (hφ.2.1.comp contMDiff_snd))
  have hs : ContMDiff (𝓡 3) I ∞ (g 1 ∘ φ) := (hg.contMDiff_apply 1).comp hφ.2.1
  refine isPositiveEmbedding_of_isOrientationPreserving hs
    ((hg.injective 1).comp hφ.1.injective) fun p => ?_
  have hbij : ∀ t, Bijective (differential (𝓡 3) I (fun z => g t (φ z)) p) := fun t => by
    have hi : Injective (differential (𝓡 3) I (fun z => g t (φ z)) p) := by
      show Injective (mfderiv (𝓡 3) I (g t ∘ φ) p)
      rw [mfderiv_comp p ((hg.contMDiff_apply t).mdifferentiableAt (by simp))
        (hφ.2.1.mdifferentiableAt (by simp))]
      exact (hg.immersed t _).comp (hφ.bijective_mfderiv p).1
    refine ⟨hi, ((differential (𝓡 3) I (fun z => g t (φ z)) p).toLinearMap
      |>.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
    obtain ⟨-, -, h, -⟩ := hφ
    rw [finrank_euclideanSpace_fin, h]
  have h0 : g 0 ∘ φ = φ := funext fun z => hg.map_zero (φ z)
  refine preservesOrientation_family (f := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => g q.1 (φ q.2))
    (fun t => (hG.of_le (by simp)).contMDiffAt) hbij _ o ?_
  show PreservesOrientation (differential (𝓡 3) I (g 0 ∘ φ) p).toLinearMap _
    (o.orient ((g 0 ∘ φ) p))
  rw [h0]
  exact hφ.isOrientationPreserving p

end Push

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}

/-- The framed points of the tangle of a link are those of the link. -/
lemma Tangle.IsClosedLinkOf.support_eq {α : Tangle F}
    {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)} (h : α.IsClosedLinkOf L) :
    α.support = tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F) '' L.support := by
  obtain ⟨h₀, e, he⟩ := h
  ext q
  simp only [Tangle.support, FramedLink.support, mem_union, mem_iUnion, mem_range, mem_image]
  constructor
  · rintro (⟨i, t, rfl⟩ | ⟨i, -⟩)
    · exact ⟨_, ⟨e.symm i, t, rfl⟩, by rw [heightIncl, ← he, Equiv.apply_symm_apply]⟩
    · exact (Fin.cast h₀ i).elim0
  · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact .inl ⟨e i, t, he i t⟩

/-- A stated tangle without arcs has no ends. -/
lemma StatedTangle.statedEnds_eq_empty {α : StatedTangle F} (h : α.numArcs = 0) :
    α.statedEnds = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨p, _⟩ => (Fin.cast h p.1).elim0

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The centre of space projects to the origin of the plane. -/
lemma planePoint_zero : planePoint 0 = 0 := by
  ext i
  fin_cases i <;> simp [planePoint]

/-- The local models lie in the middle quarter of the cube in height. -/
lemma abs_lt_quarter_of_mem_model {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : S = crossingModel ∨ S = smoothingModelA ∨ S = smoothingModelB ∨ S = unknotModel ∨
      S = ∅) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S) : |p 2| < 1 / 4 := by
  have h : p 2 = 0 ∨ ∃ s, p 2 = bend s := by
    rcases hS with rfl | rfl | rfl | rfl | rfl
    · exact hp.elim (fun h => .inr ⟨_, h.2⟩) fun h => .inl h.2
    · exact .inl hp.2
    · exact .inl hp.2
    · exact .inl hp.2
    · exact hp.elim
  rcases h with h | ⟨s, h⟩ <;> rw [h]
  · norm_num
  · rw [abs_of_nonneg (bend_nonneg s)]
    linarith [bend_le s]

open StatedClosed in
/-- The framed points of a column, seen in `F × ℝ`. -/
lemma tangentMap_heightIncl_columnEmbedding {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r δ : ℝ}
    (hψ : IsPositivePlaneChart o ψ) (hr : 0 < r) (h0 : 0 ≤ c - r) (h1 : c + r ≤ 1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : |δ * p 2| < 1 / 4) :
    tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F)
        (tangentMap (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ)) (fun q => columnEmbedding ψ c r (δ • q))
          ⟨p, vertical⟩) =
      ⟨column ((fun v => ψ (δ • v)) ∘ planePoint) c (r * δ) p,
        ((0 : EuclideanSpace ℝ (Fin 2)), r * δ)⟩ := by
  obtain ⟨hΦ, hd⟩ := isPositiveEmbedding_columnEmbedding hψ hr h0 h1
  have hpl : planePoint (δ • p) = δ • planePoint p := by
    ext i
    fin_cases i <;> simp [planePoint]
  have hsq : deriv squeeze (δ * p 2) = 1 := by
    have he : squeeze =ᶠ[𝓝 (δ * p 2)] id := eventually_of_mem
      ((isOpen_lt continuous_abs continuous_const).mem_nhds hp) fun x hx => squeeze_eq_self hx
    rw [he.deriv_eq, deriv_id]
  have hv : planePoint (δ • vertical) = 0 := by
    ext i
    fin_cases i <;> simp [planePoint, vertical]
  rw [tangentMap_heightIncl]
  refine Bundle.TotalSpace.ext (Prod.ext ?_ ?_) (heq_of_eq ?_)
  · show ψ (planePoint (δ • p)) = ψ (δ • planePoint p)
    rw [hpl]
  · show ((columnEmbedding ψ c r (δ • p)).2 : ℝ) = c + r * δ * p 2
    rw [coe_snd_columnEmbedding hr h0 h1, show (δ • p) 2 = δ * p 2 from rfl, squeeze_eq_self hp]
    ring
  · show mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ))
        (columnEmbedding ψ c r ∘ fun q : EuclideanSpace ℝ (Fin 3) => δ • q) p vertical =
      ((0 : EuclideanSpace ℝ (Fin 2)), r * δ)
    have hsm : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => δ • q)
        (δ • ContinuousLinearMap.id ℝ _) p := (hasFDerivAt_id p).const_smul δ
    rw [mfderiv_comp p (hΦ.2.1.mdifferentiableAt (by simp)) hsm.hasMFDerivAt.mdifferentiableAt,
      hsm.hasMFDerivAt.mfderiv]
    refine (hd (δ • p) (δ • vertical)).trans (Prod.ext ?_ ?_)
    · rw [hv]
      exact map_zero _
    · show r * deriv squeeze ((δ • p) 2) * (δ • vertical) 2 = r * δ
      rw [show (δ • p) 2 = δ * p 2 from rfl, hsq, show (δ • vertical) 2 = δ * vertical 2 from rfl]
      simp [vertical]

variable [T2Space F]

open StatedClosed in
/-- A ball in the thickening may be moved to a column over the interior: links that agree with the
local models in the ball are isotopic to links whose tangles agree with them in the column. -/
theorem exists_agreesInColumn {φ : EuclideanSpace ℝ (Fin 3) → F × openUnitInterval}
    {K : Set (TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval))}
    {S₀ : Set (EuclideanSpace ℝ (Fin 3))}
    {L₀ : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hφ : IsPositiveEmbedding (thickeningOrientation o) φ) (h₀ : AgreesWith φ K S₀ L₀) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) (K' : Set (FramedPoint F)),
      IsPositivePlaneChart o ψ ∧ IsColumn (ψ ∘ planePoint) modelBox c r K' ∧
      ∀ S L, AgreesWith φ K S L →
        (S = crossingModel ∨ S = smoothingModelA ∨ S = smoothingModelB ∨ S = unknotModel ∨
          S = ∅) →
        ∃ L' α, L.IsIsotopic L' ∧ α.toTangle.IsClosedLinkOf L' ∧
          AgreesInColumn (ψ ∘ planePoint) modelBox c r K' ∅ S ∅ α := by
  have hφfst : ∀ {φ : EuclideanSpace ℝ (Fin 3) → F × openUnitInterval},
      IsPositiveEmbedding (thickeningOrientation o) φ →
      ∀ p, (𝓡∂ 2).IsInteriorPoint (φ p).1 :=
    fun h p => isInteriorPoint_fst_of_isPositiveEmbedding h p
  have hcl : IsCompact (⋃ i, range (L₀.curve i)) := isCompact_iUnion fun i =>
    Periodic.compact_of_continuous (L₀.periodic_curve i) one_ne_zero
      (L₀.contMDiff_curve i).continuous
  obtain ⟨g, hg, hgK⟩ := exists_inward_family (I := (𝓡∂ 2).prod 𝓘(ℝ)) hcl
  have hint : ∀ {x : F × openUnitInterval},
      ((𝓡∂ 2).prod 𝓘(ℝ)).IsInteriorPoint x → (𝓡∂ 2).IsInteriorPoint x.1 := fun hx =>
    ((ModelWithCorners.interior_prod (I := 𝓡∂ 2) (J := 𝓘(ℝ)) (M := F)
      (N := openUnitInterval)).subset hx).1
  have hint' : ∀ {x : F × openUnitInterval},
      (𝓡∂ 2).IsInteriorPoint x.1 → ((𝓡∂ 2).prod 𝓘(ℝ)).IsInteriorPoint x := fun hx =>
    (ModelWithCorners.interior_prod (I := 𝓡∂ 2) (J := 𝓘(ℝ)) (M := F)
      (N := openUnitInterval)).superset ⟨hx, BoundarylessManifold.isInteriorPoint⟩
  have hφ₁ := hφ.comp_inwardFamily hg
  set φ₁ := g 1 ∘ φ with hφ₁def
  set x := φ₁ 0 with hx
  obtain ⟨ψ₀, hψ₀, hψ₀x⟩ := exists_isPositivePlaneChart (o := o) (hφfst hφ₁ 0)
  set c := (x.2 : ℝ) with hc
  obtain ⟨hc0, hc1⟩ : 0 < c ∧ c < 1 := x.2.2
  set r := min c (1 - c) with hr
  have hr0 : 0 < r := lt_min hc0 (sub_pos.2 hc1)
  have h0 : 0 ≤ c - r := sub_nonneg.2 (min_le_left _ _)
  have h1 : c + r ≤ 1 := by linarith [min_le_right c (1 - c)]
  have hΦ := (isPositiveEmbedding_columnEmbedding hψ₀ hr0 h0 h1).1
  have hΦ0 : φ₁ 0 = columnEmbedding ψ₀ c r 0 := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show x.1 = ψ₀ (planePoint 0)
      rw [planePoint_zero, hψ₀x]
    · rw [coe_snd_columnEmbedding hr0 h0 h1, PiLp.zero_apply, squeeze_eq_self (by simp)]
      simp [c, x]
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ, ⟨hΦδ, f, hf, hagree⟩, hδ, hδ'⟩ :=
    ((exists_isPinnedStep_agreesWith_chart hφ₁ hΦ hΦ0).and hev).exists
  set incl := tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F)
  set τ := tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) (g 1)
  set π := (fun v => ψ₀ (δ • v)) ∘ planePoint
  have hbox : ∀ {p : EuclideanSpace ℝ (Fin 3)}, p ∈ modelBox → |δ * p 2| < 1 / 4 := fun hp => by
    rw [abs_mul, abs_of_pos hδ]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hδ.le (hp 2).le) hδ'
  have hpush : ∀ S L, AgreesWith φ K S L →
      AgreesWith φ₁ (τ '' K) S
        (L.map (hg.contMDiff_apply 1) (hg.injective 1) (hg.immersed 1)) := fun S L h => by
    have := h.map_union (C := ∅) hφ.2.1 (hg.contMDiff_apply 1) (hg.injective 1) (by simp)
      (L' := L.map (hg.contMDiff_apply 1) (hg.injective 1) (hg.immersed 1))
      (by rw [FramedLink.support_map, union_empty])
    rwa [union_empty] at this
  refine ⟨fun v => ψ₀ (δ • v), c, r * δ, incl '' (f '' (τ '' K)),
    IsPositivePlaneChart.comp_smul hψ₀ hδ, ⟨mul_pos hr0 hδ, by nlinarith, by nlinarith, ?_⟩, ?_⟩
  · obtain ⟨L₁, -, hd, -⟩ := hagree _ _ _ (hpush S₀ L₀ h₀)
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ ⟨p, hp, he⟩
    refine Set.disjoint_left.1 hd ⟨k, hk, rfl⟩ ⟨p, hp, heightIncl_injective ?_⟩
    refine Eq.trans ?_ he
    exact congrArg Bundle.TotalSpace.proj
      (tangentMap_heightIncl_columnEmbedding hψ₀ hr0 h0 h1 (hbox hp))
  intro S L hL hS
  obtain ⟨L', hiso, hd, hsup⟩ := hagree _ _ _ (hpush S L hL)
  have hi : ∀ a ∈ L'.image, (𝓡∂ 2).IsInteriorPoint a.1 := by
    rintro _ ⟨a, ha, rfl⟩
    rw [hsup] at ha
    rcases ha with ⟨_, ⟨k, hk, rfl⟩, rfl⟩ | ⟨p, -, rfl⟩
    · rcases hf (τ k) with h | ⟨q, hq⟩
      · rw [h]
        have hk0 : k.proj ∈ L₀.image := ⟨k, h₀.2.symm ▸ .inl hk, rfl⟩
        obtain ⟨i, t, hit⟩ := FramedLink.mem_image.1 hk0
        exact hint (hgK 1 one_ne_zero _ (mem_iUnion.2 ⟨i, t, hit⟩))
      · rw [← hq]
        exact hφfst hφ₁ q
    · exact hφfst hΦδ p
  obtain ⟨α, hα⟩ := Tangle.exists_isClosedLinkOf_of_interior L' fun i t =>
    hi _ (L'.proj_band_mem_image i t)
  refine ⟨L', ⟨α, fun _ => 1⟩, ?_, hα, ?_, ?_⟩
  · refine .trans _ _ _ ?_ hiso.isIsotopic
    have hfam := FramedLink.isSmoothFamily_map L hg.contMDiff hg.injective hg.immersed
    exact .trans _ _ _ (FramedLink.isIsotopic_of_band_eq (L' := hfam.member 0) (Equiv.refl _)
      fun i => funext fun t => FramedLink.tangentMap_inwardFamily_zero hg _) hfam.isIsotopic
  · rw [hα.support_eq, hsup, image_union]
    refine congrArg _ ?_
    rw [localPiece, columnPiece, image_image]
    exact image_congr fun p hp => tangentMap_heightIncl_columnEmbedding hψ₀ hr0 h0 h1
      (hbox hp.2)
  · rw [StatedTangle.statedEnds_eq_empty hα.1]
    simp [columnEnds]

/-- A Kauffman triple of links in the thickening is isotopic to three links whose tangles form a
Kauffman triple of stated tangles. -/
theorem IsKauffmanTriple.exists_isStatedKauffmanTriple
    {L LA LB : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    (h : IsKauffmanTriple (thickeningOrientation o) L LA LB) :
    ∃ (L' LA' LB' : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval))
      (α αA αB : StatedTangle F), L.IsIsotopic L' ∧ LA.IsIsotopic LA' ∧ LB.IsIsotopic LB' ∧
      α.toTangle.IsClosedLinkOf L' ∧ αA.toTangle.IsClosedLinkOf LA' ∧
      αB.toTangle.IsClosedLinkOf LB' ∧ IsStatedKauffmanTriple o α αA αB := by
  obtain ⟨φ, K, hφ, h, hA, hB⟩ := h
  obtain ⟨ψ, c, r, K', hψ, hcol, hmove⟩ := exists_agreesInColumn hφ h
  obtain ⟨L', α, hi, hα, ha⟩ := hmove _ _ h (.inl rfl)
  obtain ⟨LA', αA, hiA, hαA, haA⟩ := hmove _ _ hA (.inr (.inl rfl))
  obtain ⟨LB', αB, hiB, hαB, haB⟩ := hmove _ _ hB (.inr (.inr (.inl rfl)))
  exact ⟨L', LA', LB', α, αA, αB, hi, hiA, hiB, hα, hαA, hαB,
    ψ, c, r, K', ∅, hψ, hcol, ha, haA, haB⟩

/-- A link with a trivial circle added is isotopic to one whose tangle has a trivial loop added. -/
theorem IsTrivialCircleExtension.exists_isStatedTrivialLoop
    {L L₁ : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    (h : IsTrivialCircleExtension (thickeningOrientation o) L L₁) :
    ∃ (L' L₁' : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)) (α α₁ : StatedTangle F),
      L.IsIsotopic L' ∧ L₁.IsIsotopic L₁' ∧ α.toTangle.IsClosedLinkOf L' ∧
      α₁.toTangle.IsClosedLinkOf L₁' ∧ IsStatedTrivialLoop o α α₁ := by
  obtain ⟨φ, hφ, h⟩ := h
  have h0 : AgreesWith φ L.support ∅ L := ⟨h.1, by simp [localPiece]⟩
  obtain ⟨ψ, c, r, K', hψ, hcol, hmove⟩ := exists_agreesInColumn hφ h
  obtain ⟨L', α, hi, hα, ha⟩ := hmove _ _ h0 (.inr (.inr (.inr (.inr rfl))))
  obtain ⟨L₁', α₁, hi₁, hα₁, ha₁⟩ := hmove _ _ h (.inr (.inr (.inr (.inl rfl))))
  have hK : α.support = K' := by simpa [columnPiece] using ha.1
  have hE : α.statedEnds = ∅ := StatedTangle.statedEnds_eq_empty hα.1
  refine ⟨L', L₁', α, α₁, hi, hi₁, hα, hα₁, ψ, c, r, hψ, ?_, ?_⟩
  · rwa [hK]
  · rwa [hK, hE]

end Canon.Skein

end
