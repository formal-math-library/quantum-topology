import Canon.Skein.Algebra.Stacking.Widening.Surjective
import Canon.Skein.Algebra.Stacking.Widening.CompressedCharts

noncomputable section

open Set Kauffman LaurentPolynomial
open scoped Manifold ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace StackingSurjective

section UnionData

variable {M : Type*} [TopologicalSpace M]

/-- The inclusion of the parameter space of the second link into that of the union. -/
def unionInr (K A : FramedLink M) (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂) :
    A.ι × Circle × unitInterval → (union K A h).ι × Circle × unitInterval :=
  fun x => ((Sum.inr x.1 : K.ι ⊕ A.ι), x.2)

/-- `unionInr` is injective. -/
theorem unionInr_injective (K A : FramedLink M)
    (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂) : Function.Injective (unionInr K A h) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ hab
  change ((Sum.inr a : K.ι ⊕ A.ι), x) = ((Sum.inr b : K.ι ⊕ A.ι), y) at hab
  rw [Prod.mk.injEq, Sum.inr.injEq] at hab
  obtain ⟨rfl, rfl⟩ := hab
  rfl

/-- The arc band of a component of the second link, read in the union. -/
theorem arcBand_union_inr (K A : FramedLink M) (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂)
    (k : A.ι) (a ℓ : ℝ) :
    (union K A h).arcBand (Sum.inr k) a ℓ = unionInr K A h '' A.arcBand k a ℓ := by
  ext ⟨j, θ, s⟩
  constructor
  · rintro ⟨hj, hθ⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = Sum.inr j' := ⟨k, hj⟩
    exact ⟨(j', θ, s), ⟨Sum.inr_injective hj, hθ⟩, rfl⟩
  · rintro ⟨⟨j', θ', s'⟩, ⟨hj, hθ⟩, he⟩
    have e1 : (Sum.inr j' : K.ι ⊕ A.ι) = j := congrArg Prod.fst he
    have e2 : θ' = θ := congrArg (fun p => p.2.1) he
    exact ⟨e1.symm.trans (congrArg Sum.inr hj), e2 ▸ hθ⟩

/-- The arc fibre of a component of the second link, read in the union. -/
theorem arcFibre_union_inr (K A : FramedLink M)
    (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂) (k : A.ι) (a : ℝ) :
    (union K A h).arcFibre (Sum.inr k) a = unionInr K A h '' A.arcFibre k a := by
  ext ⟨j, θ, s⟩
  constructor
  · rintro ⟨hj, hθ⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = Sum.inr j' := ⟨k, hj⟩
    exact ⟨(j', θ, s), ⟨Sum.inr_injective hj, hθ⟩, rfl⟩
  · rintro ⟨⟨j', θ', s'⟩, ⟨hj, hθ⟩, he⟩
    have e1 : (Sum.inr j' : K.ι ⊕ A.ι) = j := congrArg Prod.fst he
    have e2 : θ' = θ := congrArg (fun p => p.2.1) he
    exact ⟨e1.symm.trans (congrArg Sum.inr hj), e2 ▸ hθ⟩

/-- The fibre clause of the second link passes to the union, if the first link's ribbon misses
the chart. -/
theorem fibreClause_union (K A : FramedLink M) (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂)
    {β : C(SkeinCube, M)} (hK : Disjoint (range β) K.ribbon)
    {S₁ E₁ E₁' S₂ E₂ E₂' : Set SkeinCube}
    (hA : FibreClause A.ribbonMap A.bands β S₁ E₁ E₁' S₂ E₂ E₂') :
    FibreClause (union K A h).ribbonMap (union K A h).bands β S₁ E₁ E₁' S₂ E₂ E₂' := by
  obtain ⟨b₁, ⟨k₁, a₁, ℓ₁, hℓ₁, hℓ₁', rfl⟩, b₂, ⟨k₂, a₂, ℓ₂, hℓ₂, hℓ₂', rfl⟩, hd, hpre, h1, h2⟩ :=
    hA
  have himg : ∀ X, (union K A h).ribbonMap '' (unionInr K A h '' X) = A.ribbonMap '' X :=
    fun X => by
      rw [image_image]
      rfl
  have hband : ∀ {b : Set _ × Set _ × Set _} {S E E' : Set SkeinCube},
      BandOnto A.ribbonMap β b S E E' →
        BandOnto (union K A h).ribbonMap β
          (unionInr K A h '' b.1, unionInr K A h '' b.2.1, unionInr K A h '' b.2.2) S E E' := by
    intro b S E E' hb
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨by rw [himg, hb1], ?_⟩
    rcases hb2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨by rw [himg, hx], by rw [himg, hy]⟩
    · exact Or.inr ⟨by rw [himg, hx], by rw [himg, hy]⟩
  refine ⟨_, ⟨Sum.inr k₁, a₁, ℓ₁, hℓ₁, hℓ₁', rfl⟩, _, ⟨Sum.inr k₂, a₂, ℓ₂, hℓ₂, hℓ₂', rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · simp only [arcBand_union_inr]
    exact (disjoint_image_iff (unionInr_injective K A h)).2 hd
  · simp only [arcBand_union_inr]
    rw [← image_union]
    ext ⟨j, θ, s⟩
    constructor
    · intro hx
      cases j with
      | inl k =>
        exact absurd ⟨k, θ, s, rfl⟩ (disjoint_left.1 hK hx)
      | inr k =>
        refine ⟨(k, θ, s), ?_, rfl⟩
        change A.ribbonMap (k, θ, s) ∈ range β at hx
        rw [← hpre]
        exact hx
    · rintro ⟨⟨k, θ', s'⟩, hy, he⟩
      rw [← he]
      rw [← hpre] at hy
      exact hy
  · simp only [arcBand_union_inr, arcFibre_union_inr]
    exact hband h1
  · simp only [arcBand_union_inr, arcFibre_union_inr]
    exact hband h2

/-- The data of a crossing relation through `β` pass to the unions with a link `K` whose ribbon
misses the chart (`K` first). -/
theorem crossingData_union (K A A₀ A₁ : FramedLink M)
    (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂)
    (h₀ : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A₀.toFun k₂ x₂)
    (h₁ : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A₁.toFun k₂ x₂) {β : C(SkeinCube, M)}
    (hK : Disjoint (range β) K.ribbon) (e₀ : A₀.ribbon \ range β = A.ribbon \ range β)
    (e₁ : A₁.ribbon \ range β = A.ribbon \ range β) (hx : β ⁻¹' A.ribbon = crossingRibbon)
    (ha : β ⁻¹' A₀.ribbon = aSmoothingRibbon) (hb : β ⁻¹' A₁.ribbon = bSmoothingRibbon)
    (hf : IsFibredTriple β A A₀ A₁) :
    (union K A₀ h₀).ribbon \ range β = (union K A h).ribbon \ range β ∧
      (union K A₁ h₁).ribbon \ range β = (union K A h).ribbon \ range β ∧
      β ⁻¹' (union K A h).ribbon = crossingRibbon ∧
      β ⁻¹' (union K A₀ h₀).ribbon = aSmoothingRibbon ∧
      β ⁻¹' (union K A₁ h₁).ribbon = bSmoothingRibbon ∧
      IsFibredTriple β (union K A h) (union K A₀ h₀) (union K A₁ h₁) := by
  have hKβ : β ⁻¹' K.ribbon = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx => disjoint_left.1 hK ⟨x, rfl⟩ hx
  refine ⟨?_, ?_, ?_, ?_, ?_, fibreClause_union K A h hK hf.1,
    fibreClause_union K A₀ h₀ hK hf.2.1, fibreClause_union K A₁ h₁ hK hf.2.2⟩
  · rw [ribbon_union, ribbon_union, union_sdiff_distrib, union_sdiff_distrib, e₀]
  · rw [ribbon_union, ribbon_union, union_sdiff_distrib, union_sdiff_distrib, e₁]
  · rw [ribbon_union, preimage_union, hKβ, empty_union, hx]
  · rw [ribbon_union, preimage_union, hKβ, empty_union, ha]
  · rw [ribbon_union, preimage_union, hKβ, empty_union, hb]

/-- The data of an unknot relation through `β` pass to the unions with a link `K` whose ribbon
misses the chart (`K` first). -/
theorem unknotData_union (K A A' : FramedLink M)
    (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂)
    (h' : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A'.toFun k₂ x₂) {β : C(SkeinCube, M)}
    (hK : Disjoint (range β) K.ribbon) (hd : Disjoint (range β) A.ribbon)
    (hL : A'.ribbon = A.ribbon ∪ β '' unknotRibbon) :
    Disjoint (range β) (union K A h).ribbon ∧
      (union K A' h').ribbon = (union K A h).ribbon ∪ β '' unknotRibbon := by
  rw [ribbon_union, ribbon_union, hL]
  exact ⟨disjoint_union_right.2 ⟨hK, hd⟩, (union_assoc _ _ _).symm⟩

/-- The inclusion of the parameter space of the first link into that of the union. -/
def unionInl (K A : FramedLink M) (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂) :
    K.ι × Circle × unitInterval → (union K A h).ι × Circle × unitInterval :=
  fun x => ((Sum.inl x.1 : K.ι ⊕ A.ι), x.2)

/-- `unionInl` is injective. -/
theorem unionInl_injective (K A : FramedLink M)
    (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂) : Function.Injective (unionInl K A h) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ hab
  change ((Sum.inl a : K.ι ⊕ A.ι), x) = ((Sum.inl b : K.ι ⊕ A.ι), y) at hab
  rw [Prod.mk.injEq, Sum.inl.injEq] at hab
  obtain ⟨rfl, rfl⟩ := hab
  rfl

/-- The arc band of a component of the first link, read in the union. -/
theorem arcBand_union_inl (K A : FramedLink M) (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂)
    (k : K.ι) (a ℓ : ℝ) :
    (union K A h).arcBand (Sum.inl k) a ℓ = unionInl K A h '' K.arcBand k a ℓ := by
  ext ⟨j, θ, s⟩
  constructor
  · rintro ⟨hj, hθ⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = Sum.inl j' := ⟨k, hj⟩
    exact ⟨(j', θ, s), ⟨Sum.inl_injective hj, hθ⟩, rfl⟩
  · rintro ⟨⟨j', θ', s'⟩, ⟨hj, hθ⟩, he⟩
    have e1 : (Sum.inl j' : K.ι ⊕ A.ι) = j := congrArg Prod.fst he
    have e2 : θ' = θ := congrArg (fun p => p.2.1) he
    exact ⟨e1.symm.trans (congrArg Sum.inl hj), e2 ▸ hθ⟩

/-- The arc fibre of a component of the first link, read in the union. -/
theorem arcFibre_union_inl (K A : FramedLink M)
    (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂) (k : K.ι) (a : ℝ) :
    (union K A h).arcFibre (Sum.inl k) a = unionInl K A h '' K.arcFibre k a := by
  ext ⟨j, θ, s⟩
  constructor
  · rintro ⟨hj, hθ⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = Sum.inl j' := ⟨k, hj⟩
    exact ⟨(j', θ, s), ⟨Sum.inl_injective hj, hθ⟩, rfl⟩
  · rintro ⟨⟨j', θ', s'⟩, ⟨hj, hθ⟩, he⟩
    have e1 : (Sum.inl j' : K.ι ⊕ A.ι) = j := congrArg Prod.fst he
    have e2 : θ' = θ := congrArg (fun p => p.2.1) he
    exact ⟨e1.symm.trans (congrArg Sum.inl hj), e2 ▸ hθ⟩

/-- The fibre clause of the first link passes to the union, if the second link's ribbon misses
the chart. -/
theorem fibreClause_union_left (K A : FramedLink M)
    (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂)
    {β : C(SkeinCube, M)} (hA : Disjoint (range β) A.ribbon)
    {S₁ E₁ E₁' S₂ E₂ E₂' : Set SkeinCube}
    (hK : FibreClause K.ribbonMap K.bands β S₁ E₁ E₁' S₂ E₂ E₂') :
    FibreClause (union K A h).ribbonMap (union K A h).bands β S₁ E₁ E₁' S₂ E₂ E₂' := by
  obtain ⟨b₁, ⟨k₁, a₁, ℓ₁, hℓ₁, hℓ₁', rfl⟩, b₂, ⟨k₂, a₂, ℓ₂, hℓ₂, hℓ₂', rfl⟩, hd, hpre, h1, h2⟩ :=
    hK
  have himg : ∀ X, (union K A h).ribbonMap '' (unionInl K A h '' X) = K.ribbonMap '' X :=
    fun X => by
      rw [image_image]
      rfl
  have hband : ∀ {b : Set _ × Set _ × Set _} {S E E' : Set SkeinCube},
      BandOnto K.ribbonMap β b S E E' →
        BandOnto (union K A h).ribbonMap β
          (unionInl K A h '' b.1, unionInl K A h '' b.2.1, unionInl K A h '' b.2.2) S E E' := by
    intro b S E E' hb
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨by rw [himg, hb1], ?_⟩
    rcases hb2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨by rw [himg, hx], by rw [himg, hy]⟩
    · exact Or.inr ⟨by rw [himg, hx], by rw [himg, hy]⟩
  refine ⟨_, ⟨Sum.inl k₁, a₁, ℓ₁, hℓ₁, hℓ₁', rfl⟩, _, ⟨Sum.inl k₂, a₂, ℓ₂, hℓ₂, hℓ₂', rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · simp only [arcBand_union_inl]
    exact (disjoint_image_iff (unionInl_injective K A h)).2 hd
  · simp only [arcBand_union_inl]
    rw [← image_union]
    ext ⟨j, θ, s⟩
    constructor
    · intro hx
      cases j with
      | inl k =>
        refine ⟨(k, θ, s), ?_, rfl⟩
        change K.ribbonMap (k, θ, s) ∈ range β at hx
        rw [← hpre]
        exact hx
      | inr k =>
        exact absurd ⟨k, θ, s, rfl⟩ (disjoint_left.1 hA hx)
    · rintro ⟨⟨k, θ', s'⟩, hy, he⟩
      rw [← he]
      rw [← hpre] at hy
      exact hy
  · simp only [arcBand_union_inl, arcFibre_union_inl]
    exact hband h1
  · simp only [arcBand_union_inl, arcFibre_union_inl]
    exact hband h2

/-- The data of a crossing relation through `β` pass to the unions with a link `A` whose ribbon
misses the chart (`A` second). -/
theorem crossingData_union_left (K K₀ K₁ A : FramedLink M)
    (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂)
    (h₀ : ∀ k₁ x₁ k₂ x₂, K₀.toFun k₁ x₁ ≠ A.toFun k₂ x₂)
    (h₁ : ∀ k₁ x₁ k₂ x₂, K₁.toFun k₁ x₁ ≠ A.toFun k₂ x₂) {β : C(SkeinCube, M)}
    (hA : Disjoint (range β) A.ribbon) (e₀ : K₀.ribbon \ range β = K.ribbon \ range β)
    (e₁ : K₁.ribbon \ range β = K.ribbon \ range β) (hx : β ⁻¹' K.ribbon = crossingRibbon)
    (ha : β ⁻¹' K₀.ribbon = aSmoothingRibbon) (hb : β ⁻¹' K₁.ribbon = bSmoothingRibbon)
    (hf : IsFibredTriple β K K₀ K₁) :
    (union K₀ A h₀).ribbon \ range β = (union K A h).ribbon \ range β ∧
      (union K₁ A h₁).ribbon \ range β = (union K A h).ribbon \ range β ∧
      β ⁻¹' (union K A h).ribbon = crossingRibbon ∧
      β ⁻¹' (union K₀ A h₀).ribbon = aSmoothingRibbon ∧
      β ⁻¹' (union K₁ A h₁).ribbon = bSmoothingRibbon ∧
      IsFibredTriple β (union K A h) (union K₀ A h₀) (union K₁ A h₁) := by
  have hAβ : β ⁻¹' A.ribbon = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx => disjoint_left.1 hA ⟨x, rfl⟩ hx
  refine ⟨?_, ?_, ?_, ?_, ?_, fibreClause_union_left K A h hA hf.1,
    fibreClause_union_left K₀ A h₀ hA hf.2.1, fibreClause_union_left K₁ A h₁ hA hf.2.2⟩
  · rw [ribbon_union, ribbon_union, union_sdiff_distrib, union_sdiff_distrib, e₀]
  · rw [ribbon_union, ribbon_union, union_sdiff_distrib, union_sdiff_distrib, e₁]
  · rw [ribbon_union, preimage_union, hAβ, union_empty, hx]
  · rw [ribbon_union, preimage_union, hAβ, union_empty, ha]
  · rw [ribbon_union, preimage_union, hAβ, union_empty, hb]

/-- The data of an unknot relation through `β` pass to the unions with a link `A` whose ribbon
misses the chart (`A` second). -/
theorem unknotData_union_left (K K' A : FramedLink M)
    (h : ∀ k₁ x₁ k₂ x₂, K.toFun k₁ x₁ ≠ A.toFun k₂ x₂)
    (h' : ∀ k₁ x₁ k₂ x₂, K'.toFun k₁ x₁ ≠ A.toFun k₂ x₂) {β : C(SkeinCube, M)}
    (hA : Disjoint (range β) A.ribbon) (hd : Disjoint (range β) K.ribbon)
    (hL : K'.ribbon = K.ribbon ∪ β '' unknotRibbon) :
    Disjoint (range β) (union K A h).ribbon ∧
      (union K' A h').ribbon = (union K A h).ribbon ∪ β '' unknotRibbon := by
  rw [ribbon_union, ribbon_union, hL]
  refine ⟨disjoint_union_right.2 ⟨hd, hA⟩, ?_⟩
  rw [union_assoc, union_comm (β '' unknotRibbon), ← union_assoc]

end UnionData

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IF : ModelWithCorners ℝ E H}
  (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold IF ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]

/-- A framed link compressed into `F × (0,1)`. -/
def upLink (L : FramedLink (F × 𝕀)) : FramedLink (F × 𝕀) :=
  mapInj (compress F 1 (by norm_num) le_rfl) (compress_injective F 1 (by norm_num) le_rfl) L

/-- A framed link compressed into `F × (-1,0)`. -/
def downLink (N : FramedLink (F × 𝕀)) : FramedLink (F × 𝕀) :=
  mapInj (compress F (-1) le_rfl (by norm_num)) (compress_injective F (-1) le_rfl (by norm_num)) N

omit [SecondCountableTopology F] in
/-- A link compressed upward and a link compressed downward have disjoint thickenings. -/
theorem upLink_downLink_ne (L N : FramedLink (F × 𝕀)) :
    ∀ k₁ x₁ k₂ x₂, (upLink F L).toFun k₁ x₁ ≠ (downLink F N).toFun k₂ x₂ := by
  intro k₁ x₁ k₂ x₂ he
  have h2 := congrArg (fun p : F × 𝕀 => ((p.2 : 𝕀) : ℝ)) he
  change (((L.toFun k₁ x₁).2 : ℝ) + 1) / 2 = (((N.toFun k₂ x₂).2 : ℝ) + -1) / 2 at h2
  linarith [(L.toFun k₁ x₁).2.2.1, (N.toFun k₂ x₂).2.2.2]

omit [SecondCountableTopology F] in
/-- The ribbon of a link compressed upward misses every chart compressed downward. -/
theorem disjoint_range_downChart_upLink (β : C(SkeinCube, F × 𝕀)) (L : FramedLink (F × 𝕀)) :
    Disjoint (range ((compress F (-1) le_rfl (by norm_num)).comp β)) (upLink F L).ribbon := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, rfl⟩ ⟨k, θ, s, he⟩
  have h2 := congrArg (fun p : F × 𝕀 => ((p.2 : 𝕀) : ℝ)) he
  change (((L.toFun k (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩)).2 : ℝ) + 1) / 2 =
    (((β q).2 : ℝ) + -1) / 2 at h2
  linarith [(L.toFun k (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩)).2.2.1,
    (β q).2.2.2]

/-- Left stacking by `L` carries a crossing relation `N - A N₀ - A⁻¹ N_∞` of `K(F × (-1,1))`
through an oriented cube chart `β` to a crossing relation
`[c₊ L ∪ c₋ N] - A [c₊ L ∪ c₋ N₀] - A⁻¹ [c₊ L ∪ c₋ N_∞]`, through the oriented chart `c₋ ∘ β`. -/
theorem stack_crossing_mem_skeinRelations
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (L : FramedLink (F × 𝕀))
    {β : C(SkeinCube, F × 𝕀)} (hβ : β ∈ SkeinCube.orientedCharts o)
    {N N₀ N₁ : FramedLink (F × 𝕀)} (e₀ : N₀.ribbon \ range β = N.ribbon \ range β)
    (e₁ : N₁.ribbon \ range β = N.ribbon \ range β) (hx : β ⁻¹' N.ribbon = crossingRibbon)
    (ha : β ⁻¹' N₀.ribbon = aSmoothingRibbon) (hb : β ⁻¹' N₁.ribbon = bSmoothingRibbon)
    (hf : IsFibredTriple β N N₀ N₁) :
    Finsupp.single (Quot.mk _ (union (upLink F L) (downLink F N) (upLink_downLink_ne F L N))) 1 -
      Finsupp.single
        (Quot.mk _ (union (upLink F L) (downLink F N₀) (upLink_downLink_ne F L N₀))) (T 1) -
      Finsupp.single
        (Quot.mk _ (union (upLink F L) (downLink F N₁) (upLink_downLink_ne F L N₁))) (T (-1)) ∈
      skeinRelations (F × 𝕀) o := by
  obtain ⟨e₀', e₁', hx', ha', hb'⟩ :=
    crossingData_mapInj (compress F (-1) le_rfl (by norm_num))
      (compress_injective F (-1) le_rfl (by norm_num)) e₀ e₁ hx ha hb
  obtain ⟨e₀'', e₁'', hx'', ha'', hb'', hf''⟩ :=
    crossingData_union (upLink F L) (downLink F N) (downLink F N₀) (downLink F N₁)
      (upLink_downLink_ne F L N) (upLink_downLink_ne F L N₀) (upLink_downLink_ne F L N₁)
      (disjoint_range_downChart_upLink F β L) e₀' e₁' hx' ha' hb'
      (isFibredTriple_mapInj _ _ hf)
  exact Or.inl ⟨_, compress_mem_orientedCharts F (-1) le_rfl (by norm_num) o hβ, _, _, _,
    e₀'', e₁'', hx'', ha'', hb'', hf'', rfl⟩

/-- Left stacking by `L` carries an unknot relation `N' + (A² + A⁻²) N` of `K(F × (-1,1))`
through an oriented cube chart `β` to the unknot relation
`[c₊ L ∪ c₋ N'] + (A² + A⁻²) [c₊ L ∪ c₋ N]`, through the oriented chart `c₋ ∘ β`. -/
theorem stack_unknot_mem_skeinRelations
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (L : FramedLink (F × 𝕀))
    {β : C(SkeinCube, F × 𝕀)} (hβ : β ∈ SkeinCube.orientedCharts o)
    {N N' : FramedLink (F × 𝕀)} (hd : Disjoint (range β) N.ribbon)
    (hL : N'.ribbon = N.ribbon ∪ β '' unknotRibbon) :
    Finsupp.single (Quot.mk _ (union (upLink F L) (downLink F N') (upLink_downLink_ne F L N'))) 1 +
      Finsupp.single (Quot.mk _ (union (upLink F L) (downLink F N) (upLink_downLink_ne F L N)))
        (T 2 + T (-2)) ∈ skeinRelations (F × 𝕀) o := by
  obtain ⟨hd', hL'⟩ :=
    unknotData_mapInj (compress F (-1) le_rfl (by norm_num))
      (compress_injective F (-1) le_rfl (by norm_num)) hd hL
  obtain ⟨hd'', hL''⟩ :=
    unknotData_union (upLink F L) (downLink F N) (downLink F N') (upLink_downLink_ne F L N)
      (upLink_downLink_ne F L N') (disjoint_range_downChart_upLink F β L) hd' hL'
  exact Or.inr ⟨_, compress_mem_orientedCharts F (-1) le_rfl (by norm_num) o hβ, _, _,
    hd'', hL'', rfl⟩

omit [SecondCountableTopology F] in
/-- The ribbon of a link compressed downward misses every chart compressed upward. -/
theorem disjoint_range_upChart_downLink (β : C(SkeinCube, F × 𝕀)) (N : FramedLink (F × 𝕀)) :
    Disjoint (range ((compress F 1 (by norm_num) le_rfl).comp β)) (downLink F N).ribbon := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, rfl⟩ ⟨k, θ, s, he⟩
  have h2 := congrArg (fun p : F × 𝕀 => ((p.2 : 𝕀) : ℝ)) he
  change (((N.toFun k (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩)).2 : ℝ) + -1) / 2 =
    (((β q).2 : ℝ) + 1) / 2 at h2
  linarith [(N.toFun k (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩)).2.2.2,
    (β q).2.2.1]

/-- Right stacking by `N` carries a crossing relation `L - A L₀ - A⁻¹ L_∞` of `K(F × (-1,1))`
through an oriented cube chart `β` to a crossing relation
`[c₊ L ∪ c₋ N] - A [c₊ L₀ ∪ c₋ N] - A⁻¹ [c₊ L_∞ ∪ c₋ N]`, through the oriented chart `c₊ ∘ β`. -/
theorem stack_crossing_mem_skeinRelations_left
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (N : FramedLink (F × 𝕀))
    {β : C(SkeinCube, F × 𝕀)} (hβ : β ∈ SkeinCube.orientedCharts o)
    {L L₀ L₁ : FramedLink (F × 𝕀)} (e₀ : L₀.ribbon \ range β = L.ribbon \ range β)
    (e₁ : L₁.ribbon \ range β = L.ribbon \ range β) (hx : β ⁻¹' L.ribbon = crossingRibbon)
    (ha : β ⁻¹' L₀.ribbon = aSmoothingRibbon) (hb : β ⁻¹' L₁.ribbon = bSmoothingRibbon)
    (hf : IsFibredTriple β L L₀ L₁) :
    Finsupp.single (Quot.mk _ (union (upLink F L) (downLink F N) (upLink_downLink_ne F L N))) 1 -
      Finsupp.single
        (Quot.mk _ (union (upLink F L₀) (downLink F N) (upLink_downLink_ne F L₀ N))) (T 1) -
      Finsupp.single
        (Quot.mk _ (union (upLink F L₁) (downLink F N) (upLink_downLink_ne F L₁ N))) (T (-1)) ∈
      skeinRelations (F × 𝕀) o := by
  obtain ⟨e₀', e₁', hx', ha', hb'⟩ :=
    crossingData_mapInj (compress F 1 (by norm_num) le_rfl)
      (compress_injective F 1 (by norm_num) le_rfl) e₀ e₁ hx ha hb
  obtain ⟨e₀'', e₁'', hx'', ha'', hb'', hf''⟩ :=
    crossingData_union_left (upLink F L) (upLink F L₀) (upLink F L₁) (downLink F N)
      (upLink_downLink_ne F L N) (upLink_downLink_ne F L₀ N) (upLink_downLink_ne F L₁ N)
      (disjoint_range_upChart_downLink F β N) e₀' e₁' hx' ha' hb'
      (isFibredTriple_mapInj _ _ hf)
  exact Or.inl ⟨_, compress_mem_orientedCharts F 1 (by norm_num) le_rfl o hβ, _, _, _,
    e₀'', e₁'', hx'', ha'', hb'', hf'', rfl⟩

/-- Right stacking by `N` carries an unknot relation `L' + (A² + A⁻²) L` of `K(F × (-1,1))`
through an oriented cube chart `β` to the unknot relation
`[c₊ L' ∪ c₋ N] + (A² + A⁻²) [c₊ L ∪ c₋ N]`, through the oriented chart `c₊ ∘ β`. -/
theorem stack_unknot_mem_skeinRelations_left
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (N : FramedLink (F × 𝕀))
    {β : C(SkeinCube, F × 𝕀)} (hβ : β ∈ SkeinCube.orientedCharts o)
    {L L' : FramedLink (F × 𝕀)} (hd : Disjoint (range β) L.ribbon)
    (hL : L'.ribbon = L.ribbon ∪ β '' unknotRibbon) :
    Finsupp.single (Quot.mk _ (union (upLink F L') (downLink F N) (upLink_downLink_ne F L' N))) 1 +
      Finsupp.single (Quot.mk _ (union (upLink F L) (downLink F N) (upLink_downLink_ne F L N)))
        (T 2 + T (-2)) ∈ skeinRelations (F × 𝕀) o := by
  obtain ⟨hd', hL'⟩ :=
    unknotData_mapInj (compress F 1 (by norm_num) le_rfl)
      (compress_injective F 1 (by norm_num) le_rfl) hd hL
  obtain ⟨hd'', hL''⟩ :=
    unknotData_union_left (upLink F L) (upLink F L') (downLink F N) (upLink_downLink_ne F L N)
      (upLink_downLink_ne F L' N) (disjoint_range_upChart_downLink F β N) hd' hL'
  exact Or.inr ⟨_, compress_mem_orientedCharts F 1 (by norm_num) le_rfl o hβ, _, _,
    hd'', hL'', rfl⟩

end StackingSurjective
