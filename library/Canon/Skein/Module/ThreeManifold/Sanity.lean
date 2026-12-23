import Canon.Skein.Module.ThreeManifold

noncomputable section

open Set LaurentPolynomial Kauffman Topology Filter
open scoped Manifold Polynomial ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace SkeinModuleThreeManifoldSanity

section Helpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)

theorem ribbon_empty {M : Type*} [TopologicalSpace M] : (FramedLink.empty M).ribbon = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨k, _⟩ => by cases k

theorem crossing {R : Type*} [CommRing R] (A : Rˣ) {β : C(SkeinCube, M)}
    (hβ : β ∈ SkeinCube.orientedCharts o) {L L₀ L₁ : FramedLink M}
    (h₀ : L₀.ribbon \ range β = L.ribbon \ range β) (h₁ : L₁.ribbon \ range β = L.ribbon \ range β)
    (hc : β ⁻¹' L.ribbon = crossingRibbon) (ha : β ⁻¹' L₀.ribbon = aSmoothingRibbon)
    (hb : β ⁻¹' L₁.ribbon = bSmoothingRibbon) (hf : IsFibredTriple β L L₀ L₁) :
    (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1) : skeinModule M o R A) =
      (A : R) • Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L₀) 1) +
        ((A⁻¹ : Rˣ) : R) • Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L₁) 1) := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.eq, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, ← sub_sub]
  refine Submodule.subset_span ⟨_, Or.inl ⟨β, hβ, L, L₀, L₁, h₀, h₁, hc, ha, hb, hf, rfl⟩, ?_⟩
  simp only [Finsupp.mapRange_sub', Finsupp.mapRange_single, map_one, eval₂_T, zpow_one,
    zpow_neg_one]

theorem union_unknot {R : Type*} [CommRing R] (A : Rˣ) {β : C(SkeinCube, M)}
    (hβ : β ∈ SkeinCube.orientedCharts o)
    {L L' : FramedLink M} (hL : Disjoint (range β) L.ribbon)
    (hL' : L'.ribbon = L.ribbon ∪ β '' unknotRibbon) :
    (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L') 1) : skeinModule M o R A) =
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.single_neg, sub_neg_eq_add]
  refine Submodule.subset_span ⟨_, Or.inr ⟨β, hβ, L, L', hL, hL', rfl⟩, ?_⟩
  simp only [Finsupp.mapRange_add', Finsupp.mapRange_single, map_one, map_add, eval₂_T,
    zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]

theorem unitT_val (R : Type*) [CommRing R] :
    (((isUnit_T 1).unit : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = T 1 :=
  IsUnit.unit_spec _

theorem unitT_inv_val (R : Type*) [CommRing R] :
    ((((isUnit_T 1).unit : (R[T;T⁻¹])ˣ)⁻¹ : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = T (-1) :=
  Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero])

theorem parallelCopy_one (j : Fin 1) (p : Circle × unitInterval × unitInterval) :
    FramedLink.parallelCopy 1 j p = p := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
  norm_num [FramedLink.parallelCopy]

theorem isotopic_cable_one {M : Type*} [TopologicalSpace M] (L : FramedLink M) :
    FramedLink.Isotopic (L.cable fun _ => 1) L := by
  refine ⟨ContinuousMap.id M, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl M, rfl⟩, ?_⟩
  rw [ContinuousMap.coe_id, image_id]
  ext x
  constructor
  · rintro ⟨⟨k, j⟩, θ, s, rfl⟩
    exact ⟨k, θ, s, (congrArg (L.toFun k) (parallelCopy_one j _)).symm⟩
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨⟨k, 0⟩, θ, s, congrArg (L.toFun k) (parallelCopy_one 0 _)⟩

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {IF : ModelWithCorners ℝ E' H'}
  (F : Type*) [TopologicalSpace F] [ChartedSpace H' F] [IsManifold IF ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E' = 2)]
  (oF : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀))

theorem of_eq_ofSkeinModule (R : Type*) [CommRing R] (A : Rˣ) (L : FramedLink (F × 𝕀)) :
    SkeinAlgebra.of F oF R A L = SkeinAlgebra.ofSkeinModule F oF R A
      (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)) := by
  simp only [SkeinAlgebra.ofSkeinModule, Submodule.liftQ_apply, LinearMap.comp_apply,
    Finsupp.linearCombination_single, one_smul, AlgHom.toLinearMap_apply]
  rfl

theorem of_crossing (R : Type*) [CommRing R] (A : Rˣ) {β : C(SkeinCube, F × 𝕀)}
    (hβ : β ∈ SkeinCube.orientedCharts oF) {L L₀ L₁ : FramedLink (F × 𝕀)}
    (h₀ : L₀.ribbon \ range β = L.ribbon \ range β) (h₁ : L₁.ribbon \ range β = L.ribbon \ range β)
    (hc : β ⁻¹' L.ribbon = crossingRibbon) (ha : β ⁻¹' L₀.ribbon = aSmoothingRibbon)
    (hb : β ⁻¹' L₁.ribbon = bSmoothingRibbon) (hf : IsFibredTriple β L L₀ L₁) :
    SkeinAlgebra.of F oF R A L =
      (A : R) • SkeinAlgebra.of F oF R A L₀ + ((A⁻¹ : Rˣ) : R) • SkeinAlgebra.of F oF R A L₁ := by
  rw [of_eq_ofSkeinModule, of_eq_ofSkeinModule, of_eq_ofSkeinModule,
    crossing oF A hβ h₀ h₁ hc ha hb hf, map_add, map_smul, map_smul]

end Helpers

section Coefficients

local notation "⟪" L "⟫" => Submodule.Quotient.mk (Finsupp.single (Quot.mk FramedLink.Isotopic L) 1)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)
  {β : C(SkeinCube, M)} (hβ : β ∈ SkeinCube.orientedCharts o)
include hβ

theorem ratFuncSkeinModule_crossing {L L₀ L₁ : FramedLink M}
    (h₀ : L₀.ribbon \ range β = L.ribbon \ range β) (h₁ : L₁.ribbon \ range β = L.ribbon \ range β)
    (hc : β ⁻¹' L.ribbon = crossingRibbon) (ha : β ⁻¹' L₀.ribbon = aSmoothingRibbon)
    (hb : β ⁻¹' L₁.ribbon = bSmoothingRibbon) (hf : IsFibredTriple β L L₀ L₁) :
    (⟪L⟫ : ratFuncSkeinModule M o) = (RatFunc.X : RatFunc ℚ) • (⟪L₀⟫ : ratFuncSkeinModule M o) +
      (RatFunc.X : RatFunc ℚ)⁻¹ • (⟪L₁⟫ : ratFuncSkeinModule M o) := by
  rw [crossing o _ hβ h₀ h₁ hc ha hb hf]
  simp only [ratFuncParameter, Units.val_inv_eq_inv_val, Units.val_mk0]

theorem ratFuncSkeinModule_union_unknot {L L' : FramedLink M} (hL : Disjoint (range β) L.ribbon)
    (hL' : L'.ribbon = L.ribbon ∪ β '' unknotRibbon) :
    (⟪L'⟫ : ratFuncSkeinModule M o) =
      (-((RatFunc.X : RatFunc ℚ) ^ 2 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2)) •
        (⟪L⟫ : ratFuncSkeinModule M o) := by
  rw [union_unknot o _ hβ hL hL']
  simp only [ratFuncParameter, Units.val_inv_eq_inv_val, Units.val_mk0]

theorem rationalSkeinModule_crossing {L L₀ L₁ : FramedLink M}
    (h₀ : L₀.ribbon \ range β = L.ribbon \ range β) (h₁ : L₁.ribbon \ range β = L.ribbon \ range β)
    (hc : β ⁻¹' L.ribbon = crossingRibbon) (ha : β ⁻¹' L₀.ribbon = aSmoothingRibbon)
    (hb : β ⁻¹' L₁.ribbon = bSmoothingRibbon) (hf : IsFibredTriple β L L₀ L₁) :
    (⟪L⟫ : rationalSkeinModule M o) = (T 1 : ℚ[T;T⁻¹]) • (⟪L₀⟫ : rationalSkeinModule M o) +
      (T (-1) : ℚ[T;T⁻¹]) • (⟪L₁⟫ : rationalSkeinModule M o) := by
  rw [crossing o _ hβ h₀ h₁ hc ha hb hf, unitT_val, unitT_inv_val]

theorem rationalSkeinModule_union_unknot {L L' : FramedLink M}
    (hL : Disjoint (range β) L.ribbon) (hL' : L'.ribbon = L.ribbon ∪ β '' unknotRibbon) :
    (⟪L'⟫ : rationalSkeinModule M o) =
      (-(T 2 + T (-2)) : ℚ[T;T⁻¹]) • (⟪L⟫ : rationalSkeinModule M o) := by
  rw [union_unknot o _ hβ hL hL', unitT_val, unitT_inv_val, T_pow, T_pow]
  norm_num

end Coefficients

theorem ratFuncSkeinAlgebra_crossing {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {IF : ModelWithCorners ℝ E' H'}
    (F : Type*) [TopologicalSpace F] [ChartedSpace H' F] [IsManifold IF ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E' = 2)]
    (oF : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀))
    {β : C(SkeinCube, F × 𝕀)} (hβ : β ∈ SkeinCube.orientedCharts oF)
    {L L₀ L₁ : FramedLink (F × 𝕀)}
    (h₀ : L₀.ribbon \ range β = L.ribbon \ range β) (h₁ : L₁.ribbon \ range β = L.ribbon \ range β)
    (hc : β ⁻¹' L.ribbon = crossingRibbon) (ha : β ⁻¹' L₀.ribbon = aSmoothingRibbon)
    (hb : β ⁻¹' L₁.ribbon = bSmoothingRibbon) (hf : IsFibredTriple β L L₀ L₁) :
    (SkeinAlgebra.of F oF _ _ L : ratFuncSkeinAlgebra F oF) =
      (RatFunc.X : RatFunc ℚ) • (SkeinAlgebra.of F oF _ _ L₀ : ratFuncSkeinAlgebra F oF) +
        (RatFunc.X : RatFunc ℚ)⁻¹ • (SkeinAlgebra.of F oF _ _ L₁ : ratFuncSkeinAlgebra F oF) := by
  rw [of_crossing F oF _ _ hβ h₀ h₁ hc ha hb hf]
  simp only [ratFuncParameter, Units.val_inv_eq_inv_val, Units.val_mk0]

theorem isStandardPresentation_one {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {IF : ModelWithCorners ℝ E' H'}
    (F : Type*) [TopologicalSpace F] [ChartedSpace H' F] [IsManifold IF ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E' = 2)]
    (oF : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (ζ : ℂˣ) :
    IsStandardPresentation F oF ζ 1 (Finsupp.single (Quot.mk _ (FramedLink.empty _)) 1) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · have h := Finsupp.support_single_subset (Finset.mem_coe.1 hc)
    rw [Finset.mem_singleton] at h
    subst h
    refine ⟨FramedLink.empty _, ?_, rfl⟩
    unfold SurfaceFramedLink.IsSimpleDiagram
    refine ⟨(by intro k; cases k), (by rintro ⟨k, _⟩; cases k), (by intro k; cases k)⟩
  · rw [Finsupp.linearCombination_single, one_smul]
    exact (RingQuot.mkAlgHom_rel ℂ (s := stackRel F oF ℂ ζ)
      (Or.inr (Or.inl ⟨FramedLink.empty _, ribbon_empty, rfl, rfl⟩))).trans (map_one _)

theorem not_isStandardPresentation_zero_one {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {IF : ModelWithCorners ℝ E' H'} [ChartedSpace H' Empty] [IsManifold IF ∞ Empty]
    [SecondCountableTopology Empty] [Fact (Module.finrank ℝ E' = 2)]
    (oE : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (Empty × 𝕀)) (ζ : ℂˣ) :
    ¬IsStandardPresentation Empty oE ζ 1 0 := by
  rintro ⟨-, h⟩
  rw [map_zero] at h
  let f : FreeAlgebra ℂ (FramedLinkClass (Empty × 𝕀)) →ₐ[ℂ] ℂ := FreeAlgebra.lift ℂ fun _ => 1
  have hrel : skeinRelations (Empty × 𝕀) oE = ∅ := eq_empty_of_forall_notMem fun x hx => by
    rcases hx with ⟨β, -⟩ | ⟨β, -⟩ <;> exact (β SkeinCube.center).1.elim
  have hf : ∀ ⦃x y⦄, stackRel Empty oE ℂ ζ x y → f x = f y := by
    rintro x y (⟨L₁, L₂, L, -, -, -, rfl, rfl⟩ | ⟨L, -, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩)
    · simp [f]
    · simp [f]
    · rw [hrel, image_empty, Submodule.span_empty, Submodule.mem_bot] at hz
      subst hz
      simp
  have := congrArg (RingQuot.liftAlgHom ℂ ⟨f, hf⟩) h
  rw [map_zero, map_one] at this
  exact zero_ne_one this

end SkeinModuleThreeManifoldSanity
