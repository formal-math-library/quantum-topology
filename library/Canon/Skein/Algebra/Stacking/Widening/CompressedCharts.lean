import Canon.Skein.Algebra.Stacking.Widening.VerticalOrientation

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace StackingSurjective

/-- The height `(s + t)/2` of `(-1,1)` for `s ∈ (-1,1)` and `-1 ≤ t ≤ 1`. -/
def halfHeight (t : ℝ) (h₀ : -1 ≤ t) (h₁ : t ≤ 1) (s : 𝕀) : 𝕀 :=
  ⟨((s : ℝ) + t) / 2, by linarith [s.2.1, s.2.2], by linarith [s.2.1, s.2.2]⟩

/-- `halfHeight` is smooth. -/
theorem contMDiff_halfHeight (t : ℝ) (h₀ : -1 ≤ t) (h₁ : t ≤ 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (halfHeight t h₀ h₁) := by
  rw [contMDiff_iff_target]
  refine ⟨Continuous.subtype_mk (by fun_prop) _, fun y => ?_⟩
  have hval : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Subtype.val : 𝕀 → ℝ) :=
    contMDiff_subtype_val (U := OpenInterval.opens (-1) 1)
  have haff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : 𝕀 => ((s : ℝ) + t) / 2 :=
    (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞ fun r : ℝ => (r + t) / 2)).comp hval
  exact haff.contMDiffOn

/-- Carrying an orientation along two linear equivalences in turn is carrying it along their
composite. -/
theorem orientation_map_map_trans {M N P ι : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module ℝ M] [Module ℝ N] [Module ℝ P] (e₁ : M ≃ₗ[ℝ] N) (e₂ : N ≃ₗ[ℝ] P)
    (x : Orientation ℝ M ι) :
    Orientation.map ι e₂ (Orientation.map ι e₁ x) = Orientation.map ι (e₁.trans e₂) x := by
  induction x using Module.Ray.ind with | h v hv =>
  rfl

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IF : ModelWithCorners ℝ E H}
  (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold IF ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (t : ℝ) (h₀ : -1 ≤ t) (h₁ : t ≤ 1)

/-- The compression `(x, s) ↦ (x, (s + t)/2)` of `F × (-1,1)` onto
`F × ((t - 1)/2, (t + 1)/2)`. -/
def compress : C(F × 𝕀, F × 𝕀) :=
  ⟨Prod.map id (halfHeight t h₀ h₁),
    continuous_id.prodMap (contMDiff_halfHeight t h₀ h₁).continuous⟩

omit [FiniteDimensional ℝ E] [IsManifold IF ∞ F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)] in
/-- The compression is smooth. -/
theorem contMDiff_compress :
    ContMDiff (IF.prod 𝓘(ℝ, ℝ)) (IF.prod 𝓘(ℝ, ℝ)) ∞ (compress F t h₀ h₁) :=
  contMDiff_id.prodMap (contMDiff_halfHeight t h₀ h₁)

omit [SecondCountableTopology F] in
/-- The height of a compressed point. -/
theorem compress_height (z : F × 𝕀) :
    (((compress F t h₀ h₁ z).2 : 𝕀) : ℝ) = ((z.2 : ℝ) + t) / 2 :=
  rfl

omit [SecondCountableTopology F] in
/-- The compression is injective. -/
theorem compress_injective : Function.Injective (compress F t h₀ h₁) := by
  intro a b h
  have h2 : (((compress F t h₀ h₁ a).2 : 𝕀) : ℝ) = (((compress F t h₀ h₁ b).2 : 𝕀) : ℝ) := by
    rw [h]
  rw [compress_height, compress_height] at h2
  have h1 : (compress F t h₀ h₁ a).1 = (compress F t h₀ h₁ b).1 := by rw [h]
  exact Prod.ext h1 (Subtype.ext (by linarith))

omit [FiniteDimensional ℝ E] [IsManifold IF ∞ F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)] in
/-- Read in the extended chart at a point, the compression is `(v, r) ↦ (v, (r + t)/2)`. -/
theorem extChartAt_compress (z w : F × 𝕀) :
    extChartAt (IF.prod 𝓘(ℝ, ℝ)) (compress F t h₀ h₁ z) (compress F t h₀ h₁ w) =
      ((extChartAt (IF.prod 𝓘(ℝ, ℝ)) z w).1, ((extChartAt (IF.prod 𝓘(ℝ, ℝ)) z w).2 + t) / 2) :=
  rfl

/-- The compression carries the oriented cube charts of `(F × (-1,1), o)` to oriented cube
charts: `c_t ∘ β` is again in `SkeinCube.orientedCharts o`. -/
theorem compress_mem_orientedCharts (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀))
    {β : C(SkeinCube, F × 𝕀)} (hβ : β ∈ SkeinCube.orientedCharts o) :
    (compress F t h₀ h₁).comp β ∈ SkeinCube.orientedCharts o := by
  obtain ⟨hT2, U, T, hU, hcube, hsm, hinj, hor, hβT⟩ := hβ
  refine ⟨hT2, U, compress F t h₀ h₁ ∘ T, hU, hcube,
    (contMDiff_compress F t h₀ h₁).comp_contMDiffOn hsm,
    fun a ha b hb hab => hinj ha hb (compress_injective F t h₀ h₁ hab), fun p hp => ?_,
    fun q => ?_⟩
  swap
  · have h := hβT q
    simp only [ContinuousMap.comp_apply] at h ⊢
    rw [h]
    rfl
  obtain ⟨e, he, ho⟩ := hor p hp
  set f : ℝ × ℝ × ℝ → E × ℝ := fun y ↦ extChartAt (IF.prod 𝓘(ℝ, ℝ)) (T p) (T y) with hf_def
  have hdiff : DifferentiableAt ℝ f p := by
    by_contra hnd
    rw [fderiv_zero_of_not_differentiableAt hnd] at he
    have h1 := congrArg (fun g : (ℝ × ℝ × ℝ) →L[ℝ] E × ℝ => g (e.symm ((0 : E), (1 : ℝ)))) he
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h1
    exact one_ne_zero (congrArg Prod.snd h1)
  let D : (E × ℝ) ≃L[ℝ] (E × ℝ) := (ContinuousLinearEquiv.refl ℝ E).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (1 / 2 : ℝ) (by norm_num)))
  have hfun : (fun y ↦ extChartAt (IF.prod 𝓘(ℝ, ℝ)) ((compress F t h₀ h₁ ∘ T) p)
      ((compress F t h₀ h₁ ∘ T) y)) = fun y => D (f y) + ((0 : E), t / 2) := by
    funext y
    rw [Function.comp_apply, Function.comp_apply, extChartAt_compress]
    refine Prod.ext ?_ ?_
    · simp only [D, ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
        Prod.fst_add, add_zero, hf_def]
    · simp only [D, ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0, Prod.snd_add, hf_def]
      ring
  refine ⟨e.trans D, ?_, ?_⟩
  · have hF : HasFDerivAt (fun y => D (f y) + ((0 : E), t / 2))
        ((D : (E × ℝ) →L[ℝ] (E × ℝ)).comp (fderiv ℝ f p)) p :=
      (D.hasFDerivAt.comp p hdiff.hasFDerivAt).add_const _
    rw [hfun, hF.fderiv, ← he]
    rfl
  · have hv : o.toFun ((compress F t h₀ h₁ ∘ T) p) = o.toFun (T p) :=
      orientation_vertical F o (T p).1 (halfHeight t h₀ h₁ (T p).2) (T p).2
    rw [show (e.trans D).toLinearEquiv = e.toLinearEquiv.trans D.toLinearEquiv from rfl,
      ← orientation_map_map_trans, ho, hv]
    refine (Orientation.map_eq_iff_det_pos _ _ ?_).2 ?_
    · rw [Fintype.card_fin]
      exact (Fact.out : Module.finrank ℝ (E × ℝ) = 3).symm
    · have hD : (D.toLinearEquiv : E × ℝ →ₗ[ℝ] E × ℝ) =
          LinearMap.prodMap LinearMap.id ((1 / 2 : ℝ) • LinearMap.id) := by
        refine LinearMap.ext fun v => Prod.ext ?_ ?_
        · rfl
        · change (D v).2 = ((1 / 2 : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) v.2
          simp only [D, ContinuousLinearEquiv.prodCongr_apply,
            ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0, LinearMap.smul_apply,
            LinearMap.id_apply, smul_eq_mul]
          ring
      rw [hD, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id,
        Module.finrank_self]
      norm_num

section Transport

open Kauffman

variable {M : Type*} [TopologicalSpace M]

/-- A framed link carried along an injective continuous map `c : M → M`: the same components,
each thickened annulus followed by `c`. -/
def mapInj (c : C(M, M)) (hc : Function.Injective c) (L : FramedLink M) : FramedLink M :=
  ⟨L.ι, fun k => c.comp (L.toFun k), fun _ _ h => L.injective (hc h)⟩

/-- The ribbon of `mapInj c hc L` is the image of the ribbon of `L`. -/
theorem ribbon_mapInj (c : C(M, M)) (hc : Function.Injective c) (L : FramedLink M) :
    (mapInj c hc L).ribbon = c '' L.ribbon := by
  ext x
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
    exact ⟨k, θ, s, rfl⟩

/-- One band of the fibre clause is carried along `c`. -/
theorem bandOnto_comp {P : Type*} (c : C(M, M)) {ρ : P → M} {β : C(SkeinCube, M)}
    {b : Set P × Set P × Set P} {S E E' : Set SkeinCube} (h : BandOnto ρ β b S E E') :
    BandOnto (c ∘ ρ) (c.comp β) b S E E' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [image_comp, h1, ContinuousMap.coe_comp, image_comp], ?_⟩
  rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨by rw [image_comp, ha, ContinuousMap.coe_comp, image_comp],
      by rw [image_comp, hb, ContinuousMap.coe_comp, image_comp]⟩
  · exact Or.inr ⟨by rw [image_comp, ha, ContinuousMap.coe_comp, image_comp],
      by rw [image_comp, hb, ContinuousMap.coe_comp, image_comp]⟩

/-- The fibre clause is carried along an injective `c`. -/
theorem fibreClause_comp {P : Type*} (c : C(M, M)) (hc : Function.Injective c) {ρ : P → M}
    {bands : Set (Set P × Set P × Set P)} {β : C(SkeinCube, M)}
    {S₁ E₁ E₁' S₂ E₂ E₂' : Set SkeinCube} (h : FibreClause ρ bands β S₁ E₁ E₁' S₂ E₂ E₂') :
    FibreClause (c ∘ ρ) bands (c.comp β) S₁ E₁ E₁' S₂ E₂ E₂' := by
  obtain ⟨b₁, hb₁, b₂, hb₂, hd, hpre, h1, h2⟩ := h
  refine ⟨b₁, hb₁, b₂, hb₂, hd, ?_, bandOnto_comp c h1, bandOnto_comp c h2⟩
  rw [← hpre, ContinuousMap.coe_comp, range_comp, preimage_comp, hc.preimage_image]

/-- The fibre clause of a triple of framed links is carried along an injective `c`. -/
theorem isFibredTriple_mapInj (c : C(M, M)) (hc : Function.Injective c) {β : C(SkeinCube, M)}
    {L L₀ L₁ : FramedLink M} (h : IsFibredTriple β L L₀ L₁) :
    IsFibredTriple (c.comp β) (mapInj c hc L) (mapInj c hc L₀) (mapInj c hc L₁) :=
  ⟨fibreClause_comp c hc h.1, fibreClause_comp c hc h.2.1, fibreClause_comp c hc h.2.2⟩

/-- The data of a crossing relation `L - A L₀ - A⁻¹ L_∞` through `β` are carried along an
injective `c` to data through `c ∘ β`. -/
theorem crossingData_mapInj (c : C(M, M)) (hc : Function.Injective c) {β : C(SkeinCube, M)}
    {L L₀ L₁ : FramedLink M} (h₀ : L₀.ribbon \ range β = L.ribbon \ range β)
    (h₁ : L₁.ribbon \ range β = L.ribbon \ range β) (hx : β ⁻¹' L.ribbon = crossingRibbon)
    (ha : β ⁻¹' L₀.ribbon = aSmoothingRibbon) (hb : β ⁻¹' L₁.ribbon = bSmoothingRibbon) :
    (mapInj c hc L₀).ribbon \ range (c.comp β) = (mapInj c hc L).ribbon \ range (c.comp β) ∧
      (mapInj c hc L₁).ribbon \ range (c.comp β) = (mapInj c hc L).ribbon \ range (c.comp β) ∧
      (c.comp β) ⁻¹' (mapInj c hc L).ribbon = crossingRibbon ∧
      (c.comp β) ⁻¹' (mapInj c hc L₀).ribbon = aSmoothingRibbon ∧
      (c.comp β) ⁻¹' (mapInj c hc L₁).ribbon = bSmoothingRibbon := by
  have hr : range (c.comp β) = c '' range β := by rw [ContinuousMap.coe_comp, range_comp]
  have hpre : ∀ A : Set M, (c.comp β) ⁻¹' (c '' A) = β ⁻¹' A := fun A => by
    rw [ContinuousMap.coe_comp, preimage_comp, hc.preimage_image]
  simp only [ribbon_mapInj, hr, hpre, ← image_sdiff hc, h₀, h₁, hx, ha, hb, and_self]

/-- The data of an unknot relation `L ⊔ ○ + (A² + A⁻²) L` through `β` are carried along an
injective `c` to data through `c ∘ β`. -/
theorem unknotData_mapInj (c : C(M, M)) (hc : Function.Injective c) {β : C(SkeinCube, M)}
    {L L' : FramedLink M} (hd : Disjoint (range β) L.ribbon)
    (hL : L'.ribbon = L.ribbon ∪ β '' unknotRibbon) :
    Disjoint (range (c.comp β)) (mapInj c hc L).ribbon ∧
      (mapInj c hc L').ribbon = (mapInj c hc L).ribbon ∪ (c.comp β) '' unknotRibbon := by
  have hr : range (c.comp β) = c '' range β := by rw [ContinuousMap.coe_comp, range_comp]
  refine ⟨?_, ?_⟩
  · rw [hr, ribbon_mapInj]
    exact (disjoint_image_iff hc).2 hd
  · rw [ribbon_mapInj, ribbon_mapInj, hL, image_union, ContinuousMap.coe_comp, image_comp]

end Transport

open Kauffman LaurentPolynomial in
/-- A crossing relation of `K(F × (-1,1))` through an oriented cube chart, carried along the
compression `c_t`, is again a crossing relation: through the oriented chart `c_t ∘ β`. -/
theorem compress_crossing_mem_skeinRelations
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) {β : C(SkeinCube, F × 𝕀)}
    (hβ : β ∈ SkeinCube.orientedCharts o) {L L₀ L₁ : FramedLink (F × 𝕀)}
    (e₀ : L₀.ribbon \ range β = L.ribbon \ range β)
    (e₁ : L₁.ribbon \ range β = L.ribbon \ range β) (hx : β ⁻¹' L.ribbon = crossingRibbon)
    (ha : β ⁻¹' L₀.ribbon = aSmoothingRibbon) (hb : β ⁻¹' L₁.ribbon = bSmoothingRibbon)
    (hf : IsFibredTriple β L L₀ L₁) :
    Finsupp.single (Quot.mk _ (mapInj (compress F t h₀ h₁) (compress_injective F t h₀ h₁) L)) 1 -
      Finsupp.single (Quot.mk _ (mapInj (compress F t h₀ h₁) (compress_injective F t h₀ h₁) L₀))
        (T 1) -
      Finsupp.single (Quot.mk _ (mapInj (compress F t h₀ h₁) (compress_injective F t h₀ h₁) L₁))
        (T (-1)) ∈ skeinRelations (F × 𝕀) o := by
  obtain ⟨e₀', e₁', hx', ha', hb'⟩ :=
    crossingData_mapInj (compress F t h₀ h₁) (compress_injective F t h₀ h₁) e₀ e₁ hx ha hb
  exact Or.inl ⟨_, compress_mem_orientedCharts F t h₀ h₁ o hβ, _, _, _, e₀', e₁', hx', ha', hb',
    isFibredTriple_mapInj (compress F t h₀ h₁) (compress_injective F t h₀ h₁) hf, rfl⟩

open Kauffman LaurentPolynomial in
/-- An unknot relation of `K(F × (-1,1))` through an oriented cube chart, carried along the
compression `c_t`, is again an unknot relation: through the oriented chart `c_t ∘ β`. -/
theorem compress_unknot_mem_skeinRelations
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) {β : C(SkeinCube, F × 𝕀)}
    (hβ : β ∈ SkeinCube.orientedCharts o) {L L' : FramedLink (F × 𝕀)}
    (hd : Disjoint (range β) L.ribbon) (hL : L'.ribbon = L.ribbon ∪ β '' unknotRibbon) :
    Finsupp.single (Quot.mk _ (mapInj (compress F t h₀ h₁) (compress_injective F t h₀ h₁) L'))
        1 +
      Finsupp.single (Quot.mk _ (mapInj (compress F t h₀ h₁) (compress_injective F t h₀ h₁) L))
        (T 2 + T (-2)) ∈ skeinRelations (F × 𝕀) o := by
  obtain ⟨hd', hL'⟩ :=
    unknotData_mapInj (compress F t h₀ h₁) (compress_injective F t h₀ h₁) hd hL
  exact Or.inr ⟨_, compress_mem_orientedCharts F t h₀ h₁ o hβ, _, _, hd', hL', rfl⟩

end StackingSurjective
