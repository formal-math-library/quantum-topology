import Canon.Skein.CharacterVariety.Specialization
import Mathlib.Order.Interval.Set.IsoIoo

noncomputable section

open Set Filter Topology LaurentPolynomial
open scoped Manifold ContDiff

namespace Kauffman

/-- The vertical shift of `(-1,1)` by `c` in the coordinate `ℝ ≃ (-1,1)` of
`orderIsoIooNegOneOne`.
See more: library device (Korinman §1).
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
def heightShift (c : ℝ) : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 :=
  ((orderIsoIooNegOneOne ℝ).symm.toHomeomorph.trans (Homeomorph.addRight c)).trans
    (orderIsoIooNegOneOne ℝ).toHomeomorph

/-- The vertical shift of `(-1,1)` by `c`, in its coordinate.
See more: library device; Korinman §1.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem heightShift_apply (c : ℝ) (s : Ioo (-1 : ℝ) 1) :
    heightShift c s = orderIsoIooNegOneOne ℝ ((orderIsoIooNegOneOne ℝ).symm s + c) := rfl

/-- The coordinate of `heightShift c s` is that of `s` plus `c`.
See more: library device (Korinman §1).
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem symm_heightShift (c : ℝ) (s : Ioo (-1 : ℝ) 1) :
    (orderIsoIooNegOneOne ℝ).symm (heightShift c s) = (orderIsoIooNegOneOne ℝ).symm s + c := by
  rw [heightShift_apply, OrderIso.symm_apply_apply]

/-- A point of `(-1,1)` whose coordinate exceeds that of `0` is positive.
See more: library device (Korinman §1).
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem pos_of_lt_symm_zero {z : ℝ}
    (h : (orderIsoIooNegOneOne ℝ).symm ⟨0, by norm_num, by norm_num⟩ < z) :
    (0 : ℝ) < (orderIsoIooNegOneOne ℝ z : ℝ) := by
  have h' := (orderIsoIooNegOneOne ℝ).strictMono h
  rw [OrderIso.apply_symm_apply] at h'
  exact Subtype.coe_lt_coe.mpr h'

/-- A point of `(-1,1)` whose coordinate is below that of `0` is negative.
See more: library device (Korinman §1).
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem neg_of_symm_zero_lt {z : ℝ}
    (h : z < (orderIsoIooNegOneOne ℝ).symm ⟨0, by norm_num, by norm_num⟩) :
    (orderIsoIooNegOneOne ℝ z : ℝ) < 0 := by
  have h' := (orderIsoIooNegOneOne ℝ).strictMono h
  rw [OrderIso.apply_symm_apply] at h'
  exact Subtype.coe_lt_coe.mpr h'

/-- The vertical shift `(x, s) ↦ (x, heightShift c s)` of the thickening `F × (-1,1)`.
See more: library device (Korinman §1).
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
def thickeningShift (F : Type*) [TopologicalSpace F] (c : ℝ) :
    F × Ioo (-1 : ℝ) 1 ≃ₜ F × Ioo (-1 : ℝ) 1 :=
  (Homeomorph.refl F).prodCongr (heightShift c)

/-- The vertical shift keeps the point of `F` and shifts the height.
See more: library device (Korinman §1).
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem thickeningShift_apply (F : Type*) [TopologicalSpace F] (c : ℝ)
    (p : F × Ioo (-1 : ℝ) 1) : thickeningShift F c p = (p.1, heightShift c p.2) := rfl

variable {F : Type*} [TopologicalSpace F]

/-- The vertical shift by `c` is isotopic to the identity through the shifts by `t c`,
`t ∈ [0,1]`.
See more: library device (Korinman §1).
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
def thickeningShiftHomotopy (c : ℝ) :
    (ContinuousMap.id (F × Ioo (-1 : ℝ) 1)).HomotopyWith
      (thickeningShift F c : C(F × Ioo (-1 : ℝ) 1, F × Ioo (-1 : ℝ) 1))
      (fun f => ∃ e : F × Ioo (-1 : ℝ) 1 ≃ₜ F × Ioo (-1 : ℝ) 1, ⇑e = ⇑f) where
  toFun p := thickeningShift F ((p.1 : ℝ) * c) p.2
  continuous_toFun := by
    simp only [thickeningShift_apply, heightShift_apply]
    refine continuous_snd.fst.prodMk ?_
    exact (orderIsoIooNegOneOne ℝ).toHomeomorph.continuous.comp
      (((orderIsoIooNegOneOne ℝ).symm.toHomeomorph.continuous.comp continuous_snd.snd).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
  map_zero_left x := by
    simp [thickeningShift_apply, heightShift_apply]
  map_one_left x := by
    simp
  prop' t := ⟨thickeningShift F ((t : ℝ) * c), rfl⟩

/-- A framed link pushed along a homeomorphism `e` of `M`.
See more: library device; Korinman §1.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
def homeomorphLink {M : Type*} [TopologicalSpace M] (e : M ≃ₜ M) (L : FramedLink M) :
    FramedLink M where
  ι := L.ι
  toFun k := (e : C(M, M)).comp (L.toFun k)
  injective _ _ h := L.injective (e.injective h)

/-- The ribbon of a framed link pushed along `e` is the image of its ribbon.
See more: library device (Korinman §1).
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem ribbon_homeomorphLink {M : Type*} [TopologicalSpace M] (e : M ≃ₜ M)
    (L : FramedLink M) : (homeomorphLink e L).ribbon = e '' L.ribbon := by
  ext x
  simp only [FramedLink.ribbon, mem_ofPred_eq,mem_image]
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
    exact ⟨k, θ, s, rfl⟩

/-- A framed link of `F × (-1,1)` is isotopic to its vertical shift.
See more: library device; Korinman §1.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem isotopic_thickeningShift (c : ℝ) (L : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    FramedLink.Isotopic L (homeomorphLink (thickeningShift F c) L) :=
  ⟨thickeningShift F c, ⟨thickeningShiftHomotopy c⟩, (ribbon_homeomorphLink _ L).symm⟩

/-- The heights of a framed link, read in the coordinate `ℝ` of `(-1,1)`, are bounded.
See more: library device (Korinman §1).
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem exists_abs_height_le (L : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    ∃ m : ℝ, ∀ k x, |(orderIsoIooNegOneOne ℝ).symm (L.toFun k x).2| ≤ m := by
  have hb : ∀ k, ∃ m : ℝ, ∀ x, |(orderIsoIooNegOneOne ℝ).symm (L.toFun k x).2| ≤ m := by
    intro k
    have hc : Continuous fun x => |(orderIsoIooNegOneOne ℝ).symm (L.toFun k x).2| :=
      ((orderIsoIooNegOneOne ℝ).symm.toHomeomorph.continuous.comp
        (continuous_snd.comp (L.toFun k).continuous)).abs
    obtain ⟨m, hm⟩ := (isCompact_range hc).bddAbove
    exact ⟨m, fun x => hm ⟨x, rfl⟩⟩
  choose m hm using hb
  refine ⟨∑ k, |m k|, fun k x => (hm k x).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun k => |m k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

/-- A framed link of `F × (-1,1)` whose thickening has the heights of `L₁` shifted up by `c`
and that of `L₂` shifted down by `c`: the disjoint union, for `c` beyond the heights.
See more: library device (Korinman §1).
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
def stackedLink (L₁ L₂ : FramedLink (F × Ioo (-1 : ℝ) 1)) (c : ℝ)
    (hc : ∀ k x, |(orderIsoIooNegOneOne ℝ).symm (L₁.toFun k x).2| < c)
    (hc' : ∀ k x, |(orderIsoIooNegOneOne ℝ).symm (L₂.toFun k x).2| < c) :
    FramedLink (F × Ioo (-1 : ℝ) 1) where
  ι := L₁.ι ⊕ L₂.ι
  toFun := Sum.elim (homeomorphLink (thickeningShift F c) L₁).toFun
    (homeomorphLink (thickeningShift F (-c)) L₂).toFun
  injective := by
    have key : ∀ k x k' x', thickeningShift F c (L₁.toFun k x) ≠
        thickeningShift F (-c) (L₂.toFun k' x') := by
      intro k x k' x' h
      have h2 := congrArg (fun p => (orderIsoIooNegOneOne ℝ).symm p.2) h
      simp only [thickeningShift_apply, symm_heightShift] at h2
      have h1 := abs_lt.1 (hc k x)
      have h3 := abs_lt.1 (hc' k' x')
      linarith [h1.1, h3.2]
    rintro ⟨a | a, x⟩ ⟨b | b, y⟩ h
    · have := (homeomorphLink (thickeningShift F c) L₁).injective (a₁ := (a, x)) (a₂ := (b, y)) h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
      rfl
    · exact absurd h (key a x b y)
    · exact absurd h.symm (key b y a x)
    · have := (homeomorphLink (thickeningShift F (-c)) L₂).injective
        (a₁ := (a, x)) (a₂ := (b, y)) h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
      rfl

/-- The ribbon of the stacked link is the union of the ribbons of the two shifted links.
See more: library device (Korinman §1).
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem ribbon_stackedLink (L₁ L₂ : FramedLink (F × Ioo (-1 : ℝ) 1)) (c : ℝ) (hc hc') :
    (stackedLink L₁ L₂ c hc hc').ribbon = (homeomorphLink (thickeningShift F c) L₁).ribbon ∪
      (homeomorphLink (thickeningShift F (-c)) L₂).ribbon := by
  ext x
  simp only [FramedLink.ribbon, mem_ofPred_eq,mem_union]
  constructor
  · rintro ⟨k | k, θ, s, rfl⟩
    · exact Or.inl ⟨k, θ, s, rfl⟩
    · exact Or.inr ⟨k, θ, s, rfl⟩
  · rintro (⟨k, θ, s, rfl⟩ | ⟨k, θ, s, rfl⟩)
    · exact ⟨Sum.inl k, θ, s, rfl⟩
    · exact ⟨Sum.inr k, θ, s, rfl⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IF : ModelWithCorners ℝ E H}
  [ChartedSpace H F] [IsManifold IF ∞ F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × Ioo (-1 : ℝ) 1)) (R : Type*) [CommRing R]
  (A : Rˣ)

/-- In `K_A(F)` the product of two link classes is a link class: `[L₁][L₂] = [L]`.
See more: library device; Korinman §1.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem exists_of_mul_of (L₁ L₂ : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    ∃ L, SkeinAlgebra.of F o R A L₁ * SkeinAlgebra.of F o R A L₂ = SkeinAlgebra.of F o R A L := by
  obtain ⟨m₁, hm₁⟩ := exists_abs_height_le L₁
  obtain ⟨m₂, hm₂⟩ := exists_abs_height_le L₂
  set z₀ := (orderIsoIooNegOneOne ℝ).symm ⟨0, by norm_num, by norm_num⟩
  set c := |m₁| + |m₂| + |z₀| + 1
  have hc : ∀ k x, |(orderIsoIooNegOneOne ℝ).symm (L₁.toFun k x).2| < c := fun k x => by
    linarith [hm₁ k x, le_abs_self m₁, abs_nonneg m₂, abs_nonneg z₀]
  have hc' : ∀ k x, |(orderIsoIooNegOneOne ℝ).symm (L₂.toFun k x).2| < c := fun k x => by
    linarith [hm₂ k x, le_abs_self m₂, abs_nonneg m₁, abs_nonneg z₀]
  refine ⟨stackedLink L₁ L₂ c hc hc', ?_⟩
  have e₁ : SkeinAlgebra.of F o R A L₁ =
      SkeinAlgebra.of F o R A (homeomorphLink (thickeningShift F c) L₁) := by
    simp only [SkeinAlgebra.of]
    rw [Quot.sound (isotopic_thickeningShift c L₁)]
  have e₂ : SkeinAlgebra.of F o R A L₂ =
      SkeinAlgebra.of F o R A (homeomorphLink (thickeningShift F (-c)) L₂) := by
    simp only [SkeinAlgebra.of]
    rw [Quot.sound (isotopic_thickeningShift (-c) L₂)]
  have hpos : ∀ p ∈ (homeomorphLink (thickeningShift F c) L₁).ribbon, 0 < (p.2 : ℝ) := by
    rintro _ ⟨k, θ, s, rfl⟩
    refine pos_of_lt_symm_zero ?_
    show z₀ < (orderIsoIooNegOneOne ℝ).symm
      (L₁.toFun k (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩)).2 + c
    linarith [le_abs_self m₁, le_abs_self z₀, abs_nonneg m₂,
      hm₁ k (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩),
      neg_abs_le ((orderIsoIooNegOneOne ℝ).symm
        (L₁.toFun k (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩)).2)]
  have hneg : ∀ p ∈ (homeomorphLink (thickeningShift F (-c)) L₂).ribbon, (p.2 : ℝ) < 0 := by
    rintro _ ⟨k, θ, s, rfl⟩
    refine neg_of_symm_zero_lt ?_
    show (orderIsoIooNegOneOne ℝ).symm
      (L₂.toFun k (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩)).2 + -c < z₀
    linarith [neg_abs_le z₀, abs_nonneg m₁, le_abs_self m₂,
      hm₂ k (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩),
      le_abs_self ((orderIsoIooNegOneOne ℝ).symm
        (L₂.toFun k (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩)).2)]
  rw [e₁, e₂]
  simp only [SkeinAlgebra.of]
  rw [← map_mul]
  exact RingQuot.mkAlgHom_rel R (s := stackRel F o R A)
    (Or.inl ⟨_, _, _, hpos, hneg, ribbon_stackedLink L₁ L₂ c hc hc', rfl, rfl⟩)

/-- The classes `[L]` of framed links span `K_A(F)` over `R`.
See more: library device; Korinman §1.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem span_range_of_eq_top : Submodule.span R (range (SkeinAlgebra.of F o R A)) = ⊤ := by
  have he : (FramedLink.empty (F × Ioo (-1 : ℝ) 1)).ribbon = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => Empty.elim k
  have hempty : SkeinAlgebra.of F o R A (FramedLink.empty (F × Ioo (-1 : ℝ) 1)) = 1 :=
    (RingQuot.mkAlgHom_rel R (s := stackRel F o R A) (Or.inr (Or.inl ⟨_, he, rfl, rfl⟩))).trans
      (map_one _)
  suffices h : ∀ x, x ∈ Submodule.span R (range (SkeinAlgebra.of F o R A)) from
    eq_top_iff.2 fun x _ => h x
  intro x
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (stackRel F o R A) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← hempty]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨_, rfl⟩)
  | grade1 c =>
    induction c using Quot.ind with
    | mk L => exact Submodule.subset_span ⟨L, rfl⟩
  | mul a b ha hb =>
    rw [map_mul]
    have hm := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at hm
    refine Submodule.span_le.2 ?_ hm
    rintro _ ⟨_, ⟨L₁, rfl⟩, _, ⟨L₂, rfl⟩, rfl⟩
    obtain ⟨L, hL⟩ := exists_of_mul_of o R A L₁ L₂
    exact Submodule.subset_span ⟨L, hL.symm⟩
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb

/-- The map `K_A(F × (-1,1)) → K_A(F)`, `[L] ↦ [L]`, from the skein module onto the skein
algebra is surjective.
See more: library device (Korinman §1).
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem ofSkeinModule_surjective : Function.Surjective (SkeinAlgebra.ofSkeinModule F o R A) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_of_eq_top o R A, Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  refine ⟨Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1), ?_⟩
  rw [SkeinAlgebra.ofSkeinModule, Submodule.liftQ_apply, LinearMap.comp_apply,
    Finsupp.linearCombination_single, one_smul, AlgHom.toLinearMap_apply]
  rfl

end Kauffman
