/-
Tests of the images and products of sections.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Unique
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveUnion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.EmptySurface
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.VacuaFunctor
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.OnePointSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.DilationPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Pointed
import Canon.Lemmas.Bordism.IntegralLagrangianTorus
import Canon.Lemmas.Bordism.MarkedTorus
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.PointedUnion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.SectionImage
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.AssocImage
import Canon.Lemmas.FurtherNotions.Ghost.TorusFrames
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.TorusPushScalar
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.UnmarkedSphereProduct
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.VacuaSphereImages
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.VacuaTorusImages
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.VacuaUnionCurves
import Canon.Lemmas.QuantisationTheory.VacuaRescale.NotSewing

/-!
# Tests of the vacua identification

On empty surfaces the morphism with the identity and the integer `1` multiplies a section by
`exp (-π i c / 4)`, at every level, and the product of two sections has the product of the values.
With points: two one-point spheres make a curve, whose coordinates are theirs and not dilated
ones, with a line of vacua at weights zero and none at a first weight not zero; the identity
pushes each form forward to itself alone.
A morphism which keeps the Lagrangian subgroup acts by its integer, and on a torus the identity
between the lines of the two circles acts by the change of the ghost frames too.
Morphisms push subgroups and values forward, with the frame, along the diffeomorphisms of their
class alone; products see curves with further points, both coordinates and both structures;
morphisms and unions do not give sewing.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open BordismB CFT CategoryTheory FurtherNotions

namespace FarTopology.ConformalBlocks.VacuaFunctorTest

section Empty

variable {N : ℕ} (hN : 2 ≤ N) (K : ℕ)

/-- The empty labelled marked surface. -/
def emptyObject : MarkedSurface.Labeled (LevelLabel hN K) :=
  MarkedSurface.Labeled.mk MarkedSurface.empty fun p => absurd p.2 (Finset.notMem_empty _)

theorem isEmpty_carrier : IsEmpty (emptyObject hN K).toMarkedSurface.surface.carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)

theorem isEmpty_sum_carrier :
    IsEmpty ((emptyObject hN K).sum (emptyObject hN K)).toMarkedSurface.surface.carrier :=
  ⟨fun x => match x with
    | Sum.inl a => (isEmpty_carrier hN K).false a
    | Sum.inr a => (isEmpty_carrier hN K).false a⟩

attribute [local instance] isEmpty_carrier isEmpty_sum_carrier EmptySurface.isEmpty_pointIndex

/-- The identity diffeomorphism with the integer `1`. -/
def anomalyMorphism : emptyObject hN K ⟶ emptyObject hN K :=
  ⟨⟨(MarkedSurface.Morphism.id MarkedSurface.empty).isotopyClass, 1⟩,
    fun _ _ p => ((isEmpty_carrier hN K).false p.1).elim⟩

variable {hN K}

/-- The number which a section is on the empty surface. -/
def value (X : MarkedSurface.Labeled (LevelLabel hN K))
    [IsEmpty X.toMarkedSurface.surface.carrier] (Φ : sectionSpace X) : ℂ :=
  Φ.1 0 (EmptySurface.curve _) (PiTensorProduct.tprod ℂ isEmptyElim)

/-- **The integer `1` on the empty surface is the factor `exp (-π i c / 4)`** of the central charge
`c = K (N² - 1) / (K + N)`. -/
theorem isSectionImage_anomaly_iff (Φ Ψ : sectionSpace (emptyObject hN K)) :
    IsSectionImage (anomalyMorphism hN K) Φ Ψ ↔
      value _ Ψ = Complex.exp (-(Real.pi * Complex.I * (K * (N ^ 2 - 1) / (K + N))) / 4) *
        value _ Φ := by
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
      (emptyObject hN K).toMarkedSurface.surface.carrier ℤ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_of_subsingleton ℤ _ ℤ one_ne_zero
  have hf {m : ℕ} (c : PointedCurve (emptyObject hN K).toMarkedSurface m) :
      ghostFactor (centralCharge N K / 2) (anomalyMorphism hN K).toMorphism c =
        Complex.exp (-(Real.pi * Complex.I * (K * (N ^ 2 - 1) / (K + N))) / 4) := by
    rw [ghostFactor_of_subsingleton, centralCharge,
      show (anomalyMorphism hN K).toMorphism.weight = 1 from rfl]
    congr 1
    push_cast
    ring
  constructor
  · intro h
    have h' := h ⟨Diffeomorph.refl (𝓡 2) _ ∞, MarkedSurface.Morphism.isMarkedDiffeo_refl _⟩ rfl 0
      (EmptySurface.curve _) (EmptySurface.curve _)
      ⟨fun x => isEmptyElim (α := (emptyObject hN K).toMarkedSurface.surface.carrier) x,
        isEmptyElim, isEmptyElim, fun p => ((isEmpty_carrier hN K).false p.1).elim⟩
      isEmptyElim isEmptyElim
      (fun p => ((isEmpty_carrier hN K).false p.1).elim) isEmptyElim
    rw [hf] at h'
    exact h'
  · intro h φ hφ m c c' _ u u' _ _
    obtain rfl := EmptySurface.eq_zero c
    rw [hf, EmptySurface.apply_eq_apply_curve _ _ Ψ c' u' isEmptyElim, LinearMap.smul_apply,
      EmptySurface.apply_eq_apply_curve _ _ Φ c u isEmptyElim, smul_eq_mul]
    exact h

/-- **The product of two sections has the product of their values.** -/
theorem value_isSectionProduct (Φ Φ' : sectionSpace (emptyObject hN K))
    (Ψ : sectionSpace ((emptyObject hN K).sum (emptyObject hN K))) (h : IsSectionProduct Φ Φ' Ψ) :
    value _ Ψ = value _ Φ * value _ Φ' := by
  have : IsEmpty (PointIndex ((emptyObject hN K).sum (emptyObject hN K)).toMarkedSurface (0 + 0)) :=
    EmptySurface.isEmpty_pointIndex ((emptyObject hN K).sum (emptyObject hN K)).toMarkedSurface
  have h' := h 0 0 (EmptySurface.curve _) (EmptySurface.curve _) (EmptySurface.curve _)
    ⟨fun x => isEmptyElim (α := (emptyObject hN K).toMarkedSurface.surface.carrier) x,
      fun x => isEmptyElim (α := (emptyObject hN K).toMarkedSurface.surface.carrier) x, isEmptyElim,
      isEmptyElim, isEmptyElim, isEmptyElim⟩
    isEmptyElim isEmptyElim isEmptyElim
    (fun p => ((isEmpty_carrier hN K).false p.1).elim)
    (fun p => ((isEmpty_carrier hN K).false p.1).elim)
    isEmptyElim isEmptyElim
  exact h'

variable {V : BordismB.ModularFunctor (LevelLabel hN K)} {e : SectionIdentification V}

/-- **In an identification the integer `1` acts on the empty surface by `exp (-π i c / 4)`.** -/
theorem isVacuaIdentification_anomaly (h : IsVacuaIdentification V e)
    (x : V.obj (emptyObject hN K)) :
    value _ (e _ (V.map (anomalyMorphism hN K) x)) =
      Complex.exp (-(Real.pi * Complex.I * (K * (N ^ 2 - 1) / (K + N))) / 4) * value _ (e _ x) :=
  (isSectionImage_anomaly_iff _ _).1 (h.1 _ _ (anomalyMorphism hN K) x)

/-- **In an identification values multiply on a union of empty surfaces.** -/
theorem isVacuaIdentification_union (h : IsVacuaIdentification V e)
    (a b : V.obj (emptyObject hN K)) :
    value _ (e _ ((V.unionIso (emptyObject hN K) (emptyObject hN K)).symm (a ⊗ₜ[ℂ] b))) =
      value _ (e _ a) * value _ (e _ b) :=
  value_isSectionProduct _ _ _ (h.2.1 _ _ a b)

/-- **Identifications with the vacua exist** at every level, with the factor `exp (-π i c / 4)` on
the empty surface. -/
theorem exists_isVacuaIdentification (hN : 2 ≤ N) (K : ℕ) :
    ∃ (V : BordismB.ModularFunctor (LevelLabel hN K)) (e : SectionIdentification V),
      IsVacuaIdentification V e ∧ ∀ x, value _ (e _ (V.map (anomalyMorphism hN K) x)) =
        Complex.exp (-(Real.pi * Complex.I * (K * (N ^ 2 - 1) / (K + N))) / 4) * value _ (e _ x) :=
  let ⟨V, e, he⟩ := exists_isVacuaIdentification_level hN K
  ⟨V, e, he, isVacuaIdentification_anomaly he⟩

/-- An identification multiplied by two. -/
def doubled (e : SectionIdentification V) : SectionIdentification V :=
  fun X => (e X).trans (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℂ) two_ne_zero))

/-- **Disjoint unions fix the scale**: there is an identification whose double is none, as a union
of two empty surfaces would then have four times the value and not twice it. -/
theorem exists_isVacuaIdentification_not_doubled (hN : 2 ≤ N) (K : ℕ) :
    ∃ (V : BordismB.ModularFunctor (LevelLabel hN K)) (e : SectionIdentification V),
      IsVacuaIdentification V e ∧ ¬ IsVacuaIdentification V (doubled e) := by
  obtain ⟨V, e, he⟩ := exists_isVacuaIdentification_level hN K
  refine ⟨V, e, he, fun h => ?_⟩
  obtain ⟨a, ha⟩ := (e (emptyObject hN K)).surjective (EmptySurface.constantSection _ _ 1)
  have hv : value _ (e _ a) = 1 := by
    rw [value, ha, EmptySurface.constantSection_apply]
  have h₁ := isVacuaIdentification_union he a a
  have h₂ := isVacuaIdentification_union h a a
  rw [hv, one_mul] at h₁
  have hd : ∀ (X : MarkedSurface.Labeled (LevelLabel hN K))
      [IsEmpty X.toMarkedSurface.surface.carrier] (y : V.obj X),
      value X (doubled e X y) = 2 * value X (e X y) := fun X _ y => rfl
  rw [hd, hd, hv, h₁] at h₂
  norm_num at h₂

end Empty

/-- **The vacua of a curve made of two multiply dimensions.** -/
theorem finrank_vacua_union {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S T : MarkedSurface} {m₁ m₂ : ℕ}
    {c₁ : PointedCurve S m₁} {c₂ : PointedCurve T m₂}
    {c : PointedCurve (S.union T) (m₁ + m₂)} (h : PointedCurve.IsUnion c₁ c₂ c)
    (l₁ : S.points → Weight N K) (l₂ : T.points → Weight N K)
    (l : (S.union T).points → Weight N K) (hl₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
    (hl₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p) :
    Module.finrank ℂ (vacua hN c l) =
      Module.finrank ℂ (vacua hN c₁ l₁) * Module.finrank ℂ (vacua hN c₂ l₂) := by
  obtain ⟨e, -⟩ := exists_vacua_equiv_union hN h l₁ l₂ l hl₁ hl₂
  rw [← e.finrank_eq, Module.finrank_tensorProduct]

section Points

variable {S T : MarkedSurface} {m₁ m₂ : ℕ} {N : ℕ} (hN : 2 ≤ N) {K : ℕ}

/-- **The disjoint union exists and is unique**: the identity takes one to the other, with its
complex structure, its points and its coordinates near them. -/
theorem exists_isUnion_and_isImage (c₁ : PointedCurve S m₁) (c₂ : PointedCurve T m₂) :
    (∃ c, PointedCurve.IsUnion c₁ c₂ c) ∧ ∀ c c' : PointedCurve (S.union T) (m₁ + m₂),
      PointedCurve.IsUnion c₁ c₂ c → PointedCurve.IsUnion c₁ c₂ c' →
        PointedCurve.IsImage
          ⟨Diffeomorph.refl (𝓡 2) _ ∞, MarkedSurface.Morphism.isMarkedDiffeo_refl _⟩ c c' := by
  refine ⟨PointedCurve.exists_isUnion c₁ c₂, fun c c' h h' => ?_⟩
  have hhol {A : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure A)
      {ι : A.carrier → (S.union T).surface.carrier} (hι : Topology.IsOpenEmbedding ι)
      (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) (M' := c.complexStructure.Curve) ι)
      (hc' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) (M' := c'.complexStructure.Curve) ι)
      (x : A.carrier) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve) (M' := c'.complexStructure.Curve)
        id (ι x) := by
    have : Nonempty A.carrier := ⟨x⟩
    have : Nonempty C.Curve := ⟨x⟩
    have hd := (StableMappingClass.Moduli.mdifferentiableOn_invFun hc hι (ι x)
      (Set.mem_range_self _)).mdifferentiableAt (hι.isOpen_range.mem_nhds (Set.mem_range_self _))
    refine (MDifferentiableAt.comp (M := c.complexStructure.Curve) (M' := C.Curve)
      (M'' := c'.complexStructure.Curve) (g := ι) (ι x) (hc' _) hd).congr_of_eventuallyEq ?_
    filter_upwards [hι.isOpen_range.mem_nhds (Set.mem_range_self x)] with y ⟨z, hz⟩
    exact (Function.invFun_eq ⟨z, hz⟩).symm
  have hl (i : PointIndex S m₁) : ∀ᶠ y in nhds (Sum.inl (c₁.point i) : (S.union T).surface.carrier),
      c'.coord (i.map (MarkedSurface.sumInl S T) (Fin.castAdd m₂)) y =
        c.coord (i.map (MarkedSurface.sumInl S T) (Fin.castAdd m₂)) y :=
    (nhds_inl (X := S.surface.carrier) (Y := T.surface.carrier) (c₁.point i)).symm ▸
      Filter.eventually_map.2 ((h'.2.2.2.2.1 i).trans (h.2.2.2.2.1 i).symm)
  have hr (i : PointIndex T m₂) : ∀ᶠ y in nhds (Sum.inr (c₂.point i) : (S.union T).surface.carrier),
      c'.coord (i.map (MarkedSurface.sumInr S T) (Fin.natAdd m₁)) y =
        c.coord (i.map (MarkedSurface.sumInr S T) (Fin.natAdd m₁)) y :=
    (nhds_inr (X := S.surface.carrier) (Y := T.surface.carrier) (c₂.point i)).symm ▸
      Filter.eventually_map.2 ((h'.2.2.2.2.2 i).trans (h.2.2.2.2.2 i).symm)
  refine ⟨?_, fun k => ?_, fun k => ?_, ?_⟩
  · rintro (x | x)
    · exact hhol c₁.complexStructure Topology.IsOpenEmbedding.inl h.1 h'.1 x
    · exact hhol c₂.complexStructure Topology.IsOpenEmbedding.inr h.2.1 h'.2.1 x
  · induction k using Fin.addCases with
    | left k => exact (h'.2.2.1 k).trans (h.2.2.1 k).symm
    | right k => exact (h'.2.2.2.1 k).trans (h.2.2.2.1 k).symm
  · induction k using Fin.addCases with
    | left k => exact (h.2.2.1 k) ▸ hl (.inr k)
    | right k => exact (h.2.2.2.1 k) ▸ hr (.inr k)
  · rintro ⟨a | b, hp⟩
    · have := hl (.inl ⟨a, Finset.inl_mem_disjSum.1 hp⟩)
      rw [show c₁.point (.inl ⟨a, _⟩) = a from c₁.point_inl _] at this
      exact this
    · have := hr (.inl ⟨b, Finset.inr_mem_disjSum.1 hp⟩)
      rw [show c₂.point (.inl ⟨b, _⟩) = b from c₂.point_inl _] at this
      exact this

/-- **Dilating the coordinates of the first curve spoils a union.** -/
theorem not_isUnion_dilation [Nonempty (PointIndex S m₁)] {c₁ : PointedCurve S m₁}
    {c₂ : PointedCurve T m₂} {c : PointedCurve (S.union T) (m₁ + m₂)}
    (h : PointedCurve.IsUnion c₁ c₂ c) :
    ¬ PointedCurve.IsUnion (c₁.dilation (fun _ => 1) 1) c₂ c := by
  intro h'
  obtain ⟨i⟩ := ‹Nonempty (PointIndex S m₁)›
  obtain ⟨hA, hs, h0⟩ := c₁.insertion.2 i
  have hev : ∀ᶠ y in nhds (c₁.point i), c₁.coord i y = 0 := by
    filter_upwards [h.2.2.2.2.1 i, h'.2.2.2.2.1 i] with y e e'
    have e1 := (e'.symm.trans e).symm
    rw [PointedCurve.coord_dilation] at e1
    have hf : PointedCurve.dilationFactor 1 1 ≠ 1 := by
      simp [PointedCurve.dilationFactor, -Complex.ofReal_exp]
    have e2 : (PointedCurve.dilationFactor 1 1 - 1) * c₁.coord i y = 0 := by
      linear_combination -e1
    exact (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 hf)
  obtain ⟨W, hW, hWo, hWm⟩ := eventually_nhds_iff.1
    (hev.and ((c₁.insertion.coord i).open_source.mem_nhds hs))
  have hsub : c₁.insertion.coord i '' W = {0} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨_, hWm, h0⟩, fun z ⟨y, hy, hyz⟩ => hyz ▸ (hW y hy).1⟩
  exact not_isOpen_singleton (0 : ℂ)
    (hsub ▸ (c₁.insertion.coord i).isOpen_image_of_subset_source hWo fun y hy => (hW y hy).2)

/-- **Two one-point spheres make a curve, whose vacua multiply**: a line at weights zero, none
when the first weight is not zero. -/
theorem exists_isUnion_spheres (w : Weight N K) (hw : w.1 ≠ 0) :
    ∃ c, PointedCurve.IsUnion OnePointSphere.curve OnePointSphere.curve c ∧
      ¬ PointedCurve.IsUnion (OnePointSphere.curve.dilation (fun _ => 1) 1) OnePointSphere.curve c ∧
      Module.finrank ℂ (vacua hN c fun _ => zeroWeight (K := K) hN) = 1 ∧
      ∀ l, (∀ p, l (MarkedSurface.sumInl _ _ p) = w) →
        (∀ p, l (MarkedSurface.sumInr _ _ p) = zeroWeight hN) →
          Module.finrank ℂ (vacua hN c l) = 0 := by
  obtain ⟨c, hc⟩ := PointedCurve.exists_isUnion OnePointSphere.curve OnePointSphere.curve
  let := Classical.decEq (PointIndex OnePointSphere.surface 0)
  have hline : Module.finrank ℂ
      (vacua hN OnePointSphere.curve fun _ => zeroWeight (K := K) hN) = 1 := by
    rw [vacua_eq_slVacua]
    obtain ⟨e, -⟩ := exists_slVacua_equiv_of_unique hN OnePointSphere.holomorphicOneForms_curve
      OnePointSphere.curve.insertion (pointWeight hN fun _ => zeroWeight (K := K) hN) rfl
    rw [e.finrank_eq, Module.finrank_self]
  refine ⟨c, hc, not_isUnion_dilation hc, ?_, fun l hl hr => ?_⟩
  · rw [finrank_vacua_union hN hc (fun _ => zeroWeight hN) (fun _ => zeroWeight hN) _
      (fun _ => rfl) (fun _ => rfl), hline, one_mul]
  · rw [finrank_vacua_union hN hc (fun _ => w) (fun _ => zeroWeight hN) l hl hr]
    have hbot : vacua hN OnePointSphere.curve (fun _ => w) = ⊥ := by
      rw [vacua_eq_slVacua]
      exact slVacua_eq_bot_of_unique hN OnePointSphere.holomorphicOneForms_curve _ _ hw
    rw [hbot, finrank_bot, zero_mul]

/-- **The identity pushes a form forward to itself, and to no other.** -/
theorem isPushforward_refl_iff {m : ℕ} (l : S.points → Weight N K)
    (Φ Φ' : Module.Dual ℂ (StateSpace hN l m)) :
    IsPushforward hN
      (⟨Diffeomorph.refl (𝓡 2) _ ∞, MarkedSurface.Morphism.isMarkedDiffeo_refl S⟩ :
        MarkedSurface.Morphism.MarkedDiffeo S S) l l (fun _ => rfl) Φ Φ' ↔ Φ' = Φ := by
  constructor
  · intro h
    exact PiTensorProduct.ext (MultilinearMap.ext fun u => h u u (fun _ => rfl) fun _ => rfl)
  · rintro rfl u u' hp hk
    congr 2
    funext i
    rcases i with p | k
    · exact hp p
    · exact hk k

end Points

/-- **Morphisms and unions do not give sewing**: some identification respects both and is no
identification with the vacua. -/
theorem exists_not_isVacuaIdentification_without_sewing :
    ∃ (V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 0)) (e : SectionIdentification V),
      (∀ (X Y : MarkedSurface.Labeled (LevelLabel (le_rfl : 2 ≤ 2) 0)) (f : X ⟶ Y) (x : V.obj X),
        IsSectionImage f (e X x) (e Y (V.map f x))) ∧
      (∀ (X Y : MarkedSurface.Labeled (LevelLabel (le_rfl : 2 ≤ 2) 0)) (x : V.obj X) (y : V.obj Y),
        IsSectionProduct (e X x) (e Y y) (e (X.sum Y) ((V.unionIso X Y).symm (x ⊗ₜ[ℂ] y)))) ∧
      ¬ IsVacuaIdentification V e :=
  let ⟨V, e, hm, hu, _, h⟩ := QuantisationTheory.VacuaRescale.exists_not_isVacuaIdentification
  ⟨V, e, hm, hu, h⟩

/-- **Subgroups are pushed forward**: the turn of the torus from the line of `a + b` to that of
`a` acts on the powers of the ghost theory by its integer alone, while the pulled back line, that of
`b`, has another frame. -/
theorem ghostFactor_turn (α : ℂ) (s : ℤ) {m : ℕ}
    (c : PointedCurve (TorusTurn.target (hN := (le_rfl : 2 ≤ 2)) (K := 1)).toMarkedSurface m) :
    ghostFactor α (TorusTurn.morphism (hN := (le_rfl : 2 ≤ 2)) (K := 1) s).toMorphism c =
        Complex.exp (-(Real.pi * Complex.I * α * s) / 2) ∧
      ¬ @IsFrameExponent flatTorus (PlumbedTorus.surfaceChartedSpace 0)
        (Submodule.span ℤ {Manifold.FlatTorus.windingClassTwo ℤ})
        (Submodule.span ℤ {Manifold.FlatTorus.windingClassOne ℤ}) 0 :=
  ⟨TorusTurn.ghostFactor_morphism α s c, TorusTurn.not_isFrameExponent_zero⟩

/-- **An image carries the change of frame**: some image of a section is at some curve not the
push-forward of the value times the scalar of the integer alone. -/
theorem exists_isSectionImage_not_anomaly :
    ∃ (X Y : MarkedSurface.Labeled (LevelLabel (le_rfl : 2 ≤ 2) 1)) (f : X ⟶ Y)
      (Φ : sectionSpace X) (Ψ : sectionSpace Y)
      (φ : MarkedSurface.Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface)
      (hφ : Quot.mk _ φ = f.toMorphism.isotopyClass) (m : ℕ)
      (c : PointedCurve X.toMarkedSurface m) (c' : PointedCurve Y.toMarkedSurface m),
      IsSectionImage f Φ Ψ ∧ PointedCurve.IsImage φ c c' ∧
        ¬ IsPushforward le_rfl φ (labelWeight X) (labelWeight Y)
          (fun p => congrArg LevelLabel.weight (f.preservesLabels φ hφ p))
          (frameFactor (centralCharge 2 1) 0 f.toMorphism.weight • Φ.1 m c) (Ψ.1 m c') :=
  let ⟨Φ, Ψ, c, c', h, hc, hn⟩ :=
    QuantisationTheory.VacuaTests.exists_isSectionImage_not_anomaly (le_rfl : 2 ≤ 2) one_pos 0
  ⟨_, _, _, Φ, Ψ, _, rfl, 1, c, c', h, hc, hn⟩

/-- **Values are pushed along the diffeomorphisms of the class only.** -/
theorem exists_isSectionImage_not_outside_class :
    ∃ (X : MarkedSurface.Labeled (LevelLabel (le_rfl : 2 ≤ 2) 1)) (f : X ⟶ X)
      (Φ : sectionSpace X)
      (φ : MarkedSurface.Morphism.MarkedDiffeo X.toMarkedSurface X.toMarkedSurface)
      (hl : ∀ p : X.toMarkedSurface.points,
        labelWeight X ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = labelWeight X p)
      (c c' : PointedCurve X.toMarkedSurface 0),
      IsSectionImage f Φ Φ ∧ PointedCurve.IsImage φ c c' ∧
        ghostFactor (centralCharge 2 1 / 2) f.toMorphism c' = 1 ∧
        ¬ IsPushforward le_rfl φ (labelWeight X) (labelWeight X) hl
          ((1 : ℂ) • Φ.1 0 c) (Φ.1 0 c') :=
  let ⟨Φ, h, hc, hz, hn⟩ := QuantisationTheory.VacuaTests.exists_isSectionImage_not_outside_class
  ⟨_, _, Φ, _, _, _, _, h, hc, hz, hn⟩

/-- **Pushing forward and not back**: one turn of a point of label one multiplies by `i` and not
by `-i`. -/
theorem exists_isSectionImage_turn :
    ∃ Φ : sectionSpace QuantisationTheory.VacuaTests.boxSphere,
      IsSectionImage QuantisationTheory.VacuaTests.boxTurn Φ (Complex.I • Φ) ∧
        ¬ IsSectionImage QuantisationTheory.VacuaTests.boxTurn Φ ((-Complex.I) • Φ) :=
  QuantisationTheory.VacuaTests.exists_isSectionImage_turn

/-- **Products are read at curves with further points**: two spheres without marked points have
no others, and zero is no product of two sections there. -/
theorem exists_not_isSectionProduct_zero :
    ∃ (X : MarkedSurface.Labeled (LevelLabel (le_rfl : 2 ≤ 2) 1)) (Φ Φ' : sectionSpace X),
      IsEmpty (PointedCurve X.toMarkedSurface 0) ∧ ¬ IsSectionProduct Φ Φ' 0 :=
  FarTopology.ConformalBlocks.exists_not_isSectionProduct_zero 2 le_rfl 1

/-- **A union sees the coordinates of the second curve.** -/
theorem exists_not_isUnion_coord_right :
    ∃ (S T : MarkedSurface) (m₁ m₂ : ℕ) (c₁ : PointedCurve S m₁) (c₂ c₂' : PointedCurve T m₂)
      (c : PointedCurve (S.union T) (m₁ + m₂)),
      PointedCurve.IsUnion c₁ c₂ c ∧ c₂'.complexStructure = c₂.complexStructure ∧
        (∀ i, c₂'.point i = c₂.point i) ∧ ¬ PointedCurve.IsUnion c₁ c₂' c :=
  let ⟨c, hc⟩ := PointedCurve.exists_isUnion OnePointSphere.curve OnePointSphere.curve
  ⟨_, _, _, _, _, _, OnePointSphere.curve.dilation (fun _ => 1) 1, c, hc, rfl, fun _ => rfl,
    QuantisationTheory.VacuaTests.not_isUnion_dilation_right hc⟩

/-- **A union sees the complex structures**, not only points and coordinates. -/
theorem exists_not_isUnion_structure :
    ∃ (S : MarkedSurface) (c₀ c₁ : PointedCurve S 1) (c : PointedCurve (S.union S) (1 + 1)),
      PointedCurve.IsUnion c₀ c₀ c ∧
      (∀ i, c₁.point i = c₀.point i ∧ c₁.coord i =ᶠ[nhds (c₀.point i)] c₀.coord i) ∧
      ¬ PointedCurve.IsUnion c₁ c₀ c :=
  QuantisationTheory.VacuaTests.exists_not_isUnion_structure

open PlumbedTorus QuantisationTheory.VacuaTests in
/-- **A union sees the second structure too**: the mirror image of the last test. -/
theorem exists_not_isUnion_structure_right :
    ∃ (S : MarkedSurface) (c₀ c₁ : PointedCurve S 1) (c : PointedCurve (S.union S) (1 + 1)),
      PointedCurve.IsUnion c₀ c₀ c ∧
      (∀ i, c₁.point i = c₀.point i ∧ c₁.coord i =ᶠ[nhds (c₀.point i)] c₀.coord i) ∧
      ¬ PointedCurve.IsUnion c₀ c₁ c := by
  let r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
    fun _ => rayOfNeZero ℝ _ Manifold.FlatTorus.single_zero_one_ne_zero
  obtain ⟨c, hc⟩ := PointedCurve.exists_isUnion (torusCurve r' 0) (torusCurve r' 0)
  refine ⟨_, torusCurve r' 0, torusCurve r' 1, c, hc, fun i => ?_, fun h =>
    not_isExtension_torusCurve_one r' _ hc.isExtension.2 h.isExtension.2⟩
  rcases i with p | k
  · exact (Finset.notMem_empty _ p.2).elim
  · obtain ⟨hp₀, hc₀⟩ := torusCurve_inr r' 0 k
    obtain ⟨hp₁, hc₁⟩ := torusCurve_inr r' 1 k
    refine ⟨hp₁.trans hp₀.symm, ?_⟩
    rw [hp₀, hc₀, hc₁]
    exact midChart_eventuallyEq 1 0

/-- **The morphisms are determined, not only constrained**: the clause on morphisms names one
section, so an identified functor acts on every morphism as the vacua do. -/
theorem isVacuaIdentification_map_eq {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    {V : BordismB.ModularFunctor (LevelLabel hN K)} {e : SectionIdentification V}
    (he : IsVacuaIdentification V e) {X Y : MarkedSurface.Labeled (LevelLabel hN K)} (f : X ⟶ Y)
    (x : V.obj X) (Ψ : sectionSpace Y) (hΨ : IsSectionImage f (e X x) Ψ) :
    e Y (V.map f x) = Ψ :=
  (existsUnique_isSectionImage f (e X x)).unique (he.1 X Y f x) hΨ

/-- **One functor**: any two functors identified with the vacua are isomorphic, once the glueing
of one is rescaled label by label, the freedom which every modular functor has. -/
theorem exists_isomorphism_of_isVacuaIdentification {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    {V W : BordismB.ModularFunctor (LevelLabel hN K)} {e : SectionIdentification V}
    {e' : SectionIdentification W} (he : IsVacuaIdentification V e)
    (he' : IsVacuaIdentification W e') :
    ∃ a : LevelLabel hN K → ℂˣ,
      Nonempty (BordismB.ModularFunctor.Isomorphism (rescale a V) W) :=
  IsVacuaModularFunctor.exists_isomorphism_rescale ⟨e, he⟩ ⟨e', he'⟩

/-- **In an identification a full turn at a point of label one is `i`**, on the sphere. -/
theorem exists_turn_eq {V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 1)}
    {e : SectionIdentification V} (he : IsVacuaIdentification V e) :
    ∃ x : V.obj QuantisationTheory.VacuaTests.boxSphere, x ≠ 0 ∧
      V.map QuantisationTheory.VacuaTests.boxTurn x = Complex.I • x := by
  obtain ⟨Φ, hΦ, h⟩ := exists_isSectionImage_turn
  obtain ⟨x, rfl⟩ := (e _).surjective Φ
  refine ⟨x, fun hx => h ?_, (e _).injective ?_⟩
  · simpa only [hx, map_zero, smul_zero] using hΦ
  · rw [isVacuaIdentification_map_eq he _ x _ hΦ, map_smul]

/-- At the curves with the complex atlas `A` the section `Ψ` has the values of `Φ`, pushed forward
along the diffeomorphisms of `f`, times `z`. -/
def ActsBy {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {X Y : MarkedSurface.Labeled (LevelLabel hN K)} (f : X ⟶ Y)
    (A : ChartedSpace ℂ Y.toMarkedSurface.surface.carrier) (z : ℂ) (Φ : sectionSpace X)
    (Ψ : sectionSpace Y) : Prop :=
  ∀ (φ : MarkedSurface.Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface)
    (hφ : Quot.mk _ φ = f.toMorphism.isotopyClass) (m : ℕ)
    (c : PointedCurve X.toMarkedSurface m) (c' : PointedCurve Y.toMarkedSurface m),
    PointedCurve.IsImage φ c c' → c'.complexStructure.chartedSpace = A →
      IsPushforward hN φ (labelWeight X) (labelWeight Y)
        (fun p => congrArg LevelLabel.weight (f.preservesLabels φ hφ p)) (z • Φ.1 m c) (Ψ.1 m c')

/-- **In an identification a morphism which keeps the Lagrangian subgroup** acts by the scalar
`exp (-π i c s / 4)` of its integer `s`, at every level and in every genus. -/
theorem isVacuaIdentification_of_push_eq {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    {V : BordismB.ModularFunctor (LevelLabel hN K)} {e : SectionIdentification V}
    (he : IsVacuaIdentification V e) {X Y : MarkedSurface.Labeled (LevelLabel hN K)} (f : X ⟶ Y)
    (hf : MarkedSurface.Morphism.push f.toMorphism.isotopyClass X.toMarkedSurface.lagrangian =
      Y.toMarkedSurface.lagrangian) (A) (x : V.obj X) :
    ActsBy f A (Complex.exp (-(Real.pi * Complex.I * (K * (N ^ 2 - 1) / (K + N)) *
      f.toMorphism.weight / 4))) (e X x) (e Y (V.map f x)) :=
  fun φ hφ m c c' h _ => by
    have e₁ := he.1 X Y f x φ hφ m c c' h
    rw [ghostFactor_of_push_eq _ hf, centralCharge] at e₁
    convert e₁ using 3
    ring

/-- The identity of the torus from the line of the second circle to that of the first, with the
integer `1`, at the level one of `sl(2)`. -/
def circleMorphism : MarkedSurface.Labeled.mk (Λ := LevelLabel (le_rfl : 2 ≤ 2) 1)
      (MarkedSurface.markedTorus ∅ Manifold.FlatTorus.single_zero_one_ne_zero
        isIntegralLagrangian_flatTorus_span_windingClassTwo)
      (fun p => absurd p.2 (Finset.notMem_empty _)) ⟶
    MarkedSurface.Labeled.mk
      (MarkedSurface.markedTorus ∅ Manifold.FlatTorus.single_zero_one_ne_zero
        isIntegralLagrangian_flatTorus_span_windingClassOne)
      (fun p => absurd p.2 (Finset.notMem_empty _)) :=
  ⟨MarkedSurface.torusIdentity _ _ 1, fun _ _ p => absurd p.2 (Finset.notMem_empty _)⟩

/-- **In an identification the change of frame counts**: on the torus with `τ = 2 π i / P` the
identity from the line of one circle to that of the other, with the integer `1`, acts by
`|τ| ^ (1 / 2) exp (-π i / 4)`. -/
theorem isVacuaIdentification_torus
    {V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 1)} {e : SectionIdentification V}
    (he : IsVacuaIdentification V e) (x) :
    ActsBy circleMorphism (PlumbedTorus.surfaceChartedSpace 0)
      (Complex.exp (Real.log (2 * Real.pi / PlumbedTorus.period) / 2) *
        Complex.exp (-(Real.pi * Complex.I) / 4))
      (e _ x) (e _ (V.map circleMorphism x)) := by
  intro φ hφ m c c' h hc
  have e₁ := he.1 _ _ circleMorphism x φ hφ m c c' h
  have hΛ : @IsFrameExponent flatTorus c'.complexStructure.chartedSpace
      (Submodule.span ℤ {Manifold.FlatTorus.windingClassTwo ℤ})
      (Submodule.span ℤ {Manifold.FlatTorus.windingClassOne ℤ})
      (Real.log (2 * Real.pi / PlumbedTorus.period)) :=
    hc ▸ (PlumbedTorus.isFrameExponent_circles _).2 rfl
  have e₂ := ghostFactor_torusIdentity isIntegralLagrangian_flatTorus_span_windingClassTwo
    isIntegralLagrangian_flatTorus_span_windingClassOne 1 (centralCharge 2 1 / 2) c' hΛ
  convert e₁ using 3
  refine Eq.trans ?_ e₂.symm
  congr 2 <;> norm_num [centralCharge] <;> ring

end FarTopology.ConformalBlocks.VacuaFunctorTest

end
