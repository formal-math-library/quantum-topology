/-
Tests for pseudo-developing maps.
-/
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Lemmas.Links3.ThreeDIndex.EdgeHolonomy
import Canon.Lemmas.ThreeDIndex.ConedFigureEight
import Canon.Published3.ThreeDIndex.PseudoDevelopingMap

/-!
# Tests for `Published3.PseudoDevelopingMap`

* The shape parameters solve the edge equations, and every solution comes from a pseudo-developing
  map, which is unique up to the lifts of the tetrahedra.
* The holonomy is that of `HasDevelopingHolonomy`.
* Examples: the two regular tetrahedra of the complement of the figure-eight knot, the equation
  between its two shape parameters, and a triangulation without pseudo-developing maps.
-/

namespace Published3.PseudoDevelopingMapSanity

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealExamples Hyperbolic
open UpperHalfSpace (edgeParameters)
open scoped MatrixGroups

attribute [local instance] sphereMoebiusAction

/-- The shape parameters of a pseudo-developing map solve the edge equations. -/
theorem prod_edgeParameters : ∀ {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (D : PseudoDevelopingMap T) (e : T.Edge),
      ∏ t, ∏ j, edgeParameters (shapeParameter (D.vertex t)) j ^ T.edgeCount e t j = 1 := by
  intro M _ T D
  exact (IdealShapes.deckHolonomy_eq_one_iff D.isOrientedIdeal D.injective_vertex
    D.deck_smul_vertex).1 D.deckHolonomy_eq_one

/-- A Möbius transformation takes the vertices of a tetrahedron to `∞`, `0`, `1` and the shape
parameter, which is neither zero nor one. -/
theorem exists_smul_eq : ∀ {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (D : PseudoDevelopingMap T) (t : T.Tet), (∃ g : SL(2, ℂ), ∀ a, (g : PSL(2, ℂ)) • D.vertex t a =
        idealVertices (shapeParameter (D.vertex t)) a) ∧
      shapeParameter (D.vertex t) ≠ 0 ∧ shapeParameter (D.vertex t) ≠ 1 := by
  intro M _ T D t
  have hv := D.injective_vertex t
  obtain ⟨g, hg⟩ := exists_moebius_eq_infty_zero_one _ (hv.ne (by decide)) (hv.ne (by decide))
    (hv.ne (by decide)) (hv.ne (by decide))
  have hi : Function.Injective (idealVertices (shapeParameter (D.vertex t))) := by
    rw [idealVertices, ← hg]
    exact (MulAction.injective _).comp hv
  exact ⟨⟨g, congrFun hg⟩,
    fun h => absurd (hi (a₁ := 3) (a₂ := 1) (congrArg ((↑) : ℂ → OnePoint ℂ) h)) (by decide),
    fun h => absurd (hi (a₁ := 3) (a₂ := 2) (congrArg ((↑) : ℂ → OnePoint ℂ) h)) (by decide)⟩

/-- Every solution of the edge equations of an oriented ideal triangulation consists of the shape
parameters of a pseudo-developing map. -/
theorem exists_shapeParameter_eq : ∀ {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {z : T.Tet → ℂ}, T.IsOrientedIdeal → (∀ t, z t ≠ 0 ∧ z t ≠ 1) →
      (∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) →
        ∃ D : PseudoDevelopingMap T, ∀ t, shapeParameter (D.vertex t) = z t := by
  intro M _ T z hT hz he
  have hv (t : T.Tet) := IdealShapes.injective_idealVertices (hz t)
  obtain ⟨deck, hdeck⟩ := IdealShapes.exists_deck T hv
  have hs (t : T.Tet) : shapeParameter (idealVertices (z t)) = z t :=
    shapeParameter_infty_zero_one _
  refine ⟨⟨⟨fun t => idealVertices (z t), deck, hdeck,
    (IdealShapes.deckHolonomy_eq_one_iff hT hv hdeck).2 fun e => ?_⟩, hT, hv⟩, hs⟩
  rw [← he e]
  exact Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun j _ => by rw [hs]

/-- Two pseudo-developing maps with the same shape parameters differ by the lifts of the
tetrahedra. -/
theorem exists_changeLifts_eq : ∀ {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (D D' : PseudoDevelopingMap T),
      (∀ t, shapeParameter (D.vertex t) = shapeParameter (D'.vertex t)) →
        ∃ k, D'.toDevelopingData = D.toDevelopingData.changeLifts k := by
  intro M _ T D D' h
  have key (t : T.Tet) : ∃ k : PSL(2, ℂ), ∀ a, k • D.vertex t a = D'.vertex t a := by
    obtain ⟨g, hg⟩ := (exists_smul_eq D t).1
    obtain ⟨g', hg'⟩ := (exists_smul_eq D' t).1
    exact ⟨(g' : PSL(2, ℂ))⁻¹ * (g : PSL(2, ℂ)), fun a => by
      rw [mul_smul, inv_smul_eq_iff, hg, hg', h]⟩
  choose k hk using key
  refine ⟨k, ?_⟩
  have hv : D'.vertex = (D.toDevelopingData.changeLifts k).vertex := by
    funext t a
    exact (hk t a).symm
  have hd : D'.deck = (D.toDevelopingData.changeLifts k).deck := by
    funext f
    refine eq_of_smul_eq (a := fun i => D'.vertex (T.side (f, true)).1
      (T.perm f ((T.side (f, false)).2.succAbove i))) ((D'.injective_vertex _).comp
        ((T.perm f).injective.comp Fin.succAbove_right_injective)) fun i => ?_
    rw [D'.deck_smul_vertex f _ (Fin.succAbove_ne _ _), hv,
      (D.toDevelopingData.changeLifts k).deck_smul_vertex f _ (Fin.succAbove_ne _ _)]
  exact DevelopingData.ext hv hd

/-- The shapes of a pseudo-developing map develop with the holonomy `ρ` exactly when `ρ` takes the
loops through the faces to the holonomies of the faces.  A loop through a face carries positions on
the first side to positions on the second, so the inverse appears. -/
theorem hasDevelopingHolonomy_iff : ∀ {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {x₀ : M} {z : T.Tet → ℂ} {ρ : FundamentalGroup M x₀ →* PSL(2, ℂ)}, T.IsOrientedIdeal →
      (∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) →
        (T.HasDevelopingHolonomy z ρ ↔ ∃ (D : PseudoDevelopingMap T)
          (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)),
            (∀ t, shapeParameter (D.vertex t) = z t) ∧
              ∀ f, D.deck f = (ρ (T.crossingLoop γ f))⁻¹) := by
  intro M _ T x₀ z ρ hT he
  constructor
  · rintro ⟨hz, γ, g, hg⟩
    have hs (t : T.Tet) :
        shapeParameter (fun a => (g t : PSL(2, ℂ)) • idealVertices (z t) a) = z t :=
      (shapeParameter_smul _ _).trans (shapeParameter_infty_zero_one _)
    have hv (t : T.Tet) : Function.Injective fun a => (g t : PSL(2, ℂ)) • idealVertices (z t) a :=
      (MulAction.injective _).comp (IdealShapes.injective_idealVertices (hz t))
    have hdeck (f : T.Face) (b : Fin 4) (hb : b ≠ (T.side (f, false)).2) :
        (ρ (T.crossingLoop γ f))⁻¹ • (g (T.side (f, true)).1 : PSL(2, ℂ)) •
          idealVertices (z (T.side (f, true)).1) (T.perm f b) =
            (g (T.side (f, false)).1 : PSL(2, ℂ)) • idealVertices (z (T.side (f, false)).1) b := by
      obtain ⟨A, hA, h⟩ := hg f
      rw [inv_smul_eq_iff, ← hA, ← mul_smul]
      exact (h b hb).symm
    refine ⟨⟨⟨fun t a => (g t : PSL(2, ℂ)) • idealVertices (z t) a,
      fun f => (ρ (T.crossingLoop γ f))⁻¹, hdeck,
        (IdealShapes.deckHolonomy_eq_one_iff hT hv hdeck).2 fun e => ?_⟩, hT, hv⟩, γ, hs,
          fun f => rfl⟩
    rw [← he e]
    exact Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun j _ => by rw [hs]
  · rintro ⟨D, γ, hz, hd⟩
    obtain rfl : (fun t => shapeParameter (D.vertex t)) = z := funext hz
    choose g hg using fun t => (exists_smul_eq D t).1
    refine ⟨fun t => (exists_smul_eq D t).2, γ, fun t => (g t)⁻¹, fun f => ?_⟩
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ (T.crossingLoop γ f))
    refine ⟨A, hA, fun b hb => ?_⟩
    change ((A : PSL(2, ℂ)) * (g _ : PSL(2, ℂ))⁻¹) • idealVertices _ b =
      (g _ : PSL(2, ℂ))⁻¹ • idealVertices _ _
    have h := D.deck_smul_vertex f b hb
    rw [hd, ← hA, inv_smul_eq_iff] at h
    rw [mul_smul, ← hg, ← hg, inv_smul_smul, inv_smul_smul, h]

/-- Example: the complement of the figure-eight knot consists of two regular ideal tetrahedra. -/
theorem exists_figureEight : ∃ D : PseudoDevelopingMap figureEight,
    ∀ t, shapeParameter (D.vertex t) = FigureEightCusp.ω :=
  have h := FigureEightCusp.isCompleteShape_figureEight
  exists_shapeParameter_eq h.1 h.2.1 h.2.2.1

/-- Example: the equation between the shape parameters of the two tetrahedra of the complement of
the figure-eight knot. -/
theorem shapeParameter_figureEight : ∀ D : PseudoDevelopingMap figureEight,
    shapeParameter (D.vertex false) ^ 2 * (shapeParameter (D.vertex true) - 1) ^ 2 =
      shapeParameter (D.vertex true) * (1 - shapeParameter (D.vertex false)) := by
  intro D
  have h := prod_edgeParameters D (figureEight.edge false ⟨{0, 1}, rfl⟩)
  have hz := sub_ne_zero.2 (exists_smul_eq D false).2.2.symm
  have hw := (exists_smul_eq D true).2.1
  simp only [Fintype.prod_bool, Fin.prod_univ_three, FigureEightCusp.edgeCount_figureEight,
    edgeParameters] at h
  simp at h
  field_simp at h
  linear_combination h

/-- The figure-eight triangulation with its ideal vertex replaced by a point has no
pseudo-developing map. -/
theorem isEmpty_conedFigureEight :
    IsEmpty (PseudoDevelopingMap IndexExamples.conedFigureEight) :=
  ⟨fun D => D.isOrientedIdeal.1 false 0⟩

end Published3.PseudoDevelopingMapSanity
