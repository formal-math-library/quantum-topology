/-
Tests of `Published3.IsStickTrefoil`.
-/
import Canon.Published3.Knot.StickTrefoil
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.PolygonExamples
import Canon.Lemmas.Diagram.PolygonFamilies
import Canon.Lemmas.Diagram.PolygonRoundingIsotopy
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.FibrewiseIsotopy
import Canon.Lemmas.Knot.PlaneDisc
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.PiecewiseLinear.PolygonChain

/-!
# Tests of the stick trefoils

A hexagon that is a stick trefoil; polygons that are left-handed or right-handed trefoils; linear
maps and another choice of the first vertex; the vertices of a stick trefoil are distinct, and they
do not lie in a plane.
-/

namespace Published3.StickTrefoilSanity

open Knot Set Diagram.PolygonWitness PiecewiseLinear
open scoped Manifold

variable {v : Fin 6 → EuclideanSpace ℝ (Fin 3)}

/-! ### An example -/

/-- Two links of space with the same diagram have ambient isotopic images, whatever their
orientations are. -/
theorem ambientIsotopic_carrier_of_isDiagramOf {k : ℕ} {P : Diagram.PD} {o o' : P.Orientation}
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L) (h' : P.IsDiagramOf o' L') :
    AmbientIsotopic L.carrier L'.carrier := by
  obtain ⟨ε, hε⟩ := h.exists_reorient o'
  obtain ⟨σ, hσ⟩ := hε.equivalent h'
  have := hσ.ambientIsotopic_carrier
  rwa [Link.carrier_reindex, Link.carrier_reorient] at this

/-- The hexagon with the vertices `(1,1,2)`, `(-3,-3,-3)`, `(1,-3,0)`, `(-1,1,0)`, `(-2,-1,1)` and
`(1,-1,-2)` is a left-handed trefoil. -/
theorem ambientIsotopic_trefoilHexagon :
    AmbientIsotopic (polygonPath trefoilHexagon '' (univ ×ˢ Ico (0 : ℝ) 1))
      leftTrefoil.carrier := by
  obtain ⟨o, L, hL, hiso⟩ := Diagram.PolygonExamples.trefoilHexagon_isDiagramOfPolygons
    |>.exists_isDiagramOf_ambientIsotopic
  refine (Diagram.polygonCarrier_single trefoilHexagon ▸ hiso).trans ?_
  exact ambientIsotopic_carrier_of_isDiagramOf hL Diagram.PD.isDiagramOf_trefoilCode_leftTrefoil

/-- These points are the vertices of a stick trefoil. -/
theorem isStickTrefoil_trefoilHexagon : IsStickTrefoil trefoilHexagon := by
  refine ⟨fun p hp q hq h => ?_, ambientIsotopic_trefoilHexagon.coarseEquivalent⟩
  have e := @Diagram.PolygonExamples.trefoilHexagon_injOn (⟨0, p.1⟩, p.2) ⟨mem_univ _, hp.2⟩
    (⟨0, q.1⟩, q.2) ⟨mem_univ _, hq.2⟩ h
  rw [Prod.mk.injEq, Sigma.mk.injEq] at e
  exact Prod.ext (eq_of_heq e.1.2) e.2

/-! ### Properties -/

/-- A simple hexagon that is ambient isotopic to the left-handed or to the right-handed trefoil is a
stick trefoil. -/
theorem isStickTrefoil_of_ambientIsotopic
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1))
    (h : AmbientIsotopic (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1)) leftTrefoil.carrier ∨
      AmbientIsotopic (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1)) rightTrefoil.carrier) :
    IsStickTrefoil v := by
  refine ⟨hv, ?_⟩
  rcases h with h | h
  · exact h.coarseEquivalent
  · obtain ⟨φ, hφ⟩ := h.exists_homeomorph
    refine ⟨φ.trans mirrorMap.symm.toHomeomorph, ?_⟩
    refine (image_comp mirrorMap.symm φ _).trans ?_
    rw [hφ, carrier_rightTrefoil_eq_image]
    exact mirrorMap.toEquiv.symm_image_image _

/-- A linear automorphism of space, for instance a rotation or a reflection, carries stick trefoils
to stick trefoils. -/
theorem isStickTrefoil_map (h : IsStickTrefoil v)
    (f : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsStickTrefoil fun i => f (v i) := by
  refine ⟨fun p hp q hq e => h.1 hp hq (f.injective ?_), ?_⟩
  · rwa [polygonPath_linear_comp, polygonPath_linear_comp] at e
  · obtain ⟨φ, hφ⟩ := h.2
    refine ⟨f.symm.toHomeomorph.trans φ, ?_⟩
    rw [image_image, ← hφ, image_image]
    refine image_congr fun p _ => congrArg φ ?_
    rw [polygonPath_linear_comp]
    exact f.symm_apply_apply _

/-- The first vertex of a stick trefoil may be chosen at will. -/
theorem isStickTrefoil_rotate (h : IsStickTrefoil v) (k : Fin 6) :
    IsStickTrefoil fun i => v (i + k) := by
  have e (p : Fin 6 × ℝ) :
      polygonPath (fun i => v (i + k)) p = polygonPath v (p.1 + k, p.2) := by
    rw [polygonPath, polygonPath, add_right_comm]
  have him : polygonPath (fun i => v (i + k)) '' (univ ×ˢ Ico (0 : ℝ) 1) =
      polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1 + k, p.2), ⟨mem_univ _, hp.2⟩, (e p).symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1 - k, p.2), ⟨mem_univ _, hp.2⟩, by rw [e, sub_add_cancel]⟩
  refine ⟨fun p hp q hq hpq => ?_, him.symm ▸ h.2⟩
  rw [e, e] at hpq
  have := @h.1 (p.1 + k, p.2) ⟨mem_univ _, hp.2⟩ (q.1 + k, q.2) ⟨mem_univ _, hq.2⟩ hpq
  simpa [Prod.ext_iff] using this

/-- The vertices of a stick trefoil are distinct. -/
theorem injective_of_isStickTrefoil (h : IsStickTrefoil v) : Function.Injective v := by
  intro i j hij
  have := @h.1 (i, 0) ⟨mem_univ _, by simp⟩ (j, 0) ⟨mem_univ _, by simp⟩
    (by simpa [polygonPath] using hij)
  exact congrArg Prod.fst this

/-- A hexagon whose vertical projection to the plane has no double points is no stick trefoil. -/
theorem not_isStickTrefoil_of_injOn_shadow
    (h : InjOn (fun q => (polygonPath v q 0, polygonPath v q 1)) (univ ×ˢ Ico (0 : ℝ) 1)) :
    ¬ IsStickTrefoil v := by
  have hv := (ambientIsotopic_circle_of_injOn_shadow h).exists_homeomorph
  rw [← show unknot.carrier = {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} from
    Set.ext fun p => mem_carrier_unknot_iff] at hv
  obtain ⟨φ, hφ⟩ := hv
  rintro ⟨-, ψ, hψ⟩
  refine not_coarseEquivalent_leftTrefoil_unknot ⟨ψ.symm.trans φ, ?_⟩
  refine (image_comp φ ψ.symm _).trans ?_
  rw [← hψ]
  exact (congrArg _ (ψ.toEquiv.symm_image_image _)).trans hφ

/-- No flat hexagon is a stick trefoil. -/
theorem not_isStickTrefoil_of_flat (hv : ∀ i, v i 2 = 0) : ¬ IsStickTrefoil v := by
  intro h
  refine not_isStickTrefoil_of_injOn_shadow (fun p hp q hq e => h.1 hp hq ?_) h
  have h₂ (p : Fin 6 × ℝ) : polygonPath v p 2 = 0 := by
    simp [polygonPath, AffineMap.lineMap_apply_module, hv]
  ext i
  fin_cases i
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e
  · exact (h₂ p).trans (h₂ q).symm

end Published3.StickTrefoilSanity
