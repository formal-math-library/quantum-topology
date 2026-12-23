/-
Tests for the identity diagrams of the skein category.
-/
import Canon.Lemmas.RibbonGraph.FullTwist
import Canon.Lemmas.RibbonGraph.Surface.FigureEq
import Canon.Lemmas.RibbonGraph.Surface.Skein
import Canon.Published2.SkeinCategory.IdentityDiagram

/-!
# Tests for the identity diagrams of the skein category

The identity diagram of an object is an identity diagram, and every other identity diagram of the
object is isotopic to it. Every identity diagram gives the identity morphism of the skein category,
its points are those over the points of the object, and it has no coupon; the ribbon with a full
twist of its framing is no identity diagram.
-/

namespace Published2.SkeinCategory.IdentityDiagramSanity

open CategoryTheory MonoidalCategory TopologicalSpace RibbonGraphB Set
open scoped ContDiff Manifold

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M}

/-- Example. The identity diagram of an object is an identity diagram. -/
theorem isIdentityDiagram_identityDiagram (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    IsIdentityDiagram (identityDiagram X) :=
  SurfaceDiagram.isVertical_verticals X

/-- Value. The identity diagram of an object has one ribbon for each point `a` of the object, which
is over this point at all heights and has its colour and its direction. -/
theorem exists_ribbon_identityDiagram (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    ∃ e : X.pts ≃ Fin (identityDiagram X).graph.ribbons, ∀ a : X.pts,
      (∀ s, (identityDiagram X).strand (e a) s = (a.1.1.proj, s)) ∧
        (identityDiagram X).colouring.ribbon (e a) = a.1.2.1 ∧
          (identityDiagram X).graph.dir (e a) = a.1.2.2 := by
  refine ⟨X.enum.symm, fun a => ⟨fun s => ?_, ?_, ?_⟩⟩
  · change ((X.enum (X.enum.symm a)).1.1.proj, s) = _
    rw [Equiv.apply_symm_apply]
  · change (X.enum (X.enum.symm a)).1.2.1 = _
    rw [Equiv.apply_symm_apply]
  · change (X.enum (X.enum.symm a)).1.2.2 = _
    rw [Equiv.apply_symm_apply]

/-- Property. In the skein category an identity diagram is the identity morphism. -/
theorem homMk_eq_id [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
    {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {E : SurfaceDiagram U X X} (h : IsIdentityDiagram E) :
    SkeinCat.homMk k θ E = 𝟙 (SkeinCat.obj k θ X) :=
  SkeinCat.homMk_eq_id k θ h

/-- Property. Over a surface that is not empty every identity diagram of an object is isotopic to
the diagram `identityDiagram` of the object. -/
theorem isomorphic_identityDiagram [T2Space M] {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {E : SurfaceDiagram U X X} (h : IsIdentityDiagram E) {p : M} (hp : p ∈ U) :
    E.Isomorphic (identityDiagram X) :=
  .rel _ _ (.inl (SurfaceDiagram.isotopicB_of_figure_eq
    ((isIdentityDiagram_identityDiagram X).trans h.symm) hp))

/-- Property. An identity diagram has no coupon. -/
theorem coupons_eq_zero {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {E : SurfaceDiagram U X X}
    (h : IsIdentityDiagram E) : E.graph.coupons = 0 := by
  by_contra hc
  have h2 : E.figure.2 = ∅ := congrArg Prod.snd h
  exact (range_eq_empty_iff.1 h2).false ⟨0, Nat.pos_of_ne_zero hc⟩

/-- Property. The points of an identity diagram are the points of `M × [0, 1]` over the points of
the object. -/
theorem mem_support_iff {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {E : SurfaceDiagram U X X}
    (h : IsIdentityDiagram E) (q : M × ℝ) :
    q ∈ E.support ↔ (∃ a ∈ X.pts, a.1.proj = q.1) ∧ q.2 ∈ Icc (0 : ℝ) 1 := by
  have h1 : E.figure.1 = X.cylinder.1 := congrArg Prod.fst h
  constructor
  · rintro (hq | hq)
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hq
      have hz := h1.subset ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
      obtain ⟨a, ha, t, ht, x, -, y, -, w, e⟩ := hz
      have e1 : E.strand r s = (a.1.proj, t) := congrArg Prod.fst e
      rw [e1]
      exact ⟨⟨a, ha, rfl⟩, ht⟩
    · obtain ⟨c, -⟩ := mem_iUnion.1 hq
      exact (Fin.cast (coupons_eq_zero h) c).elim0
  · rintro ⟨⟨a, ha, hp⟩, ht⟩
    obtain ⟨r, s, hs, x, -, y, -, c, e⟩ := h1.superset
      (⟨a, ha, q.2, ht, 1, one_pos, 1, one_pos, 0, rfl⟩ :
        ((a.1.proj, q.2), (0, 0, 1 * outward a.2.2),
          (1 * (a.1.snd : ℝ × ℝ).1, 1 * (a.1.snd : ℝ × ℝ).2, 0), a.2.1) ∈ X.cylinder.1)
    have e1 : (a.1.proj, q.2) = E.strand r s := congrArg Prod.fst e
    exact Or.inl (mem_iUnion.2 ⟨r, s, hs, by rw [← e1, hp]⟩)

/-- Non-example. The vertical ribbon over the centre of the square whose framing makes a full turn
is no identity diagram. -/
theorem not_isIdentityDiagram_fullTwist (V : C) (d : Bool) :
    ¬ IsIdentityDiagram (Diagram.fullTwist V d).toSurface := by
  intro h
  have h1 := congrArg Prod.fst ((Diagram.isVertical_toSurface_iff _).1 h)
  have ht : twistAngle (1 / 2) = Real.pi := by
    have hs : smoothStep (4 / 9) (5 / 9) (1 / 2) = 1 / 2 := by
      have e : ((1 / 2 : ℝ) - 4 / 9) / (5 / 9 - 4 / 9) = 1 / 2 := by norm_num
      have e' : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have hp := (expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
      rw [smoothStep, e, Real.smoothTransition, e']
      field_simp
      norm_num
    rw [twistAngle, hs]
    ring
  obtain ⟨a, ha, t, -, x, -, y, hy, w, e⟩ := h1.subset ((Diagram.mem_fullTwist_figure V d _).2
    ⟨1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩)
  obtain rfl : a = ((1 / 2, 1 / 2), (1, 0), V, d) := ha
  have e3 := congrArg (fun z => z.2.2.1.1) e
  simp only [ht, Real.cos_pi] at e3
  linarith

end Published2.SkeinCategory.IdentityDiagramSanity
