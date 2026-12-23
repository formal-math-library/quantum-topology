/-
Tests for the gluing scheme of an ideal triangulation.
-/
import Canon.Lemmas.Links2.IdealTriangulation.RoundTriangle
import Canon.Lemmas.QuantumTeichmuller.TorusPattern
import Canon.Published2.IdealTriangulation.Scheme

/-!
# Tests for the gluing scheme of an ideal triangulation

* The surface is glued from triangles according to its scheme, for every choice of the directions.
* The edges of every ideal triangulation can be directed.
* The torus with one marked point, glued from two triangles: the words `a b c⁻¹` and `a⁻¹ b⁻¹ c`.
-/

namespace Published2.IdealTriangulation.SchemeSanity

open Metric Real Surface PuncturedIdealTriangulation.RepresentationSanity

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F E : Type*}
  {T : PuncturedIdealTriangulation S P F E} (d : EdgeDirection T)

/-- The point of the side `k` of the closed triangle at the parameter `t`. -/
def sidePoint (k : Fin 3) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : stdSimplex ℝ (Fin 3) :=
  ⟨sideAt k t, sideAt_nonneg k ht, sum_sideAt k t⟩

/-- The edges of every ideal triangulation can be directed. -/
theorem nonempty_edgeDirection (T : PuncturedIdealTriangulation S P F E) :
    Nonempty (EdgeDirection T) := by
  classical
  choose f k h using T.side_surjective
  refine ⟨⟨fun g l => decide ((g, l) = (f (T.side g l), k (T.side g l))),
    fun g l g' l' hne hs => ?_⟩⟩
  have h1 := T.side_le_two (g, l) (g', l') (f (T.side g' l'), k (T.side g' l')) hs (h _).symm
  rw [hs]
  rcases h1 with h1 | h1 | h1
  · exact absurd h1 hne
  · simp [h1.symm, hne]
  · simp [h1.symm, hne.symm]

/-- **The torus with one marked point**, glued from two triangles.  If the edges `a` and `b` run
counterclockwise around the first triangle and `c` runs clockwise, its word is `a b c⁻¹`, and the
word of the second triangle is `a⁻¹ b⁻¹ c`. -/
theorem scheme_torus (d : EdgeDirection torus) (h0 : d.isCounterclockwise 0 0 = true)
    (h1 : d.isCounterclockwise 0 1 = true) (h2 : d.isCounterclockwise 0 2 = false) :
    (scheme d).word 0 = [(0, true), (1, true), (2, false)] ∧
      (scheme d).word 1 = [(0, false), (1, false), (2, true)] := by
  have h : ∀ k, d.isCounterclockwise 1 k = !d.isCounterclockwise 0 k := fun k =>
    Bool.eq_not_iff.2 (d.ne_of_side_eq 1 k 0 k (by simp) (by fin_cases k <;> rfl))
  constructor
  · simp only [scheme, h0, h1, h2]
    rfl
  · simp only [scheme, h, h0, h1, h2]
    rfl

/-- The edges of the torus can be directed in this way. -/
theorem exists_scheme_torus : ∃ d : EdgeDirection torus,
    (scheme d).word 0 = [(0, true), (1, true), (2, false)] ∧
      (scheme d).word 1 = [(0, false), (1, false), (2, true)] :=
  ⟨⟨fun f k => xor (decide (f = 0)) (decide (k = 2)), by
    change ∀ (f : Fin 2) (k : Fin 3) (g : Fin 2) (l : Fin 3), (f, k) ≠ (g, l) →
      torusPattern f k = torusPattern g l →
      xor (decide (f = 0)) (decide (k = 2)) ≠ xor (decide (g = 0)) (decide (l = 2))
    decide⟩, scheme_torus _ rfl rfl rfl⟩

/-- The letter on the side `k` of the triangle `f`. -/
theorem label_side (f : F) (k : Fin 3) : PolygonalPresentation.Side.label (P := scheme d) ⟨f, k⟩ =
    (T.side f k, d.isCounterclockwise f k) := by
  fin_cases k <;> rfl

/-- **The surface of the scheme.**  Gluing one disc for every triangle according to the words of the
scheme gives back the surface: there is a homeomorphism that restricts on every disc to the
characteristic map of the triangle, up to a homeomorphism between the triangle and the disc. -/
theorem exists_homeomorph : ∃ (e : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1)
    (h : (scheme d).Realisation ≃ₜ S), ∀ f x, h (Quot.mk _ ⟨f, e x⟩) = T.faceMap f x := by
  obtain ⟨e, he⟩ := exists_homeomorph_closedBall
  have hp : ∀ (f : F) (k : Fin 3) (x : stdSimplex ℝ (Fin 3)), x (k + 2) = 0 →
      PolygonalPresentation.Side.point (P := scheme d) ⟨f, k⟩ (x (k + 1)) = ⟨f, e x⟩ := by
    intro f k x hx
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    rw [he k x hx]
    rfl
  have hq : ∀ (f : F) (k : Fin 3) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      PolygonalPresentation.Side.point (P := scheme d) ⟨f, k⟩ t = ⟨f, e (sidePoint k t ht)⟩ := by
    intro f k t ht
    rw [← hp f k (sidePoint k t ht) (sideAt_add_two k t)]
    exact congrArg _ (sideAt_add_one k t).symm
  have hA : ∀ a b, (scheme d).Glue a b → ClosedRealization.mk T.side a.1 (e.symm a.2) =
      ClosedRealization.mk T.side b.1 (e.symm b.2) := by
    rintro _ _ (⟨⟨f, k⟩, ⟨g, l⟩, h, t, ht⟩ | ⟨⟨f, k⟩, ⟨g, l⟩, h, t, ht⟩)
    · change Fin 3 at k l
      rw [label_side, label_side, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ : f = g ∧ k = l := by
        by_contra hne
        exact d.ne_of_side_eq f k g l (fun h' => hne (Prod.mk.inj h')) h.1 h.2
      rfl
    · change Fin 3 at k l
      rw [label_side, label_side, Prod.mk.injEq] at h
      have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [hq f k t ht, hq g l (1 - t) ht', e.symm_apply_apply, e.symm_apply_apply]
      refine ClosedRealization.mk_eq_mk_of_glued ⟨k, l, fun h' => ?_, h.1, sideAt_add_two k t,
        sideAt_add_two l (1 - t), ?_, ?_⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact absurd h.2 (by simp)
      · exact (sideAt_self l (1 - t)).trans ((sub_sub_self 1 t).trans (sideAt_add_one k t).symm)
      · exact (sideAt_add_one l (1 - t)).trans (sideAt_self k t).symm
  have hB : ∀ p q, ClosedSideGlued T.side p q →
      (Quot.mk _ ⟨p.1, e p.2⟩ : (scheme d).Realisation) = Quot.mk _ ⟨q.1, e q.2⟩ := by
    rintro ⟨f, x⟩ ⟨g, y⟩ ⟨k, l, hne, hs, hx, hy, h1, h2⟩
    have hsum : x k + x (k + 1) + x (k + 2) = 1 := by
      obtain ⟨-, -, -, hs⟩ := stdSimplex_coords x
      fin_cases k <;> simp at hs ⊢ <;> linarith
    have h0 : 0 ≤ x k := x.2.1 _
    have h3 : 0 ≤ x (k + 1) := x.2.1 _
    change x (k + 2) = 0 at hx
    change y (l + 1) = x k at h2
    have hy1 : y (l + 1) = 1 - x (k + 1) := by linarith
    change Quot.mk _ (⟨f, e x⟩ : Σ _ : F, closedBall (0 : ℂ) 1) = Quot.mk _ ⟨g, e y⟩
    rw [← hp f k x hx, ← hp g l y hy, hy1]
    refine Quot.sound (.inverse _ _ ?_ _ ⟨h3, by linarith⟩)
    rw [label_side, label_side, Prod.mk.injEq]
    exact ⟨hs, Bool.eq_not_iff.2 (d.ne_of_side_eq f k g l hne hs)⟩
  let h : (scheme d).Realisation ≃ₜ ClosedRealization T.side :=
    { toFun := Quot.lift (fun a => ClosedRealization.mk T.side a.1 (e.symm a.2)) hA
      invFun := Quot.lift (fun p => Quot.mk _ ⟨p.1, e p.2⟩) hB
      left_inv := by
        rintro ⟨⟨f, z⟩⟩
        exact congrArg (fun w => Quot.mk _ (⟨f, w⟩ : Σ _ : F, closedBall (0 : ℂ) 1))
          (e.apply_symm_apply z)
      right_inv := by
        rintro ⟨⟨f, x⟩⟩
        exact congrArg (ClosedRealization.mk T.side f) (e.symm_apply_apply x)
      continuous_toFun := continuous_quot_lift _ <| continuous_sigma fun f =>
        (ClosedRealization.continuous_mk T.side f).comp e.symm.continuous
      continuous_invFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
        continuous_sigma fun f => continuous_sigmaMk.comp e.continuous }
  exact ⟨e, h.trans T.toHomeomorph, fun f x =>
    congrArg (fun y => T.toHomeomorph (ClosedRealization.mk T.side f y)) (e.symm_apply_apply x)⟩

end Published2.IdealTriangulation.SchemeSanity
