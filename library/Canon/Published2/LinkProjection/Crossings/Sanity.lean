/-
Tests for the crossing points of a link projection.
-/
import Canon.Diagram.Projection
import Canon.Export.Skein.ShadowDiagram.Sanity
import Canon.Published2.LinkProjection.Crossings
import Canon.Tangle.Diagram
import Mathlib.Analysis.Complex.Norm

/-!
# Tests for crossing points

* A link has no crossing point exactly when the projection is injective on it.
* Two unit circles with centres `0` and `1` at different heights have exactly the two crossing
  points in which the circles of the plane meet.
* The crossing points of a tangle, or of a link in space, are the crossings of its plane diagram.
* In a regular projection of a framed link the crossing points are the crossings of the diagram.
-/

namespace Published2.LinkProjection.CrossingsSanity

open Set
open scoped Manifold ContDiff Topology

/-- A link has no crossing point exactly when the projection is injective on it. -/
theorem crossings_eq_empty_iff {M F : Type*} {p : M → F} {K : Set M} :
    crossings p K = ∅ ↔ InjOn p K := by
  constructor
  · intro h a ha b hb hab
    by_contra hne
    exact (eq_empty_iff_forall_notMem.1 h) (p a) ⟨a, ha, b, hb, hne, rfl, hab.symm⟩
  · intro h
    refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
    obtain ⟨a, ha, b, hb, hne, rfl, hab⟩ := hy
    exact hne (h ha hb hab.symm)

/-- Two unit circles of three-space, with centres `0` at the height `0` and `1` at the height `1`,
have two crossing points, with first coordinate `1 / 2`. -/
theorem crossings_circles :
    crossings (Prod.fst : ℂ × ℝ → ℂ)
        ({x | ‖x.1‖ = 1 ∧ x.2 = 0} ∪ {x | ‖x.1 - 1‖ = 1 ∧ x.2 = 1}) =
      {⟨1 / 2, Real.sqrt 3 / 2⟩, ⟨1 / 2, -(Real.sqrt 3 / 2)⟩} := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have key : ∀ y : ℂ, (‖y‖ = 1 ∧ ‖y - 1‖ = 1) ↔
      y ∈ ({⟨1 / 2, Real.sqrt 3 / 2⟩, ⟨1 / 2, -(Real.sqrt 3 / 2)⟩} : Set ℂ) := by
    intro y
    have e : ∀ z : ℂ, ‖z‖ = 1 ↔ z.re * z.re + z.im * z.im = 1 := fun z => by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
        pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]
    rw [e, e, mem_insert_iff, mem_singleton_iff, Complex.ext_iff, Complex.ext_iff]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    constructor
    · rintro ⟨h1, h2⟩
      have hre : y.re = 1 / 2 := by linarith
      have him : (y.im - Real.sqrt 3 / 2) * (y.im + Real.sqrt 3 / 2) = 0 := by
        rw [hre] at h1
        linarith
      rcases mul_eq_zero.1 him with h | h
      · exact Or.inl ⟨hre, by linarith⟩
      · exact Or.inr ⟨hre, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> constructor <;> linarith
  ext y
  rw [← key]
  constructor
  · rintro ⟨⟨a, s⟩, ha, ⟨b, t⟩, hb, hne, rfl, hab⟩
    obtain rfl : b = a := hab
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hne (Prod.ext rfl (ha.2.trans hb.2.symm))).elim
    · exact ⟨ha.1, hb.1⟩
    · exact ⟨hb.1, ha.1⟩
    · exact (hne (Prod.ext rfl (ha.2.trans hb.2.symm))).elim
  · rintro ⟨h1, h2⟩
    exact ⟨(y, 0), Or.inl ⟨h1, rfl⟩, (y, 1), Or.inr ⟨h2, rfl⟩, by simp, rfl, rfl⟩

/-- The crossing points of a tangle are the crossings of its plane diagram. -/
theorem crossings_tangle {m n : ℕ} (T : TangleB m n) :
    crossings TangleB.proj T.carrier = T.crossings :=
  rfl

/-- For a link in space that is projected to a plane diagram they are the crossings of the diagram. -/
theorem crossings_planeDiagram {n : ℕ} {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) : crossings Diagram.vertProj L.carrier = D.crossings := by
  have hc (p) : p ∈ L.carrier ↔ ∃ i t, L i t = p := by simp [Knot.Link.carrier]
  ext y
  constructor
  · rintro ⟨p, hp, q, hq, hne, hpy, hqy⟩
    obtain ⟨i, s, rfl⟩ := (hc p).1 hp
    obtain ⟨j, t, rfl⟩ := (hc q).1 hq
    refine ⟨i, j, s, t, (h.1 i s).trans hpy, (h.1 j t).trans hqy, ?_⟩
    rintro ⟨rfl, k, hk⟩
    refine hne ?_
    rw [show s = t + k * (2 * Real.pi) by linarith]
    exact (L.periodic i).int_mul k t
  · rintro ⟨i, j, s, t, hs, ht, hst⟩
    exact ⟨L i s, (hc _).2 ⟨i, s, rfl⟩, L j t, (hc _).2 ⟨j, t, rfl⟩,
      fun e => hst (L.injective' i j s t e), (h.1 i s).symm.trans hs, (h.1 j t).symm.trans ht⟩

section Diagram

open Skein Skein.Fibred Skein.SurfaceDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- In a regular projection of a link to a surface, the crossing points are the crossings of the
diagram of the link. -/
theorem crossings_of_isLinkDiagramOver {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {c : Fin n → ℝ → M} {D : SurfaceDiagram (∅ : Set F)} (h : Export.IsLinkDiagramOver o p c D) :
    crossings p {x | ∃ i s, c i s = x} = D.crossings := by
  obtain ⟨hp, hc, hreg, hD⟩ := Export.ShadowDiagramSanity.isLinkDiagramOver_iff.1 h
  ext y
  constructor
  · rintro ⟨_, ⟨i, s, rfl⟩, _, ⟨j, t, rfl⟩, hne, h1, h2⟩
    have hper : ∀ i' j' s' t', c i' s' ≠ c j' t' → ¬ (i' = j' ∧ ∃ k : ℤ, t' = s' + k) := by
      rintro i' _ s' _ hne' ⟨rfl, k, rfl⟩
      exact hne' (hc.apply_add_intCast i' s' k).symm
    obtain ⟨m, hm, hm'⟩ := hreg.exists_mark hp hc ⟨i, j, s, t, h1, h2, hper i j s t hne⟩
    have hmark : D.mark y = m := by
      obtain ⟨e, ψ, hψ, hs⟩ := hp.1 (c i s) (hc.2.2.2.2 i s)
      have hs' : p (c j t) ∈ e.source := by rwa [h2, ← h1]
      have hx := hψ.mem_range _ (hc.2.2.2.2 i s) hs
      have hx' := hψ.mem_range _ (hc.2.2.2.2 j t) hs'
      have key : ∀ i' j' s' t', p (c i' s') = y → p (c j' t') = y → c i' s' ≠ c j' t' →
          p (c i' s') ∈ e.source → chartHeight ψ (c j' t') < chartHeight ψ (c i' s') →
          D.mark y = m := by
        rintro i' j' s' t' rfl g2 hne' hsrc hlt
        obtain ⟨η, hη, hd⟩ := hD.2 e ψ hψ i' j' s' t' g2.symm hsrc (hper _ _ _ _ hne') hlt
        obtain ⟨η', hη', hd'⟩ := hm' e ψ hψ i' j' s' t' rfl g2 hsrc (hper _ _ _ _ hne') hlt
        have hpos : 0 < min η η' := lt_min hη hη'
        rw [hd (min η η' / 2) ⟨half_pos hpos, (half_lt_self hpos).trans_le (min_le_left _ _)⟩,
          hd' (min η η' / 2) ⟨half_pos hpos, (half_lt_self hpos).trans_le (min_le_right _ _)⟩]
      rcases lt_or_gt_of_ne (hψ.chartHeight_ne hx hx' (h1.trans h2.symm) hne) with hlt | hgt
      · exact key j i t s h2 h1 hne.symm hs' hlt
      · exact key i j s t h1 h2 hne hs hgt
    show IsCrossingAt D.carrier y (D.mark y)
    rw [hmark, hD.1]
    exact hm
  · intro hy
    have hcr : IsCrossingAt D.carrier y (D.mark y) := hy
    have hmem : y ∈ D.carrier := hcr.mem
    rw [hD.1] at hmem hcr
    obtain ⟨i, s, rfl⟩ := hmem
    by_contra hn
    refine not_isCrossingAt_of_isArcAt (hreg.isArcAt_shadow hp hc fun hy' => hn ?_) _ hcr
    obtain ⟨i', j', s', t', g1, g2, hne⟩ := hy'
    exact ⟨_, ⟨i', s', rfl⟩, _, ⟨j', t', rfl⟩, fun hx => hne (hc.2.2.2.1 _ _ _ _ hx), g1, g2⟩

end Diagram

end Published2.LinkProjection.CrossingsSanity
