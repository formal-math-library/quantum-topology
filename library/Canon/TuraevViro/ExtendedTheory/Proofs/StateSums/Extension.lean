/-
Triangulated surfaces that extend a triangulation of their circles.
-/
import Canon.Lemmas.StatementNotions.StateSums.DirectedPart
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CurveIso
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.CurveSurface
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.KeyedSurface

/-!
# Extensions of a triangulation of the circles

Fix a triangulation of the circles on which surfaces end.  A triangulation of a surface extends it
when it has no chord and its first vertices are those of the circles in their order.  Any two such
triangulations agree on the circles.  A diffeomorphism of surfaces carries such a triangulation,
with some renumbering, to one that extends a given triangulation of the other circles.

## Main definitions

* `StatementNotions.StateSums.Extends`: the triangulations that extend one of the circles.

## Main results

* `StatementNotions.StateSums.exists_extends`: the carried triangulation.
-/

open Set Function CategoryTheory BordismB DefectTQFT TuraevViro AbstractSimplicialComplex
open ShortProofs.TuraevViroExtended (exists_keyedSurface isChordFree_carried isCirclePoint_carried)
open ShortProofs.TuraevViroExtended.Pieces (IsRelabelling)
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.StateSums

variable {N N' : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N'} {ι ι' : Type} {p : ι → N.carrier}
  {p' : ι' → N'.carrier}

/-- The triangulation `T` extends the triangulation `Tb` of the circles, whose vertices `φ` puts
first, and has no chord. -/
structure Extends (T : SurfaceTriangulation false S p) (Tb : TriangulationB N.carrier)
    (φ : Fin Tb.numVertices → Fin T.triangulation.numVertices) : Prop where
  isChordFree : T.IsChordFree
  strictMono : StrictMono φ
  lt : ∀ u v, v ∉ range φ → φ u < v
  point : ∀ y : Tb.complex.stdRealization, T.IsCirclePoint
    (stdSimplex.map φ ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩) (Tb.toHomeomorph y)

/-- **A diffeomorphism carries a triangulation without chords to one that extends a given
triangulation of the circles**, with the vertices off the circles in the same order. -/
theorem exists_extends (T : SurfaceTriangulation false S p) (hT : T.IsChordFree)
    {Tb : TriangulationB N.carrier} {φ : Fin Tb.numVertices → Fin T.triangulation.numVertices}
    (hφ : Function.Injective φ)
    (hpt : ∀ y : Tb.complex.stdRealization, T.IsCirclePoint
      (stdSimplex.map φ ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩) (Tb.toHomeomorph y))
    (h : S.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S'.carrier)
    (ho : S.orientation.Preserves S'.orientation h) {ν : N.carrier → N'.carrier}
    (hν : Surjective ν)
    (hh : ∀ y, h (S.outCollar (⟨0, le_rfl⟩, y)) = S'.outCollar (⟨0, le_rfl⟩, ν y)) (e : ι ≃ ι')
    (hp : ∀ a, ν (p a) = p' (e a)) {Tb' : TriangulationB N'.carrier} (E : EndIso Tb Tb' ν) :
    ∃ (T' : SurfaceTriangulation false S' p')
      (τ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices),
      Extends T' Tb' (τ ∘ φ ∘ E.e.symm) ∧ IsRelabelling T.closure T'.closure τ e ∧
      (∀ s, s.image τ ∈ T'.triangulation.faces ↔ s ∈ T.triangulation.faces) ∧
      (∀ (y : T.triangulation.complex.stdRealization)
        (y' : T'.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin T'.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin T.triangulation.numVertices → ℝ) u) →
        T'.triangulation.toHomeomorph y' = h (T.triangulation.toHomeomorph y)) ∧
      (∀ a b c, T'.triangulation.IsPositiveOrdering S'.orientation ![τ a, τ b, τ c] ↔
        T.triangulation.IsPositiveOrdering S.orientation ![a, b, c]) ∧
      ∀ u v, u ∉ range φ → v ∉ range φ → u < v → τ u < τ v := by
  classical
  let key : Fin T.triangulation.numVertices → ℕ ×ₗ ℕ := fun v =>
    if hv : ∃ u, φ u = v then toLex (0, (E.e hv.choose : ℕ)) else toLex (1, (v : ℕ))
  have hk (u) : key (φ u) = toLex (0, (E.e u : ℕ)) := by
    have hv : ∃ u', φ u' = φ u := ⟨u, rfl⟩
    simp only [key, dif_pos hv, hφ hv.choose_spec]
  have hk' (v) (hv : v ∉ range φ) : key v = toLex (1, (v : ℕ)) := dif_neg hv
  have hkey : Function.Injective key := by
    intro a b hab
    by_cases ha : a ∈ range φ <;> by_cases hb : b ∈ range φ
    · obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      rw [hk, hk] at hab
      rw [E.e.injective (Fin.ext (Prod.ext_iff.1 (toLex.injective hab)).2)]
    · obtain ⟨u, rfl⟩ := ha
      rw [hk, hk' b hb] at hab
      exact absurd (Prod.ext_iff.1 (toLex.injective hab)).1 (by simp)
    · obtain ⟨v, rfl⟩ := hb
      rw [hk, hk' a ha] at hab
      exact absurd (Prod.ext_iff.1 (toLex.injective hab)).1 (by simp)
    · rw [hk' a ha, hk' b hb] at hab
      exact Fin.ext (Prod.ext_iff.1 (toLex.injective hab)).2
  obtain ⟨T', τ, hlt, hr, hf, hy, ho'⟩ := exists_keyedSurface T h ho e (p' := p')
    (fun a => (hh _).trans (by rw [hp])) hkey
  refine ⟨T', τ, ⟨isChordFree_carried hh hf hy hν hT, fun u v huv => hlt _ _ ?_, fun u v hv => ?_,
    fun y' => ?_⟩, hr, hf, hy, ho', fun u v hu hv huv => hlt _ _ ?_⟩
  · rw [Function.comp_apply, Function.comp_apply, hk, hk, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, by simpa using huv⟩
  · obtain ⟨v, rfl⟩ := τ.surjective v
    refine hlt _ _ ?_
    rw [Function.comp_apply, hk, hk' v fun ⟨w, hw⟩ => hv ⟨E.e w, by simp [hw]⟩,
      Prod.Lex.toLex_lt_toLex]
    exact Or.inl zero_lt_one
  · obtain ⟨y, hy'⟩ := hν (Tb'.toHomeomorph y')
    obtain ⟨z, rfl⟩ := Tb.toHomeomorph.surjective y
    let w : stdSimplex ℝ (Fin Tb.numVertices) := ⟨z, Tb.complex.realization_subset_stdSimplex z.2⟩
    have hw := TuraevViro.CobordismTriangulation.map_mem_stdRealization E.e (A := Tb.complex)
      (L := Tb'.complex) (fun s hs => (E.mem_iff s).2 hs) w z.2
    obtain rfl : ⟨_, hw⟩ = y' := Tb'.toHomeomorph.injective ((E.apply z ⟨_, hw⟩ fun v =>
      ShortProofs.TuraevViro.map_coordinate E.e.injective w v).trans hy')
    have hz := isCirclePoint_carried hh hf hy (hpt z)
    rw [hy', stdSimplex.map_comp_apply] at hz
    refine (congrArg (fun t => T'.IsCirclePoint t _) ?_).mp hz
    refine Eq.trans ?_ (stdSimplex.map_comp_apply _ _ w).symm
    refine congrArg (fun t => stdSimplex.map t w) (funext fun v => ?_)
    simp
  · rw [hk' u hu, hk' v hv, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, huv⟩

namespace Extends

variable {S₁ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {T : SurfaceTriangulation false S p} {T₁ : SurfaceTriangulation false S₁ p}
  {Tb : TriangulationB N.carrier} {φ : Fin Tb.numVertices → Fin T.triangulation.numVertices}
  {φ₁ : Fin Tb.numVertices → Fin T₁.triangulation.numVertices}

/-- Two surfaces that extend one triangulation of the circles bound a triangulated cobordism. -/
theorem nonempty_cobordismTriangulation (h : Extends T Tb φ) (h₁ : Extends T₁ Tb φ₁)
    (W : TwoBordism S S₁) : Nonempty (CobordismTriangulation W T T₁) :=
  ShortProofs.TuraevViroExtended.nonempty_cobordismTriangulation W
    (Surfaces.agreeOnCircles_of_curve h.strictMono h₁.strictMono h.point h₁.point)
    h.isChordFree.haveNoCommonChord

/-- An edge between two vertices of the circles is an edge of the circles. -/
theorem mem_faces (h : Extends T Tb φ) {a b : Fin Tb.numVertices}
    (hab : {φ a, φ b} ∈ T.triangulation.faces) : {a, b} ∈ Tb.faces := by
  have hc (a) : T.OnCircles {φ a} := by
    have ha := h.point (Tb.complex.vertex a)
    refine ha.onCircles_singleton ?_
    rw [ShortProofs.TuraevViro.map_coordinate h.strictMono.injective]
    show 0 < (Tb.complex.vertex a : Fin Tb.numVertices → ℝ) a
    rw [vertex_apply, if_pos rfl]
    exact one_pos
  obtain ⟨x, y, hxy, hpos⟩ := h.isChordFree _ hab (by simp [hc])
  obtain ⟨z, rfl⟩ := Tb.toHomeomorph.surjective y
  obtain rfl := hxy.unique (h.point z)
  obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 z.2
  refine Tb.down_closed s hs _ (fun v hv => by_contra fun hvs => ?_) (Finset.insert_nonempty _ _)
  have hv' := hpos (φ v) (by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · simp
    · rw [Finset.mem_singleton.1 hv]; simp)
  rw [ShortProofs.TuraevViro.map_coordinate h.strictMono.injective] at hv'
  exact hv'.ne' (hz.2 v hvs)

/-- **A diffeomorphism carries a surface that extends a triangulation of its circles to one that
extends a given triangulation of the other circles**, with the directions of the edges when those of
the circles are kept. -/
theorem exists_carried (hT : Extends T Tb φ)
    (h : S.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S'.carrier)
    (ho : S.orientation.Preserves S'.orientation h) {ν : N.carrier → N'.carrier}
    (hν : Surjective ν)
    (hh : ∀ y, h (S.outCollar (⟨0, le_rfl⟩, y)) = S'.outCollar (⟨0, le_rfl⟩, ν y)) (e : ι ≃ ι')
    (hp : ∀ a, ν (p a) = p' (e a)) {Tb' : TriangulationB N'.carrier} (E : EndIso Tb Tb' ν)
    (hE : ∀ a b, {a, b} ∈ Tb.faces → a < b → E.e a < E.e b) :
    ∃ (T' : SurfaceTriangulation false S' p')
      (φ' : Fin Tb'.numVertices → Fin T'.triangulation.numVertices)
      (τ : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices)
      (hτ : IsPartAlong T' T h τ e), Extends T' Tb' φ' ∧ Bijective hτ.part.embedding.edge ∧
        Bijective hτ.part.embedding.face := by
  obtain ⟨T', τ, hT', hr, hf, hy, ho', hlt⟩ :=
    exists_extends T hT.isChordFree hT.strictMono.injective hT.point h ho hν hh e hp E
  have hφ (a) : τ (φ a) = (τ ∘ φ ∘ E.e.symm) (E.e a) := by simp
  have hdir : ∀ a b, {a, b} ∈ T.triangulation.faces → a < b → τ a < τ b := by
    intro a b hab hlt'
    by_cases ha : a ∈ range φ <;> by_cases hb : b ∈ range φ
    · obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      rw [hφ, hφ]
      exact hT'.strictMono (hE a b (hT.mem_faces hab) (hT.strictMono.lt_iff_lt.1 hlt'))
    · obtain ⟨a, rfl⟩ := ha
      rw [hφ]
      refine hT'.lt _ _ fun ⟨c, hc⟩ => hb ⟨E.e.symm c, τ.injective hc⟩
    · obtain ⟨b, rfl⟩ := hb
      exact absurd hlt' (hT.lt b a ha).asymm
    · exact hlt a b ha hb hlt'
  have hpart := hr.isDirectedPart hdir (fun s hs => (hf s).2 hs) ho'
  have hb := hpart.bijective_embedding τ.bijective (fun s => (hf s).1) e.bijective
  refine ⟨T', _, τ, ⟨hpart, fun x hx => ?_⟩, hT', hb.1, hb.2⟩
  have hx' := TuraevViro.CobordismTriangulation.map_mem_stdRealization τ
    (A := T.triangulation.complex) (L := T'.triangulation.complex) (fun s hs => (hf s).2 hs) x hx
  exact ⟨hx', hy ⟨x, hx⟩ ⟨_, hx'⟩ fun u => ShortProofs.TuraevViro.map_coordinate τ.injective x u⟩

end Extends

end StatementNotions.StateSums
