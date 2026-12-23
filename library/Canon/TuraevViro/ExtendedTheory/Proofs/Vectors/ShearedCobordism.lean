/-
A triangulated cobordism between sheared surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Converse
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.ShearEmbedding

/-!
# Sheared cobordisms

The two ends of a triangulated cobordism cut their common circles in the same edges, with the same
parametrisations.  So the narrow shears of the two ends are restrictions of one shear of the
cobordism, which keeps the relative complex and the state sum.

## Main results

* `ShortProofs.TuraevViroExtended.Vectors.image_circleEdges`, `edgeGraph_map`: two surfaces that
  agree on the circles have the same edges there, with the same parametrisations.
* `ShortProofs.TuraevViroExtended.Vectors.exists_sheared_cobordism`: **the sheared cobordism.**
-/

open Function Set AbstractSimplicialComplex BordismB TuraevViro TuraevViro.Surfaces
open TuraevViro.SurfaceTriangulation (IsCircleMap map_congr)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Vectors

variable {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {W : TwoBordism S S'}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}

theorem onCircles_mono {a b : Finset (Fin T.triangulation.numVertices)} (h : T.OnCircles b)
    (hab : a ⊆ b) : T.OnCircles a :=
  let ⟨x, y, hxy, hpos⟩ := h
  ⟨x, y, hxy, fun v hv => hpos v (hab hv)⟩

/-- A circle map carries the edges on the circles. -/
theorem image_circleEdges {φ : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices}
    (h : IsCircleMap T T' φ) :
    (circleEdges T).image (Prod.map φ φ) = circleEdges T' := by
  classical
  have hlt : ∀ {a b}, T.OnCircles {a, b} → (φ a < φ b ↔ a < b) := fun {a b} hab =>
    h.1.lt_iff_lt (onCircles_mono hab (by simp)) (onCircles_mono hab (by simp))
  ext ⟨a', b'⟩
  simp only [mem_circleEdges, Finset.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨hab, hc⟩, rfl, rfl⟩
    exact ⟨(hlt hc).2 hab, by simpa using h.onCircles_image hc⟩
  · rintro ⟨hab, hc⟩
    obtain ⟨s, hs, he⟩ := h.exists_preimage hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_insert_self a' {b'} :
      a' ∈ s.image φ)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self b') : b' ∈ s.image φ)
    have hc' := onCircles_mono hs (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
    exact ⟨a, b, ⟨(hlt hc').1 hab, hc'⟩, rfl, rfl⟩

/-- A circle map keeps the parametrisations of the edges. -/
theorem edgeGraph_map {φ : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices}
    (h : IsCircleMap T T' φ) {q : Fin T.triangulation.numVertices × Fin T.triangulation.numVertices}
    (hq : q ∈ circleEdges T) : edgeGraph T' (Prod.map φ φ q) = edgeGraph T q :=
  ((isCircleEmbedding_of_isCircleMap h).edgeGraph_map hq).trans (by simp)

section Cobordism

variable (Φ : Set (ℝ × N.carrier) → {F : ℝ → ℝ → ℝ // IsNarrow F})

/-- Narrow families carried along an injection of vertices. -/
theorem isNarrowShear_push {V V' : Type*} [DecidableEq V] [DecidableEq V'] {g : V → V'}
    (hg : Injective g) {E : Finset (V × V)} {F : V × V → ℝ → ℝ → ℝ} (h : IsNarrowShear E F) :
    IsNarrowShear (E.image (Prod.map g g)) (pushFamily g F) := by
  refine ⟨fun q hq₀ => ?_, fun q hq₀ => ?_, fun q hq₀ => ?_⟩ <;>
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq₀
  · exact hg.ne (h.ne q hq)
  · intro hq'
    obtain ⟨q', hq', he⟩ := Finset.mem_image.1 hq'
    obtain rfl : q' = q.swap := hg.prodMap hg he
    exact h.swap_notMem q hq hq'
  · rw [pushFamily_map hg]
    exact h.isNarrow q hq

/-- The edges on the circles and their families, in a triangulated cobordism. -/
theorem exists_cobordismShear (K : CobordismTriangulation W T T') :
    ∃ (A : Finset (Fin K.triangulation.numVertices × Fin K.triangulation.numVertices))
      (F : Fin K.triangulation.numVertices × Fin K.triangulation.numVertices → ℝ → ℝ → ℝ),
      IsNarrowShear A F ∧
      (A = (circleEdges T).image (Prod.map K.relative.source K.relative.source) ∧
        ∀ q ∈ circleEdges T, F (Prod.map K.relative.source K.relative.source q) =
          (Φ (edgeGraph T q)).1) ∧
      A = (circleEdges T').image (Prod.map K.relative.target K.relative.target) ∧
        ∀ q ∈ circleEdges T', F (Prod.map K.relative.target K.relative.target q) =
          (Φ (edgeGraph T' q)).1 := by
  have hs := K.relative.source_strictMono.injective
  have hF := pushFamily_map hs fun q => (Φ (edgeGraph T q)).1
  refine ⟨_, _, isNarrowShear_push hs (isNarrowShear_circleEdges Φ T),
    ⟨rfl, fun q _ => hF q⟩, ?_⟩
  rcases isEmpty_or_nonempty (Fin T'.triangulation.numVertices) with hT | hT
  · have h : ∀ q, q ∉ circleEdges T := fun q hq => by
      obtain ⟨x, y, -⟩ := (mem_circleEdges.1 hq).2
      exact hT.elim (T'.nonempty_vertices y).some
    refine ⟨?_, fun q => (hT.false q.1).elim⟩
    rw [Finset.eq_empty_of_forall_notMem h, Finset.eq_empty_of_forall_notMem (s := circleEdges T')
      fun q => (hT.false q.1).elim]
    rfl
  obtain ⟨φ, hφ, hst⟩ := K.exists_isCircleMap
  have hq : ∀ q ∈ circleEdges T, Prod.map K.relative.target K.relative.target (Prod.map φ φ q) =
      Prod.map K.relative.source K.relative.source q := fun q hq =>
    have hc := (mem_circleEdges.1 hq).2
    Prod.ext (hst _ (onCircles_mono hc (by simp))) (hst _ (onCircles_mono hc (by simp)))
  rw [← image_circleEdges hφ]
  refine ⟨?_, fun q' hq' => ?_⟩
  · rw [Finset.image_image]
    exact (Finset.image_congr fun q h => hq q h).symm
  · obtain ⟨q, h, rfl⟩ := Finset.mem_image.1 hq'
    rw [hq q h, hF, edgeGraph_map hφ h]

/-- The points of an end of a sheared triangulation are those of the sheared end. -/
theorem reparametrise_apply {X : Type*} [TopologicalSpace X] (U : TriangulationB X)
    {g g' : Fin T.triangulation.numVertices → Fin U.numVertices} (hgg : g' = g) (hg : Injective g)
    (hmem : ∀ s ∈ T.triangulation.faces, s.image g ∈ U.faces)
    {F : Fin U.numVertices × Fin U.numVertices → ℝ → ℝ → ℝ}
    (hF : ∀ q ∈ circleEdges T, F (Prod.map g g q) = (Φ (edgeGraph T q)).1)
    {e : U.complex.stdRealization ≃ₜ U.complex.stdRealization}
    (he : ∀ y, (e y : Fin U.numVertices → ℝ) =
      shearMap ((circleEdges T).image (Prod.map g g)) F y) {c : S.carrier → X}
    (hc : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map g x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
      U.toHomeomorph ⟨_, hy⟩ = c (T.triangulation.toHomeomorph ⟨_, hx⟩))
    (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
    (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
    (hy : (stdSimplex.map g' x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization) :
    (reparametrise U e).toHomeomorph ⟨_, hy⟩ =
      c ((sheared Φ T).triangulation.toHomeomorph ⟨_, hx⟩) := by
  subst hgg
  have hx' := (circleShear Φ T ⟨_, hx⟩).2
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx'
  let x' : stdSimplex ℝ (Fin T.triangulation.numVertices) := ⟨_, hxs.1⟩
  have hy' :=
    TuraevViro.CobordismTriangulation.map_mem_stdRealization _ (L := U.complex) hmem x' hx'
  refine Eq.trans (congrArg U.toHomeomorph (Subtype.ext ?_)) (hc x' hx' hy')
  refine (he _).trans ?_
  show shearMap _ F (stdSimplex.map g' x : Fin U.numVertices → ℝ) = stdSimplex.map g' x'
  rw [map_eq_extend hg, map_eq_extend hg, shearMap_push hg hF]
  exact congrArg (extend g' · 0) (coe_circleShear Φ T ⟨_, hx⟩).symm

universe w v u

open CategoryTheory
open MonoidalCategory TensorCat

/-- **The sheared cobordism.**  A triangulated cobordism gives one between the sheared surfaces,
with the same state sum. -/
theorem exists_sheared_cobordism (K : CobordismTriangulation W T T') :
    ∃ K' : CobordismTriangulation W (sheared Φ T) (sheared Φ T'),
      ∀ (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
        [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
        [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (Y : ι → Center C)
        (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
          (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
        (D : {D : k // TensorCat.IsGlobalDimension k C D}) (x : T.closure.space k Y),
        K'.relative.map k Y r D
            (copyEquiv k (setOf_isPositiveOrdering_circleShear Φ T) T.closure Y x) =
          copyEquiv k (setOf_isPositiveOrdering_circleShear Φ T') T'.closure Y
            (K.relative.map k Y r D x) := by
  obtain ⟨A, F, hA, ⟨hAs, hFs⟩, hAt, hFt⟩ := exists_cobordismShear Φ K
  obtain ⟨e, he⟩ := hA.exists_homeomorph K.triangulation.complex
  have hQ : {w : Fin 4 → Fin K.triangulation.numVertices |
        K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) w} =
      {w | (reparametrise K.triangulation e).IsPositiveOrderingOver
        (orientBy reversed W.orientation) (Quot.mk _) w} :=
    Set.ext fun w => (hA.isPositiveOrderingOver_iff he (by norm_num) w).symm
  have hP := setOf_isPositiveOrdering_circleShear Φ T
  have hP' := setOf_isPositiveOrdering_circleShear Φ T'
  refine ⟨{ triangulation := reparametrise K.triangulation e
            relative := copyRelative hP hP' hQ K.relative
            source_point := reparametrise_apply Φ K.triangulation
              (source_copyRelative hP hP' hQ K.relative)
              K.relative.source_strictMono.injective (fun s hs => K.relative.image_source_mem s hs)
              hFs (hAs ▸ he) (c := fun z => Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, z)))
              K.source_point
            target_point := reparametrise_apply Φ K.triangulation
              (target_copyRelative hP hP' hQ K.relative)
              K.relative.target_strictMono.injective (fun s hs => K.relative.image_target_mem s hs)
              hFt (hAt ▸ he) (c := fun z => Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, z)))
              K.target_point }, ?_⟩
  intro k _ _ C _ _ _ _ _ _ _ _ _ _ Y r D x
  exact map_copyRelative k hP hP' hQ K.relative Y r D x

end Cobordism

end ShortProofs.TuraevViroExtended.Vectors
