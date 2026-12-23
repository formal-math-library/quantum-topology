/-
Triangulations of a surface with circles that extend one of the circles.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.Extension
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.TuraevViro.ClosureGenus
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Circles
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Closure
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.EndShear
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Restrict
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Sheared

/-!
# Chord-free triangulations of surfaces with circles

A topological triangulation of the circles with vertices at the marked points is straightened,
extended to the surface with a full end and sheared back along the edges of the circles: the
result is a chord-free extended surface which cuts the circles as the given triangulation does.

## Main results

* `TuraevViro.Surfaces.exists_chordFree_of_triangulation`: the extension.
* `TuraevViro.Surfaces.nonempty_surfaceTriangulation`: every surface has a triangulation.
* `TuraevViro.Surfaces.exists_agreeOnCircles`: every surface with the same circles has a
  chord-free triangulation which agrees on them with a given one.
-/

open Function Set Relation AbstractSimplicialComplex BordismB Oriented CategoryTheory Bicategory
  DefectTQFT
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace TuraevViro.Surfaces

/-- The ends of an edge have the same colour. -/
theorem colour_eq_of_edge {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [DiscreteTopology α] (T : TriangulationB X) {c : X → α} (hc : Continuous c)
    {u x : Fin T.numVertices} (h : {u, x} ∈ T.faces) :
    c (T.toHomeomorph (T.complex.vertex u)) = c (T.toHomeomorph (T.complex.vertex x)) := by
  have hpre : _root_.IsPreconnected ((Subtype.val : T.complex.stdRealization → _) ⁻¹'
      closedFace ({u, x} : Finset (Fin T.numVertices))) :=
    (convex_closedFace _).isPreconnected.preimage_of_isClosedMap Subtype.val_injective
      T.complex.isCompact_realization.isClosed.isClosedMap_subtype_val (by
        rw [Subtype.range_coe]
        exact closedFace_subset_realization T.complex h)
  refine hpre.constant ((hc.comp T.toHomeomorph.continuous).continuousOn) ?_ ?_ <;>
    (rw [mem_preimage, coe_vertex]; exact single_mem_closedFace (by simp))

variable {n : ℕ} {S : BordismB (ClosedOrientedManifold.empty 1) (CobBicat.as (circles n))}

/-- **A chord-free surface on a triangulation of the circles.** -/
theorem exists_chordFree_of_triangulation (Tb : TriangulationB (CobBicat.as (circles n)).carrier)
    (hmk : ∀ j, ∃ v, Tb.toHomeomorph (Tb.complex.vertex v) = markedPoint n j) :
    ∃ (T : SurfaceTriangulation false S (markedPoint n))
      (φ : Fin Tb.numVertices → Fin T.triangulation.numVertices),
      T.IsChordFree ∧ StrictMono φ ∧ ∀ y : Tb.complex.stdRealization, T.IsCirclePoint
        (stdSimplex.map φ ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩)
        (Tb.toHomeomorph y) := by
  classical
  choose mk hmk using hmk
  obtain ⟨c, hc, hconn, hcp⟩ := exists_circleIndex n
  obtain ⟨F, eb, hSb, hFd, heb, hC1⟩ :=
    exists_straightening_families (hasRegularArcs_circles n) Tb
  set T₁ := reparametrise Tb eb.symm
  obtain ⟨A⟩ := exists_triangulation_fullEnds S
    (T₀ := { numVertices := 0
             faces := ∅
             nonempty_of_mem := fun s hs => absurd hs (notMem_empty s)
             down_closed := fun s hs => absurd hs (notMem_empty s)
             singleton_mem := fun v => v.elim0
             toHomeomorph := @Homeomorph.empty _ _ _ _ ⟨fun x => by simpa using x.2⟩
               (inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)) })
    ⟨le_rfl, fun s hs => absurd hs (notMem_empty s)⟩ hC1
  have hvert : ∀ v, eb.symm (Tb.complex.vertex v) = Tb.complex.vertex v := fun v => by
    refine eb.symm_apply_eq.2 (Subtype.ext ?_)
    rw [heb, hSb.map_eq_self (s := {v}) (by rw [coe_vertex]; exact single_mem_closedFace (by simp))
      fun p hp h₁ h₂ => hSb.ne p hp (by rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂])]
  have hpt : ∀ v, T₁.simplex {v} = {Tb.toHomeomorph (Tb.complex.vertex v)} := fun v => by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      have : y = Tb.complex.vertex v := Subtype.ext (funext fun w => by
        rw [vertex_apply]
        split_ifs with hw
        · subst hw
          have h1 := hy.1.2
          rwa [Fintype.sum_eq_single w fun i hi => hy.2 i (by simpa using hi)] at h1
        · exact hy.2 w (by simpa using hw))
      subst this
      exact congrArg Tb.toHomeomorph (hvert v)
    · rintro rfl
      exact ⟨Tb.complex.vertex v, by
        rw [mem_preimage, coe_vertex]; exact single_mem_closedFace (Finset.mem_singleton_self v),
        congrArg Tb.toHomeomorph (hvert v)⟩
  obtain ⟨⟨K, sm, mk', sim, D⟩, hK⟩ := exists_surfaceTriangulation A hC1 (p := markedPoint n)
    (fun v => c (Tb.toHomeomorph (Tb.complex.vertex v))) mk
    (fun j => by rw [hmk]; exact hcp j) (fun j => by rw [hpt, hmk])
    (fun u x hf => colour_eq_of_edge Tb hc hf)
    (fun u x he => reflTransGen_of_colour_eq Tb hconn he)
  dsimp only at hK
  subst hK
  have hi := A.strictMono₁.injective
  obtain ⟨e, hS, he, hend⟩ := exists_endShear hSb heb A
  obtain ⟨T, hT⟩ := exists_sheared
    (T := (⟨A.T, sm, mk', sim, D⟩ : SurfaceTriangulation false S (markedPoint n))) hS
    (fun q hq => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
      rw [pushFamily_map hi]
      exact hFd x hx) he
  obtain ⟨K', sm', mk'', sim', D'⟩ := T
  dsimp only at hT
  subst hT
  have hpoint : ∀ y : Tb.complex.stdRealization,
      SurfaceTriangulation.IsCirclePoint
        (⟨reparametrise A.T e, sm', mk'', sim', D'⟩ : SurfaceTriangulation false S (markedPoint n))
        (stdSimplex.map A.ι₁ ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩)
        (Tb.toHomeomorph y) := fun y => (hend y).imp fun _ hy => hy.trans (by
    show S.outCollar _ = S.outCollar _
    rw [halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl])
  refine ⟨⟨reparametrise A.T e, sm', mk'', sim', D'⟩, A.ι₁, fun a ha hv => ?_, A.strictMono₁,
    hpoint⟩
  -- a simplex with all vertices on the circles is a simplex of their triangulation
  have hrange : ∀ v ∈ a, v ∈ range A.ι₁ := fun v hva => by
    obtain ⟨x, z, hxz, hpos⟩ := hv v hva
    obtain ⟨y, rfl⟩ := Tb.toHomeomorph.surjective z
    obtain rfl := hxz.unique (hpoint y)
    by_contra hr
    refine (hpos v (Finset.mem_singleton_self v)).ne' ?_
    rw [map_eq_extend hi]
    exact extend_apply' _ _ _ hr
  set b := Finset.univ.filter fun u => A.ι₁ u ∈ a
  have hba : b.image A.ι₁ = a := by
    ext v
    refine ⟨fun hv' => ?_, fun hv' => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv'
      exact (Finset.mem_filter.1 hu).2
    · obtain ⟨u, rfl⟩ := hrange v hv'
      exact Finset.mem_image.2 ⟨u, by simp [b, hv'], rfl⟩
  have hb : b ∈ Tb.faces := (A.mem_iff₁ b).1 (hba.symm ▸ ha)
  obtain ⟨y, -, hy, -⟩ := TriangulationB.exists_barycentre (T := Tb) hb
  refine ⟨_, _, hpoint y, fun v hv' => ?_⟩
  obtain ⟨u, rfl⟩ := hrange v hv'
  rw [map_eq_extend hi, hi.extend_apply]
  exact hy u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv'⟩)

/-- A triangulation of the circles carried into a triangulated surface has vertices at the marked
points. -/
theorem exists_marked_vertex {N : BordismB.ClosedOrientedManifold 1} {rev : Bool} {ι : Type}
    {p : ι → N.carrier} {S : BordismB (ClosedOrientedManifold.empty 1) N}
    (T : SurfaceTriangulation rev S p) (Tb : TriangulationB N.carrier)
    (j : Fin Tb.numVertices → Fin T.triangulation.numVertices) (hj : Function.Injective j)
    (hpt : ∀ y : Tb.complex.stdRealization, T.IsCirclePoint
      (stdSimplex.map j ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩) (Tb.toHomeomorph y))
    (i : ι) : ∃ v, Tb.toHomeomorph (Tb.complex.vertex v) = p i := by
  classical
  obtain ⟨y, hy⟩ := Tb.toHomeomorph.surjective (p i)
  obtain ⟨hx, he⟩ := hpt y
  rw [hy] at he
  have hm := T.simplex_marked i
  rw [← he] at hm
  obtain ⟨w, hw, hwe⟩ := hm.symm ▸ mem_singleton (T.triangulation.toHomeomorph ⟨_, hx⟩)
  have hw' := congrArg Subtype.val (T.triangulation.toHomeomorph.injective hwe)
  dsimp only at hw'
  obtain ⟨b, -, hyb⟩ := mem_iUnion₂.1 y.2
  -- the point is a vertex
  obtain ⟨v, hv⟩ : ∃ v, 0 < (y : Fin Tb.numVertices → ℝ) v := by
    by_contra! hle
    have h1 := hyb.1.2
    rw [Finset.sum_eq_zero fun v _ => le_antisymm (hle v) (hyb.1.1 v)] at h1
    exact zero_ne_one h1
  have hzero : ∀ u, 0 < (y : Fin Tb.numVertices → ℝ) u → j u = T.marked i := fun u hu => by
    by_contra hne
    have h0 : (w : Fin T.triangulation.numVertices → ℝ) (j u) = 0 := hw.2 _ (by simpa using hne)
    rw [hw'] at h0
    exact (SurfaceTriangulation.map_pos j ⟨y, _⟩ hu).ne' h0
  refine ⟨v, hy ▸ congrArg Tb.toHomeomorph (Subtype.ext (funext fun u => ?_))⟩
  rw [vertex_apply]
  have hoth : ∀ u, u ≠ v → (y : Fin Tb.numVertices → ℝ) u = 0 := fun u hu => by
    refine le_antisymm (not_lt.1 fun hpos => hu (hj ?_)) (hyb.1.1 u)
    rw [hzero u hpos, hzero v hv]
  split_ifs with huv
  · subst huv
    have h1 := hyb.1.2
    rw [Fintype.sum_eq_single u hoth] at h1
    exact h1.symm
  · exact (hoth u huv).symm

/-- A chord-free triangulation of one surface that agrees on the circles with a triangulation
of another surface on the same circles. -/
theorem exists_agreeOnCircles_of
    {S' : BordismB (ClosedOrientedManifold.empty 1) (CobBicat.as (circles n))}
    (T : SurfaceTriangulation false S (markedPoint n)) :
    ∃ T' : SurfaceTriangulation false S' (markedPoint n),
      T'.IsChordFree ∧ T.AgreeOnCircles T' := by
  classical
  obtain ⟨Tb, j, hj, hpt⟩ := exists_restriction T
  have hmk := exists_marked_vertex T Tb j hj.injective hpt
  obtain ⟨T', φ', hfree, hφ', hpt'⟩ := exists_chordFree_of_triangulation (S := S') Tb hmk
  refine ⟨T', hfree, fun hN => ?_⟩
  have := T'.nonempty_vertices hN.some
  set φ := Function.extend j φ' fun _ => this.some
  have hφj : ∀ u, φ (j u) = φ' u := fun u => hj.injective.extend_apply φ' _ u
  have hφ : φ ∘ j = φ' := funext hφj
  have hrepr : ∀ x y, T.IsCirclePoint x y → ∃ z : Tb.complex.stdRealization,
      x = stdSimplex.map j ⟨z, Tb.complex.realization_subset_stdSimplex z.2⟩ ∧
        Tb.toHomeomorph z = y := fun x y hxy => by
    refine ⟨Tb.toHomeomorph.symm y, ?_, Tb.toHomeomorph.apply_symm_apply y⟩
    have h' := hpt (Tb.toHomeomorph.symm y)
    rw [Tb.toHomeomorph.apply_symm_apply] at h'
    exact hxy.unique h'
  have hdom : ∀ v, T.OnCircles {v} → ∃ u, j u = v := fun v ⟨x, y, hxy, hpos⟩ => by
    obtain ⟨z, rfl, -⟩ := hrepr x y hxy
    obtain ⟨u, hu, -⟩ :=
      SurfaceTriangulation.exists_pos_of_map_pos j _ (hpos v (Finset.mem_singleton_self v))
    exact ⟨u, hu⟩
  refine ⟨φ, ⟨fun v hv v' hv' hlt => ?_, fun x y hxy => ?_⟩⟩
  · obtain ⟨u, rfl⟩ := hdom v hv
    obtain ⟨u', rfl⟩ := hdom v' hv'
    show φ (j u) < φ (j u')
    rw [hφj u, hφj u']
    exact hφ' (hj.lt_iff_lt.1 hlt)
  · obtain ⟨z, rfl, rfl⟩ := hrepr x y hxy
    rw [stdSimplex.map_comp_apply, hφ]
    exact hpt' z

/-- **Every surface has a triangulation with vertices at the marked points.** -/
theorem nonempty_surfaceTriangulation {n : ℕ}
    (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circles n) :
    Nonempty (SurfaceTriangulation false f (markedPoint n)) := by
  obtain ⟨Tb, hmk⟩ := exists_triangulation_circles n
  obtain ⟨T, -⟩ := exists_chordFree_of_triangulation (S := f) Tb hmk
  exact ⟨T⟩

/-- **Chord-free triangulations agreeing with a given one on the circles.** -/
theorem exists_agreeOnCircles {n : ℕ}
    {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circles n}
    (T : SurfaceTriangulation false f (markedPoint n)) :
    ∃ T' : SurfaceTriangulation false f' (markedPoint n), T'.IsChordFree ∧ T.AgreeOnCircles T' :=
  exists_agreeOnCircles_of T

/-- Every surface has a chord-free triangulation. -/
theorem exists_isChordFree {n : ℕ}
    (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circles n) :
    ∃ T : SurfaceTriangulation false f (markedPoint n), T.IsChordFree := by
  obtain ⟨Tb, hmk⟩ := exists_triangulation_circles n
  obtain ⟨T, -, hT, -⟩ := exists_chordFree_of_triangulation (S := f) Tb hmk
  exact ⟨T, hT⟩

end TuraevViro.Surfaces
