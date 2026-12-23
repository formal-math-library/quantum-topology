/-
Triangulated surfaces on a triangulated curve.
-/
import Canon.Lemmas.Triangulation.SimplexBoundaryChain
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Existence

/-!
# Surfaces on a triangulated curve

A triangulated surface whose circles are cut as a triangulation of the curve cuts them, by an
increasing map of the vertices, as every other such surface does.  A surface with a full end on a
triangulation of class `C¹` is such a surface without chords.  The circles have a triangulation
of class `C¹` with a marked vertex on each.

## Main results

* `TuraevViro.Surfaces.agreeOnCircles_of_curve`: surfaces on one curve agree on the circles.
* `TuraevViro.Surfaces.endMap_of_fullEnd`: a surface with a full end.
* `TuraevViro.Surfaces.exists_circleLabels`: labels and marks of a triangulation of the circles.
* `TuraevViro.Surfaces.exists_curveTriangulation`: a triangulation of class `C¹` of the circles.
* `TuraevViro.Surfaces.exists_curveSurface`: the surfaces on it.
-/

open Function Set Relation AbstractSimplicialComplex BordismB Oriented CategoryTheory Bicategory
  DefectTQFT
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

variable {N : BordismB.ClosedOrientedManifold 1} {rev : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {Tb : TriangulationB N.carrier}

/-- A vertex on the circles of a surface on a triangulated curve is a vertex of the curve. -/
theorem mem_range_of_onCircles {T : SurfaceTriangulation rev S p}
    {φ : Fin Tb.numVertices → Fin T.triangulation.numVertices}
    (hpt : ∀ y : Tb.complex.stdRealization, T.IsCirclePoint
      (stdSimplex.map φ ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩) (Tb.toHomeomorph y))
    {v : Fin T.triangulation.numVertices} (h : T.OnCircles {v}) : v ∈ range φ := by
  obtain ⟨x, q, hxq, hpos⟩ := h
  obtain ⟨y, rfl⟩ := Tb.toHomeomorph.surjective q
  obtain rfl := hxq.unique (hpt y)
  obtain ⟨u, hu, -⟩ :=
    SurfaceTriangulation.exists_pos_of_map_pos φ _ (hpos v (Finset.mem_singleton_self v))
  exact ⟨u, hu⟩

/-- **Surfaces on one triangulated curve agree on the circles.** -/
theorem agreeOnCircles_of_curve {T : SurfaceTriangulation rev S p}
    {T' : SurfaceTriangulation rev S' p} {φ : Fin Tb.numVertices → Fin T.triangulation.numVertices}
    {φ' : Fin Tb.numVertices → Fin T'.triangulation.numVertices} (hφ : StrictMono φ)
    (hφ' : StrictMono φ')
    (hpt : ∀ y : Tb.complex.stdRealization, T.IsCirclePoint
      (stdSimplex.map φ ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩) (Tb.toHomeomorph y))
    (hpt' : ∀ y : Tb.complex.stdRealization, T'.IsCirclePoint
      (stdSimplex.map φ' ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩) (Tb.toHomeomorph y)) :
    T.AgreeOnCircles T' := by
  intro hne
  have : Nonempty (Fin T'.triangulation.numVertices) := T'.nonempty_vertices hne.some
  refine ⟨extend φ φ' fun _ => Classical.arbitrary _, fun a ha b hb hab => ?_, fun x q hx => ?_⟩
  · obtain ⟨u, rfl⟩ := mem_range_of_onCircles hpt ha
    obtain ⟨u', rfl⟩ := mem_range_of_onCircles hpt hb
    rw [hφ.injective.extend_apply, hφ.injective.extend_apply]
    exact hφ' (hφ.lt_iff_lt.1 hab)
  · obtain ⟨y, rfl⟩ := Tb.toHomeomorph.surjective q
    obtain rfl := hx.unique (hpt y)
    rw [stdSimplex.map_comp_apply,
      show extend φ φ' _ ∘ φ = φ' from funext fun u => hφ.injective.extend_apply _ _ u]
    exact hpt' y

/-- **A surface with a full end** cuts the circles as the triangulation of the end does, and has
no chord. -/
theorem endMap_of_fullEnd {T₀ : TriangulationB (ClosedOrientedManifold.empty 1).carrier}
    (T : SurfaceTriangulation rev S p) (A : FullEndsTriangulation S T₀ Tb)
    (hT : T.triangulation = A.T) :
    T.IsChordFree ∧ ∃ φ : Fin Tb.numVertices → Fin T.triangulation.numVertices, StrictMono φ ∧
      ∀ y : Tb.complex.stdRealization, T.IsCirclePoint
        (stdSimplex.map φ ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩)
        (Tb.toHomeomorph y) := by
  classical
  obtain ⟨K, sm, mk', sim, D⟩ := T
  dsimp only at hT
  subst hT
  have hpt : ∀ y : Tb.complex.stdRealization, SurfaceTriangulation.IsCirclePoint
      (⟨A.T, sm, mk', sim, D⟩ : SurfaceTriangulation rev S p)
      (stdSimplex.map A.ι₁ ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩)
      (Tb.toHomeomorph y) := fun y => by
    obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization A.strictMono₁.injective
      (fun s hs => (A.mem_iff₁ s).2 hs) y
    have he : (stdSimplex.map A.ι₁ ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩ :
        Fin A.T.numVertices → ℝ) = y'.1 := by
      rw [hy']
      funext w
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      by_cases hw : w ∈ range A.ι₁
      · obtain ⟨u, rfl⟩ := hw
        rw [A.strictMono₁.injective.extend_apply, Finset.sum_eq_single u
          (fun b hb hne => absurd (A.strictMono₁.injective (Finset.mem_filter.1 hb).2) hne)
          (by simp)]
        rfl
      · rw [Function.extend_apply' _ _ _ hw]
        exact Finset.sum_eq_zero fun b hb => absurd ⟨b, (Finset.mem_filter.1 hb).2⟩ hw
    refine ⟨he ▸ y'.2, (A.apply₁ y ⟨_, _⟩ fun w => ?_).trans ?_⟩
    · exact (congrFun he _).trans ((congrFun hy' _).trans
        (A.strictMono₁.injective.extend_apply _ _ w))
    · show S.outCollar _ = S.outCollar _
      rw [halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl]
  refine ⟨fun a ha hv => ?_, A.ι₁, A.strictMono₁, hpt⟩
  set b := Finset.univ.filter fun w => A.ι₁ w ∈ a
  have hba : b.image A.ι₁ = a := by
    ext v
    refine ⟨fun hv' => ?_, fun hv' => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv'
      exact (Finset.mem_filter.1 hu).2
    · obtain ⟨u, rfl⟩ := mem_range_of_onCircles hpt (hv v hv')
      exact Finset.mem_image.2 ⟨u, by simp [b, hv'], rfl⟩
  obtain ⟨y, -, hy, -⟩ :=
    TriangulationB.exists_barycentre (T := Tb) ((A.mem_iff₁ b).1 (hba.symm ▸ ha))
  refine ⟨_, _, hpt y, fun x hx => ?_⟩
  obtain ⟨w, rfl⟩ := mem_range_of_onCircles hpt (hv x hx)
  exact SurfaceTriangulation.map_pos A.ι₁ _ (hy w (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩))

variable {n : ℕ}

/-- **Labels and marks** of a triangulation of the circles with vertices at the marked points. -/
theorem exists_circleLabels (Tb : TriangulationB (CobBicat.as (circles n)).carrier)
    (hmk : ∀ j, ∃ v, Tb.toHomeomorph (Tb.complex.vertex v) = markedPoint n j) :
    ∃ (mk : Fin n → Fin Tb.numVertices) (col : Fin Tb.numVertices → Fin n),
      (∀ j, col (mk j) = j) ∧
      (∀ j, Tb.toHomeomorph (Tb.complex.vertex (mk j)) = markedPoint n j) ∧
      (∀ u x, {u, x} ∈ Tb.faces → col u = col x) ∧
      ∀ u x, col u = col x → ReflTransGen (fun a b => {a, b} ∈ Tb.faces) u x := by
  choose mk hmk using hmk
  obtain ⟨c, hc, hconn, hcp⟩ := exists_circleIndex n
  exact ⟨mk, fun v => c (Tb.toHomeomorph (Tb.complex.vertex v)),
    fun j => (congrArg c (hmk j)).trans (hcp j), hmk, fun u x hf => colour_eq_of_edge Tb hc hf,
    fun u x he => reflTransGen_of_colour_eq Tb hconn he⟩

/-- **A triangulation of class `C¹` of the circles** with vertices at the marked points. -/
theorem exists_curveTriangulation (n : ℕ) :
    ∃ (T₁ : TriangulationB (CobBicat.as (circles n)).carrier)
      (mk : Fin n → Fin T₁.numVertices) (col : Fin T₁.numVertices → Fin n),
      T₁.IsOfClass (𝓡 1) 1 ∧ (∀ j, T₁.simplex {mk j} = {markedPoint n j}) ∧
      (∀ j, col (mk j) = j) ∧ (∀ u x, {u, x} ∈ T₁.faces → col u = col x) ∧
      ∀ u x, col u = col x → ReflTransGen (fun a b => {a, b} ∈ T₁.faces) u x := by
  classical
  obtain ⟨Tb, hmk⟩ := exists_triangulation_circles n
  obtain ⟨mk, col, hcol, hp, hadj, hconn⟩ := exists_circleLabels Tb hmk
  obtain ⟨h, eb, hSb, heb, hC1⟩ := exists_straightening (hasRegularArcs_circles n) Tb
  refine ⟨reparametrise Tb eb.symm, mk, col, hC1, fun j => ?_, hcol, hadj, hconn⟩
  have hvert : eb.symm (Tb.complex.vertex (mk j)) = Tb.complex.vertex (mk j) := by
    refine eb.symm_apply_eq.2 (Subtype.ext ?_)
    rw [heb, hSb.map_eq_self (s := {mk j})
      (by rw [coe_vertex]; exact single_mem_closedFace (by simp))
      fun p hp h₁ h₂ => hSb.ne p hp (by rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂])]
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    obtain rfl : y = Tb.complex.vertex (mk j) := Subtype.ext (funext fun w => by
      rw [vertex_apply]
      split_ifs with hw
      · subst hw
        have h1 := hy.1.2
        rwa [Fintype.sum_eq_single (mk j) fun i hi => hy.2 i (by simpa using hi)] at h1
      · exact hy.2 w (by simpa using hw))
    exact (congrArg Tb.toHomeomorph hvert).trans (hp j)
  · rintro rfl
    exact ⟨Tb.complex.vertex (mk j), by
      rw [mem_preimage, coe_vertex]; exact single_mem_closedFace (Finset.mem_singleton_self _),
      (congrArg Tb.toHomeomorph hvert).trans (hp j)⟩

/-- **A surface on a given curve** from any surface of the circles. -/
theorem exists_curveSurface {T₁ : TriangulationB (CobBicat.as (circles n)).carrier}
    {mk : Fin n → Fin T₁.numVertices} {col : Fin T₁.numVertices → Fin n}
    (hC1 : T₁.IsOfClass (𝓡 1) 1) (hp : ∀ j, T₁.simplex {mk j} = {markedPoint n j})
    (hmk : ∀ j, col (mk j) = j) (hadj : ∀ u x, {u, x} ∈ T₁.faces → col u = col x)
    (hconn : ∀ u x, col u = col x → ReflTransGen (fun a b => {a, b} ∈ T₁.faces) u x)
    (S : BordismB (ClosedOrientedManifold.empty 1) (CobBicat.as (circles n))) :
    ∃ (T : SurfaceTriangulation false S (markedPoint n))
      (A : FullEndsTriangulation S (TriangulationB.ofIsEmpty _) T₁), T.triangulation = A.T := by
  obtain ⟨A⟩ := exists_triangulation_fullEnds S
    (T₀ := TriangulationB.ofIsEmpty (ClosedOrientedManifold.empty 1).carrier)
    ⟨le_rfl, fun s hs => absurd hs (notMem_empty s)⟩ hC1
  obtain ⟨T, hT⟩ := exists_surfaceTriangulation A hC1 (p := markedPoint n) col mk hmk hp hadj hconn
  exact ⟨T, A, hT⟩

end TuraevViro.Surfaces
