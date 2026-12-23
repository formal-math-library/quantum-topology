/-
The positive orderings of a triangulated extended surface.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.AgreeOnCircles
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.PositivePermutation
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Coherence

/-!
# The positive orderings of a triangulated extended surface

The positive orderings of the triangles of a smoothly oriented triangulation are closed under
rotation and not under reversal.  So those of an extended surface are coherent, and an edge with a
triangle on one side only lies on the circles, by invariance of domain.

## Main results

* `ShortProofs.TuraevViroExtended.positive_rotate`, `positive_asymm`: the two rules.
* `ShortProofs.TuraevViroExtended.isTriangleOrder_positive`: the orderings of a smooth surface.
* `ShortProofs.TuraevViroExtended.onCircles_of_isFree`: a free dart lies on the circles.
-/

open scoped Manifold
open Set TuraevViro

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Orders

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] {T : TriangulationB X} {o : Manifold.Orientation I X}
  {a b c : Fin T.numVertices}

/-- A rotation of a positive ordering is positive. -/
theorem positive_rotate (h : T.IsPositiveOrdering o ![a, b, c]) :
    T.IsPositiveOrdering o ![b, c, a] := by
  have h' := (TriangulationB.IsPositiveOrderingOver.comp_perm h (finRotate 3)).1 (by decide)
  rwa [show ![a, b, c] ∘ finRotate 3 = ![b, c, a] by ext i; fin_cases i <;> rfl] at h'

/-- The reverse of a positive ordering is not positive. -/
theorem positive_asymm (h : T.IsPositiveOrdering o ![a, b, c]) :
    ¬ T.IsPositiveOrdering o ![a, c, b] := fun h' => by
  have h₁ := (TriangulationB.IsPositiveOrderingOver.comp_perm h (Equiv.swap 1 2)).2 (by decide)
  rw [show ![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![a, c, b] by
    ext i; fin_cases i <;> rfl] at h₁
  obtain ⟨-, _, F, hF, hp⟩ := h'
  obtain ⟨-, _, G, hG, hq⟩ := h₁
  obtain ⟨t⟩ : Nonempty (TriangulationB.openSimplex 2) :=
    ⟨⟨WithLp.toLp 2 fun _ => 1 / 3, fun i => by norm_num,
      by simp only [Fin.sum_univ_two]; norm_num⟩⟩
  exact (hp t).not_neg ((show G = F from funext fun t => (hG t).trans (hF t).symm) ▸ hq t)

/-- A positive ordering lists a triangle. -/
theorem positive_triangle (h : T.IsPositiveOrdering o ![a, b, c]) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a, b, c} ∈ T.faces :=
  ⟨fun e => absurd (h.1 (a₁ := 0) (a₂ := 1) e) (by decide),
    fun e => absurd (h.1 (a₁ := 0) (a₂ := 2) e) (by decide),
    fun e => absurd (h.1 (a₁ := 1) (a₂ := 2) e) (by decide), by
    obtain ⟨-, hs, -⟩ := h
    convert hs using 1
    ext z
    simp [Fin.exists_fin_succ, eq_comm]⟩

/-- The positive orderings of a smooth surface are a triangle order. -/
theorem isTriangleOrder_positive (h : T.IsSmoothlyOrientable o id 2) :
    Surfaces.IsTriangleOrder T.complex.toPreAbstractSimplicialComplex
      {s : Fin 3 → Fin T.numVertices | T.IsPositiveOrdering o s} := by
  refine ⟨fun a b c => positive_rotate, fun a b c => positive_triangle,
    fun a b c hab hac hbc hf => ?_, fun a b c => positive_asymm⟩
  obtain ⟨v, hv, hp⟩ := (h _ hf).2 (Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)
  have hp0 : T.IsPositiveOrdering o ![v 0, v 1, v 2] := by
    rw [show ![v 0, v 1, v 2] = v by funext i; fin_cases i <;> rfl]
    exact hp
  have hmem : ∀ i, v i = a ∨ v i = b ∨ v i = c := fun i => by
    have : v i ∈ ({a, b, c} : Finset _) := hv ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
    simpa using this
  have hp1 := positive_rotate hp0
  have hp2 := positive_rotate hp1
  have hinj := hp.1
  rcases hmem 0 with e0 | e0 | e0 <;> rcases hmem 1 with e1 | e1 | e1 <;>
    rcases hmem 2 with e2 | e2 | e2 <;> first
      | exact absurd (hinj (a₁ := 0) (a₂ := 1) (e0.trans e1.symm)) (by decide)
      | exact absurd (hinj (a₁ := 0) (a₂ := 2) (e0.trans e2.symm)) (by decide)
      | exact absurd (hinj (a₁ := 1) (a₂ := 2) (e1.trans e2.symm)) (by decide)
      | (left; subst e0 e1 e2; assumption)
      | (right; subst e0 e1 e2; assumption)

end Orders

section FreeEdge

open BordismB TriangulationB AbstractSimplicialComplex

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N} (T : SurfaceTriangulation reversed S p)

/-- The orderings of an extended surface are coherent. -/
theorem isCoherent_positive :
    Surfaces.IsCoherent T.triangulation.complex.toPreAbstractSimplicialComplex
      {s : Fin 3 → Fin T.triangulation.numVertices |
        T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s} :=
  Surfaces.isCoherent_of_discClosure (isTriangleOrder_positive T.smooth) T.closure

/-- **A dart with no positive triangle on it lies on the circles.** -/
theorem onCircles_of_isFree {d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hd : Surfaces.IsFree {s : Fin 3 → Fin T.triangulation.numVertices |
      T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s} d) :
    T.OnCircles {d.1.1, d.1.2} := by
  classical
  have hcoh := isCoherent_positive T
  set a := d.1.1
  set b := d.1.2
  obtain ⟨c, hc⟩ := Classical.not_forall_not.1 (hcoh.oneSided d hd)
  obtain ⟨-, hbc, hac, -⟩ := hcoh.triangle _ _ _ hc
  -- the only simplex on the edge is that triangle
  have honly : ∀ s ∈ T.triangulation.faces, a ∈ s → b ∈ s → s ⊆ {a, b, c} := by
    intro s hs has hbs x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! hcon
    have hf : {a, b, x} ∈ T.triangulation.faces := T.triangulation.down_closed s hs _
      (by simp [Finset.insert_subset_iff, has, hbs, hx]) (Finset.insert_nonempty _ _)
    rcases hcoh.positive a b x d.2.1 hcon.1.symm hcon.2.1.symm hf with hp | hp
    · exact hd x hp
    · exact hcon.2.2 (hcoh.unique _ _ _ _ (hcoh.rotate _ _ _ (hcoh.rotate _ _ _ hp)) hc)
  -- the middle of the edge
  let m₀ : Fin T.triangulation.numVertices → ℝ := fun i =>
    (if i = a then 1 / 2 else 0) + if i = b then 1 / 2 else 0
  have hm₀ : m₀ ∈ closedFace ({a, b} : Finset _) := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
    · simp only [m₀]; split_ifs <;> norm_num
    · simp [m₀, Finset.sum_add_distrib]; norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [m₀, hi.1, hi.2]
  have hma : m₀ a = 1 / 2 := by simp [m₀, d.2.1, a, b]
  have hmb : m₀ b = 1 / 2 := by simp [m₀, d.2.1.symm, a, b]
  let m : T.triangulation.complex.stdRealization :=
    ⟨m₀, closedFace_subset_realization _ d.2.2 hm₀⟩
  by_cases hbd : (𝓡∂ (1 + 1)).IsBoundaryPoint (T.triangulation.toHomeomorph m)
  · -- a point of the boundary is one of the circles
    have hmem : T.triangulation.toHomeomorph m ∈ (𝓡∂ (1 + 1)).boundary S.carrier := hbd
    rw [S.boundary_eq] at hmem
    rcases hmem with ⟨⟨u, x⟩, -, -⟩ | ⟨⟨u, y⟩, hu, he⟩
    · exact (show IsEmpty (ClosedOrientedManifold.empty 1).carrier from inferInstance).elim x
    have hu0 : u = ⟨0, le_rfl⟩ := Subtype.ext (by
      ext i
      rw [Subsingleton.elim i 0]
      simpa using hu)
    refine ⟨⟨m₀, hm₀.1⟩, y, ⟨m.2, hu0 ▸ he.symm⟩, fun v hv => ?_⟩
    show 0 < m₀ v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [hma]; norm_num
    · rw [hmb]; norm_num
  -- an inner point would have a neighbourhood in the half plane of the triangle
  exfalso
  obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph _ _).1
    ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hbd)
  let χ := T.triangulation.toHomeomorph.toOpenPartialHomeomorph.trans e
  have hχ : m ∈ χ.source := ⟨Set.mem_univ _, he⟩
  set O : Set T.triangulation.complex.stdRealization := χ.source ∩
    {y | 0 < (y : Fin T.triangulation.numVertices → ℝ) a ∧
      0 < (y : Fin T.triangulation.numVertices → ℝ) b} with hO
  have hOo : IsOpen O := χ.open_source.inter
    ((isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const ((continuous_apply b).comp continuous_subtype_val)))
  have hmO : m ∈ O := ⟨hχ, by show 0 < m₀ a; rw [hma]; norm_num, by
    show 0 < m₀ b; rw [hmb]; norm_num⟩
  have hV : IsOpen (χ '' O) := χ.isOpen_image_of_subset_source hOo inter_subset_left
  have hVt : χ '' O ⊆ χ.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact χ.map_source hy.1
  let q : T.triangulation.complex.stdRealization → ℝ × ℝ := fun y =>
    ((y : Fin T.triangulation.numVertices → ℝ) a, (y : Fin T.triangulation.numVertices → ℝ) c)
  have hq : InjOn q O := by
    intro y hy y' hy' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have hz : ∀ y ∈ O, ∀ i, i ≠ a → i ≠ b → i ≠ c →
        (y : Fin T.triangulation.numVertices → ℝ) i = 0 := fun y hy i hia hib hic => by
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
      refine hys.2 i fun his => ?_
      have := honly s hs (mem_of_mem_closedFace_of_ne_zero hys hy.2.1.ne')
        (mem_of_mem_closedFace_of_ne_zero hys hy.2.2.ne') his
      simp [hia, hib, hic] at this
    have hother : ∀ i, i ≠ b → (y : Fin T.triangulation.numVertices → ℝ) i =
        (y' : Fin T.triangulation.numVertices → ℝ) i := fun i hib => by
      by_cases hia : i = a
      · exact hia ▸ h1
      by_cases hic : i = c
      · exact hic ▸ h2
      rw [hz y hy i hia hib hic, hz y' hy' i hia hib hic]
    refine Subtype.ext (funext fun i => ?_)
    by_cases hib : i = b
    · subst hib
      have s1 := (T.triangulation.complex.realization_subset_stdSimplex y.2).2
      have s2 := (T.triangulation.complex.realization_subset_stdSimplex y'.2).2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at s1 s2
      rw [Finset.sum_congr rfl fun j hj => hother j (Finset.ne_of_mem_erase hj)] at s1
      linarith
    · exact hother i hib
  have hint := Brouwer.mem_interior_image_of_injOn (f := q ∘ χ.symm) (s := χ '' O) (by simp)
    ((((continuous_apply a).prodMk (continuous_apply c)).comp
      continuous_subtype_val).comp_continuousOn (χ.continuousOn_symm.mono hVt))
    (hq.comp (χ.symm.injOn.mono hVt) (by
      rintro _ ⟨y, hy, rfl⟩
      rwa [χ.left_inv hy.1]))
    (hV.interior_eq.symm ▸ mem_image_of_mem χ hmO)
  have hqm : (q ∘ χ.symm) (χ m) = (1 / 2, 0) := by
    rw [Function.comp_apply, χ.left_inv hχ]
    exact Prod.ext hma (hm₀.2 c (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hac.symm, hbc.symm⟩))
  rw [hqm] at hint
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  obtain ⟨z, hz, hzq⟩ := hball (show ((1 / 2 : ℝ), -(δ / 2)) ∈ Metric.ball (1 / 2, 0) δ by
    simp [Prod.dist_eq, abs_of_pos hδ]; exact hδ)
  have := (T.triangulation.complex.realization_subset_stdSimplex (χ.symm z).2).1 c
  rw [show (χ.symm z : Fin T.triangulation.numVertices → ℝ) c = -(δ / 2) from
    congrArg Prod.snd hzq] at this
  linarith

end FreeEdge

end ShortProofs.TuraevViroExtended
