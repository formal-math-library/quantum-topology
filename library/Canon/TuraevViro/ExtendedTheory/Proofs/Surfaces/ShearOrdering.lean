/-
Shears keep the positive orderings of a triangulation.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.PositiveOrdering
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.ShearJacobian
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Straighten

/-!
# Shears and positive orderings

A shear by families that are regular off height `0` is a homeomorphism with positive Jacobian on
every open simplex of dimension at least two.  So a triangulation read through it has the same
positive orderings.

## Main results

* `TuraevViro.Surfaces.IsShear.isPositiveOrderingOver_iff`: **shears change no positive ordering.**
-/

open Function Set AbstractSimplicialComplex
open ShortProofs.TuraevViroExtended (mdifferentiableAt_of_preservesAt)
open scoped Manifold

noncomputable section

namespace TuraevViro.Surfaces

variable {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {v : Fin (d + 1) → V}

omit [DecidableEq V] in
/-- The point of a simplex with given barycentric coordinates. -/
theorem map_barycentric_apply (hv : Injective v) (t : TriangulationB.openSimplex d)
    (k : Fin (d + 1)) :
    (stdSimplex.map v (TriangulationB.barycentric t) : V → ℝ) (v k) = bary t.1 k := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single k
    (fun l hl hne => absurd (hv (Finset.mem_filter.1 hl).2) hne) (by simp)]
  rfl

/-- A map of a realisation that keeps the carriers of the points, on an open simplex. -/
theorem exists_continuousMap {K : AbstractSimplicialComplex V}
    {e : K.stdRealization → K.stdRealization} (he : Continuous e)
    (hz : ∀ y w, (e y : V → ℝ) w = 0 ↔ (y : V → ℝ) w = 0) (hv : Injective v)
    (hs : Finset.univ.image v ∈ K.faces) :
    ∃ θ : C(TriangulationB.openSimplex d, TriangulationB.openSimplex d),
      ∀ t (y : K.stdRealization), (y : V → ℝ) = stdSimplex.map v (TriangulationB.barycentric t) →
        (e y : V → ℝ) = stdSimplex.map v (TriangulationB.barycentric (θ t)) := by
  have hface : ∀ t : TriangulationB.openSimplex d,
      (stdSimplex.map v (TriangulationB.barycentric t) : V → ℝ) ∈
        closedFace (Finset.univ.image v) := fun t =>
    map_mem_closedFace v (fun k => Finset.mem_image_of_mem v (Finset.mem_univ k)) _
  let y : TriangulationB.openSimplex d → K.stdRealization := fun t =>
    ⟨_, closedFace_subset_realization K hs (hface t)⟩
  have hpos : ∀ t k, 0 < (e (y t) : V → ℝ) (v k) := fun t k => by
    obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 (e (y t)).2
    refine lt_of_le_of_ne (hs.1.1 _) fun h => (bary_pos t.2 k).ne' ?_
    rw [← map_barycentric_apply hv t k]
    exact (hz (y t) _).1 h.symm
  have hzero : ∀ t, ∀ w ∉ Finset.univ.image v, (e (y t) : V → ℝ) w = 0 := fun t w hw =>
    (hz _ _).2 ((hface t).2 w hw)
  have hsum : ∀ t, ∑ k, (e (y t) : V → ℝ) (v k) = 1 := fun t => by
    obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 (e (y t)).2
    rw [← hs.1.2, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image v)) fun w _ hw =>
      hzero t w hw, Finset.sum_image hv.injOn]
  have hy : Continuous y := by
    refine Continuous.subtype_mk (continuous_pi fun w => ?_) _
    by_cases hw : w ∈ Finset.univ.image v
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
      refine Continuous.congr ?_ fun t => (map_barycentric_apply hv t k).symm
      refine Fin.cases ?_ (fun l => ?_) k <;> simp only [bary, Fin.cons_zero, Fin.cons_succ] <;>
        fun_prop
    · exact continuous_const.congr fun t => ((hface t).2 w hw).symm
  have hc : ∀ w, Continuous fun t => (e (y t) : V → ℝ) w := fun w =>
    (continuous_apply w).comp (continuous_subtype_val.comp (he.comp hy))
  refine ⟨⟨fun t => ⟨WithLp.toLp 2 fun l => (e (y t) : V → ℝ) (v l.succ), fun l => hpos t _, ?_⟩,
    ?_⟩, fun t y' hy' => ?_⟩
  · have := hsum t
    rw [Fin.sum_univ_succ] at this
    show ∑ l : Fin d, (e (y t) : V → ℝ) (v l.succ) < 1
    linarith [hpos t 0]
  · exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => hc _)) _
  · obtain rfl : y' = y t := Subtype.ext hy'
    funext w
    by_cases hw : w ∈ Finset.univ.image v
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
      rw [map_barycentric_apply hv]
      refine Fin.cases ?_ (fun l => rfl) k
      have := hsum t
      rw [Fin.sum_univ_succ] at this
      show _ = 1 - ∑ l : Fin d, (e (y t) : V → ℝ) (v l.succ)
      linarith
    · rw [hzero t w hw]
      exact ((map_mem_closedFace v (fun k => Finset.mem_image_of_mem v (Finset.mem_univ k)) _).2 w
        hw).symm

/-- A homeomorphism of a realisation that keeps the carriers of the points, on an open simplex. -/
theorem exists_openHomeomorph {K : AbstractSimplicialComplex V}
    (e : K.stdRealization ≃ₜ K.stdRealization)
    (hz : ∀ y w, (e y : V → ℝ) w = 0 ↔ (y : V → ℝ) w = 0) (hv : Injective v)
    (hs : Finset.univ.image v ∈ K.faces) :
    ∃ θ : TriangulationB.openSimplex d ≃ₜ TriangulationB.openSimplex d,
      ∀ t (y : K.stdRealization), (y : V → ℝ) = stdSimplex.map v (TriangulationB.barycentric t) →
        (e y : V → ℝ) = stdSimplex.map v (TriangulationB.barycentric (θ t)) := by
  obtain ⟨θ, hθ⟩ := exists_continuousMap e.continuous hz hv hs
  obtain ⟨θ', hθ'⟩ := exists_continuousMap e.symm.continuous (fun y w => by
    rw [← hz, e.apply_symm_apply]) hv hs
  have hinj : ∀ t t' : TriangulationB.openSimplex d,
      (stdSimplex.map v (TriangulationB.barycentric t) : V → ℝ) =
        stdSimplex.map v (TriangulationB.barycentric t') → t = t' := fun t t' h => by
    refine Subtype.ext (PiLp.ext fun l => ?_)
    have := congrFun h (v l.succ)
    rwa [map_barycentric_apply hv, map_barycentric_apply hv] at this
  have hy : ∀ t : TriangulationB.openSimplex d, ∃ y : K.stdRealization,
      (y : V → ℝ) = stdSimplex.map v (TriangulationB.barycentric t) := fun t =>
    ⟨⟨_, K.map_mem_realization v hs (fun k => Finset.mem_image_of_mem v (Finset.mem_univ k)) _⟩,
      rfl⟩
  refine ⟨⟨⟨θ, θ', fun t => ?_, fun t => ?_⟩, θ.continuous, θ'.continuous⟩, hθ⟩
  · obtain ⟨y, hy⟩ := hy t
    refine hinj _ _ ((hθ' _ _ (hθ t y hy)).symm.trans ?_)
    rw [e.symm_apply_apply, hy]
  · obtain ⟨y, hy⟩ := hy t
    refine hinj _ _ ((hθ _ _ (hθ' t y hy)).symm.trans ?_)
    rw [e.apply_symm_apply, hy]

/-- The shear on an open simplex has positive Jacobian. -/
theorem IsShear.hasPositiveJacobian {K : AbstractSimplicialComplex V} {E : Finset (V × V)}
    {F : V × V → ℝ → ℝ → ℝ} (hS : IsShear K E F)
    (hF : ∀ p ∈ E, ∀ r s, 0 < r → ∃ D : ℝ, 0 < D ∧ ContDiffAt ℝ 1 (uncurry (F p)) (r, s) ∧
      HasDerivAt (F p r) D s) (hd : 2 ≤ d) (hv : Injective v)
    (hs : Finset.univ.image v ∈ K.faces)
    {θ : TriangulationB.openSimplex d → TriangulationB.openSimplex d}
    (hθ : ∀ t, shearMap E F (stdSimplex.map v (TriangulationB.barycentric t) : V → ℝ) =
      stdSimplex.map v (TriangulationB.barycentric (θ t))) : HasPositiveJacobian θ := by
  have hface : ∀ t : TriangulationB.openSimplex d,
      (stdSimplex.map v (TriangulationB.barycentric t) : V → ℝ) ∈
        closedFace (Finset.univ.image v) := fun t =>
    map_mem_closedFace v (fun k => Finset.mem_image_of_mem v (Finset.mem_univ k)) _
  have hcoord : ∀ t k, bary (θ t).1 k =
      shearMap E F (stdSimplex.map v (TriangulationB.barycentric t) : V → ℝ) (v k) := fun t k => by
    rw [hθ, map_barycentric_apply hv]
  by_cases hno : ∀ p ∈ E, p.1 ∈ Finset.univ.image v → p.2 ∉ Finset.univ.image v
  · refine ⟨id, fun t => PiLp.ext fun l => ?_, fun t => ⟨.id ℝ _, hasFDerivAt_id _, ?_⟩⟩
    swap
    · exact zero_lt_one.trans_eq LinearMap.det_id.symm
    have := hcoord t l.succ
    rwa [hS.map_eq_self (hface t) hno, map_barycentric_apply hv] at this
  push Not at hno
  obtain ⟨⟨a, b⟩, hp, ha, hb⟩ := hno
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  have hij : i ≠ j := fun h => hS.ne _ hp (by rw [h])
  refine ⟨simplexShear (F (v i, v j)) i j, fun t => PiLp.ext fun l => ?_, fun t =>
    exists_hasFDerivAt_simplexShear (hF _ hp) hd hij t.2⟩
  have := hcoord t l.succ
  rw [hS.map_eq hs (hface t) hp ha hb] at this
  refine this.trans ?_
  simp [simplexShear, shearCoeff, map_barycentric_apply hv, bary, Pi.single_apply, hv.eq_iff,
    -stdSimplex.map_coe]

section Ordering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {X : Type*} [TopologicalSpace X] {o : Manifold.Orientation I M} {π : M → X}

/-- **A shear by regular families changes no positive ordering.** -/
theorem IsShear.isPositiveOrderingOver_iff {T : TriangulationB X}
    {B : Finset (Fin T.numVertices × Fin T.numVertices)}
    {F : Fin T.numVertices × Fin T.numVertices → ℝ → ℝ → ℝ} (hS : IsShear T.complex B F)
    (hF : ∀ p ∈ B, ∀ r s, 0 < r → ∃ D : ℝ, 0 < D ∧ ContDiffAt ℝ 1 (uncurry (F p)) (r, s) ∧
      HasDerivAt (F p r) D s) {e : T.complex.stdRealization ≃ₜ T.complex.stdRealization}
    (he : ∀ y, (e y : Fin T.numVertices → ℝ) = shearMap B F y) (hd : 2 ≤ d)
    (v : Fin (d + 1) → Fin T.numVertices) :
    (reparametrise T e).IsPositiveOrderingOver o π v ↔ T.IsPositiveOrderingOver o π v := by
  have : NeZero d := ⟨by omega⟩
  refine and_congr_right fun hv => exists_congr fun hs => ?_
  obtain ⟨θ, hθ⟩ := exists_openHomeomorph e (fun y w => by
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    rw [he, hS.apply_eq_zero_iff hs hys]) hv hs
  have hy : ∀ t : TriangulationB.openSimplex d, ∃ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) = stdSimplex.map v (TriangulationB.barycentric t) := fun t =>
    ⟨⟨_, T.complex.map_mem_realization v hs
      (fun k => Finset.mem_image_of_mem v (Finset.mem_univ k)) _⟩, rfl⟩
  have hJ : HasPositiveJacobian θ := hS.hasPositiveJacobian hF hd hv hs fun t => by
    obtain ⟨y, hy⟩ := hy t
    rw [← hθ t y hy, he, hy]
  constructor
  · rintro ⟨G, hG, hpres⟩
    refine ⟨G ∘ θ.symm, fun t => ?_, fun t => ?_⟩
    · refine (hG (θ.symm t)).trans (congrArg T.toHomeomorph (Subtype.ext ?_))
      refine (hθ (θ.symm t) _ rfl).trans ?_
      rw [θ.apply_symm_apply]
    · obtain ⟨hd', ho⟩ := hJ.symm.preserves t
      exact (hpres _).comp ho (mdifferentiableAt_of_preservesAt (hpres _)) hd'
  · rintro ⟨G, hG, hpres⟩
    refine ⟨G ∘ θ, fun t => ?_, fun t => ?_⟩
    · exact (hG (θ t)).trans (congrArg T.toHomeomorph (Subtype.ext (hθ t _ rfl).symm))
    · obtain ⟨hd', ho⟩ := hJ.preserves t
      exact (hpres _).comp ho (mdifferentiableAt_of_preservesAt (hpres _)) hd'

end Ordering

end TuraevViro.Surfaces
