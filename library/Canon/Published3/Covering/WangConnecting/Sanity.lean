import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.CassonGordon.CyclicCoverBound.CohomologyWang
import Canon.Lemmas.Covering.InfiniteCyclic
import Canon.Published3.Covering.WangConnecting
import Canon.Topology.InfiniteCyclicCovering

/-!
# Tests for the connecting map of an infinite cyclic covering

For an infinite cyclic covering there is exactly one connecting map in rational cohomology, and with
it the Wang sequence is exact.  It sends the class `1` to a class that is `1` on the loops of the
base over which a path leads from a point `e` to `t e`.
-/

namespace Published3.WangConnectingSanity

open AlgebraicTopology

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] {p : C(E, Y)} {t : E ≃ₜ E} {k : ℕ}
  {d : singularCohomologyB ℚ E ℚ k →ₗ[ℚ] singularCohomologyB ℚ Y ℚ (k + 1)}

/-- The connecting map exists. -/
theorem exists_isWangConnecting (h : IsInfiniteCyclicCovering p t) (k : ℕ) :
    ∃ d : singularCohomologyB ℚ E ℚ k →ₗ[ℚ] singularCohomologyB ℚ Y ℚ (k + 1),
      IsWangConnecting p t k d ∧
        (∀ c, d c = 0 ↔ ∃ b, singularCohomologyB.map ℚ ℚ k t b - b = c) ∧
        ∀ c, singularCohomologyB.map ℚ ℚ (k + 1) p c = 0 ↔ ∃ b, d b = c := by
  let _ := t.zpowAddAction
  have := h.2.2.1
  have hq : IsAddQuotientCoveringMap p ℤ :=
    h.1.isAddQuotientCoveringMap_zpow h.2.1 h.2.2.2.1 fun n hn =>
      h.2.2.2.2 n (Classical.arbitrary E) (by rw [hn]; rfl)
  have hd : CyclicCovering.deck hq 1 = (t : C(E, E)) :=
    ContinuousMap.ext fun y => congrArg (fun f : E ≃ₜ E => f y) (zpow_one t)
  refine ⟨CassonGordon.wangConnecting hq k, fun w z y h1 h2 =>
    CassonGordon.wangConnecting_mk hq z.2 y.2 ⟨w, by rw [hd]; exact h1, h2⟩, fun c => ?_, fun c => ?_⟩
  · rw [CassonGordon.wangConnecting_eq_zero_iff, hd]
  · exact CassonGordon.map_proj_eq_zero_iff hq c

/-- Every cocycle of `E` has the data that determine its image. -/
theorem exists_eq_sub (h : IsInfiniteCyclicCovering p t) (z : singularCocyclesB ℚ E ℚ k) :
    ∃ (w : singularCochain E ℚ k) (y : singularCocyclesB ℚ Y ℚ (k + 1)),
      singularCochainMap ℚ ℚ k t w - w = z.1 ∧
        singularCochainMap ℚ ℚ (k + 1) p y.1 = singularCoboundary ℚ E ℚ k w := by
  let _ := t.zpowAddAction
  have := h.2.2.1
  have hq : IsAddQuotientCoveringMap p ℤ :=
    h.1.isAddQuotientCoveringMap_zpow h.2.1 h.2.2.2.1 fun n hn =>
      h.2.2.2.2 n (Classical.arbitrary E) (by rw [hn]; rfl)
  have hd : CyclicCovering.deck hq 1 = (t : C(E, E)) :=
    ContinuousMap.ext fun y => congrArg (fun f : E ≃ₜ E => f y) (zpow_one t)
  obtain ⟨y, hy, w, h1, h2⟩ := CassonGordon.exists_isWangLift hq z.2
  exact ⟨w, ⟨y, hy⟩, by rw [← hd]; exact h1, h2⟩

/-- The connecting map is unique. -/
theorem isWangConnecting_unique (h : IsInfiniteCyclicCovering p t)
    {d' : singularCohomologyB ℚ E ℚ k →ₗ[ℚ] singularCohomologyB ℚ Y ℚ (k + 1)}
    (hd : IsWangConnecting p t k d) (hd' : IsWangConnecting p t k d') : d = d' := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨z, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨w, y, h1, h2⟩ := exists_eq_sub h z
  rw [hd w z y h1 h2, hd' w z y h1 h2]

/-- **The Wang sequence is exact at `E`**: the kernel of the connecting map is the image of
`t^* - 1`. -/
theorem eq_zero_iff (h : IsInfiniteCyclicCovering p t) (hd : IsWangConnecting p t k d)
    (c : singularCohomologyB ℚ E ℚ k) :
    d c = 0 ↔ ∃ b, singularCohomologyB.map ℚ ℚ k t b - b = c := by
  obtain ⟨d', hd', h1, -⟩ := exists_isWangConnecting h k
  rw [isWangConnecting_unique h hd hd', h1]

/-- **The Wang sequence is exact at `Y`**: the kernel of the pull-back `p^*` is the image of the
connecting map. -/
theorem map_eq_zero_iff (h : IsInfiniteCyclicCovering p t) (hd : IsWangConnecting p t k d)
    (c : singularCohomologyB ℚ Y ℚ (k + 1)) :
    singularCohomologyB.map ℚ ℚ (k + 1) p c = 0 ↔ ∃ b, d b = c := by
  obtain ⟨d', hd', -, h1⟩ := exists_isWangConnecting h k
  rw [isWangConnecting_unique h hd hd', h1]

/-- **The image of the class `1`**: its value is `1` on the loops of `Y` over which a path leads
from a point `e` to `t e`. -/
theorem evalLoop_one (h : IsInfiniteCyclicCovering p t)
    {d : singularCohomologyB ℚ E ℚ 0 →ₗ[ℚ] singularCohomologyB ℚ Y ℚ 1}
    (hd : IsWangConnecting p t 0 d) (z : singularCocyclesB ℚ E ℚ 0) (hz : z.1 = 1)
    {e : E} (γ : Path e (t e)) (δ : Path (p e) (p e)) (hδ : ∀ s, δ s = p (γ s)) :
    singularCohomologyB.evalLoop ℚ ℚ δ (d (Submodule.Quotient.mk z)) = 1 := by
  obtain ⟨w, y, h1, h2⟩ := exists_eq_sub h z
  have h3 : SingularSimplex.ofPath δ = SingularSimplex.ofPath (γ.map p.continuous) :=
    SingularSimplex.ext_toMap fun s => by
      rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath, hδ]
      rfl
  have h4 := congrFun h2 (SingularSimplex.ofPath γ)
  have h5 := congrFun h1 (SingularSimplex.vertexAt e)
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath,
    singularCoboundary_zero_ofPath] at h4
  rw [hd w z y h1 h2, singularCohomologyB.evalLoop_mk, h3, h4]
  rw [hz] at h5
  exact h5

end Published3.WangConnectingSanity
