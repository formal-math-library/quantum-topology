/-
Generation of the fundamental group by choices of paths to all points.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.BasedPaths

/-!
# Generation by choices of paths

Choose a path from the base point to every point.  If near each point every path, closed up by the
chosen paths at its ends, gives an element of a subgroup, then the subgroup is everything: along
a loop the set of times up to which this holds is open and closed.

## Main statements

* `ConjectureProofs.SymplecticVolume.eq_top_of_pathTurn_mem`: the criterion.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ConjectureProofs.SymplecticVolume

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- The turns between three paths compose. -/
theorem pathTurn_trans {x : X} (p q r : Path.Homotopic.Quotient x₀ x) :
    pathTurn p r = pathTurn q r * pathTurn p q := by
  show (p.trans r.symm : Path.Homotopic.Quotient x₀ x₀) = (p.trans q.symm).trans (q.trans r.symm)
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc q.symm q, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The turn from a path to itself. -/
@[simp] theorem pathTurn_self {x : X} (p : Path.Homotopic.Quotient x₀ x) : pathTurn p p = 1 := by
  show (p.trans p.symm : Path.Homotopic.Quotient x₀ x₀) = .refl x₀
  simp

/-- The turn back. -/
theorem pathTurn_inv {x : X} (p q : Path.Homotopic.Quotient x₀ x) :
    (pathTurn p q)⁻¹ = pathTurn q p :=
  inv_eq_of_mul_eq_one_right (by rw [← pathTurn_trans, pathTurn_self])

/-- Two paths extended by the same path have the same turn. -/
@[simp] theorem pathTurn_trans_right {x y : X} (p q : Path.Homotopic.Quotient x₀ x)
    (r : Path.Homotopic.Quotient x y) : pathTurn (p.trans r) (q.trans r) = pathTurn p q := by
  show ((p.trans r).trans (q.trans r).symm : Path.Homotopic.Quotient x₀ x₀) = p.trans q.symm
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  induction r using Path.Homotopic.Quotient.ind with | mk r =>
  simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk r),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- Turns of extended paths in a subgroup. -/
theorem pathTurn_mem_trans_iff {H : Subgroup (FundamentalGroup X x₀)} {x : X}
    {p q r : Path.Homotopic.Quotient x₀ x} (h : pathTurn p q ∈ H) :
    pathTurn p r ∈ H ↔ pathTurn q r ∈ H := by
  rw [pathTurn_trans p q r]
  exact H.mul_mem_cancel_right h

/-- Turns to extended paths in a subgroup. -/
theorem pathTurn_mem_trans {H : Subgroup (FundamentalGroup X x₀)} {x : X}
    {p q r : Path.Homotopic.Quotient x₀ x} (h : pathTurn p q ∈ H) (h' : pathTurn q r ∈ H) :
    pathTurn p r ∈ H :=
  (pathTurn_mem_trans_iff h).2 h'

/-- Turns back in a subgroup. -/
theorem pathTurn_mem_symm {H : Subgroup (FundamentalGroup X x₀)} {x : X}
    {p q : Path.Homotopic.Quotient x₀ x} (h : pathTurn p q ∈ H) : pathTurn q p ∈ H :=
  pathTurn_inv p q ▸ H.inv_mem h

/-- **The criterion.** -/
theorem eq_top_of_pathTurn_mem (H : Subgroup (FundamentalGroup X x₀))
    (P : ∀ y, Path.Homotopic.Quotient x₀ y)
    (h0 : pathTurn (P x₀) (.refl x₀) ∈ H)
    (hloc : ∀ y, ∃ U ∈ 𝓝 y, ∀ (z z' : X) (r : Path z z'), range r ⊆ U →
      pathTurn ((P z).trans (.mk r)) (P z') ∈ H) : H = ⊤ := by
  refine eq_top_iff.2 fun γ _ => ?_
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  let f : C(ℝ × ℝ, X) := ⟨fun p => γ.extend p.1, γ.extend.continuous.comp continuous_fst⟩
  let R : ℝ → ℝ → Prop := fun a b =>
    pathTurn ((P (f (a, 0))).trans (planeClass f (a, 0) (b, 0))) (P (f (b, 0))) ∈ H
  have htrans : ∀ a b c, R a b → R b c → R a c := fun a b c hab hbc => by
    refine pathTurn_mem_trans ?_ hbc
    rw [← planeClass_trans f (a, 0) (b, 0) (c, 0), ← Path.Homotopic.Quotient.trans_assoc,
      pathTurn_trans_right]
    exact hab
  have hnear : ∀ t, ∀ᶠ s in 𝓝 t, R t s ∧ R s t := by
    intro t
    obtain ⟨U, hU, hUr⟩ := hloc (f (t, 0))
    have hpre : ∀ᶠ s : ℝ in 𝓝 t, f (s, 0) ∈ U :=
      (f.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually hU
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hpre
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    have hseg : ∀ a ∈ Metric.ball t ε, ∀ b ∈ Metric.ball t ε, R a b := fun a ha b hb' => by
      refine hUr _ _ ((Path.segment ((a, 0) : ℝ × ℝ) (b, 0)).map f.continuous) ?_
      rintro _ ⟨u, rfl⟩
      have := hb _ ((convex_ball t ε).lineMap_mem ha hb' u.2)
      simpa [Path.segment, f, AffineMap.lineMap_apply_module] using this
    exact ⟨hseg _ (Metric.mem_ball_self hε) _ hs, hseg _ hs _ (Metric.mem_ball_self hε)⟩
  have hall : {s | R 0 s} = univ := by
    refine IsClopen.eq_univ ⟨⟨?_⟩, ?_⟩ ⟨0, ?_⟩
    · refine isOpen_iff_mem_nhds.2 fun t ht => ?_
      filter_upwards [hnear t] with s hs hs'
      exact ht (htrans _ _ _ hs' hs.2)
    · refine isOpen_iff_mem_nhds.2 fun t ht => ?_
      filter_upwards [hnear t] with s hs
      exact htrans _ _ _ ht hs.1
    · show pathTurn _ _ ∈ H
      rw [planeClass_self, Path.Homotopic.Quotient.trans_refl, pathTurn_self]
      exact H.one_mem
  have h1 : R 0 1 := hall.ge trivial
  have e0 : f (0, 0) = x₀ := by simp [f]
  have e1 : f (1, 0) = x₀ := by simp [f]
  have key : ∀ (u v : X) (hu : u = x₀) (hv : v = x₀) (q : Path.Homotopic.Quotient u v),
      pathTurn ((P u).trans q) (P v) ∈ H →
      (FundamentalGroup.fromPath (q.cast hu.symm hv.symm) : FundamentalGroup X x₀) ∈ H := by
    rintro u v hu hv q hq
    subst hu hv
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    have hq' := pathTurn_mem_trans hq h0
    have h' := (pathTurn_mem_trans_iff (by rw [pathTurn_trans_right]; exact h0)).1 hq'
    rw [Path.Homotopic.Quotient.refl_trans] at h'
    have he : pathTurn q (Path.Homotopic.Quotient.refl _) = FundamentalGroup.fromPath q := by
      induction q using Path.Homotopic.Quotient.ind with | mk q =>
      simp only [pathTurn, ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm,
        Path.refl_symm]
      simp
    exact he ▸ h'
  have h2 := key _ _ e0 e1 _ h1
  have hγ : (planeClass f (0, 0) (1, 0)).cast e0.symm e1.symm = Path.Homotopic.Quotient.mk γ := by
    rw [planeClass_eq f (Path.segment ((0, 0) : ℝ × ℝ) (1, 0)),
      ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_))
    simp [Path.segment, f, AffineMap.lineMap_apply_module, Path.extend_apply γ u.2]
  rwa [hγ] at h2

end ConjectureProofs.SymplecticVolume

end
