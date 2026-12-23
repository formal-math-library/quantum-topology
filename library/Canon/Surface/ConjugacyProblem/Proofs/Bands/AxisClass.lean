/-
Crossing numbers with the class of the axis of a deck transformation.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Bands.Loop
import Canon.Surface.ConjugacyProblem.Proofs.Bands.Sides
import Canon.Surface.ConjugacyProblem.Proofs.Bands.Stabiliser
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Relative
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.CurveCrossings

/-!
# Classes of axes

A curve class is that of the axis of a deck transformation when a carrier has a lift moved a
period by it, the direction disregarded.  Its crossings with a class are at most the walls over
that class between any point and its translate, and at least the walls across the axis.

## Main definitions

* `NormalSurfaces.Conjugacy.MarkedSurface.IsAxisClass`.

## Main results

* `MarkedSurface.exists_wallFamily_inter_le`: the upper bound.
* `MarkedSurface.encard_across_le_inter`: the lower bound.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy.MarkedSurface

variable {G : ℕ} (M : MarkedSurface G) {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → M.carrier}

/-- A carrier of the class has a lift moved a period by the transformation, up to direction. -/
def IsAxisClass (p : E → M.carrier) (k : Canon.deckTransformations p) (z : M.Curve) : Prop :=
  ∃ (s : SimpleClosedCurve (𝓡 2) M.carrier) (L : C(ℝ, E)) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
    (∀ t, p (L t) = s (ε * t)) ∧ (∀ t, L (t + 1) = k • L t) ∧ M.Carries s z.1

variable {M}

/-- A transformation of a band sum other than the identity has an axis class. -/
theorem exists_isAxisClass (hp : IsCoveringMap p) {k : Canon.deckTransformations p}
    (h : HasCurve p k) (hk : k ≠ 1) : ∃ z, M.IsAxisClass p k z := by
  obtain ⟨s, L, g, hg, hL, hLg⟩ := h
  have hg1 : g ≠ 1 := by
    rcases hg with rfl | rfl
    exacts [hk, inv_ne_one.2 hk]
  obtain ⟨z, hz⟩ := M.exists_carries_of_deck hp hL hLg hg1
  rcases hg with rfl | rfl
  · exact ⟨z, s, L, 1, .inl rfl, fun t => by rw [one_mul]; exact hL t, hLg, hz⟩
  · refine ⟨z, s, ⟨fun t => L (-t), by fun_prop⟩, -1, .inr rfl, fun t => ?_, fun t => ?_, hz⟩
    · show p (L (-t)) = _
      rw [hL, neg_one_mul]
    · show L (-(t + 1)) = k • L (-t)
      have h1 := hLg (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at h1
      rw [h1, smul_inv_smul]

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- An axis class has, relative to any curve that is not null-homotopic, a carrier in minimal
position with the lift. -/
theorem IsAxisClass.exists_minimal (hp : IsCoveringMap p) {k : Canon.deckTransformations p}
    {z : M.Curve} (h : M.IsAxisClass p k z) (θ : SimpleClosedCurve (𝓡 2) M.carrier) :
    ∃ (s : SimpleClosedCurve (𝓡 2) M.carrier) (L : C(ℝ, E)) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ t, p (L t) = s (ε * t)) ∧ (∀ t, L (t + 1) = k • L t) ∧ M.Carries s z.1 ∧
        s.IsTransverse θ ∧ s.IsMinimalWith θ ∧ θ.IsMinimalWith s := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨s, L, ε, hε, hL, hLk, hs⟩ := h
  obtain ⟨s', hgen, ⟨ε', hε', hh⟩, hmin⟩ := exists_homotopic_isMinimalWith o
    (d := fun _ : Unit => θ) ⟨fun i j h => absurd (Subsingleton.elim i j) h,
      fun i j h => absurd (Subsingleton.elim i j) h,
      fun i j k h => absurd (Subsingleton.elim i j) h⟩ hs.not_null
  have hh' : LoopHomotopic s.toFun fun t => s'.toFun (ε' * t) := by
    have := (hh.comp_mul hε').symm
    have hεε : ε' * ε' = 1 := by rcases hε' with rfl | rfl <;> norm_num
    simpa only [← mul_assoc, hεε, one_mul] using this
  obtain ⟨L', hL', hLk'⟩ := exists_lift_of_loopHomotopic hp hL hLk (γ := s'.toFun) (ε := ε' * ε)
    (by simpa only [mul_assoc] using hh'.comp_mul hε)
  refine ⟨s', L', ε' * ε, ?_, hL', hLk', hs.of_isHomotopicTo ⟨ε', hε', hh⟩,
    hgen.transverse (), (hmin ()).1, (hmin ()).2⟩
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num

/-- **Crossings with an axis class**: at most the walls between a point and its translate. -/
theorem exists_wallFamily_inter_le (hp : IsCoveringMap p) (hps : Surjective p) {q : M.Curve}
    {θ : SimpleClosedCurve (𝓡 2) M.carrier} (hθ : M.Carries θ q.1) :
    ∃ W : TwoSidedFamily Unit M.carrier E, W.proj = p ∧ (∀ i, W.set i = θ.range) ∧
      ∀ {k : Canon.deckTransformations p} {z : M.Curve}, M.IsAxisClass p k z →
        ∀ u, p u ∉ θ.range → M.inter q z ≤ (sepWalls W u (k.1 u)).ncard := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨W, hWp, hset, hcross⟩ := exists_wallFamily_crossings_le o θ hθ.not_null hp hps
  refine ⟨W, hWp, hset, fun {k z} hk u hu => ?_⟩
  obtain ⟨s, L, ε, hε, hL, hLk, hs, ht, hm, -⟩ := hk.exists_minimal hp θ
  rw [M.inter_comm, inter_eq_ncard hs hθ ht hm]
  subst hWp
  rcases hε with rfl | rfl
  · exact hcross s ht.symm hm L k (fun t => by simpa using hL t) hLk u hu
  · refine (hcross s ht.symm hm ⟨fun t => L (-t), by fun_prop⟩ k⁻¹ (fun t => ?_) (fun t => ?_)
      u hu).trans_eq ?_
    · show W.proj (L (-t)) = s t
      rw [hL, neg_one_mul, neg_neg]
    · show L (-(t + 1)) = k⁻¹ • L (-t)
      rw [eq_inv_smul_iff, ← hLk]
      exact congrArg L (by ring)
    · have hu' : W.proj u ∉ ⋃ i, W.set i := fun h => hu <| by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact hset i ▸ hi
      show (sepWalls W u (k⁻¹ • u)).ncard = (sepWalls W u (k • u)).ncard
      rw [← ncard_sepWalls_smul k hu' (v := k⁻¹ • u)
        (by rwa [show W.proj (k⁻¹ • u) = W.proj u from (k⁻¹).2 u]), smul_inv_smul, sepWalls_comm]

/-- **Crossings with an axis class**: at least the walls across the axis. -/
theorem encard_across_le_inter {x : M.Curve} {ξ : SimpleClosedCurve (𝓡 2) M.carrier}
    (hξ : M.Carries ξ x.1) {W : TwoSidedFamily Unit M.carrier E}
    (hset : ∀ i, W.set i = ξ.range) {k : Canon.deckTransformations W.proj} {z : M.Curve}
    (hz : M.IsAxisClass W.proj k z) {q₁ q₂ : E} {S : Set W.Wall}
    (hS : ∀ D ∈ S, ∃ b, IsAxisAcross k (halfSet D (!b)) (halfSet D b) q₁ q₂) :
    S.encard ≤ M.inter x z := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨s, L, ε, hε, hL, hLk, hs, ht, hm, -⟩ := hz.exists_minimal W.isCoveringMap ξ
  rw [M.inter_comm, inter_eq_ncard hs hξ ht hm, (finite_inter_range o ht).cast_ncard_eq,
    ← encard_times_eq]
  refine (encard_across_le_times L.continuous hLk hS ()).trans ?_
  rw [hset, show (fun t => W.proj (L t)) = fun t => s.toFun (ε * t) from funext hL]
  exact encard_preimage_comp_mul s.periodic hε _

end NormalSurfaces.Conjugacy.MarkedSurface

end
