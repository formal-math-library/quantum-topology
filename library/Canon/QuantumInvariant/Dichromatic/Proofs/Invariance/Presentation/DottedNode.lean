/-
The node of a closed presentation read on its link with dots.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Data
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Level
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.CrossingPresentation

/-!
# The node of a closed presentation

A node of a closed presentation, whose cut is the cut inside the hollow ball and whose tubes are
crossings joined to the shrunk attaching regions, has a level presented by round circles beside
these crossings, and these are a model of the link with dots.

## Main results

* `HandleCalculus.Presentation.Data.exists_pairPresentation`
-/

open scoped Manifold ContDiff Real Topology
open Set Function Metric Filter
open Kirby (secondCoord attachingMap)
open Canon (ClosedOrientedManifold SpatialFramedLink)
open HandleCalculus.HollowCut (cutFun IsCutData)

noncomputable section

namespace HandleCalculus.Presentation.Data

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : E4) 1

private theorem fact_finrank : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

attribute [local instance] fact_finrank

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M}

/-- The attaching map at a point `exp (is)` is the tube at `s`. -/
private theorem attachingMap_exp {n : ℕ} {L : Knot.Link (𝓡 3) S3 n} (T : Knot.Tube L) (i : Fin n)
    (s : ℝ) (b : closedBall (0 : ℂ) 1) : attachingMap T i (Circle.exp s, b) = T i (s, b) := by
  obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
  show T i (Complex.arg (Circle.exp s : ℂ), (b : ℂ)) = _
  rw [hz, T.apply_add_int_mul]

/-- **A node of a closed presentation is presented by the link with dots**: round circles for the
dots, the crossings for the other components. -/
theorem exists_pairPresentation {n m k : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 n} {d : Set (Fin n)}
    {T : Knot.Tube L.toLink} {c : Fin n → ℂ} {ε : ℝ} {f : Fin m ↪ Fin n} {a : Fin k ↪ Fin n}
    (hf : range f = dᶜ) (ha : range a = d)
    (hdot : ∀ i ∈ d, L.framing i = 0 ∧
      T i '' (univ ×ˢ closedBall (0 : ℂ) 1) = {x : S3 | ‖secondCoord x - c i‖ ≤ ε})
    (hlk : ∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (D : Data M o (fun j => attachingMap T (f j)) (c ∘ a) ε) {N : Cerf.Node M} (hN : N.IsRegular)
    {μ ν ρ δ : ℝ} (h : IsCutData (c ∘ a) ε μ ν ρ)
    (hnear : ∀ l, ‖c (a l) / ρ - c (a l)‖ < ε) (hδ : 0 < δ)
    (hlevel : N.level = D.g '' {p | cutFun (c ∘ a) μ ν ρ p = 0})
    (hcut : ∀ p, cutFun (c ∘ a) μ ν ρ p = 0 → N.cut ∘ D.g =ᶠ[𝓝 p] cutFun (c ∘ a) μ ν ρ)
    (e : Fin m ≃ Fin N.count) (P : ℝ → Fin m → ℝ × ℂ → S3)
    (hP : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => P q.1 i q.2)
    (hper : ∀ u i s w, P u i (s + 2 * π, w) = P u i (s, w))
    (hPd : ∀ u i p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (P u i) p))
    (hPi : ∀ u i i' s s' w w', P u i (s, w) = P u i' (s', w') →
      i = i' ∧ w = w' ∧ ∃ z : ℤ, s - s' = z * (2 * π))
    (hoff : ∀ u i p l, ε < ‖secondCoord (P u i p : E4) - c (a l)‖)
    (hclear : ∀ i p l, ν ≤ ‖ρ • secondCoord (P 0 i p : E4) - c (a l)‖ ^ 2)
    (htube : ∀ i p, N.tube (e i) p = D.g (ρ • (P 0 i p : E4)))
    (hend : ∀ i s w (b : closedBall (0 : ℂ) 1), (b : ℂ) = δ • Cerf.squash w →
      P 1 i (s, w) = attachingMap T (f i) (Circle.exp s, b))
    (hδ1 : δ < 1) :
    ∃ (Y : ClosedOrientedManifold 3) (j : Y.carrier → M)
      (τ : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier) (F G : SpatialFramedLink)
      (e₁ : Fin N.count ≃ Fin G.numComponents) (hFG : F.IsApart G) (b : Fin n → Bool)
      (q : Fin n ≃ Fin (F.join G hFG).numComponents),
      IsLevelCopy N o Y j ∧ (∀ i t, tangentMap (𝓡 3) (𝓡 4) j (τ i t) = nodeBand N i t) ∧
        IsPairPresentation Y τ F G e₁ ∧ F.linkingMatrix = 0 ∧
        SpatialModel ⟨L.toLink.reorient b, L.framing⟩ (F.join G hFG) q ∧
        ∀ i, i ∈ d ↔ (q i).val < F.numComponents := by
  obtain ⟨Y, j, hj⟩ := exists_isLevelCopy hN o
  have hend' : ∀ i s w, P 1 i (s, w) = T (f i) (s, δ • Cerf.squash w) := fun i s w => by
    have hb : ‖δ • Cerf.squash w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      exact mul_le_one₀ hδ1.le (norm_nonneg _) (Cerf.norm_squash_lt_one w).le
    rw [hend i s w ⟨_, mem_closedBall_zero_iff.2 hb⟩ rfl, attachingMap_exp]
  have hzero : {p | cutFun (c ∘ a) μ ν ρ p = 0} ⊆
      interior (Kirby.hollowBall (range (c ∘ a)) ε) := by
    refine fun p hp => interior_maximal (s := Kirby.hollowBall (range (c ∘ a)) ε) ?_
      (t := {p | ‖p‖ < 1 ∧ ∀ i, ε < ‖secondCoord p - (c ∘ a) i‖}) ?_ (h.setOf_le_subset hp.le)
    · rintro q ⟨h1, h2⟩
      exact ⟨h1.le, forall_mem_range.2 fun l => (h2 l).le⟩
    · simp only [ofPred_and, ofPred_forall]
      refine (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_iInter_of_finite fun l => ?_)
      exact isOpen_lt continuous_const
        (Kirby.Straightening.continuous_secondCoord'.sub continuous_const).norm
  have hzero' : {p | cutFun (c ∘ a) μ ν ρ p = 0} ⊆ D.ballNhds :=
    (hzero.trans interior_subset).trans D.ginv_spec.subset
  refine ⟨Y, j, exists_pairPresentation_of_crossings hN hj T hf ha
    (ε := ε) ?_ (fun i hi => (hdot i hi).2) (fun i hi => (hdot i hi).1) hlk h
    (D.ginv_spec.leftInvOn.injOn.mono hzero')
    (fun p hp => D.ginv_spec.isLocalDiffeomorphAt p (hzero hp))
    (fun p hp => D.oriented p (interior_subset (hzero hp))) hlevel hcut
    (fun l => by
      convert hnear l using 2
      rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div])
    P hP hper hPd hPi hoff hclear e.symm
    (fun i p => by simpa using htube (e.symm i) p)
    (fun i t => by rw [hend', Cerf.squash_zero, smul_zero, T.core])
    (z := fun _ => δ • Cerf.squash 1) (fun _ => ?_) (fun i t => hend' i t 1) |>.imp ?_⟩
  · rw [← ha, ← range_comp]
    exact D.config
  · refine smul_ne_zero hδ.ne' fun h0 => ?_
    have := Cerf.unsquash_squash 1
    rw [h0] at this
    simp [Cerf.unsquash] at this
  · intro τ hτ
    obtain ⟨F, G, e₁, hFG, b, q, hrest⟩ := hτ
    exact ⟨F, G, e₁, hFG, b, q, hj, hrest⟩

end HandleCalculus.Presentation.Data

end
