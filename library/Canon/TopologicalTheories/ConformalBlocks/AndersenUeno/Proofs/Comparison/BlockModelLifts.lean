/-
Lifts of half turns of glueings along the standard seam.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockCut
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockLifts

/-!
# Half turns of glueings along the standard seam

A glueing along the standard seam collapses like an upright diffeomorphism near what comes from
the two caps, so the half turns of two neighbours lift when the arc between them comes from one
of the caps.

## Main results

* `FarTopology.ConformalBlocks.liftsLeft_of_seam`: neighbours in the first piece.
* `FarTopology.ConformalBlocks.liftsRight_of_seam`: neighbours in the second piece.
-/

open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff Topology
open Filter Set Metric

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The unit circle misses the caps and their half turns. -/
theorem notMem_circle_of_mem_farCap {p : (ClosedOrientedManifold.sphere 2).carrier}
    (hp : p ∈ farCap (1 / 2)) :
    p ∉ equatorChart 0 '' sphere 0 1 ∧ polarTurn Real.pi p ∉ equatorChart 0 '' sphere 0 1 := by
  obtain ⟨u, hu, rfl⟩ := hp
  rw [mem_ball_zero_iff] at hu
  refine ⟨fun ⟨z, hz, he⟩ => ?_, fun ⟨z, hz, he⟩ => ?_⟩
  · have h := (norm_mul_norm_eq_one he.symm).2.2
    rw [mem_sphere_zero_iff_norm.1 hz, mul_one] at h
    linarith
  · rw [polarTurn_pi_pi] at he
    rw [← injective_equatorChart 0 he, mem_sphere_zero_iff_norm.1 hz] at hu
    norm_num at hu

variable {κ : (ClosedOrientedManifold.sphere 2).carrier →
    (ClosedOrientedManifold.sphere 2).carrier ⊕ (ClosedOrientedManifold.sphere 2).carrier}
  {m n : ℕ} {c : BlockMap m n}

/-- **Half turns of the first piece lift** along the standard seam, when the arcs between its
neighbouring points come from the first cap. -/
theorem liftsLeft_of_seam (hκ : IsSeamMap κ) (G : BlockGlueing m n c)
    {A B f : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    (hA : IsUpright A) (hf : IsUpright f.symm)
    (hG : G.collapse = fun y => Sum.map A B (κ (f.symm y))) (hnum : IsBlockNumbered G)
    (hseam : range G.seam = f '' (equatorChart 0 '' sphere 0 1))
    (harc : ∀ (i : ℕ) (hi : i + 1 < m), ∀ θ ∈ Icc (standardAngle (m + n) ⟨i, by omega⟩)
        (standardAngle (m + n) ⟨i + 1, by omega⟩),
      f.symm (equatorChart θ 0) ∈ farCap (1 / 2)) : LiftsLeft G := by
  intro i hi
  have hpoint : ∀ (l : ℕ) (hl : l < m),
      f.symm (standardPoint (m + n) ⟨l, by omega⟩) ∈ farCap (1 / 2) →
        (f.symm.trans A) (standardPoint (m + n) ⟨l, by omega⟩) =
          standardPoint (m + 1) ⟨l, by omega⟩ := fun l hl h => by
    have h' := hnum.1 ⟨l, hl⟩
    rw [hG] at h'
    dsimp only [Fin.castAdd_mk, Fin.castSucc_mk] at h'
    rw [hκ.far_left _ h] at h'
    exact Sum.inl_injective h'
  have hc : ∀ (l : ℕ) (hl : l < m + n), equatorChart (standardAngle (m + n) ⟨l, hl⟩) 0 =
      standardPoint (m + n) ⟨l, hl⟩ := fun l hl =>
    Subtype.ext (by rw [equatorChart_zero, standardPoint_val])
  have hle : standardAngle (m + n) ⟨i, by omega⟩ ≤ standardAngle (m + n) ⟨i + 1, by omega⟩ := by
    simp only [standardAngle]
    gcongr
    simp
  refine BlockModel.liftsLeft_at G i hi (Ψ := f.symm.trans A) (hf.trans hA)
    (hpoint i (by omega) ?_) (hpoint (i + 1) hi ?_) fun θ hθ => ⟨?_, ?_⟩
  · rw [← hc]
    exact harc i hi _ ⟨le_rfl, hle⟩
  · rw [← hc]
    exact harc i hi _ ⟨hle, le_rfl⟩
  · rw [hseam]
    rintro ⟨p, hp, e⟩
    refine (notMem_circle_of_mem_farCap (harc i hi θ hθ)).1 ?_
    rwa [← e, f.symm_apply_apply]
  · filter_upwards [f.symm.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_farCap _).mem_nhds (harc i hi θ hθ))] with q hq
    rw [hG]
    dsimp only
    rw [hκ.far_left _ hq]
    rfl

/-- **Half turns of the second piece lift** along the standard seam, when the arcs between its
neighbouring points come from the second cap. -/
theorem liftsRight_of_seam (hκ : IsSeamMap κ) (G : BlockGlueing m n c)
    {A B f : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    (hB : IsUpright B) (hf : IsUpright f.symm)
    (hG : G.collapse = fun y => Sum.map A B (κ (f.symm y))) (hnum : IsBlockNumbered G)
    (hseam : range G.seam = f '' (equatorChart 0 '' sphere 0 1))
    (harc : ∀ (i : ℕ) (hi : i + 1 < n), ∀ θ ∈ Icc (standardAngle (m + n) ⟨m + i, by omega⟩)
        (standardAngle (m + n) ⟨m + i + 1, by omega⟩),
      polarTurn Real.pi (f.symm (equatorChart θ 0)) ∈ farCap (1 / 2)) : LiftsRight G := by
  intro i hi
  have hright : ∀ q, polarTurn Real.pi q ∈ farCap (1 / 2) →
      κ q = Sum.inr (polarTurn Real.pi q) := fun q hq => by
    have h := hκ.far_right _ hq
    rwa [polarTurn_pi_polarTurn_pi] at h
  have hpoint : ∀ (l : ℕ) (hl : l < n),
      polarTurn Real.pi (f.symm (standardPoint (m + n) ⟨m + l, by omega⟩)) ∈ farCap (1 / 2) →
        (f.symm.trans ((polarTurn Real.pi).trans B)) (standardPoint (m + n) ⟨m + l, by omega⟩) =
          standardPoint (n + 1) ⟨l + 1, by omega⟩ := fun l hl h => by
    have h' := hnum.2 ⟨l, hl⟩
    rw [hG] at h'
    dsimp only [Fin.natAdd_mk, Fin.succ_mk] at h'
    rw [hright _ h] at h'
    exact Sum.inr_injective h'
  have hc : ∀ (l : ℕ) (hl : l < m + n), equatorChart (standardAngle (m + n) ⟨l, hl⟩) 0 =
      standardPoint (m + n) ⟨l, hl⟩ := fun l hl =>
    Subtype.ext (by rw [equatorChart_zero, standardPoint_val])
  have hle : standardAngle (m + n) ⟨m + i, by omega⟩ ≤
      standardAngle (m + n) ⟨m + i + 1, by omega⟩ := by
    simp only [standardAngle]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.2 (Nat.le_succ (m + i))) (by positivity)) (by positivity)
  refine BlockModel.liftsRight_at G i hi (Ψ := f.symm.trans ((polarTurn Real.pi).trans B))
    (hf.trans ((isUpright_polarTurn _).trans hB))
    (hpoint i (by omega) ?_) (hpoint (i + 1) hi ?_) fun θ hθ => ⟨?_, ?_⟩
  · rw [← hc]
    exact harc i hi _ ⟨le_rfl, hle⟩
  · rw [← hc]
    exact harc i hi _ ⟨hle, le_rfl⟩
  · rw [hseam]
    rintro ⟨p, hp, e⟩
    refine (notMem_circle_of_mem_farCap (harc i hi θ hθ)).2 ?_
    rwa [polarTurn_pi_polarTurn_pi, ← e, f.symm_apply_apply]
  · filter_upwards
      [((polarTurn Real.pi).continuous.comp f.symm.continuous).continuousAt.preimage_mem_nhds
      ((isOpen_farCap _).mem_nhds (harc i hi θ hθ))] with q hq
    rw [hG]
    dsimp only
    rw [hright _ hq]
    rfl

end FarTopology.ConformalBlocks

end
