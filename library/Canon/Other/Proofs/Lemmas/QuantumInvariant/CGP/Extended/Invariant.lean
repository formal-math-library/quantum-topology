import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Computable
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.DiffeomorphicAdmissible
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Diffeomorphism
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.DoubleModificationExists
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationMeridian
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Unique

/-!
# The invariant of admissible connected triples

Every admissible connected triple has exactly one value of the extended invariant, and
diffeomorphic triples have the same.

## Main results

* `Canon.ColouredTriple.existsUnique_isExtendedCGPInvariant`
* `Canon.ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] (hr : ¬ 4 ∣ r)

/-- A compatible triple has a modification in every box. -/
private lemma exists_isModificationIn_half (Y : ColouredTriple r) (hY : Y.IsCompatible)
    (P : UnrolledWeightModule r) (φ : EuclideanSpace ℝ (Fin 3) → Y.manifold.carrier)
    (hφ : Y.IsModificationBox P φ) : ∃ G ω', Y.IsModificationIn φ G ω' :=
  hφ.exists_isModificationIn hY (1 / 2) fun n h => by
    have h' : ((2 * n : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; rw [← h]; norm_num
    have := Int.cast_injective h'
    omega

include hr

/-- An admissible connected triple has exactly one value. -/
theorem existsUnique_isExtendedCGPInvariant (X : ColouredTriple r)
    (hc : ConnectedSpace X.manifold.carrier) (hX : X.IsAdmissible) :
    ∃! x, X.IsExtendedCGPInvariant x := by
  have hval := exists_isCGPInvariant hr
  have hin := exists_isModificationIn_half (r := r)
  have hnon := fun (Y : ColouredTriple r) G ω' (h : Y.IsLocalModification G ω') =>
    h.exists_omega_ne_int
  obtain ⟨x, hx⟩ := exists_isExtendedCGPInvariant hval hnon hin hc hX
  refine ⟨x, hx, fun y hy => IsExtendedCGPInvariant.eq
    (fun _ _ _ _ h h' => IsCGPInvariant.unique h h')
    (fun _ _ _ hG _ hm _ _ h h' => IsCGPInvariant.eq_of_isLocalModification h hm h')
    hval hnon hin (fun _ _ _ _ _ _ _ _ _ _ h₁ h₂ hd => h₁.exists_double h₂ hd) hy hx⟩

/-- A value of a triple is one of every diffeomorphic triple. -/
theorem IsExtendedCGPInvariant.of_isDiffeomorphic (X Y : ColouredTriple r) (x : ℂ)
    (h : X.IsDiffeomorphic Y) (hx : X.IsExtendedCGPInvariant x) :
    Y.IsExtendedCGPInvariant x := by
  have hc := h.connectedSpace hx.1
  obtain ⟨y, hy, -⟩ := existsUnique_isExtendedCGPInvariant hr Y hc
    (hx.2.1.of_isDiffeomorphic h hc)
  exact IsExtendedCGPInvariant.eq_of_isDiffeomorphic
    (fun _ _ _ _ h h' => IsCGPInvariant.unique h h')
    (fun _ _ _ hG _ hm _ _ h h' => IsCGPInvariant.eq_of_isLocalModification h hm h')
    (exists_isCGPInvariant hr) (fun _ _ _ h => h.exists_omega_ne_int)
    (exists_isModificationIn_half)
    (fun _ _ _ _ _ _ _ _ _ _ h₁ h₂ hd => h₁.exists_double h₂ hd) h hx hy ▸ hy

end Canon.ColouredTriple

end
