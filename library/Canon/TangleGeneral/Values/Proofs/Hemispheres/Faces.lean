import Canon.TangleGeneral.Labels.Proofs.Point
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Split

/-!
# Spheres missed by a direction

A sphere with all its windows beyond the radius on one side of a direction is empty.

## Main results

* `TangleGeneral.Values.carrier_sphereEquation_eq_empty`: it has no points.
-/

open CategoryTheory HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Values

variable {c m l : ℕ} {K : Fin (c + 1 + m) → ℕ} {I : ∀ i, IntSimplex (K i) l}

/-- **A sphere which a direction misses is empty.** -/
theorem carrier_sphereEquation_eq_empty (hI : IsPlacedSphere I) (i : Fin (c + 1 + m))
    (h : ∀ s, (I i).b (Fin.last _) s ≤ -(1 / 2) ∨ 1 / 2 ≤ (I i).a 0 s) :
    (sphereEquation I hI).carrier = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => by
    have hq : IsZero I (sphereEqn c) x.2 := hx
    obtain ⟨h₁, h₂⟩ := hq.2.2 i
    obtain ⟨h₃, h₄⟩ := abs_le_of_sq_le_sq' (a := x.2.1 i) (b := 1 / 2)
      ((sq_le_of_isZero hq i).trans_eq (by norm_num)) (by norm_num)
    rcases h x.2.2 with h | h <;> linarith

end TangleGeneral.Values
