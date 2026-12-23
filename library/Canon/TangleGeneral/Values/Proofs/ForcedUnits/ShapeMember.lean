import Canon.Tangle.Higher.Tang
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.PlaneGrid

/-!
# Restrictions of selected intervals

The restrictions of the intervals selected by a face of the plane depend only on those of the two
plane directions, and the pullback of parameters along a constant map is at that vertex.

## Main results

* `TangleGeneral.Values.spatial_selectedIntervals_congr`: the restrictions.
* `TangleGeneral.Values.map_const_eq_vertex`: the pullback along a constant map.
-/

open CategoryTheory HigherBord

noncomputable section

namespace TangleGeneral.Values

variable {l : ℕ} {K K' : Fin 2 → SimplexCategory}

/-- Restrictions of selected intervals depend only on those of the two plane directions. -/
theorem spatial_selectedIntervals_congr {L : Fin 2 → SimplexCategory} {l' n : ℕ}
    {D : ∀ r, IntSimplex (K r).len l} {D' : ∀ r, IntSimplex (L r).len l'} {θ : K' ⟶ K}
    {θ' : K' ⟶ L} {f : Fin (n + 1) → Fin (l + 1)} {f' : Fin (n + 1) → Fin (l' + 1)}
    (e : ∀ r, ((D r).reindex (θ r).toOrderHom).spatial f =
      ((D' r).reindex (θ' r).toOrderHom).spatial f') :
    ∀ (j : ℕ) (i : Fin (j + 2)),
      (selectedIntervals D j θ i).spatial f = (selectedIntervals D' j θ' i).spatial f'
  | 0, i => e i
  | j + 1, i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact spatial_selectedIntervals_congr e j i

/-- The pullback along a constant map is at that vertex. -/
theorem map_const_eq_vertex {m l : ℕ} (v : Fin (l + 1)) (s : ExtSimplex m) :
    ExtSimplex.map (fun _ ↦ v) s = ExtSimplex.vertex v := by
  refine Subtype.ext (funext fun i ↦ ?_)
  have hs : ExtSimplex.pushforward (fun _ : Fin (m + 1) ↦ v) s.1 i =
      (if v = i then ∑ q, s.1 q else 0) := by
    rcases eq_or_ne v i with rfl | hv <;> simp [ExtSimplex.pushforward, *]
  rw [s.2] at hs
  simpa [ExtSimplex.map, ExtSimplex.vertex, Pi.single_apply, eq_comm] using hs

end TangleGeneral.Values

end
