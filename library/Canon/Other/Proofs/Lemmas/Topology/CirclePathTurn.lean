import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The turn of a path in `ℝ / ℤ`

The turn of a path in `ℝ / ℤ` on the unit interval is the change of any lift of it. It only
depends on the path on the interval, varies continuously in a family of paths, and the turns of
the pieces of a path add up to the change of a lift.
-/

noncomputable section

open Set

namespace Canon

/-- A continuous map of a simply connected space to `ℝ / ℤ` has a continuous lift. -/
theorem exists_addCircle_lift {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {g : A → AddCircle (1 : ℝ)} (hg : Continuous g) :
    ∃ θ : A → ℝ, Continuous θ ∧ ∀ a, (θ a : AddCircle (1 : ℝ)) = g a := by
  obtain ⟨a₀⟩ : Nonempty A := PathConnectedSpace.nonempty
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (g a₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts ⟨g, hg⟩ a₀ x hx
  exact ⟨F, F.continuous, congrFun hF⟩

/-- Two lifts of one map of a connected space to `ℝ / ℤ` change by the same amount. -/
theorem lift_sub_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {θ η : X → ℝ}
    (hθ : Continuous θ) (hη : Continuous η)
    (h : ∀ x, (θ x : AddCircle (1 : ℝ)) = η x) (x y : X) : θ x - θ y = η x - η y := by
  have hd : ∀ x, ∃ n : ℤ, θ x - η x = n := fun x => by
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      (show ((θ x - η x : ℝ) : AddCircle (1 : ℝ)) = 0 by rw [AddCircle.coe_sub, h, sub_self])
    exact ⟨n, by simpa using hn.symm⟩
  choose n hn using hd
  have hc : Continuous fun x => (n x : ℝ) := by simp only [← hn]; fun_prop
  have : n x = n y :=
    PreconnectedSpace.constant inferInstance (Int.isClosedEmbedding_coe_real.continuous_iff.2 hc)
  have hx := hn x
  rw [this, ← hn y] at hx
  linarith

/-- Along a homotopy of loops of period one the change of a lift over a period is constant. -/
theorem lift_sub_eq_of_homotopy {G : ℝ → ℝ → AddCircle (1 : ℝ)}
    (hG : Continuous (Function.uncurry G)) (hp : ∀ u, G u 1 = G u 0) {θ η : ℝ → ℝ}
    (hθ : Continuous θ) (hη : Continuous η) (hθl : ∀ t, (θ t : AddCircle (1 : ℝ)) = G 0 t)
    (hηl : ∀ t, (η t : AddCircle (1 : ℝ)) = G 1 t) : θ 1 - θ 0 = η 1 - η 0 := by
  obtain ⟨Θ, hΘ, hl⟩ := exists_addCircle_lift hG
  have h0 := lift_sub_eq hθ (η := fun t => Θ (0, t)) (by fun_prop)
    (fun t => (hθl t).trans (hl (0, t)).symm) 1 0
  have h1 := lift_sub_eq hη (η := fun t => Θ (1, t)) (by fun_prop)
    (fun t => (hηl t).trans (hl (1, t)).symm) 1 0
  have h2 := lift_sub_eq (θ := fun u => Θ (u, 1)) (η := fun u => Θ (u, 0)) (by fun_prop)
    (by fun_prop) (fun u => (hl (u, 1)).trans ((hp u).trans (hl (u, 0)).symm)) 1 0
  linarith

open Classical in
/-- The change over the unit interval of a lift of a path in `ℝ / ℤ`; zero if there is none. -/
def pathTurn (g : ℝ → AddCircle (1 : ℝ)) : ℝ :=
  if h : ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ t, (θ t : AddCircle (1 : ℝ)) = g t then
    h.choose 1 - h.choose 0
  else 0

variable {g g' : ℝ → AddCircle (1 : ℝ)}

/-- The turn is read from any lift on the unit interval. -/
theorem pathTurn_eq {θ : ℝ → ℝ} (hg : Continuous g) (hθ : ContinuousOn θ (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (θ t : AddCircle (1 : ℝ)) = g t) : pathTurn g = θ 1 - θ 0 := by
  have he := exists_addCircle_lift hg
  rw [pathTurn, dif_pos he]
  exact lift_sub_eq (he.choose_spec.1.comp continuous_subtype_val)
    (continuousOn_iff_continuous_domRestrict.1 hθ)
    (fun t => (he.choose_spec.2 t).trans (h t t.2).symm) ⟨1, right_mem_Icc.2 zero_le_one⟩
    ⟨0, left_mem_Icc.2 zero_le_one⟩

/-- Paths that agree on the unit interval have the same turn. -/
theorem pathTurn_congr (hg : Continuous g) (hg' : Continuous g') (h : EqOn g g' (Icc 0 1)) :
    pathTurn g = pathTurn g' := by
  obtain ⟨θ, hθ, hl⟩ := exists_addCircle_lift hg'
  rw [pathTurn_eq hg hθ.continuousOn fun t ht => (hl t).trans (h ht).symm,
    pathTurn_eq hg' hθ.continuousOn fun t _ => hl t]

/-- The turn of a path is the difference of its ends modulo one. -/
theorem coe_pathTurn (hg : Continuous g) : (pathTurn g : AddCircle (1 : ℝ)) = g 1 - g 0 := by
  obtain ⟨θ, hθ, hl⟩ := exists_addCircle_lift hg
  rw [pathTurn_eq hg hθ.continuousOn fun t _ => hl t, AddCircle.coe_sub, hl, hl]

/-- The turn varies continuously in a family of paths. -/
theorem continuous_pathTurn {G : ℝ → ℝ → AddCircle (1 : ℝ)}
    (hG : Continuous (Function.uncurry G)) : Continuous fun u => pathTurn (G u) := by
  obtain ⟨θ, hθ, hl⟩ := exists_addCircle_lift hG
  have e : ∀ u, pathTurn (G u) = θ (u, 1) - θ (u, 0) := fun u =>
    pathTurn_eq (hG.comp (by fun_prop : Continuous fun t : ℝ => (u, t)))
      (θ := fun t => θ (u, t)) (by fun_prop) fun t _ => hl (u, t)
  simp only [e]
  fun_prop

/-- The turns of the `N` equal pieces of a path add up to the change of a lift. -/
theorem sum_pathTurn_eq {N : ℕ} (hN : 0 < N) (hg : Continuous g) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (h : ∀ t, (θ t : AddCircle (1 : ℝ)) = g t) :
    ∑ j ∈ Finset.range N, pathTurn (fun s => g ((j + s) / N)) = θ 1 - θ 0 := by
  have e : ∀ j : ℕ, pathTurn (fun s => g ((j + s) / N)) =
      θ (((j + 1 : ℕ) : ℝ) / N) - θ ((j : ℝ) / N) := fun j => by
    rw [pathTurn_eq (g := fun s => g ((j + s) / N)) (hg.comp (by fun_prop))
      (θ := fun s => θ ((j + s) / N)) (by fun_prop) fun s _ => h _]
    simp
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_range_sub (fun j : ℕ => θ ((j : ℝ) / N)),
    div_self (Nat.cast_ne_zero.2 hN.ne'), Nat.cast_zero, zero_div]

end Canon
