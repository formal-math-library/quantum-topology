import Canon.Other.Proofs.Lemmas.StableHomotopy.MilnorConstruction

/-!
# Maps of Milnor spaces glued from maps of cones

Finitely many maps of cones whose heights add up to the height send a point of the join to a point
with one coordinate for each old coordinate and each map.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval

namespace UniversalSpace

variable {G K : Type} [TopologicalSpace G] [CompactSpace G] [T2Space G] [TopologicalSpace K]
  [CompactSpace K] [T2Space K]

/-- Maps of cones that share out the height and commute with some translations give a map of
universal spaces that commutes with them. -/
theorem exists_map_of_cones [Group G] [Group K] {m : ℕ} (hm : 0 < m)
    (ψ : Fin m → C(Cone G, Cone K))
    (hψ : ∀ z, ∑ a, (Cone.height (ψ a z) : ℝ) = Cone.height z) (f : K → G) (S : Set K)
    (hS : ∀ k ∈ S, ∀ a z, ψ a (Cone.map (f k * ·) z) = Cone.map (k * ·) (ψ a z)) :
    ∃ r : C(UniversalSpace G, UniversalSpace K), ∀ k ∈ S, ∀ x, r (f k • x) = k • r x := by
  let y : UniversalSpace G → ℕ → Cone K := fun x j => ψ ⟨j % m, Nat.mod_lt _ hm⟩ (x.1 (j / m))
  have hmem : ∀ x, (∃ N, ∀ j ≥ N, Cone.height (y x j) = 0) ∧
      ∑ᶠ j, (Cone.height (y x j) : ℝ) = 1 := by
    intro x
    obtain ⟨N, hN⟩ := x.2.1
    have h0 : ∀ j ≥ N * m, (Cone.height (y x j) : ℝ) = 0 := fun j hj => by
      have hz : (Cone.height (x.1 (j / m)) : ℝ) = 0 := by
        simp [hN _ ((Nat.le_div_iff_mul_le hm).2 hj)]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => (Cone.height _).2.1).1
        ((hψ _).trans hz) _ (Finset.mem_univ _)
    refine ⟨⟨N * m, fun j hj => Subtype.ext (h0 j hj)⟩, ?_⟩
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (N * m)) fun j hj =>
      Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h => hj (h0 j h))),
      Finset.sum_range, ← (finProdFinEquiv (m := N) (n := m)).sum_comp, Fintype.sum_prod_type]
    have e : ∀ (i : Fin N) (a : Fin m),
        (Cone.height (y x (finProdFinEquiv (i, a) : Fin (N * m))) : ℝ) =
          Cone.height (ψ a (x.1 i)) := fun i a => by
      have hd : ((a : ℕ) + m * i) / m = i := by
        rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt a.2, Nat.zero_add]
      have hr : (⟨((a : ℕ) + m * i) % m, Nat.mod_lt _ hm⟩ : Fin m) = a :=
        Fin.ext (by simp [Nat.mod_eq_of_lt a.2])
      simp only [y, finProdFinEquiv_apply_val, hd, hr]
    simp only [e, hψ]
    refine Eq.trans ?_ x.2.2
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N) fun i hi =>
      Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h => hi (by simp [hN i h]))),
      Finset.sum_range]
  refine ⟨⟨fun x => ⟨y x, hmem x⟩, continuous_mk_of_apply _ fun j => ?_⟩, fun k hk x => ?_⟩
  · exact (map_continuous _).comp ((continuous_apply _).comp continuous_subtype_val)
  · exact Subtype.ext (funext fun j => hS k hk _ _)

end UniversalSpace

end StableHomotopy

end Canon

end
