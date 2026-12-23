import Canon.Lemmas.Links3.BassSerre.TreeTranslation
import Canon.Published3.BassSerre.HyperbolicAutomorphism
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Int.SuccPred

/-!
# Tests for hyperbolic automorphisms of a tree

A hyperbolic automorphism moves some vertex along a line (`IsHyperbolic.exists_dist_pow`), and an
automorphism of a tree is hyperbolic exactly when no power of it fixes a vertex
(`isHyperbolic_iff`).  On the line `ℤ` the translations by `k ≠ 0` are hyperbolic, the reflections
are not.
-/

namespace Published3.BassSerre.HyperbolicAutomorphismSanity

open SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-- A hyperbolic automorphism `s` of a tree translates some vertex: for a fixed `m > 0` the vertex
and its image under `s ^ n` have distance `n * m`. -/
theorem exists_dist_pow (hT : T.IsTree) {s : T ≃g T} (hs : IsHyperbolic s) :
    ∃ v m, 0 < m ∧ ∀ n : ℕ, T.dist v ((s ^ n) v) = n * m :=
  exists_dist_pow_eq hT s hs.1 hs.2

/-- An automorphism of a tree does not change distances. -/
theorem dist_apply (hT : T.IsTree) (s : T ≃g T) (v w : V) : T.dist (s v) (s w) = T.dist v w := by
  have key : ∀ (s : T ≃g T) v w, T.dist (s v) (s w) ≤ T.dist v w := fun s v w => by
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist v w
    exact (dist_le (p.map s.toHom)).trans_eq ((p.length_map _).trans hp)
  exact (key s v w).antisymm (by simpa using key s.symm (s v) (s w))

/-- An automorphism of a tree is hyperbolic if and only if none of its powers with positive exponent
fixes a vertex. -/
theorem isHyperbolic_iff (hT : T.IsTree) (s : T ≃g T) :
    IsHyperbolic s ↔ ∀ n : ℕ, 0 < n → ∀ v, (s ^ n) v ≠ v := by
  constructor
  · intro hs n hn v hv
    obtain ⟨u, m, hm, hu⟩ := exists_dist_pow hT hs
    have hk : ∀ k : ℕ, (s ^ (n * k)) v = v := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ, pow_add, RelIso.mul_apply, hv, ih]
    have h := hT.connected.dist_triangle (u := u) (v := v)
      (w := (s ^ (n * (2 * T.dist u v + 1))) u)
    nth_rw 3 [← hk (2 * T.dist u v + 1)] at h
    rw [dist_apply hT, hu, T.dist_comm (u := v)] at h
    have := (Nat.mul_le_mul (Nat.mul_le_mul_right (2 * T.dist u v + 1) hn) hm).trans h
    omega
  · intro h
    refine ⟨fun v => by simpa using h 1 one_pos v, fun v _ hv => h 2 two_pos v ?_⟩
    rwa [pow_two, RelIso.mul_apply]

/-- A conjugate of a hyperbolic automorphism is hyperbolic. -/
theorem isHyperbolic_conj {s : T ≃g T} (hs : IsHyperbolic s) (g : T ≃g T) :
    IsHyperbolic (g * s * g⁻¹) := by
  have h : ∀ v, (g * s * g⁻¹) (g v) = g (s v) := fun v => congrArg (fun w => g (s w))
    (g.symm_apply_apply v)
  refine ⟨fun v => ?_, fun v => ?_⟩ <;> obtain ⟨v, rfl⟩ := g.surjective v
  · rw [h, g.injective.ne_iff]
    exact hs.1 v
  · rw [h, h, g.map_adj_iff, g.injective.ne_iff]
    exact hs.2 v

/-- The line, with the integers for vertices, is a tree. -/
theorem isTree_line : (hasse ℤ).IsTree := by
  refine ⟨⟨hasse_preconnected_of_succ ℤ⟩, isAcyclic_iff_forall_adj_isBridge.2 fun v w h => ?_⟩
  rw [isBridge_iff]
  rintro ⟨γ⟩
  have key : ∀ {a b}, ((hasse ℤ).deleteEdges {s(v, w)}).Walk a b → (a ≤ min v w ↔ b ≤ min v w) := by
    intro a b γ
    induction γ with
    | nil => rfl
    | cons h' _ ih =>
      rw [← ih]
      simp only [deleteEdges_adj, hasse_adj, Order.covBy_iff_add_one_eq, Set.mem_singleton_iff,
        Sym2.eq_iff] at h h'
      omega
  have := key γ
  simp only [hasse_adj, Order.covBy_iff_add_one_eq] at h
  omega

/-- Example: the translation of the line by an integer `k` is hyperbolic exactly when `k ≠ 0`. -/
theorem isHyperbolic_translation (s : hasse ℤ ≃g hasse ℤ) {k : ℤ} (hs : ∀ n, s n = n + k) :
    IsHyperbolic s ↔ k ≠ 0 := by
  refine ⟨fun h hk => h.1 0 (by simp [hs, hk]), fun hk => ⟨fun v => ?_, fun v _ => ?_⟩⟩
  · rw [hs]
    omega
  · rw [hs, hs]
    omega

/-- Non-example: no reflection `n ↦ k - n` of the line is hyperbolic. For even `k` it fixes a
vertex, for odd `k` it inverts an edge. -/
theorem not_isHyperbolic_reflection (s : hasse ℤ ≃g hasse ℤ) {k : ℤ} (hs : ∀ n, s n = k - n) :
    ¬ IsHyperbolic s := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · exact h₁ m (by rw [hs]; omega)
  · refine h₂ m ?_ (by simp [hs])
    rw [hs, hasse_adj, Order.covBy_iff_add_one_eq]
    exact .inl (by omega)

/-- The line has every translation and every reflection for an automorphism. -/
theorem exists_translation_reflection (k : ℤ) : (∃ s : hasse ℤ ≃g hasse ℤ, ∀ n, s n = n + k) ∧
    ∃ s : hasse ℤ ≃g hasse ℤ, ∀ n, s n = k - n := by
  refine ⟨⟨⟨Equiv.addRight k, ?_⟩, fun _ => rfl⟩, ⟨⟨Equiv.subLeft k, ?_⟩, fun _ => rfl⟩⟩ <;>
  · intro a b
    simp only [hasse_adj, Order.covBy_iff_add_one_eq, Equiv.coe_addRight, Equiv.subLeft_apply]
    omega

end Published3.BassSerre.HyperbolicAutomorphismSanity
