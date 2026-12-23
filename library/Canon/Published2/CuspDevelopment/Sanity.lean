/-
Tests of the developing image of the cusp triangles along a peripheral loop, and of its translation.
-/
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Published2.CuspDevelopment

/-!
# Tests: developing the cusp along a loop

* The truncation triangle at each vertex is what one sees after moving this vertex to `∞`.
* Every first triangle begins exactly one developing image.
* After one turn the sides are multiplied by the holonomy `H` of the loop, so the loop is a
  translation exactly if `H = 1`, and then the translation is half the sum of the sides opposite to
  the corners that the loop cuts off.
* At the cusp of the figure-eight knot the longitude translates by `2 √-3` times the meridian.
-/

namespace Published2.CuspDevelopmentSanity

open TuraevViro GluedTetrahedra UpperHalfSpace CuspDevelopment

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-! ### The sides of one triangle -/

private theorem cases_fin (i : Fin 4) : i ≠ 0 → i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

private theorem leadingEdge_mul_swap (π : Equiv.Perm (Fin 4)) :
    leadingEdge (π * Equiv.swap 2 3) = leadingEdge π := by
  revert π; decide +kernel

private theorem mul_swap_apply (π : Equiv.Perm (Fin 4)) :
    (π * Equiv.swap (2 : Fin 4) 3) 0 = π 0 ∧ (π * Equiv.swap (2 : Fin 4) 3) 1 = π 1 ∧
      (π * Equiv.swap (2 : Fin 4) 3) 2 = π 3 ∧ (π * Equiv.swap (2 : Fin 4) 3) 3 = π 2 := by
  revert π; decide +kernel

private theorem side_sign {z : ℂ} {a : Fin 4} {D : Fin 4 → ℂ} (h : IsCuspTriangle z a D)
    (π : Equiv.Perm (Fin 4)) (ha : π 0 = a) :
    D (π 3) - D (π 1) ≠ 0 ∧ edgeParameters z (leadingEdge π).parameterIndex ≠ 0 ∧
    D (π 2) - D (π 1) = edgeParameters z (leadingEdge π).parameterIndex ^
      (-(Equiv.Perm.sign π : ℤ)) * (D (π 3) - D (π 1)) := by
  have ne : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → D (π i) - D (π j) ≠ 0 := by
    intro i j hi hj hij e
    refine hij (π.injective (h.injOn ?_ ?_ (sub_eq_zero.1 e)))
    · exact fun e => hi (π.injective ((Set.mem_singleton_iff.1 e).trans ha.symm))
    · exact fun e => hj (π.injective ((Set.mem_singleton_iff.1 e).trans ha.symm))
  refine ⟨ne 3 1 (by decide) (by decide) (by decide), ?_⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · have e := h.side π ha hs
    have h0 : edgeParameters z (leadingEdge π).parameterIndex ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at e
      exact ne 3 1 (by decide) (by decide) (by decide) e
    refine ⟨h0, ?_⟩
    rw [e, hs]
    simp [h0]
  · obtain ⟨e0, e1, e2, e3⟩ := mul_swap_apply π
    have e := h.side (π * Equiv.swap 2 3) (e0.trans ha) (by simp [hs])
    rw [leadingEdge_mul_swap, e1, e2, e3] at e
    refine ⟨fun h0 => ?_, by rw [e, hs]; simp⟩
    rw [h0, zero_mul] at e
    exact ne 2 1 (by decide) (by decide) (by decide) e

/-! ### From one step to the next -/

/-- The step number `k` of the loop `L`, which runs around again and again. -/
private def turn (L : T.CuspLoop) (k : ℕ) : T.Tet × Equiv.Perm (Fin 4) :=
  L.step (Fin.ofNat (L.n + 1) k)

private theorem turn_succ (L : T.CuspLoop) (k : ℕ) :
    turn L (k + 1) = L.step (Fin.ofNat (L.n + 1) k + 1) := by
  unfold turn
  congr 1
  exact Fin.ext (by simp [Fin.val_add])

private theorem turn_add (L : T.CuspLoop) (k : ℕ) : turn L (k + (L.n + 1)) = turn L k := by
  unfold turn
  congr 1
  exact Fin.ext (by simp)

private theorem turn_val (L : T.CuspLoop) (i : Fin (L.n + 1)) : turn L i = L.step i := by
  unfold turn
  congr 1
  exact Fin.ext (by simp)

private theorem gluingPerm_turn (L : T.CuspLoop) (k : ℕ) :
    (turn L (k + 1)).2 0 = T.gluingPerm (turn L k).1 ((turn L k).2 3) ((turn L k).2 0) ∧
      (turn L (k + 1)).2 2 = T.gluingPerm (turn L k).1 ((turn L k).2 3) ((turn L k).2 3) := by
  rw [turn_succ]
  refine ⟨L.vertex_step_succ _, ?_⟩
  rw [T.gluingPerm_apply_self]
  exact congrArg Prod.snd (L.tet_step_succ _)

/-- The next step turns around the same corner in the same direction, or around the other corner of
the common side in the other direction. -/
private theorem next_corner (g π π' : Equiv.Perm (Fin 4)) (h0 : π' 0 = g (π 0))
    (h2 : π' 2 = g (π 3)) :
    (π' 1 = g (π 1) ∧ π' 3 = g (π 2) ∧
        Equiv.Perm.sign π' = -(Equiv.Perm.sign g * Equiv.Perm.sign π)) ∨
      (π' 1 = g (π 2) ∧ π' 3 = g (π 1) ∧
        Equiv.Perm.sign π' = Equiv.Perm.sign g * Equiv.Perm.sign π) := by
  have key : ∀ ρ : Equiv.Perm (Fin 4), ρ 0 = 0 → ρ 2 = 3 →
      (ρ 1 = 1 ∧ ρ 3 = 2 ∧ Equiv.Perm.sign ρ = -1) ∨
        (ρ 1 = 2 ∧ ρ 3 = 1 ∧ Equiv.Perm.sign ρ = 1) := by
    decide +kernel
  have e : π' = g * π * ((g * π)⁻¹ * π') := (mul_inv_cancel_left _ _).symm
  have h := key ((g * π)⁻¹ * π')
    (by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, h0, Equiv.Perm.mul_apply])
    (by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, h2, Equiv.Perm.mul_apply])
  generalize (g * π)⁻¹ * π' = ρ at e h
  subst e
  rcases h with ⟨h1, h3, h⟩ | ⟨h1, h3, h⟩
  · exact Or.inl ⟨congrArg (g * π) h1, congrArg (g * π) h3, by simp [h]⟩
  · exact Or.inr ⟨congrArg (g * π) h1, congrArg (g * π) h3, by simp [h]⟩

/-! ### The translation and the holonomy -/

variable {z : T.Tet → ℂ} {L : T.CuspLoop} {D : ℕ → Fin 4 → ℂ}

private theorem triangle (h : IsDevelopment z L D) (k : ℕ) :
    IsCuspTriangle (z (turn L k).1) ((turn L k).2 0) (D k) :=
  h.isCuspTriangle k

private theorem glue (h : IsDevelopment z L D) (k : ℕ) (b : Fin 4) (hb : b ≠ (turn L k).2 0)
    (hb' : b ≠ (turn L k).2 3) :
    D (k + 1) (T.gluingPerm (turn L k).1 ((turn L k).2 3) b) = D k b :=
  h.glue k b hb hb'

/-- The power of the parameter of the corner of a step that counts in the holonomy. -/
private noncomputable def cornerFactor (z : T.Tet → ℂ) (s : T.Tet × Equiv.Perm (Fin 4)) : ℂ :=
  edgeParameters (z s.1) (leadingEdge s.2).parameterIndex ^ (-(Equiv.Perm.sign s.2 : ℤ))

private theorem side_succ (hT : T.IsOrientedIdeal) (h : IsDevelopment z L D) (k : ℕ) :
    ((Equiv.Perm.sign (turn L (k + 1)).2 : ℤ) : ℂ) *
        (D (k + 1) ((turn L (k + 1)).2 3) - D (k + 1) ((turn L (k + 1)).2 1)) =
      cornerFactor z (turn L k) * (((Equiv.Perm.sign (turn L k).2 : ℤ) : ℂ) *
        (D k ((turn L k).2 3) - D k ((turn L k).2 1))) := by
  obtain ⟨e0, e2⟩ := gluingPerm_turn L k
  have g1 := glue h k ((turn L k).2 1) (by simp) (by simp)
  have g2 := glue h k ((turn L k).2 2) (by simp) (by simp)
  have hs := (side_sign (triangle h k) _ rfl).2.2
  have ho := hT.sign_gluingPerm (turn L k).1 ((turn L k).2 3)
  rw [mul_left_comm, cornerFactor, ← hs]
  rcases next_corner _ _ _ e0 e2 with ⟨e1, e3, e⟩ | ⟨e1, e3, e⟩
  · rw [e1, e3, g1, g2, e, ho]
    simp
  · rw [e1, e3, g1, g2, e, ho]
    simp
    ring

private theorem side_eq_prod (hT : T.IsOrientedIdeal) (h : IsDevelopment z L D) (k : ℕ) :
    ((Equiv.Perm.sign (turn L k).2 : ℤ) : ℂ) *
        (D k ((turn L k).2 3) - D k ((turn L k).2 1)) =
      (∏ i ∈ Finset.range k, cornerFactor z (turn L i)) *
        (((Equiv.Perm.sign (turn L 0).2 : ℤ) : ℂ) *
          (D 0 ((turn L 0).2 3) - D 0 ((turn L 0).2 1))) := by
  induction k with
  | zero => simp
  | succ k ih => rw [side_succ hT h, ih, Finset.prod_range_succ]; ring

private theorem zpow_sum {a : ℂ} (ha : a ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ha, ih]

private theorem edgeParameters_ne {w : ℂ} (h : w ≠ 0 ∧ w ≠ 1) (j : Fin 3) :
    edgeParameters w j ≠ 0 := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm h.2)
  have h2 : 1 - 1 / w ≠ 0 := by
    rw [one_sub_div h.1]
    exact div_ne_zero (sub_ne_zero.2 h.2) h.1
  fin_cases j
  · exact h.1
  · exact one_div_ne_zero h1
  · exact h2

private theorem holonomy_eq_prod (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) :
    L.holonomy z = ∏ i ∈ Finset.range (L.n + 1), cornerFactor z (turn L i) := by
  classical
  rw [Finset.prod_range]
  simp only [turn_val, CuspLoop.holonomy, CuspLoop.cornerCount,
    zpow_sum (edgeParameters_ne (hz _) _)]
  calc _ = ∏ t, ∏ i, ∏ j, edgeParameters (z t) j ^
        (if (L.step i).1 = t ∧ (leadingEdge (L.step i).2).parameterIndex = j
          then -(Equiv.Perm.sign (L.step i).2 : ℤ) else 0) :=
        Finset.prod_congr rfl fun t _ => Finset.prod_comm
    _ = ∏ i, ∏ t, ∏ j, edgeParameters (z t) j ^
        (if (L.step i).1 = t ∧ (leadingEdge (L.step i).2).parameterIndex = j
          then -(Equiv.Perm.sign (L.step i).2 : ℤ) else 0) := Finset.prod_comm
    _ = _ := Finset.prod_congr rfl fun i _ => by
        rw [Finset.prod_eq_single (L.step i).1 (fun t _ ht => Finset.prod_eq_one fun j _ => by
            rw [if_neg fun h => ht h.1.symm, zpow_zero]) fun h => absurd (Finset.mem_univ _) h,
          Finset.prod_eq_single (leadingEdge (L.step i).2).parameterIndex (fun j _ hj => by
            rw [if_neg fun h => hj h.2.symm, zpow_zero]) fun h => absurd (Finset.mem_univ _) h,
          if_pos ⟨rfl, rfl⟩, cornerFactor]

/-- Link: after one turn every side of the first triangle comes back multiplied by the holonomy `H`
of the loop. -/
theorem sub_eq_holonomy_mul (hT : T.IsOrientedIdeal) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (h : IsDevelopment z L D) {b c : Fin 4} (hb : b ≠ (L.step 0).2 0) (hc : c ≠ (L.step 0).2 0) :
    D (L.n + 1) b - D (L.n + 1) c = L.holonomy z * (D 0 b - D 0 c) := by
  have e := side_eq_prod hT h (L.n + 1)
  have e0 : turn L (L.n + 1) = turn L 0 := by simpa using turn_add L 0
  have hs : ((Equiv.Perm.sign (turn L 0).2 : ℤ) : ℂ) ≠ 0 := by simp
  rw [← holonomy_eq_prod hz, e0, mul_left_comm] at e
  have e3 := mul_left_cancel₀ hs e
  have t0 := (side_sign (triangle h 0) _ rfl).2.2
  have t1 := triangle h (L.n + 1)
  rw [e0] at t1
  have t1 := (side_sign t1 _ rfl).2.2
  have key : ∀ b ≠ (turn L 0).2 0, D (L.n + 1) b - D (L.n + 1) ((turn L 0).2 1) =
      L.holonomy z * (D 0 b - D 0 ((turn L 0).2 1)) := by
    intro b hb
    obtain ⟨i, rfl⟩ := (turn L 0).2.surjective b
    obtain rfl | rfl | rfl := cases_fin i fun h => hb (by rw [h])
    · simp
    · rw [t1, e3, t0]; ring
    · exact e3
  linear_combination key b hb - key c hc

/-- Link: the loop acts as a translation if and only if its holonomy `H` is `1`. -/
theorem exists_isTranslation_iff (hT : T.IsOrientedIdeal) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (h : IsDevelopment z L D) : (∃ w, IsTranslation z L D w) ↔ L.holonomy z = 1 := by
  have h1 : (turn L 0).2 1 ≠ (turn L 0).2 0 := by simp
  have h3 : (turn L 0).2 3 ≠ (turn L 0).2 0 := by simp
  constructor
  · rintro ⟨w, -, hw⟩
    have e := sub_eq_holonomy_mul hT hz h h3 h1
    rw [hw _ h3, hw _ h1, add_sub_add_right_eq_sub] at e
    exact (mul_eq_right₀ (side_sign (triangle h 0) _ rfl).1).1 e.symm
  · intro hH
    refine ⟨D (L.n + 1) ((turn L 0).2 1) - D 0 ((turn L 0).2 1), h, fun b hb => ?_⟩
    have e := sub_eq_holonomy_mul hT hz h hb h1
    rw [hH] at e
    linear_combination e

/-- Property: the translation is unique. -/
theorem translation_unique {w w' : ℂ} (h : IsTranslation z L D w) (h' : IsTranslation z L D w') :
    w = w' := by
  have h1 : (turn L 0).2 1 ≠ (turn L 0).2 0 := by simp
  exact add_left_cancel ((h.2 _ h1).symm.trans (h'.2 _ h1))

/-- Property: the developing image is determined by its first triangle. -/
theorem development_unique {D' : ℕ → Fin 4 → ℂ} (h : IsDevelopment z L D)
    (h' : IsDevelopment z L D') (h0 : ∀ b ≠ (L.step 0).2 0, D' 0 b = D 0 b) (k : ℕ) :
    ∀ b ≠ (L.step (Fin.ofNat (L.n + 1) k)).2 0, D' k b = D k b := by
  change ∀ b ≠ (turn L k).2 0, D' k b = D k b
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨e0, e2⟩ := gluingPerm_turn L k
    have g : ∀ b, b ≠ (turn L (k + 1)).2 0 → b ≠ (turn L (k + 1)).2 2 →
        D' (k + 1) b = D (k + 1) b := by
      intro b hb hb'
      obtain ⟨c, rfl⟩ := (T.gluingPerm (turn L k).1 ((turn L k).2 3)).surjective b
      have hc : c ≠ (turn L k).2 0 := fun h => hb (by rw [e0, h])
      have hc' : c ≠ (turn L k).2 3 := fun h => hb' (by rw [e2, h])
      rw [glue h k c hc hc', glue h' k c hc hc', ih c hc]
    intro b hb
    obtain ⟨i, rfl⟩ := (turn L (k + 1)).2.surjective b
    have g1 := g ((turn L (k + 1)).2 1) (by simp) (by simp)
    have g3 := g ((turn L (k + 1)).2 3) (by simp) (by simp)
    obtain rfl | rfl | rfl := cases_fin i fun h => hb (by rw [h])
    · exact g1
    · have t := (side_sign (triangle h (k + 1)) _ rfl).2.2
      have t' := (side_sign (triangle h' (k + 1)) _ rfl).2.2
      rw [g1, g3, ← t] at t'
      exact sub_left_injective t'
    · exact g3

/-- Value: the translation is half the sum of the sides opposite to the corners that the loop cuts
off, each of them directed from the side where the loop enters to the side where it leaves. -/
theorem two_mul_translation {w : ℂ} (h : IsTranslation z L D w) :
    2 * w = ∑ i : Fin (L.n + 1), (D i ((L.step i).2 2) - D i ((L.step i).2 3)) := by
  have key : ∀ k, D (k + 1) ((turn L (k + 1)).2 1) + D (k + 1) ((turn L (k + 1)).2 3) -
      (D k ((turn L k).2 1) + D k ((turn L k).2 3)) =
        D k ((turn L k).2 2) - D k ((turn L k).2 3) := by
    intro k
    obtain ⟨e0, e2⟩ := gluingPerm_turn L k
    have g1 := glue h.1 k ((turn L k).2 1) (by simp) (by simp)
    have g2 := glue h.1 k ((turn L k).2 2) (by simp) (by simp)
    rcases next_corner _ _ _ e0 e2 with ⟨e1, e3, -⟩ | ⟨e1, e3, -⟩ <;>
      rw [e1, e3, g1, g2] <;> ring
  have h1 : (turn L 0).2 1 ≠ (turn L 0).2 0 := by simp
  have h3 : (turn L 0).2 3 ≠ (turn L 0).2 0 := by simp
  simp only [← turn_val]
  rw [← Finset.sum_range fun k => D k ((turn L k).2 2) - D k ((turn L k).2 3),
    ← Finset.sum_congr rfl fun k _ => key k,
    Finset.sum_range_sub fun k => D k ((turn L k).2 1) + D k ((turn L k).2 3),
    show turn L (L.n + 1) = turn L 0 by simpa using turn_add L 0, h.2 _ h1, h.2 _ h3]
  ring

/-! ### Developing images exist -/

/-- Property: the shape of a triangle does not change under a similarity of the plane. -/
theorem isCuspTriangle_affine {w c d : ℂ} (hc : c ≠ 0) {a : Fin 4} {E : Fin 4 → ℂ}
    (h : IsCuspTriangle w a E) : IsCuspTriangle w a fun b => c * E b + d where
  injOn b hb b' hb' e := h.injOn hb hb' (mul_left_cancel₀ hc (add_right_cancel e))
  side π h0 hs := by linear_combination c * h.side π h0 hs

/-- Example: the triangle at the vertex `∞` of the tetrahedron with the vertices `∞, 0, 1, w` has
the corners `0, 1, w`. -/
theorem isCuspTriangle_zero {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1) : IsCuspTriangle w 0 ![0, 0, 1, w] where
  injOn b hb c hc e := by
    obtain rfl | rfl | rfl := cases_fin b hb <;> obtain rfl | rfl | rfl := cases_fin c hc
    · rfl
    · exact absurd e zero_ne_one
    · exact absurd e hw.1.symm
    · exact absurd e one_ne_zero
    · rfl
    · exact absurd e hw.2.symm
    · exact absurd e hw.1
    · exact absurd e hw.2
    · rfl
  side π h0 hs := by
    have key : ∀ π : Equiv.Perm (Fin 4), π 0 = 0 → Equiv.Perm.sign π = 1 →
        ((leadingEdge π).parameterIndex = 0 ∧ π 1 = 1 ∧ π 2 = 2 ∧ π 3 = 3) ∨
        ((leadingEdge π).parameterIndex = 1 ∧ π 1 = 2 ∧ π 2 = 3 ∧ π 3 = 1) ∨
        ((leadingEdge π).parameterIndex = 2 ∧ π 1 = 3 ∧ π 2 = 1 ∧ π 3 = 2) := by
      decide +kernel
    have a1 : 1 - w ≠ 0 := sub_ne_zero.2 hw.2.symm
    have a2 := hw.1
    rcases key π h0 hs with ⟨k, k1, k2, k3⟩ | ⟨k, k1, k2, k3⟩ | ⟨k, k1, k2, k3⟩ <;>
      rw [k, k1, k2, k3]
    · show w - 0 = w * (1 - 0)
      ring
    · show 0 - 1 = 1 / (1 - w) * (w - 1)
      field_simp
      ring
    · show 1 - w = (1 - 1 / w) * (0 - w)
      field_simp
      ring

/-- Value: the triangle at any vertex has as its corners the other three vertices, as they lie after
this vertex has been moved to `∞` by `u ↦ 1 / (u - v)`. -/
theorem isCuspTriangle_moebius {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1) (a : Fin 4) :
    IsCuspTriangle w a (![![0, 0, 1, w], ![0, 0, 1 / (1 - 0), 1 / (w - 0)],
      ![0, 1 / (0 - 1), 0, 1 / (w - 1)], ![0, 1 / (0 - w), 1 / (1 - w), 0]] a) := by
  have a1 : 1 - w ≠ 0 := sub_ne_zero.2 hw.2.symm
  have a2 := hw.1
  have a3 : w - 1 ≠ 0 := sub_ne_zero.2 hw.2
  have key : ∀ (κ : Equiv.Perm (Fin 4)) (a : Fin 4) (c d : ℂ) (E : Fin 4 → ℂ), c ≠ 0 → κ a = 0 →
      Equiv.Perm.sign κ = 1 →
      (∀ π, (leadingEdge (κ * π)).parameterIndex = (leadingEdge π).parameterIndex) →
      (∀ b ≠ a, E b = c * (![0, 0, 1, w] : Fin 4 → ℂ) (κ b) + d) → IsCuspTriangle w a E := by
    intro κ a c d E hc h0 hs hi hE
    have t := isCuspTriangle_affine (d := d) hc (isCuspTriangle_zero hw)
    have ne : ∀ b, b ≠ a → κ b ≠ 0 := fun b hb h => hb (κ.injective (h.trans h0.symm))
    refine ⟨fun b hb b' hb' e => κ.injective (t.injOn (ne b hb) (ne b' hb') ?_), fun π hπ h => ?_⟩
    · rw [hE b hb, hE b' hb'] at e
      exact e
    · have h' := t.side (κ * π) (by rw [Equiv.Perm.mul_apply, hπ, h0]) (by simp [hs, h])
      rw [hi] at h'
      subst hπ
      rw [hE _ (by simp), hE _ (by simp), hE _ (by simp)]
      exact h'
  have cases (a b : Fin 4) (h : b ≠ a) : a = 1 ∧ (b = 0 ∨ b = 2 ∨ b = 3) ∨
      a = 2 ∧ (b = 0 ∨ b = 1 ∨ b = 3) ∨ a = 3 ∧ (b = 0 ∨ b = 1 ∨ b = 2) ∨ a = 0 := by
    revert a b; decide
  fin_cases a
  · exact isCuspTriangle_zero hw
  · refine key (FigureEightCusp.ofValues ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)) 1
      (1 / w) 0 _ (one_div_ne_zero a2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      fun b hb => ?_
    obtain rfl | rfl | rfl : b = 0 ∨ b = 2 ∨ b = 3 := by simpa using cases 1 b hb
    · change (0 : ℂ) = 1 / w * 0 + 0
      ring
    · change 1 / (1 - 0) = 1 / w * w + 0
      field_simp
      ring
    · change 1 / (w - 0) = 1 / w * 1 + 0
      ring
  · refine key (FigureEightCusp.ofValues ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)) 2
      (1 / (1 - w)) (1 / (w - 1)) _ (one_div_ne_zero a1) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) fun b hb => ?_
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 3 := by simpa using cases 2 b hb
    · change (0 : ℂ) = 1 / (1 - w) * 1 + 1 / (w - 1)
      field_simp
      ring
    · change 1 / (0 - 1) = 1 / (1 - w) * w + 1 / (w - 1)
      field_simp
      ring
    · change 1 / (w - 1) = 1 / (1 - w) * 0 + 1 / (w - 1)
      ring
  · refine key (FigureEightCusp.ofValues ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide)) 3
      (1 / (w * (w - 1))) (1 / (1 - w)) _ (one_div_ne_zero (mul_ne_zero a2 a3)) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) fun b hb => ?_
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by simpa using cases 3 b hb
    · change (0 : ℂ) = 1 / (w * (w - 1)) * w + 1 / (1 - w)
      field_simp
      ring
    · change 1 / (0 - w) = 1 / (w * (w - 1)) * 1 + 1 / (1 - w)
      field_simp
      ring
    · change 1 / (1 - w) = 1 / (w * (w - 1)) * 0 + 1 / (1 - w)
      ring

private theorem exists_triangle {w u v : ℂ} (hw : w ≠ 0 ∧ w ≠ 1) (π : Equiv.Perm (Fin 4))
    (h : u ≠ v) :
    ∃ E, IsCuspTriangle w (π 0) E ∧ E (π 1) = u ∧ E (π 3) = v := by
  obtain ⟨m, t⟩ : ∃ m, IsCuspTriangle w (π 0) m := ⟨_, isCuspTriangle_moebius hw (π 0)⟩
  have hm := (side_sign t π rfl).1
  refine ⟨_, isCuspTriangle_affine (c := (v - u) / (m (π 3) - m (π 1)))
    (d := u - (v - u) / (m (π 3) - m (π 1)) * m (π 1))
    (div_ne_zero (sub_ne_zero.2 h.symm) hm) t, ?_, ?_⟩
  · ring
  · field_simp
    ring

/-- Property: every triangle of the right shape is the first one of a developing image. -/
theorem exists_development (L : T.CuspLoop) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) {E : Fin 4 → ℂ}
    (hE : IsCuspTriangle (z (L.step 0).1) ((L.step 0).2 0) E) :
    ∃ D, IsDevelopment z L D ∧ D 0 = E := by
  have next : ∀ (k : ℕ) (E : {E // IsCuspTriangle (z (turn L k).1) ((turn L k).2 0) E}),
      ∃ E' : {E // IsCuspTriangle (z (turn L (k + 1)).1) ((turn L (k + 1)).2 0) E},
        ∀ b, b ≠ (turn L k).2 0 → b ≠ (turn L k).2 3 →
          E'.1 (T.gluingPerm (turn L k).1 ((turn L k).2 3) b) = E.1 b := by
    intro k E
    obtain ⟨e0, e2⟩ := gluingPerm_turn L k
    generalize hg : T.gluingPerm (turn L k).1 ((turn L k).2 3) = g at e0 e2
    generalize hπ : (turn L (k + 1)).2 = π at e0 e2 ⊢
    have ne : ∀ i : Fin 4, i ≠ 0 → g.symm (π i) ≠ (turn L k).2 0 := fun i hi h =>
      hi (π.injective (by rw [e0, ← h, Equiv.apply_symm_apply]))
    have huv : E.1 (g.symm (π 1)) ≠ E.1 (g.symm (π 3)) := fun h => by
      have := E.2.injOn (ne 1 (by decide)) (ne 3 (by decide)) h
      exact absurd (π.injective (g.symm.injective this)) (by decide)
    obtain ⟨E', t, h1, h3⟩ := exists_triangle (hz (turn L (k + 1)).1) π huv
    refine ⟨⟨E', t⟩, fun b hb hb' => ?_⟩
    obtain ⟨i, hi⟩ := π.surjective (g b)
    have h0 : i ≠ 0 := fun h => hb (g.injective (by rw [← hi, h, e0]))
    have h2 : i ≠ 2 := fun h => hb' (g.injective (by rw [← hi, h, e2]))
    change E' (g b) = E.1 b
    obtain rfl | rfl | rfl := cases_fin i h0
    · rw [← hi, h1, hi, Equiv.symm_apply_apply]
    · exact absurd rfl h2
    · rw [← hi, h3, hi, Equiv.symm_apply_apply]
  choose f hf using next
  let D : ∀ k, {E // IsCuspTriangle (z (turn L k).1) ((turn L k).2 0) E} :=
    fun k => Nat.rec ⟨E, hE⟩ (fun k E => f k E) k
  exact ⟨fun k => (D k).1, ⟨fun k => (D k).2, fun k => hf k (D k)⟩, rfl⟩

/-! ### The cusp of the figure-eight knot -/

/-- One turn of the triangles of the loop, with the last one followed by the translate of the first
one, is enough for a developing image in which the loop is a translation. -/
private theorem isTranslation_of_turn {E : Fin (L.n + 1) → Fin 4 → ℂ} {w : ℂ}
    (h1 : ∀ i, IsCuspTriangle (z (L.step i).1) ((L.step i).2 0) (E i))
    (h2 : ∀ i b, b ≠ (L.step i).2 0 → b ≠ (L.step i).2 3 →
      E (i + 1) (T.gluingPerm (L.step i).1 ((L.step i).2 3) b) +
        (if i = Fin.last L.n then w else 0) = E i b) :
    ∃ D, IsTranslation z L D w ∧ ∀ i : Fin (L.n + 1), D i = E i := by
  refine ⟨fun k b => E (Fin.ofNat (L.n + 1) k) b + (k / (L.n + 1) : ℕ) * w,
    ⟨⟨fun k => ?_, fun k b hb hb' => ?_⟩, fun b _ => ?_⟩, fun i => ?_⟩
  · simpa using isCuspTriangle_affine one_ne_zero (h1 (Fin.ofNat (L.n + 1) k))
  · have e : Fin.ofNat (L.n + 1) (k + 1) = Fin.ofNat (L.n + 1) k + 1 :=
      Fin.ext (by simp [Fin.val_add])
    have hl : Fin.ofNat (L.n + 1) k = Fin.last L.n ↔ L.n + 1 ∣ k + 1 := by
      rw [Fin.ext_iff, Nat.dvd_iff_mod_eq_zero, Nat.succ_mod_succ_eq_zero_iff]
      rfl
    have h := h2 _ b hb hb'
    simp only [hl] at h
    rw [← h, e, Nat.succ_div]
    split_ifs <;> push_cast <;> ring
  · simp
  · simp [Nat.div_eq_of_lt i.2]

/-- Property: the translation has the scale and the direction of the developing image. -/
theorem isTranslation_affine {c d w : ℂ} (hc : c ≠ 0) (h : IsTranslation z L D w) :
    IsTranslation z L (fun k b => c * D k b + d) (c * w) :=
  ⟨⟨fun k => isCuspTriangle_affine hc (triangle h.1 k), fun k b hb hb' =>
    congrArg (c * · + d) (h.1.glue k b hb hb')⟩, fun b hb => by simp only [h.2 b hb]; ring⟩

open IdealExamples FigureEightCusp

private theorem isCuspTriangle_int (a : Fin 4) (X Y : Fin 4 → ℤ)
    (hi : ∀ b c, b ≠ a → c ≠ a → X b = X c → Y b = Y c → b = c)
    (hs : ∀ π : Equiv.Perm (Fin 4), π 0 = a → Equiv.Perm.sign π = 1 →
      X (π 3) - X (π 1) = -(Y (π 2) - Y (π 1)) ∧
        Y (π 3) - Y (π 1) = X (π 2) - X (π 1) + (Y (π 2) - Y (π 1))) :
    IsCuspTriangle ω a fun b => X b + Y b * ω where
  injOn b hb c hc e := by
    have e1 : (Y b : ℝ) = Y c := by
      have := congrArg Complex.im e
      simpa [ω] using this
    have e2 : (X b : ℝ) = X c := by
      have := congrArg Complex.re e
      simpa [ω, e1] using this
    exact hi b c hb hc (by exact_mod_cast e2) (by exact_mod_cast e1)
  side π h0 h := by
    obtain ⟨h1, h2⟩ := hs π h0 h
    have h1 : (X (π 3) : ℂ) - X (π 1) = -(Y (π 2) - Y (π 1)) := by exact_mod_cast h1
    have h2 : (Y (π 3) : ℂ) - Y (π 1) = X (π 2) - X (π 1) + (Y (π 2) - Y (π 1)) := by
      exact_mod_cast h2
    rw [(edgeParameters_ω _).1]
    linear_combination h1 + ω * h2 - (Y (π 2) - Y (π 1) : ℂ) * ω_sq

/-- The longitude of the figure-eight knot, in eight steps. -/
@[reducible] def longitude : figureEight.CuspLoop where
  n := 7
  step := ![
    (false, ofValues ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)),
    (true, ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)),
    (false, ofValues ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)),
    (true, ofValues ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide)),
    (false, ofValues ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide)),
    (true, ofValues ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)),
    (false, ofValues ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide)),
    (true, ofValues ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- A table of corners `X + Y ω` with integers `X`, `Y` gives a developing image. -/
private theorem isTranslation_table (L : figureEight.CuspLoop)
    (X Y : Fin (L.n + 1) → Fin 4 → ℤ) (x y : ℤ)
    (hi : ∀ i b c, b ≠ (L.step i).2 0 → c ≠ (L.step i).2 0 → X i b = X i c → Y i b = Y i c → b = c)
    (hs : ∀ i, ∀ π : Equiv.Perm (Fin 4), π 0 = (L.step i).2 0 → Equiv.Perm.sign π = 1 →
      X i (π 3) - X i (π 1) = -(Y i (π 2) - Y i (π 1)) ∧
        Y i (π 3) - Y i (π 1) = X i (π 2) - X i (π 1) + (Y i (π 2) - Y i (π 1)))
    (hg : ∀ i b, b ≠ (L.step i).2 0 → b ≠ (L.step i).2 3 →
      X (i + 1) (figureEight.gluingPerm (L.step i).1 ((L.step i).2 3) b) +
          (if i = Fin.last L.n then x else 0) = X i b ∧
        Y (i + 1) (figureEight.gluingPerm (L.step i).1 ((L.step i).2 3) b) +
          (if i = Fin.last L.n then y else 0) = Y i b) :
    ∃ D, IsTranslation (fun _ => ω) L D (x + y * ω) ∧ ∀ b, D 0 b = X 0 b + Y 0 b * ω := by
  obtain ⟨D, h, h0⟩ := isTranslation_of_turn (L := L) (z := fun _ => ω) (w := x + y * ω)
    (E := fun i b => X i b + Y i b * ω)
    (fun i => isCuspTriangle_int _ _ _ (hi i) (hs i)) fun i b hb hb' => by
      obtain ⟨h1, h2⟩ := hg i b hb hb'
      rw [← h1, ← h2]
      split_ifs <;> push_cast <;> ring
  exact ⟨D, h, fun b => congrFun (h0 0) b⟩

/-- Value: with two regular tetrahedra the meridian of the figure-eight knot is the translation by
`1 - ω` of the developing image that begins with the triangle `0, 1, ω`. -/
theorem exists_shortLoop : ∃ D, IsTranslation (fun _ => ω) shortLoop D (1 - ω) ∧
    ∀ b, D 0 b = ![0, 0, 1, ω] b := by
  obtain ⟨D, h, h0⟩ := isTranslation_table shortLoop ![![0, 0, 1, 0], ![1, 0, 0, 1]]
    ![![0, 0, 0, 1], ![0, 0, 0, -1]] 1 (-1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  refine ⟨D, by simpa [sub_eq_add_neg] using h, fun b => (h0 b).trans ?_⟩
  fin_cases b <;> simp

private theorem exists_longitude : ∃ D, IsTranslation (fun _ => ω) longitude D (2 + 2 * ω) ∧
    ∀ b, D 0 b = ![0, 0, 1, ω] b := by
  obtain ⟨D, h, h0⟩ := isTranslation_table longitude
    ![![0, 0, 1, 0], ![0, 0, 1, 1], ![1, 0, 0, 0], ![0, 1, 1, 0], ![2, 1, 0, 1], ![0, 1, 2, 2],
      ![2, 2, 3, 0], ![3, 2, 0, 3]]
    ![![0, 0, 0, 1], ![1, 0, 1, 0], ![1, 0, 1, 2], ![2, 2, 1, 0], ![1, 2, 0, 1], ![0, 2, 1, 2],
      ![1, 2, 1, 0], ![2, 2, 0, 1]] 2 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨D, by simpa using h, fun b => (h0 b).trans ?_⟩
  fin_cases b <;> simp

private theorem translation_eq {L : figureEight.CuspLoop} {D₀ D : ℕ → Fin 4 → ℂ} {w₀ w : ℂ}
    (hL : (turn L 0).2 0 = 0) (h₀ : IsTranslation (fun _ => ω) L D₀ w₀)
    (e : ∀ b, D₀ 0 b = ![0, 0, 1, ω] b) (h : IsTranslation (fun _ => ω) L D w) :
    w = (D 0 2 - D 0 1) * w₀ := by
  have t := triangle h.1 0
  rw [hL] at t
  have hc : D 0 2 - D 0 1 ≠ 0 := sub_ne_zero.2 fun h =>
    absurd (t.injOn (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 0) h) (by decide)
  have h1 := isTranslation_affine (d := D 0 1) hc h₀
  have h3 := t.side 1 rfl (map_one _)
  rw [(edgeParameters_ω _).1] at h3
  have first : ∀ b ≠ (turn L 0).2 0, (D 0 2 - D 0 1) * D₀ 0 b + D 0 1 = D 0 b := by
    intro b hb
    rw [hL] at hb
    obtain rfl | rfl | rfl := cases_fin b hb <;> rw [e]
    · simp
    · simp
    · simp only [Equiv.Perm.one_apply] at h3
      simp
      linear_combination -h3
  have hb : (1 : Fin 4) ≠ (turn L 0).2 0 := by rw [hL]; decide
  have hb' : (1 : Fin 4) ≠ (turn L (L.n + 1)).2 0 := by
    rwa [show turn L (L.n + 1) = turn L 0 by simpa using turn_add L 0]
  have u := development_unique h.1 h1.1 first (L.n + 1) 1 hb'
  have u0 := first 1 hb
  have u1 := h1.2 1 hb
  have u2 := h.2 1 hb
  linear_combination u1 - u - u2 + u0

/-- Value: at the cusp of the figure-eight knot, with its two regular ideal tetrahedra, the
longitude is the translation by `2 √-3` times that of the meridian. -/
theorem longitude_eq {D D' : ℕ → Fin 4 → ℂ} {m l : ℂ}
    (h : IsTranslation (fun _ => ω) shortLoop D m)
    (h' : IsTranslation (fun _ => ω) longitude D' l) (h0 : ∀ b ≠ 0, D' 0 b = D 0 b) :
    l = 2 * (Real.sqrt 3 * Complex.I) * m := by
  obtain ⟨E, hE, e⟩ := exists_shortLoop
  obtain ⟨E', hE', e'⟩ := exists_longitude
  rw [translation_eq rfl hE e h, translation_eq rfl hE' e' h', h0 2 (by decide),
    h0 1 (by decide)]
  have hω : Real.sqrt 3 * Complex.I = 2 * ω - 1 := by
    apply Complex.ext
    · simp [ω]
    · simp [ω]
      ring
  rw [hω]
  linear_combination (4 * (D 0 2 - D 0 1)) * ω_sq

/-- Non-example: with the shapes `i`, which are not those of the complete structure, the meridian of
the figure-eight knot is not a translation. -/
theorem not_isTranslation_I (D : ℕ → Fin 4 → ℂ) (w : ℂ) :
    ¬IsTranslation (fun _ => Complex.I) shortLoop D w := fun h => by
  have hI : Complex.I ≠ 0 ∧ Complex.I ≠ 1 :=
    ⟨Complex.I_ne_zero, fun h => by simpa using congrArg Complex.re h⟩
  have e := (exists_isTranslation_iff isOrientedIdeal_figureEight (fun _ => hI) h.1).1 ⟨w, h⟩
  have h1 : (1 : ℂ) - Complex.I ≠ 0 := sub_ne_zero.2 hI.2.symm
  simp [CuspLoop.holonomy, cornerCount_shortLoop, Fin.prod_univ_three, edgeParameters] at e
  field_simp at e
  simpa using congrArg Complex.re e

end Published2.CuspDevelopmentSanity
