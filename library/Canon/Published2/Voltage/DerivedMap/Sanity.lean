import Canon.CombinatorialMap.SquareTorus
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Published2.Voltage.DerivedMap
import Canon.Published3.Surface.FlagSurfaceVoltage
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Tests for derived maps

The square lattice on the torus is the derived map of the map with one vertex, for the voltages that
translate by the two basic vectors.  A loop on the sphere with a voltage of order two has a sphere
as its derived map, a double covering with a branch point in each of the two faces; with trivial
voltages the derived map is not connected.  On the torus with one vertex two transpositions that do
not commute give a threefold covering of genus two with one branch point.
-/

namespace Published2.Voltage.DerivedMapSanity

open Equiv CombinatorialMapB

section General

variable {D V E F X : Type*} [Finite D] [Finite X] (M : CombinatorialMapB D V E F)
  (σ : D → Perm X) (hσ : IsVoltageAssignment M σ)

/-- The copy `i` of a dart leaves the copy `i` of its first vertex. -/
theorem vert_derivedMap (d : D) (i : X) : (derivedMap M σ hσ).vert (d, i) = (M.vert d, i) :=
  rfl

/-- The copy `i` of a dart `d` leads to the copy `σ d i` of its last vertex. -/
theorem vert_flip_derivedMap (d : D) (i : X) :
    (derivedMap M σ hσ).vert ((derivedMap M σ hσ).flip (d, i)) = (M.vert (M.flip d), σ d i) :=
  rfl

/-- The projection to the map commutes with the rotation and with the flip. -/
theorem fst_rot_flip (p : D × X) :
    ((derivedMap M σ hσ).rot p).1 = M.rot p.1 ∧ ((derivedMap M σ hσ).flip p).1 = M.flip p.1 :=
  ⟨rfl, rfl⟩

/-- With trivial voltages and more than one sheet the derived map is not connected. -/
theorem not_hasGenus_one [Nontrivial X] (g : ℕ) :
    ¬ (derivedMap M (fun _ => (1 : Perm X)) fun _ => inv_one.symm).HasGenus g := by
  let M' := derivedMap M (fun _ => (1 : Perm X)) fun _ => inv_one.symm
  have key (s) (hs : s ∈ Subgroup.closure {M'.rot, M'.flip}) (p : D × X) : (s p).2 = p.2 := by
    induction hs using Subgroup.closure_induction generalizing p with
    | mem s hs => rcases hs with rfl | rfl <;> rfl
    | one => rfl
    | mul s t _ _ hs ht => exact (hs _).trans (ht p)
    | inv s _ hs => exact (hs (s⁻¹ p)).symm.trans (congrArg Prod.snd (s.apply_symm_apply p))
  rintro ⟨⟨d, -⟩, h, -⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne X
  obtain ⟨s, hs, h⟩ := h (d, i) (d, j)
  exact hij ((key s hs _).symm.trans (congrArg Prod.snd h))

end General

section Flags

variable {D V E F G : Type*} [Finite D] [Group G] (M : CombinatorialMapB D V E F)
  {N : Published3.FlagSurface (D × Bool)} (h0 : ∀ φ, N.switch 0 φ = (M.flip φ.1, !φ.2))
  (h2 : ∀ φ, N.switch 2 φ = (φ.1, !φ.2))

include h0 h2 in
/-- For the map `N` in terms of flags that an oriented map `M` determines, with one flag on each
side of a dart, the voltages with values in a group `G` are those of `M` that multiply by elements
of `G`. -/
theorem exists_voltage_iff (c : D → G) : (∃ v : N.Voltage G, ∀ φ, v.toFun φ = c φ.1) ↔
    IsVoltageAssignment M fun d => Equiv.mulRight (c d) := by
  have h (a b : G) : Equiv.mulRight a = (Equiv.mulRight b)⁻¹ ↔ a = b⁻¹ :=
    ⟨fun h => by simpa using Equiv.congr_fun h 1, fun h => by ext; simp [h]⟩
  constructor
  · rintro ⟨v, hv⟩ d
    rw [h, ← hv (d, true), ← v.map_switch_zero, h0, hv]
  · exact fun hc => ⟨⟨fun φ => c φ.1, fun φ => by rw [h0]; exact (h _ _).1 (hc φ.1),
      fun φ => by rw [h2]⟩, fun _ => rfl⟩

include h0 in
/-- The flip of the derived map is that of the derived map in terms of flags. -/
theorem derivedMap_switch_zero [Finite G] (v : N.Voltage G) (c : D → G)
    (hv : ∀ φ, v.toFun φ = c φ.1) (hc : IsVoltageAssignment M fun d => Equiv.mulRight (c d))
    (p : D × G) (b : Bool) :
    v.derivedMap.switch 0 ((p.1, b), p.2) =
      ((((derivedMap M _ hc).flip p).1, !b), ((derivedMap M _ hc).flip p).2) := by
  refine Prod.ext (h0 _) ?_
  exact congrArg (p.2 * ·) (hv (p.1, b))

end Flags

section Lattice

/-- The square lattice on the torus is a derived map of the torus with one vertex. -/
theorem exists_equiv_squareTorus (L : ℕ) [NeZero L] :
    ∃ (σ : ZMod 1 × ZMod 1 × Fin 4 → Perm (ZMod L × ZMod L))
      (hσ : IsVoltageAssignment (squareTorus 1) σ)
      (e : (ZMod 1 × ZMod 1 × Fin 4) × ZMod L × ZMod L ≃ ZMod L × ZMod L × Fin 4),
      (∀ d, e ((derivedMap _ σ hσ).rot d) = (squareTorus L).rot (e d)) ∧
        ∀ d, e ((derivedMap _ σ hσ).flip d) = (squareTorus L).flip (e d) := by
  refine ⟨fun d => Equiv.addRight (![(1, 0), (0, 1), -(1, 0), -(0, 1)] d.2.2), ?_,
    ⟨fun d => (d.2.1, d.2.2, d.1.2.2), fun d => ((0, 0, d.2.2), d.1, d.2.1), ?_, fun _ => rfl⟩,
    fun _ => rfl, ?_⟩
  · rintro ⟨x, y, k⟩
    refine eq_inv_of_mul_eq_one_left (Equiv.ext fun p => ?_)
    fin_cases k
    exacts [add_neg_cancel_right p (1, 0), add_neg_cancel_right p (0, 1),
      neg_add_cancel_right p (1, 0), neg_add_cancel_right p (0, 1)]
  · rintro ⟨⟨x, y, k⟩, p⟩
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
  · rintro ⟨⟨x, y, k⟩, p⟩
    fin_cases k
    · exact congrArg (fun v => (p.1 + 1, v, (2 : Fin 4))) (add_zero p.2)
    · exact congrArg (fun u => (u, p.2 + 1, (3 : Fin 4))) (add_zero p.1)
    · change (p.1 + -1, p.2 + -0, (0 : Fin 4)) = (p.1 - 1, p.2, 0)
      rw [neg_zero, add_zero, sub_eq_add_neg]
    · change (p.1 + -0, p.2 + -1, (1 : Fin 4)) = (p.1, p.2 - 1, 1)
      rw [neg_zero, add_zero, sub_eq_add_neg]

end Lattice

section Examples

/-- The number of cycles of a permutation of a finite set. -/
theorem card_cycles {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) =
      (Finset.univ.image fun x => Finset.univ.filter (f.SameCycle x)).card := by
  let g : Quotient (Perm.SameCycle.setoid f) → Finset α :=
    Quotient.lift (fun x => Finset.univ.filter (f.SameCycle x)) fun x y h =>
      Finset.filter_congr fun z _ => ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  have hg : Function.Injective g := by
    rintro ⟨x⟩ ⟨y⟩ h
    refine Quotient.sound ?_
    have : y ∈ g ⟦y⟧ := Finset.mem_filter.2 ⟨Finset.mem_univ y, .refl f y⟩
    exact (Finset.mem_filter.1 (h.symm ▸ this : y ∈ g ⟦x⟧)).2
  have : Set.range g = Finset.univ.image fun x => Finset.univ.filter (f.SameCycle x) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (Quotient.mk_surjective.range_comp g).symm
  rw [← Nat.card_range_of_injective hg, this, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The voltage that exchanges two sheets on the loop. -/
theorem isVoltageAssignment_swap :
    IsVoltageAssignment loopSphere fun _ => swap (0 : Fin 2) 1 :=
  fun _ => (swap_inv _ _).symm

/-- The voltage that adds one in one direction of the loop subtracts one in the other. -/
theorem isVoltageAssignment_loop :
    IsVoltageAssignment loopSphere ![Equiv.addRight (1 : Fin 3), (Equiv.addRight 1)⁻¹] := by
  intro d
  fin_cases d
  exacts [rfl, (inv_inv _).symm]

/-- Along the loop one passes from the sheet `0` to the sheet `1`, if the voltage adds one. -/
theorem flip_loop
    (h : IsVoltageAssignment loopSphere ![Equiv.addRight (1 : Fin 3), (Equiv.addRight 1)⁻¹]) :
    (derivedMap loopSphere _ h).flip (0, 0) = (1, 1) :=
  rfl

theorem rot_torus (h : IsVoltageAssignment (squareTorus 1) fun _ => (1 : Perm (Fin 1))) :
    (derivedMap (squareTorus 1) _ h).rot ((0, 0, 0), 0) = ((0, 0, 1), 0) :=
  rfl

/-- The two ends of the loop need inverse voltages. -/
theorem not_isVoltageAssignment_addRight :
    ¬ IsVoltageAssignment loopSphere fun _ => (Equiv.addRight 1 : Perm (Fin 3)) :=
  fun h => absurd (h 0) (by decide)

theorem hasGenus_loop : (derivedMap loopSphere _ isVoltageAssignment_swap).HasGenus 0 := by
  refine ⟨⟨0, 0⟩, connected_of_parent _ (0, 0)
    (fun d => (![![(0, 0), (1, 1)], ![(0, 0), (0, 0)]] : Fin 2 → Fin 2 → Fin 2 × Fin 2) d.1 d.2)
    (fun d => (![![0, 2], ![1, 1]] : Fin 2 → Fin 2 → ℕ) d.1 d.2) (by decide), ?_⟩
  · rw [Nat.card_eq_fintype_card, card_cycles, card_cycles]
    decide +kernel

/-- The voltages on the torus with one vertex that exchange the sheets `0` and `1` along one loop,
and the sheets `1` and `2` along the other one. -/
theorem isVoltageAssignment_torus :
    IsVoltageAssignment (squareTorus 1) fun d =>
      (![swap 0 1, swap 1 2, swap 0 1, swap 1 2] : Fin 4 → Perm (Fin 3)) d.2.2 := by
  rintro ⟨x, y, k⟩
  fin_cases k <;> exact (swap_inv _ _).symm

/-- The commutator of the two transpositions is a cycle of length three, so one face with twelve
sides covers the square. -/
theorem hasGenus_torus : (derivedMap (squareTorus 1) _ isVoltageAssignment_torus).HasGenus 2 := by
  refine ⟨⟨(0, 0, 0), 0⟩, connected_of_parent _ ((0, 0, 0), 0)
    (fun d => (fun p : Fin 4 × Fin 3 => ((0, 0, p.1), p.2)) <|
      (![![(0, 0), (2, 0), (2, 2)], ![(0, 0), (0, 1), (3, 1)], ![(1, 0), (0, 0), (1, 2)],
        ![(1, 0), (2, 1), (1, 1)]] : Fin 4 → Fin 3 → Fin 4 × Fin 3) d.1.2.2 d.2)
    (fun d => (![![0, 3, 5], ![1, 4, 3], ![2, 1, 4], ![2, 2, 5]] : Fin 4 → Fin 3 → ℕ)
      d.1.2.2 d.2) (by decide), ?_⟩
  rw [Nat.card_eq_fintype_card, card_cycles, card_cycles]
  decide +kernel

end Examples

end Published2.Voltage.DerivedMapSanity
