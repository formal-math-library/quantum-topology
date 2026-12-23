/-
Tests for the exterior and the meridians of a lattice link.
-/
import Canon.Published2.LatticeLink
import Canon.Published2.LatticeLink.Exterior
import Canon.Published2.Triangulation.KuhnComplex.Sanity

/-!
# Tests for the exterior and the meridians of a lattice link

The region is the union of the exterior and the tube, and no simplex of the exterior passes through
a cube of the tube.  The meridians are lattice knots, and they change their direction with the edge.
For a square knot of side two, the meridians run in the exterior, and a cocycle of the exterior
takes the value one on each of them: none of them bounds there.
-/

namespace Published2.LatticeLink.ExteriorSanity

variable {n : ℕ} {c : Fin n → Cycle (Fin 3 → ℤ)} {C : Set (Fin 3 → ℤ)}

/-! ### The exterior -/

/-- Degenerate case. The exterior of the link without components is the whole region. -/
theorem exterior_eq_of_isEmpty (c : Fin 0 → Cycle (Fin 3 → ℤ)) :
    exterior c C = Kuhn.complex C := by
  rw [exterior]
  congr 1
  simp

/-- Property. The region consists of the exterior and of the tube. -/
theorem mem_complex_iff (h : ∀ i, ∀ p ∈ c i, p ∈ C) (s : Finset (Fin 3 → ℤ)) :
    s ∈ Kuhn.complex C ↔ s ∈ exterior c C ∨ s ∈ Kuhn.complex {p | ∃ i, p ∈ c i} := by
  constructor
  · rintro ⟨hs, p, hp, hps⟩
    by_cases hc : ∃ i, p ∈ c i
    · exact Or.inr ⟨hs, p, hc, hps⟩
    · exact Or.inl ⟨hs, p, ⟨hp, hc⟩, hps⟩
  · rintro (⟨hs, p, hp, hps⟩ | ⟨hs, p, ⟨i, hp⟩, hps⟩)
    · exact ⟨hs, p, hp.1, hps⟩
    · exact ⟨hs, p, h i p hp, hps⟩

/-- Property. The diagonal of a cube of the tube does not belong to the exterior. -/
theorem diagonal_notMem_exterior {i : Fin n} {p : Fin 3 → ℤ} (hp : p ∈ c i) :
    {p, p + 1} ∉ exterior c C := by
  rintro ⟨-, q, ⟨-, hq⟩, h⟩
  have h0 := h p (by simp)
  have h1 := h (p + 1) (by simp)
  refine hq ⟨i, ?_⟩
  have : q = p := le_antisymm h0.1 (by simpa using h1.2)
  exact this ▸ hp

/-! ### The meridians -/

/-- Computed values. The meridians at an edge in the direction of the first axis, and at the
reversed edge. -/
theorem meridian_first_axis :
    meridian ![0, 0, 0] ![1, 0, 0] =
        ([![1, 0, 0], ![1, 1, 0], ![1, 1, 1], ![1, 0, 1]] : List (Fin 3 → ℤ)) ∧
      meridian ![1, 0, 0] ![0, 0, 0] =
        ([![1, 0, 0], ![1, 0, 1], ![1, 1, 1], ![1, 1, 0]] : List (Fin 3 → ℤ)) := by
  decide

/-- Property. Translations of the lattice carry meridians to meridians. -/
theorem meridian_add (a b t : Fin 3 → ℤ) :
    meridian (a + t) (b + t) = (meridian a b).map (· + t) := by
  have h (i) : b i + t i - (a i + t i) = b i - a i := by ring
  simp only [meridian, Pi.add_apply, add_le_add_iff_right, h, ← sup_add]
  split_ifs <;> simp only [Cycle.map_coe, List.map_cons, List.map_nil, add_right_comm _ t]

/-- The steps of length one of the lattice are the six unit vectors. -/
private theorem step_cases {d : Fin 3 → ℤ} (h : ∑ k, |d k| = 1) :
    d ∈ [![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]] := by
  have hd : d = ![d 0, d 1, d 2] := by
    ext i
    fin_cases i <;> rfl
  rw [Fin.sum_univ_three] at h
  have h0 : |d 0| ≤ 1 := by linarith [abs_nonneg (d 1), abs_nonneg (d 2)]
  have h1 : |d 1| ≤ 1 := by linarith [abs_nonneg (d 0), abs_nonneg (d 2)]
  have h2 : |d 2| ≤ 1 := by linarith [abs_nonneg (d 0), abs_nonneg (d 1)]
  rw [hd]
  generalize d 0 = x at *
  generalize d 1 = y at *
  generalize d 2 = z at *
  obtain ⟨_, _⟩ := abs_le.1 h0
  obtain ⟨_, _⟩ := abs_le.1 h1
  obtain ⟨_, _⟩ := abs_le.1 h2
  interval_cases x <;> interval_cases y <;> interval_cases z <;> revert h <;> decide

/-- Property. The meridian at an edge of the lattice is a lattice knot. -/
theorem isLatticeLink_meridian {a b : Fin 3 → ℤ} (h : ∑ k, |b k - a k| = 1) :
    IsLatticeLink fun _ : Fin 1 => meridian a b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + a := ⟨b - a, by simp⟩
  have hm : meridian a (d + a) = (meridian 0 d).map (· + a) := by rw [← meridian_add, zero_add]
  have hd := step_cases (d := d) (by simpa using h)
  have key : 3 ≤ (meridian 0 d).length ∧ (meridian 0 d).Nodup ∧
      (meridian 0 d).Chain fun a b => ∑ k, |b k - a k| = 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, ?_⟩ <;>
      unfold meridian <;> split_ifs <;> rw [Cycle.chain_coe_cons] <;> decide
  obtain ⟨l, hl⟩ : ∃ l : List (Fin 3 → ℤ), l = meridian 0 d := Quotient.exists_rep _
  rw [← hl] at key hm
  obtain ⟨h3, hn, hc⟩ := key
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun hij => absurd (Subsingleton.elim _ _) hij⟩ <;>
    rw [hm]
  · rwa [Cycle.map_coe, Cycle.length_coe, List.length_map]
  · rw [Cycle.chain_map]
    simpa using hc
  · rw [Cycle.map_coe, Cycle.nodup_coe_iff]
    exact List.Nodup.map (add_left_injective a) hn

/-- Property. The meridian at the reversed edge is the reversed meridian. -/
theorem meridian_reverse {a b : Fin 3 → ℤ} (h : ∑ k, |b k - a k| = 1) :
    meridian b a = (meridian a b).reverse := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + a := ⟨b - a, by simp⟩
  have hd := step_cases (d := d) (by simpa using h)
  have h1 : meridian a (d + a) = (meridian 0 d).map (· + a) := by rw [← meridian_add, zero_add]
  have h2 : meridian (d + a) a = (meridian d 0).map (· + a) := by rw [← meridian_add, zero_add]
  have key : meridian d 0 = (meridian 0 d).reverse := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨l, hl⟩ : ∃ l : List (Fin 3 → ℤ), l = meridian 0 d := Quotient.exists_rep _
  rw [h1, h2, key, ← hl, Cycle.map_coe, Cycle.reverse_coe, Cycle.reverse_coe, Cycle.map_coe,
    List.map_reverse]

/-! ### The exterior of a square -/

/-- The vertices of a square of side two in the plane of the first two coordinates. -/
def squareVertex : Fin 8 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![1, 0, 0], ![2, 0, 0], ![2, 1, 0], ![2, 2, 0], ![1, 2, 0], ![0, 2, 0], ![0, 1, 0]]

/-- The square of side two, a lattice knot. -/
def square : Fin 1 → Cycle (Fin 3 → ℤ) := fun _ => List.ofFn squareVertex

/-- The square is a lattice knot. -/
theorem isLatticeLink_square : IsLatticeLink square where
  three_le_length := by decide
  chain _ := by
    rw [square, List.ofFn_succ, Cycle.chain_coe_cons]
    decide
  nodup _ := by
    rw [square, Cycle.nodup_coe_iff]
    decide
  disjoint hij := absurd (Subsingleton.elim _ _) hij

/-- An edge of a cube off the tube belongs to the exterior of the square. The lowest corner of the
cube is given by its difference `e` from that of the edge. -/
private theorem edge_mem_exterior {v w : Fin 3 → ℤ} (e : Fin 3 → ℤ) (hq : v ⊓ w + e ∉ square 0)
    (h : (∀ i, v i ≤ w i) ∨ ∀ i, w i ≤ v i)
    (hq' : ∀ i, (v i ⊓ w i) + e i ≤ v i ⊓ w i ∧ v i ⊔ w i ≤ v i ⊓ w i + e i + 1) :
    {v, w} ∈ exterior square Set.univ := by
  refine Kuhn.ComplexSanity.mem_complex_iff.2
    ⟨Finset.insert_nonempty _ _, ?_, v ⊓ w + e, ⟨trivial, ?_⟩, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [Or.inl le_rfl, h, h.symm, Or.inl le_rfl]
  · rintro ⟨i, hi⟩
    exact hq (Subsingleton.elim i 0 ▸ hi)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl)
    exacts [⟨fun i => (hq' i).1.trans inf_le_left, fun i => le_sup_left.trans (hq' i).2⟩,
      ⟨fun i => (hq' i).1.trans inf_le_right, fun i => le_sup_right.trans (hq' i).2⟩]

/-- Example. In the exterior of the square, the number of times that a path passes upwards through
the hole of the square is given by a cocycle, and each meridian passes through it once.  So the
meridians do not bound in the exterior. -/
theorem exists_cocycle :
    ∃ f : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℤ,
      (∀ s ∈ exterior square Set.univ, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, f u v + f v w = f u w) ∧
      ∀ k, ∃ m : Fin 4 → Fin 3 → ℤ, meridian (squareVertex k) (squareVertex (k + 1)) = List.ofFn m ∧
        (∀ i, {m i, m (i + 1)} ∈ exterior square Set.univ) ∧ ∑ i, f (m i) (m (i + 1)) = 1 := by
  -- the vertices of the cube that fills the hole
  let H (u : Fin 3 → ℤ) : Prop := ∀ i, ![1, 1, 0] i ≤ u i ∧ u i ≤ ![2, 2, 1] i
  have hH (u) : H u ↔ (1 ≤ u 0 ∧ u 0 ≤ 2) ∧ (1 ≤ u 1 ∧ u 1 ≤ 2) ∧ 0 ≤ u 2 ∧ u 2 ≤ 1 := by
    simp [H, Fin.forall_fin_succ]
  have : DecidablePred H := fun u => inferInstanceAs (Decidable (∀ i, _))
  refine ⟨fun u v => if H u ∧ H v then v 2 - u 2 else 0, ?_, ?_⟩
  · rintro s ⟨-, q, ⟨-, hq⟩, hs⟩ u hu v hv w hw
    have hle (x) (hx : x ∈ s) (i) : q i ≤ x i ∧ x i ≤ q i + 1 := ⟨(hs x hx).1 i, (hs x hx).2 i⟩
    by_cases hq0 : q = ![1, 1, 0]
    · have hall (x) (hx : x ∈ s) : H x := by
        rw [hH]
        have h := hle x hx
        rw [hq0, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ] at h
        simpa using h
      simp [hall u hu, hall v hv, hall w hw]
    · have key (x) (hx : x ∈ s) (y) (hy : y ∈ s) : (if H x ∧ H y then y 2 - x 2 else 0) = 0 := by
        split_ifs with h
        · by_contra hne
          have hx' := (hH x).1 h.1
          have hy' := (hH y).1 h.2
          have h0 := hle x hx 0
          have h1 := hle x hx 1
          have h2 := hle x hx 2
          have h2' := hle y hy 2
          have hq' : q = ![q 0, q 1, q 2] := by
            ext i
            fin_cases i <;> rfl
          have h3 : q 2 = 0 := by omega
          have h4 : 0 ≤ q 0 ∧ q 0 ≤ 2 := by omega
          have h5 : 0 ≤ q 1 ∧ q 1 ≤ 2 := by omega
          rw [hq', h3] at hq0 hq
          refine hq ⟨0, ?_⟩
          obtain ⟨_, _⟩ := h4
          obtain ⟨_, _⟩ := h5
          generalize q 0 = a at *
          generalize q 1 = b at *
          interval_cases a <;> interval_cases b <;> first | exact absurd rfl hq0 | decide
        · rfl
      simp only [key u hu v hv, key v hv w hw, key u hu w hw, add_zero]
  · intro k
    refine ⟨(![![![1, 0, 0], ![1, 1, 0], ![1, 1, 1], ![1, 0, 1]],
      ![![2, 0, 0], ![2, 1, 0], ![2, 1, 1], ![2, 0, 1]],
      ![![2, 1, 0], ![2, 1, 1], ![3, 1, 1], ![3, 1, 0]],
      ![![2, 2, 0], ![2, 2, 1], ![3, 2, 1], ![3, 2, 0]],
      ![![2, 2, 0], ![2, 2, 1], ![2, 3, 1], ![2, 3, 0]],
      ![![1, 2, 0], ![1, 2, 1], ![1, 3, 1], ![1, 3, 0]],
      ![![0, 2, 0], ![1, 2, 0], ![1, 2, 1], ![0, 2, 1]],
      ![![0, 1, 0], ![1, 1, 0], ![1, 1, 1], ![0, 1, 1]]] : Fin 8 → Fin 4 → Fin 3 → ℤ) k, ?_, ?_, ?_⟩
    · revert k
      decide
    · intro i
      fin_cases k <;> fin_cases i <;> first
        | exact edge_mem_exterior 0 (by decide) (by decide) (by decide)
        | exact edge_mem_exterior ![-1, 0, 0] (by decide) (by decide) (by decide)
        | exact edge_mem_exterior ![0, -1, 0] (by decide) (by decide) (by decide)
        | exact edge_mem_exterior ![-1, -1, 0] (by decide) (by decide) (by decide)
        | exact edge_mem_exterior ![0, 0, -1] (by decide) (by decide) (by decide)
    · revert k
      simp only [Fin.sum_univ_four, hH]
      decide

end Published2.LatticeLink.ExteriorSanity
