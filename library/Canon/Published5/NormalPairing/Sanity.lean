/-
Tests for the interval pairings of a normal surface.
-/
import Canon.Published5.NormalPairing
import Canon.Models.Published5.NormalOrbits
import Canon.Models.Published5.TwoTriangles

/-!
# Tests: interval pairings of a normal surface

* Pairings are bijections between intervals, determined by their values.
* Orbits: the translations by `a` and by `b` on the numbers up to `a + b` have the residue classes
  modulo the greatest common divisor as orbits; a reflection has orbits of two numbers at most.
* An example: two parallel triangles in a tetrahedron, with all numbers, pairings and orbits.
* In a triangulated 3-manifold exactly the vectors that satisfy the matching equations have a
  numbering.  In general an edge glued to itself with its ends exchanged can be in the way.
* **Orbits are components**: the numbers correspond to the points of the surface on the edges, and
  two of them lie in one orbit exactly when the points lie in one component.
-/

namespace Published5.NormalPairingSanity

open NormalSurfaces

/-! ### Pairings -/

/-- A pairing sends the least number of its domain to `c` and the greatest to `d`. -/
theorem sends_ends (g : IntervalPairing) : g.Sends g.a g.c ∧ g.Sends g.b g.d := by
  obtain ⟨a, b, c, d, h, h'⟩ := g
  constructor <;> simp only [IntervalPairing.Sends] <;> split_ifs <;> omega

/-- The domain of a pairing is the interval `[a, b]`. -/
theorem exists_sends_iff (g : IntervalPairing) (x : ℕ) :
    (∃ y, g.Sends x y) ↔ g.a ≤ x ∧ x ≤ g.b := by
  obtain ⟨a, b, c, d, h, h'⟩ := g
  refine ⟨fun ⟨y, h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ?_⟩
  simp only [IntervalPairing.Sends] at *
  split_ifs with hcd
  · exact ⟨x + c - a, h1, h2, by omega⟩
  · exact ⟨a + c - x, h1, h2, by omega⟩

/-- The range of a pairing is the interval between `c` and `d`. -/
theorem exists_sends_iff' (g : IntervalPairing) (y : ℕ) :
    (∃ x, g.Sends x y) ↔ min g.c g.d ≤ y ∧ y ≤ max g.c g.d := by
  obtain ⟨a, b, c, d, h, h'⟩ := g
  simp only [IntervalPairing.Sends]
  constructor
  · rintro ⟨x, h1, h2, h3⟩
    split_ifs at h3 <;> omega
  · rintro ⟨h1, h2⟩
    split_ifs with hcd
    · exact ⟨y + a - c, by omega⟩
    · exact ⟨a + c - y, by omega⟩

/-- A pairing is a bijection between its domain and its range. -/
theorem sends_unique {g : IntervalPairing} {x y x' y' : ℕ} (h : g.Sends x y) (h' : g.Sends x' y') :
    x = x' ↔ y = y' := by
  obtain ⟨a, b, c, d, h1, h2⟩ := g
  simp only [IntervalPairing.Sends] at h h'
  split_ifs at h h' <;> omega

/-- The four numbers are determined by the bijection. -/
theorem ext_sends {g g' : IntervalPairing} (h : ∀ x y, g.Sends x y ↔ g'.Sends x y) : g = g' := by
  have h1 := (h g.a g.c).1 (sends_ends g).1
  have h2 := (h g.b g.d).1 (sends_ends g).2
  have h3 := (h g'.a g'.c).2 (sends_ends g').1
  have h4 := (h g'.b g'.d).2 (sends_ends g').2
  obtain ⟨a, b, c, d, h5, h6⟩ := g
  obtain ⟨a', b', c', d', h5', h6'⟩ := g'
  simp only [IntervalPairing.Sends] at h1 h2 h3 h4
  ext <;> simp only <;> split_ifs at h1 h2 h3 h4 <;> omega

/-! ### Orbits -/

/-- **Euclid's algorithm as a count of orbits**: the translations by `a` and by `b`, as far as they
stay between `1` and `a + b`, have the residue classes modulo the greatest common divisor as
orbits. -/
theorem sameOrbit_gcd {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.Icc 1 (a + b))
    (hy : y ∈ Set.Icc 1 (a + b)) :
    SameOrbit {g | g.a = 1 ∧ g.b = b ∧ g.c = 1 + a ∧ g.d = a + b ∨
      g.a = 1 ∧ g.b = a ∧ g.c = 1 + b ∧ g.d = a + b} x y ↔ x ≡ y [MOD a.gcd b] := by
  constructor
  · intro h
    clear hx hy
    induction h with
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
    | rel x y h =>
      obtain ⟨g, hg, h1, h2, h3⟩ := h
      rcases hg with ⟨h4, h5, h6, h7⟩ | ⟨h4, h5, h6, h7⟩
      · rw [if_pos (by omega)] at h3
        have : y = x + a := by omega
        rw [this]
        exact ((Nat.modEq_zero_iff_dvd.2 (Nat.gcd_dvd_left a b)).add_left x).symm
      · rw [if_pos (by omega)] at h3
        have : y = x + b := by omega
        rw [this]
        exact ((Nat.modEq_zero_iff_dvd.2 (Nat.gcd_dvd_right a b)).add_left x).symm
  · intro h
    set P : Set IntervalPairing := {g | g.a = 1 ∧ g.b = b ∧ g.c = 1 + a ∧ g.d = a + b ∨
      g.a = 1 ∧ g.b = a ∧ g.c = 1 + b ∧ g.d = a + b} with hP
    -- going on by `a`, and back by `b` where this leaves the interval
    have hstep : ∀ k : ℕ, ∃ z ∈ Set.Icc 1 (a + b), SameOrbit P x z ∧ x + k * a ≡ z [MOD a + b] := by
      intro k
      induction k with
      | zero => exact ⟨x, hx, .refl _, by rw [zero_mul, add_zero]⟩
      | succ k ih =>
        obtain ⟨z, hz, hxz, hk⟩ := ih
        rw [Set.mem_Icc] at hz
        by_cases hzb : z ≤ b
        · refine ⟨z + a, Set.mem_Icc.2 ⟨by omega, by omega⟩, .trans _ _ _ hxz (.rel _ _
            ⟨⟨1, b, 1 + a, a + b, hb, Or.inl (by omega)⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩, ?_⟩), ?_⟩
          · simp only [IntervalPairing.Sends]
            rw [if_pos (by omega)]
            omega
          · rw [add_mul, ← add_assoc, one_mul]
            exact hk.add_right a
        · refine ⟨z - b, Set.mem_Icc.2 ⟨by omega, by omega⟩, .trans _ _ _ hxz (.symm _ _ (.rel _ _
            ⟨⟨1, a, 1 + b, a + b, ha, Or.inl (by omega)⟩, Or.inr ⟨rfl, rfl, rfl, rfl⟩, ?_⟩)), ?_⟩
          · simp only [IntervalPairing.Sends]
            rw [if_pos (by omega)]
            omega
          · have h1 : z + a ≡ z - b [MOD a + b] := by
              have : z + a = z - b + (a + b) := by omega
              rw [this]
              simp [Nat.ModEq]
            rw [add_mul, ← add_assoc, one_mul]
            exact (hk.add_right a).trans h1
    -- some multiple of `a` is the difference modulo `a + b`
    obtain ⟨k, hk⟩ : ∃ k : ℕ, x + k * a ≡ y [MOD a + b] := by
      have hg : a.gcd (a + b) = a.gcd b := by simp
      obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd.1 h)
      have hbez := Nat.gcd_eq_gcd_ab a (a + b)
      rw [hg] at hbez
      have hpos : (0 : ℤ) < a + b := by exact_mod_cast Nat.add_pos_left ha b
      refine ⟨((a.gcdA (a + b) * c) % (a + b : ℤ)).toNat, ?_⟩
      rw [← Int.natCast_modEq_iff]
      push_cast
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
      have h2 : (a.gcdA (a + b) * c) % (a + b : ℤ) ≡ a.gcdA (a + b) * c [ZMOD a + b] :=
        Int.mod_modEq _ _
      refine ((h2.mul_right (a : ℤ)).add_left (x : ℤ)).trans ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨a.gcdB (a + b) * c, ?_⟩
      have h3 : (y : ℤ) = x + a.gcd b * c := by linarith
      rw [h3, hbez]
      push_cast
      ring
    obtain ⟨z, hz, hxz, hz'⟩ := hstep k
    have hzy : z ≡ y [MOD a + b] := hz'.symm.trans hk
    have : z = y := by
      rw [Set.mem_Icc] at hz hy
      have h4 : z - 1 ≡ y - 1 [MOD a + b] := by
        have h5 : z - 1 + 1 ≡ y - 1 + 1 [MOD a + b] := by
          rw [Nat.sub_add_cancel hz.1, Nat.sub_add_cancel hy.1]
          exact hzy
        exact Nat.ModEq.add_right_cancel' 1 h5
      have := Nat.ModEq.eq_of_lt_of_lt h4 (by omega) (by omega)
      omega
    exact this ▸ hxz

/-- A reflection has orbits of two numbers, and of one in the middle. -/
theorem sameOrbit_reflection {N x y : ℕ} (hx : x ∈ Set.Icc 1 N) (hy : y ∈ Set.Icc 1 N) :
    SameOrbit {g | g.a = 1 ∧ g.b = N ∧ g.c = N ∧ g.d = 1} x y ↔ x = y ∨ x + y = N + 1 := by
  rw [Set.mem_Icc] at hx hy
  constructor
  · intro h
    clear hx hy
    induction h with
    | refl x => exact Or.inl rfl
    | symm x y _ ih => omega
    | trans x y z _ _ ih ih' => omega
    | rel x y h =>
      obtain ⟨g, ⟨h4, h5, h6, h7⟩, h1, h2, h3⟩ := h
      split_ifs at h3 <;> omega
  · rintro (rfl | h)
    · exact .refl _
    · refine .rel _ _
        ⟨⟨1, N, N, 1, by omega, Or.inr (by omega)⟩, ⟨rfl, rfl, rfl, rfl⟩, hx.1, hx.2, ?_⟩
      simp only
      split_ifs <;> omega

/-- A number that no pairing moves is an orbit by itself. -/
theorem sameOrbit_alone {P : Set IntervalPairing} {x : ℕ}
    (h : ∀ g ∈ P, ∀ y, ¬ g.Sends x y ∧ ¬ g.Sends y x) (y : ℕ) : SameOrbit P x y ↔ x = y := by
  constructor
  · intro hxy
    have key : ∀ a b, SameOrbit P a b → (a = x ↔ b = x) := by
      intro a b hab
      induction hab with
      | refl a => exact Iff.rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
      | rel a b hab =>
        obtain ⟨g, hg, hs⟩ := hab
        constructor
        · rintro rfl
          exact ((h g hg b).1 hs).elim
        · rintro rfl
          exact ((h g hg a).2 hs).elim
    exact ((key x y hxy).1 rfl).symm
  · rintro rfl
    exact .refl _

/-! ### Two parallel triangles -/

/-- Two parallel triangles at the corner `0` of a free tetrahedron: the points on the edges to the
corners `1, 2, 3` have the numbers `1, 2`, `3, 4` and `5, 6`, the nearer to `0` first; any two of
these intervals are paired by a translation, and the orbits are the odd and the even numbers. -/
theorem exists_numbering_twoTriangles (G : PartialGluing 1) (hG : ∀ f, G.pairing f = none) :
    ∃ ν : PointNumbering G (fun p => if p.2 = 0 then 2 else 0),
      ν.N = 6 ∧ (∀ j : Fin 4, j ≠ 0 → ν.num 0 0 j 0 = 2 * j.val - 1 ∧ ν.num 0 0 j 1 = 2 * j.val) ∧
      (∀ g, g ∈ ν.pairings ↔ (g.a, g.b, g.c, g.d) ∈ ({(1, 2, 3, 4), (1, 2, 5, 6), (3, 4, 1, 2),
        (3, 4, 5, 6), (5, 6, 1, 2), (5, 6, 3, 4)} : Set (ℕ × ℕ × ℕ × ℕ))) ∧
      ∀ p ∈ Set.Icc 1 6, ∀ q ∈ Set.Icc 1 6, SameOrbit ν.pairings p q ↔ p ≡ q [MOD 2] := by
  have key : ∀ {G' : PartialGluing 1} {x : Fin 1 × Fin 7 → ℕ}, PointNumbering G' x →
      (∀ f, G'.pairing f = none) → G = G' := by
    intro G' x _ h
    obtain ⟨f, h1, h2, h3⟩ := G
    obtain ⟨f', h1', h2', h3'⟩ := G'
    obtain rfl : f = f' := funext fun t => (hG t).trans (h t).symm
    rfl
  obtain rfl := key twoNumbering fun _ => rfl
  refine ⟨twoNumbering, rfl, fun j hj => ⟨twoNumber_left hj (by omega), ?_⟩, fun g => ?_,
    fun p hp q hq => sameOrbit_twoNumbering hp hq⟩
  · have := val_pos hj
    exact (twoNumber_left hj (by omega)).trans (by omega)
  · refine (mem_pairings_twoNumbering g).trans ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨c, d, hc, hd, hcd, h⟩
      fin_cases c <;> fin_cases d <;> simp at hc hd hcd h ⊢ <;> omega
    · rintro (h | h | h | h | h | h)
      · exact ⟨1, 2, by simp, by simp, by simp, by simpa using h⟩
      · exact ⟨1, 3, by simp, by simp, by simp, by simpa using h⟩
      · exact ⟨2, 1, by simp, by simp, by simp, by simpa using h⟩
      · exact ⟨2, 3, by simp, by simp, by simp, by simpa using h⟩
      · exact ⟨3, 1, by simp, by simp, by simp, by simpa using h⟩
      · exact ⟨3, 2, by simp, by simp, by simp, by simpa using h⟩

/-! ### Numberings -/

/-- In a triangulated 3-manifold, with or without boundary, every vector that satisfies the matching
equations has a numbering of its points. -/
theorem nonempty_pointNumbering (n : ℕ) (G : PartialGluing n)
    [ChartedSpace (EuclideanHalfSpace 3) G.space] (x : Fin n × Fin 7 → ℕ)
    (hx : SatisfiesMatching G x) : Nonempty (PointNumbering G x) :=
  nonempty_pointNumbering_of_manifold hx

/-- A vector with a numbering of its points satisfies the matching equations. -/
theorem satisfiesMatching {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}
    (ν : PointNumbering G x) : SatisfiesMatching G x := by
  intro t a u σ h b hb
  have hσ := G.pairing_opposite _ _ _ h
  have hσ' : ∀ k, k ≠ a → σ k ≠ u.2 := fun k hk e => hk (σ.injective (e.trans hσ.symm))
  have hE : ∀ i j, i ≠ a → j ≠ a → edgePoints x t i j = edgePoints x u.1 (σ i) (σ j) := by
    intro i j hi hj
    have hm : ∀ m, SamePoint G x (t, i, j, m) (u.1, σ i, σ j, m) := fun m =>
      .rel _ _ (Or.inr ⟨a, u, σ, h, hi, hj, rfl⟩)
    have h0 : ∀ m, edgePoints x t i j ≤ m ↔ edgePoints x u.1 (σ i) (σ j) ≤ m := fun m => by
      rw [← ν.num_eq_zero_iff, ← ν.num_eq_zero_iff]
      by_cases h1 : ν.num t i j m = 0
      · by_cases h2 : ν.num u.1 (σ i) (σ j) m = 0
        · simp [h1, h2]
        · exact (h2 (((ν.num_eq_num_iff _ _ _ _ _ _ _ _ h2).2 (.symm _ _ (hm m))).trans h1)).elim
      · rw [(ν.num_eq_num_iff _ _ _ _ _ _ _ _ h1).2 (hm m)]
    exact le_antisymm ((h0 _).2 le_rfl) ((h0 _).1 le_rfl)
  have key : ∀ a b : Fin 4, b ≠ a → ∃ c d, c ≠ a ∧ d ≠ a ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by decide
  obtain ⟨c, d, hc, hd, hbc, hbd, hcd⟩ := key a b hb
  have h1 := hE b c hb hc
  have h2 := hE b d hb hd
  have h3 := hE c d hc hd
  rw [edgePoints_eq_arcsAt_add x t hb hc hbc, edgePoints_eq_arcsAt_add x u.1 (hσ' b hb) (hσ' c hc)
    (σ.injective.ne hbc)] at h1
  rw [edgePoints_eq_arcsAt_add x t hb hd hbd, edgePoints_eq_arcsAt_add x u.1 (hσ' b hb) (hσ' d hd)
    (σ.injective.ne hbd)] at h2
  rw [edgePoints_eq_arcsAt_add x t hc hd hcd, edgePoints_eq_arcsAt_add x u.1 (hσ' c hc) (hσ' d hd)
    (σ.injective.ne hcd)] at h3
  omega

/-- One tetrahedron with two faces glued so that the edge between the corners `2` and `3` is glued
to itself with its ends exchanged. -/
def reversed : PartialGluing 1 where
  pairing f := if f.2 = 0 then some ((0, 1), Equiv.swap 0 1 * Equiv.swap 2 3)
    else if f.2 = 1 then some ((0, 0), Equiv.swap 0 1 * Equiv.swap 2 3) else none
  pairing_symm := by decide
  pairing_ne := by decide
  pairing_opposite := by decide

/-- No numbering exists if an edge with two points is glued to itself with its ends exchanged. -/
theorem isEmpty_pointNumbering :
    SatisfiesMatching reversed (fun p => if p.2 = 2 ∨ p.2 = 3 then 1 else 0) ∧
      IsEmpty (PointNumbering reversed (fun p => if p.2 = 2 ∨ p.2 = 3 then 1 else 0)) := by
  constructor
  · unfold SatisfiesMatching
    decide
  · refine ⟨fun ν => ?_⟩
    have h2 : edgePoints (fun p : Fin 1 × Fin 7 => if p.2 = 2 ∨ p.2 = 3 then 1 else 0) 0 2 3 = 2 :=
      by decide
    have h0 : ν.num 0 2 3 0 ≠ 0 := fun h => by
      have := (ν.num_eq_zero_iff _ _ _ _).1 h
      omega
    have h1 : ν.num 0 2 3 0 = ν.num 0 2 3 1 := by
      refine (ν.num_eq_num_iff _ _ _ _ _ _ _ _ h0).2 (.trans _ (0, 3, 2, 0) _
        (.rel _ _ (Or.inr ⟨0, (0, 1), Equiv.swap 0 1 * Equiv.swap 2 3, rfl, by decide, by decide,
          rfl⟩)) (.rel _ _ (Or.inl ⟨1, ?_, rfl⟩)))
      decide
    rcases ν.num_succ 0 2 3 with h | h
    · have : ν.num 0 2 3 1 = ν.num 0 2 3 0 + 1 := h 0 (by omega)
      omega
    · have : ν.num 0 2 3 0 = ν.num 0 2 3 1 + 1 := h 0 (by omega)
      omega

/-- The choice of the numbering does not matter: two numberings of the same points have equally many
numbers and corresponding orbits. -/
theorem exists_equiv_orbits {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}
    (ν ν' : PointNumbering G x) :
    ν.N = ν'.N ∧ ∃ e : Set.Icc 1 ν.N ≃ Set.Icc 1 ν'.N, ∀ p q : Set.Icc 1 ν.N,
      SameOrbit ν.pairings p q ↔ SameOrbit ν'.pairings (e p) (e q) :=
  exists_equiv_numberings ν ν'

/-- The arcs that cut off the corner `b` in the face opposite to `a` give exactly one pairing: it
sends the points on the one side at `b`, from `b` on, to those on the other side. -/
theorem existsUnique_pairing {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}
    (ν : PointNumbering G x) (t : Fin n) {a b c d : Fin 4} (h : [a, b, c, d].Nodup)
    (hw : 0 < arcsAt x t a b) :
    ∃! g, g ∈ ν.pairings ∧ ∀ p q, g.Sends p q ↔
      ∃ m < arcsAt x t a b, ν.num t b c m = p ∧ ν.num t b d m = q := by
  obtain ⟨g, hg, hg'⟩ := exists_mem_pairings ν t h hw
  exact ⟨g, ⟨hg, hg'⟩, fun g' h' => ext_sends fun p q => (h'.2 p q).trans (hg' p q).symm⟩

/-- Each tetrahedron contributes at most `24` pairings, whatever the number of points. -/
theorem ncard_pairings_le {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}
    (ν : PointNumbering G x) : ν.pairings.Finite ∧ ν.pairings.ncard ≤ 24 * n := by
  classical
  let Q : Fin n × Equiv.Perm (Fin 4) → IntervalPairing → Prop := fun r g =>
    ∀ p q, g.Sends p q ↔ ∃ m < arcsAt x r.1 (r.2 0) (r.2 1),
      ν.num r.1 (r.2 1) (r.2 2) m = p ∧ ν.num r.1 (r.2 1) (r.2 3) m = q
  have hQ : ∀ r, {g | Q r g}.Subsingleton := fun r g hg g' hg' =>
    ext_sends fun p q => (hg p q).trans (hg' p q).symm
  have hsub : ν.pairings ⊆ ⋃ r, {g | Q r g} := by
    rintro g ⟨t, a, b, c, d, hn, -, hg⟩
    have hinj : Function.Injective ![a, b, c, d] := List.nodup_ofFn.1 (by simpa using hn)
    refine Set.mem_iUnion.2 ⟨(t, Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)), ?_⟩
    simpa [Q] using hg
  have hfin : (⋃ r, {g | Q r g}).Finite := Set.finite_iUnion fun r => (hQ r).finite
  have : ∀ r, Finite {g | Q r g} := fun r => (hQ r).finite
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  calc (⋃ r, {g | Q r g}).ncard ≤ ∑ r, {g | Q r g}.ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _r : Fin n × Equiv.Perm (Fin 4), 1 :=
        Finset.sum_le_sum fun r _ => Set.ncard_le_one_iff_subsingleton.2 (hQ r)
    _ = 24 * n := by
        simp [Fintype.card_perm, Nat.factorial]
        ring

/-- Pairings of a surface lead from numbers of points to numbers of points. -/
theorem sends_mem_Icc {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}
    (ν : PointNumbering G x) {g : IntervalPairing} (hg : g ∈ ν.pairings) {p q : ℕ}
    (h : g.Sends p q) : p ∈ Set.Icc 1 ν.N ∧ q ∈ Set.Icc 1 ν.N := by
  obtain ⟨t, a, b, c, d, hn, hw, hg⟩ := hg
  obtain ⟨m, hm, rfl, rfl⟩ := (hg p q).1 h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at hn
  have h1 := edgePoints_eq_arcsAt_add x t (a := a) (b := b) (c := c)
    (by tauto) (by tauto) (by tauto)
  have h2 := edgePoints_eq_arcsAt_add x t (a := a) (b := b) (c := d)
    (by tauto) (by tauto) (by tauto)
  have key : ∀ c, m < edgePoints x t b c → ν.num t b c m ∈ Set.Icc 1 ν.N := fun c hc => by
    have h0 : ν.num t b c m ≠ 0 := fun h => ((ν.num_eq_zero_iff _ _ _ _).1 h).not_gt hc
    exact ⟨Nat.one_le_iff_ne_zero.2 h0, (ν.exists_num_eq_iff _ h0).1 ⟨t, b, c, m, rfl⟩⟩
  exact ⟨key c (by omega), key d (by omega)⟩

/-! ### Orbits are components -/

/-- **Orbits are components** (Agol, Hass and Thurston): the numbers from `1` to `N` correspond to
the points in which the surface meets the edges, two numbers lie in one orbit exactly when their
points lie in one component of the surface, and every component has such points. -/
theorem orbits_eq_components (n : ℕ) (G : PartialGluing n) (S : Set G.space)
    (x : Fin n × Fin 7 → ℕ) (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x) :
    ∃ e : Set.Icc 1 ν.N ≃ {w : S // ∃ (t : Fin n) (y : stdSimplex ℝ (Fin 4)) (i j : Fin 4),
        (∀ k, k ≠ i → k ≠ j → (y : Fin 4 → ℝ) k = 0) ∧ (w : G.space) = Quot.mk G.Glued ⟨t, y⟩},
      (∀ p q : Set.Icc 1 ν.N, SameOrbit ν.pairings p q ↔
        ConnectedComponents.mk (e p).1 = ConnectedComponents.mk (e q).1) ∧
      ∀ w : S, ∃ p, ConnectedComponents.mk (e p).1 = ConnectedComponents.mk w :=
  exists_equiv_points hS ν

/-- The number `N` is the weight of the surface, the number of its points on the edges. -/
theorem ncard_points (n : ℕ) (G : PartialGluing n) (S : Set G.space) (x : Fin n × Fin 7 → ℕ)
    (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x) :
    {w ∈ S | ∃ (t : Fin n) (y : stdSimplex ℝ (Fin 4)) (i j : Fin 4),
      (∀ k, k ≠ i → k ≠ j → (y : Fin 4 → ℝ) k = 0) ∧ w = Quot.mk G.Glued ⟨t, y⟩}.ncard = ν.N := by
  obtain ⟨e, -⟩ := exists_equiv_points hS ν
  have h := Nat.card_congr e
  rw [Nat.card_coe_set_eq, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc,
    Nat.add_sub_cancel] at h
  rw [h, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm

/-- The components of a normal surface are as many as the orbits of its pairings. -/
theorem card_components (n : ℕ) (G : PartialGluing n) (S : Set G.space) (x : Fin n × Fin 7 → ℕ)
    (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x) :
    Nat.card (ConnectedComponents S) =
      {O : Set ℕ | ∃ p ∈ Set.Icc 1 ν.N, O = {q | SameOrbit ν.pairings p q}}.ncard := by
  obtain ⟨e, he, hsurj⟩ := exists_equiv_points hS ν
  have horb : ∀ p q, {r | SameOrbit ν.pairings p r} = {r | SameOrbit ν.pairings q r} ↔
      SameOrbit ν.pairings p q := fun p q => by
    constructor
    · intro h
      have : q ∈ {r | SameOrbit ν.pairings p r} := h ▸ .refl _
      exact this
    · intro h
      ext r
      exact ⟨fun hr => .trans _ _ _ (.symm _ _ h) hr, fun hr => .trans _ _ _ h hr⟩
  rw [← Nat.card_coe_set_eq]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun O => ConnectedComponents.mk (e ⟨O.2.choose, O.2.choose_spec.1⟩).1) ⟨fun O O' h => ?_,
      fun C => ?_⟩)
  · apply Subtype.ext
    rw [O.2.choose_spec.2, O'.2.choose_spec.2]
    exact (horb _ _).2 ((he _ _).2 h)
  · obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨p, hp⟩ := hsurj w
    have hO : ∃ q ∈ Set.Icc 1 ν.N,
        {r | SameOrbit ν.pairings p r} = {r | SameOrbit ν.pairings q r} := ⟨p, p.2, rfl⟩
    refine ⟨⟨_, hO⟩, ?_⟩
    rw [← hp]
    exact ((he _ _).1 ((horb _ _).1 hO.choose_spec.2)).symm

end Published5.NormalPairingSanity
