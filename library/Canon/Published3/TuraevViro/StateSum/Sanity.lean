/-
Tests of the SO(3)-admissible colourings and of the summand of the Turaev–Viro state sum.
-/
import Canon.Published3.TuraevViro.StateSum
import Canon.TuraevViro.FaceWeight.Sanity
import Canon.Topology.ThreeManifold.TuraevViro.ColourWeight

/-!
# Tests of the colourings and the summand of the Turaev–Viro state sums

The `SO(3)`-admissible colourings described by their colours `0, 2, …, r - 3`; those of every
triangulation at the level `3` and of a tetrahedron glued to itself; an admissible colouring that is
not one of them.  The summand of a colouring in terms of the weights of colours and of faces; its
form with quantum `6j`-symbols; its value at the colouring zero and on the tetrahedron glued to
itself.  The two state sums of the library as sums of these summands.
-/

namespace Published3.StateSumSanity

open TuraevViro GluedTetrahedra QuantumGroup ColouringSanity rotatedTetrahedron

variable {K : Type*} [Field K] {M : Type*} [TopologicalSpace M]

/-! ### The colourings -/

/-- For odd `r ≥ 3` the `SO(3)`-admissible colourings are those of the source: every colour lies in
`I'_r = {0, 2, …, r - 3}`, and in every tetrahedron the colours of the three edges joining any three
distinct vertices form an admissible triple. -/
theorem mem_so3AdmissibleColourings_iff (T : GluedTetrahedra M) {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (c : T.Edge → ℕ) :
    c ∈ so3AdmissibleColourings T r ↔ (∀ e, Even (c e) ∧ c e ≤ r - 3) ∧
      ∀ (t : T.Tet) (a b d : Fin 4) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d),
        Admissible r (T.colour c t a b hab) (T.colour c t a d had) (T.colour c t b d hbd) := by
  obtain ⟨k, rfl⟩ := hr
  rw [so3AdmissibleColourings, Finset.mem_filter, mem_admissibleColourings_iff]
  constructor
  · rintro ⟨⟨hc, hadm⟩, hev⟩
    refine ⟨fun e => ⟨hev e, ?_⟩, hadm⟩
    obtain ⟨m, hm⟩ := hev e
    have := hc e
    omega
  · rintro ⟨hc, hadm⟩
    exact ⟨⟨fun e => by have := (hc e).2; omega, hadm⟩, fun e => (hc e).1⟩

/-- At the level `3` the colouring zero is the only `SO(3)`-admissible colouring. -/
theorem so3AdmissibleColourings_three (T : GluedTetrahedra M) :
    so3AdmissibleColourings T 3 = {fun _ => 0} := by
  ext c
  rw [mem_so3AdmissibleColourings_iff T (by decide) le_rfl, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, -⟩
    funext e
    exact Nat.le_zero.mp (hc e).2
  · rintro rfl
    exact ⟨fun _ => ⟨Even.zero, le_rfl⟩, fun _ _ _ _ _ _ _ => by simp [colour, Admissible]⟩

/-- A colouring of the tetrahedron glued to itself by a rotation, with the colour `a` on its four
outer edges and `b` on the two diagonals, is `SO(3)`-admissible exactly when `a` and `b` are even
and the triple `(a, a, b)` is admissible. -/
theorem colouring_mem_so3AdmissibleColourings_iff (r a b : ℕ) :
    colouring a b ∈ so3AdmissibleColourings rotatedTetrahedron r ↔
      Even a ∧ Even b ∧ Admissible r a a b := by
  rw [so3AdmissibleColourings, Finset.mem_filter, colouring_mem_admissibleColourings,
    forall_even_colouring, and_comm, and_assoc]

/-- The tetrahedron glued to itself has `1` and `3` `SO(3)`-admissible colourings at the levels `3`
and `5`, where it has `2` and `6` admissible colourings. -/
theorem card_so3AdmissibleColourings_rotated :
    (so3AdmissibleColourings rotatedTetrahedron 3).card = 1 ∧
      (so3AdmissibleColourings rotatedTetrahedron 5).card = 3 := by
  refine ⟨by rw [so3AdmissibleColourings_three, Finset.card_singleton], ?_⟩
  rw [so3AdmissibleColourings, Finset.card_eq_sum_ones, Finset.sum_filter, sum_admissibleColourings]
  simp only [forall_even_colouring]
  decide

/-- An admissible colouring that is not `SO(3)`-admissible: the colours `1` and `0` on the
tetrahedron glued to itself, at any level `r ≥ 3`. -/
theorem colouring_one_zero_notMem :
    ∀ r, 3 ≤ r → colouring 1 0 ∈ rotatedTetrahedron.admissibleColourings r ∧
      colouring 1 0 ∉ so3AdmissibleColourings rotatedTetrahedron r := by
  refine fun r hr => ⟨admissibleColourings_mono _ hr rotatedColouring_one_zero_mem, fun h => ?_⟩
  exact absurd ((colouring_mem_so3AdmissibleColourings_iff r 1 0).1 h).1 (by decide)

/-! ### The summand -/

/-- The summand is the product of the weights of the colours of the edges and of the tetrahedral
coefficients of the tetrahedra, divided by the product of the weights of the faces.  Here
`q = A ^ 2` is not `1` or `-1`, so that the weight of a colour is given by the quotient
`(q^n - q^(-n)) / (q - q⁻¹)`. -/
theorem stateSumTerm_eq (T : GluedTetrahedra M) (A : ℂˣ) (hA : (A : ℂ) ^ 2 ≠ ((A : ℂ) ^ 2)⁻¹)
    (c : T.Edge → ℕ) :
    stateSumTerm T A c =
      (∏ e : T.Edge, colourWeight ((A : ℂ) ^ 2) (c e)) *
          (∏ t : T.Tet, tet A (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
            (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))
            (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide))) /
        ∏ f : T.Face, T.trihedralFaceWeight A c f := by
  have h : ∀ n : ℕ, (-1) ^ n * qInt (A ^ 2) (n + 1) = colourWeight ((A : ℂ) ^ 2) n := by
    intro n
    rw [colourWeight]
    congr 1
    rw [eq_div_iff (sub_ne_zero.mpr hA), mul_comm]
    have h := sub_inv_mul_qInt (A ^ 2) (R := ℂ) (n + 1)
    rw [← Nat.cast_succ, zpow_neg, zpow_natCast] at h
    simpa only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow, Nat.cast_succ] using h
  simp only [← h]
  rfl

/-- Where the quantum integers `[1], …, [r - 1]` do not vanish, the summand of an admissible
colouring of level `r` is the product of the weights of the edges, of the face symbols of the faces
and of the quantum `6j`-symbols of the tetrahedra. -/
theorem stateSumTerm_eq_sixJ (T : GluedTetrahedra M) (r : ℕ) (A : Kˣ)
    (hA : ∀ n : ℕ, 0 < n → n < r → qInt (A ^ 2) (n : ℤ) ≠ (0 : K)) {c : T.Edge → ℕ}
    (hc : c ∈ T.admissibleColourings r) :
    stateSumTerm T A c =
      (∏ e : T.Edge, (-1) ^ c e * qInt (A ^ 2) (c e + 1)) * (∏ f : T.Face, T.faceWeight A c f) *
        ∏ t : T.Tet, T.tetWeight A c t := by
  classical
  rw [admissibleColourings] at hc
  exact T.kauffmanLinsWeight_eq hA (Finset.mem_filter.mp hc).2

/-- The summand of the colouring zero is `1`. -/
theorem stateSumTerm_zero (T : GluedTetrahedra M) (A : Kˣ) :
    stateSumTerm T A (fun _ => 0) = 1 :=
  T.kauffmanLinsWeight_zero A

/-- At `A = 2` in the rational numbers, on the tetrahedron glued to itself, the summands of the
colourings with the colours `(1, 2)` and `(2, 2)` are `-1` and `65793 / 4112`. -/
theorem stateSumTerm_rotated_rat :
    stateSumTerm rotatedTetrahedron (Units.mk0 (2 : ℚ) two_ne_zero) (colouring 1 2) = -1 ∧
      stateSumTerm rotatedTetrahedron (Units.mk0 (2 : ℚ) two_ne_zero) (colouring 2 2) =
        65793 / 4112 := by
  have key : ∀ a b : ℕ,
      stateSumTerm rotatedTetrahedron (Units.mk0 (2 : ℚ) two_ne_zero) (colouring a b) = _ :=
    kauffmanLinsWeight_colouring _
  have hI : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  constructor
  · rw [key]
    simp [theta, tet, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
      Units.val_zpow_eq_zpow_val, Fin.prod_univ_succ, show Int.sign 3 = 1 from rfl,
      show Int.sign 2 = 1 from rfl]
    norm_num
  · rw [key]
    simp [theta, tet, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
      Units.val_zpow_eq_zpow_val, Fin.prod_univ_succ, show Int.sign 3 = 1 from rfl, hI]
    norm_num

/-! ### The state sums -/

/-- The Turaev–Viro state sum is `η_r^(2|V|)` times the sum of the summands of the admissible
colourings. -/
theorem turaevViro_eq_sum_stateSumTerm (T : GluedTetrahedra M) (r : ℕ) (A : Kˣ) :
    T.turaevViro r A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * r)) ^ Nat.card T.Vertex *
        ∑ c ∈ T.admissibleColourings r, stateSumTerm T A c :=
  rfl

/-- The `SO(3)` state sum is `η'_r^(2|V|)` times the sum of the summands of the
`SO(3)`-admissible colourings. -/
theorem turaevViroSO3_eq_sum_stateSumTerm (T : GluedTetrahedra M) (r : ℕ) (A : Kˣ) :
    T.turaevViroSO3 r A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-r)) ^ Nat.card T.Vertex *
        ∑ c ∈ so3AdmissibleColourings T r, stateSumTerm T A c :=
  rfl

end Published3.StateSumSanity
