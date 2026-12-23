import Canon.Lemmas.LambdaLattice.CommutingSquaresModulus
import Canon.Lemmas.LambdaLattice.IndexTwo
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.LambdaLattice.ToCommutingSquares
import Canon.Lemmas.TensorTower.Torus
import Canon.Published2.LambdaLattice.TwoShift

/-!
# Tests for the 2-shift of a λ-lattice

The example is the tensor λ-lattice, in which `A i j` is the algebra of the sites `i, …, j - 1` of
an infinite tensor power of `M_n(ℂ)`: there the 2-shift moves every operator by two sites.

Then come the properties that the source lists: the 2-shift slides along the word
`e (i + 1) ⋯ e (j + 1)`, and this determines it; it sends `e k` to `e (k + 2)`; the 2-shifts of
different algebras of the lattice agree where both are defined; they commute with the horizontal
and with the vertical expectations; and they preserve the trace of a tracial λ-lattice.
-/

namespace Published2.LambdaLattice.TwoShiftSanity

open CommutingSquareLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : CommutingSquareLattice 𝔄} {i j : ℕ}

/-! ### The properties in the source -/

/-- The shift relation: `S x * u = u * x` for the word `u = e (i + 1) e (i + 2) ⋯ e (j + 1)`. -/
theorem twoShift_mul_word (hij : i ≤ j) (x : L.alg i j) :
    (twoShift L hij x : 𝔄) * ((List.Ico (i + 1) (j + 2)).map L.e).prod =
      ((List.Ico (i + 1) (j + 2)).map L.e).prod * x :=
  slide_mul_jonesWord hij x

/-- The shift relation determines the 2-shift among the elements of `A (i + 1) (j + 2)`. -/
theorem eq_twoShift (hij : i ≤ j) (x : L.alg i j) (y : 𝔄) (hy : y ∈ L.alg (i + 1) (j + 2))
    (h : y * ((List.Ico (i + 1) (j + 2)).map L.e).prod =
      ((List.Ico (i + 1) (j + 2)).map L.e).prod * x) : y = twoShift L hij x :=
  (slide_eq hij hy h).symm

/-- The 2-shifts of two algebras of the lattice agree on the smaller one. -/
theorem twoShift_of_le {k l : ℕ} (hij : i ≤ j) (hki : k ≤ i) (hjl : j ≤ l) (x : L.alg i j) :
    (twoShift L (hki.trans (hij.trans hjl)) ⟨x, L.alg_mono i j k l hki hjl x.2⟩ : 𝔄) =
      twoShift L hij x := by
  have hy := (twoShift L hij x).2
  refine slide_eq (hki.trans (hij.trans hjl)) (L.alg_mono _ _ _ _ (by omega) (by omega) hy) ?_
  have h : (twoShift L hij x : 𝔄) * jonesWord L i (j + 1) = jonesWord L i (j + 1) * x :=
    slide_mul_jonesWord hij x
  rw [← jonesWord_mul_jonesWord (i := k) (j := i) (by omega) (by omega),
    ← jonesWord_mul_jonesWord (i := i) (j := j + 1) (by omega) (by omega), ← mul_assoc,
    ← (jonesWord_comm' (by omega) hy).eq, mul_assoc, ← mul_assoc _ (jonesWord L i (j + 1)), h,
    mul_assoc _ (x : 𝔄), ← (jonesWord_comm (by omega) x.2).eq]
  simp only [mul_assoc]

/-- The 2-shift sends the Jones projection `e k` to `e (k + 2)`. -/
theorem twoShift_e {k : ℕ} (hik : i + 1 ≤ k) (hkj : k + 1 ≤ j) :
    (twoShift L (by omega : i ≤ j) ⟨L.e k, L.e_mem_alg hik hkj⟩ : 𝔄) = L.e (k + 2) := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine (twoShift_of_le (i := k) (j := k + 2) (by omega) (by omega) (by omega)
    ⟨L.e (k + 1), L.e_mem_alg le_rfl le_rfl⟩).trans
    (slide_eq (Nat.le_add_right k 2) (L.e_mem_alg (by omega) le_rfl) ?_)
  have h1 := L.e_mul_e_succ_mul_e (k + 1) (by omega)
  have h2 := L.e_succ_mul_e_mul_e_succ (k + 2) (by omega)
  have h3 := L.e_mul_comm (k + 1) (k + 3) (by omega) (by omega)
  rw [jonesWord_succ (by omega), jonesWord_succ (by omega), jonesWord_succ le_rfl,
    jonesWord_self, one_mul]
  calc L.e (k + 3) * (L.e (k + 1) * L.e (k + 2) * L.e (k + 3))
      = L.e (k + 1) * (L.e (k + 3) * L.e (k + 2) * L.e (k + 3)) := by
        simp only [← mul_assoc, h3]
    _ = L.e (k + 1) * L.e (k + 2) * L.e (k + 1) * L.e (k + 3) := by
        rw [h2, h1, mul_smul_comm, smul_mul_assoc]
    _ = _ := by simp only [mul_assoc, h3]

/-- Unless the modulus is `1`, the 2-shift moves the first Jones projection, so that it is not the
identity. -/
theorem twoShift_e_one_ne (h : L.modulus ≠ 1) :
    (twoShift L (Nat.zero_le 2) ⟨L.e 1, L.e_mem_alg le_rfl le_rfl⟩ : 𝔄) ≠ L.e 1 := by
  intro h1
  rw [twoShift_e le_rfl le_rfl] at h1
  have h2 : L.e 3 ∈ L.alg 0 2 := h1 ▸ L.e_mem_alg le_rfl le_rfl
  exact absurd ((L.e_mem_alg_iff h (by omega)).1 h2).2 (by omega)

/-- The 2-shift commutes with the horizontal expectations. -/
theorem twoShift_condR (hij : i ≤ j) (x : L.alg i (j + 1)) :
    (twoShift L hij (L.condR i j x) : 𝔄) =
      L.condR (i + 2) (j + 2) (twoShift L (Nat.le_succ_of_le hij) x) := by
  have hi2 : i ≤ j + 2 := by omega
  have h1 := L.e_mul_mul_e i j hij x
  have hx := L.alg_le_succ _ _ x.2
  have he : L.e (j + 1) ∈ L.alg i (j + 2) := L.e_mem_alg (by omega) le_rfl
  have hc : (L.condR i j x : 𝔄) ∈ L.alg i (j + 2) :=
    L.alg_mono _ _ _ _ le_rfl (by omega) (L.condR i j x).2
  have h2 := congrArg (fun y => (twoShift L hi2 y : 𝔄))
    (Subtype.ext h1 : (⟨L.e (j + 1), he⟩ * ⟨x, hx⟩ * ⟨L.e (j + 1), he⟩ : L.alg i (j + 2)) =
      ⟨L.condR i j x, hc⟩ * ⟨L.e (j + 1), he⟩)
  simp only [map_mul, MulMemClass.coe_mul] at h2
  rw [twoShift_e (by omega) (by omega), twoShift_of_le (by omega) le_rfl (by omega) x,
    twoShift_of_le hij le_rfl (by omega) (L.condR i j x),
    L.e_mul_mul_e (i + 2) (j + 2) (by omega) (twoShift L _ x)] at h2
  refine sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero (i := i + 2) (j := j + 3) (by omega)
    (sub_mem (L.alg_le_succ _ _ (twoShift L _ _).2) (L.alg_le_succ _ _ (L.condR _ _ _).2)) ?_)
  rw [sub_mul, h2, sub_self]

/-- The 2-shift commutes with the vertical expectations, from the second row on. -/
theorem twoShift_condL (hi : 1 ≤ i) (hij : i + 1 ≤ j) (x : L.alg i j) :
    (twoShift L hij (L.condL i j x) : 𝔄) =
      L.condL (i + 2) (j + 2) (twoShift L (Nat.le_of_succ_le hij) x) := by
  have hi1 : i - 1 ≤ j := by omega
  have h1 := L.e_mul_mul_e' i j hi hij x
  have hx : (x : 𝔄) ∈ L.alg (i - 1) j := L.alg_mono _ _ _ _ (by omega) le_rfl x.2
  have he : L.e i ∈ L.alg (i - 1) j := L.e_mem_alg (by omega) hij
  have hc : (L.condL i j x : 𝔄) ∈ L.alg (i - 1) j :=
    L.alg_mono _ _ _ _ (by omega) le_rfl (L.condL i j x).2
  have h2 := congrArg (fun y => (twoShift L hi1 y : 𝔄))
    (Subtype.ext h1 : (⟨L.e i, he⟩ * ⟨x, hx⟩ * ⟨L.e i, he⟩ : L.alg (i - 1) j) =
      ⟨L.condL i j x, hc⟩ * ⟨L.e i, he⟩)
  simp only [map_mul, MulMemClass.coe_mul] at h2
  rw [twoShift_e (by omega) (by omega), twoShift_of_le (by omega) (by omega) le_rfl x,
    twoShift_of_le hij (by omega) le_rfl (L.condL i j x),
    L.e_mul_mul_e' (i + 2) (j + 2) (by omega) (by omega) (twoShift L _ x)] at h2
  refine sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero' (i := i + 2) (j := j + 2) (by omega)
    (sub_mem (L.alg_succ_le _ _ (twoShift L _ _).2) (L.alg_succ_le _ _ (L.condL _ _ _).2)) ?_)
  rw [sub_mul, h2, sub_self]

/-! ### Tracial λ-lattices -/

/-- On a tracial λ-lattice the 2-shifts are the restrictions of one endomorphism of the union,
the shift by two steps that the trace gives. -/
theorem twoShift_eq_shift {T : _root_.LambdaLattice 𝔄} (hij : i ≤ j) (x : T.alg i j) :
    (twoShift T.toCommutingSquareLattice hij x : 𝔄) = T.shift x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hw : ∀ k, T.asc i k = jonesWord T.toCommutingSquareLattice i (i + k) := by
    intro k
    induction k with
    | zero => exact jonesWord_self.symm
    | succ k ih =>
      rw [T.asc_succ, ih]
      exact (jonesWord_succ (Nat.le_add_right i k)).symm
  refine (_root_.LambdaLattice.shift_eq x.2
    ⟨(twoShift T.toCommutingSquareLattice hij x).2, ?_⟩).symm
  rw [hw]
  exact slide_mul_jonesWord (L := T.toCommutingSquareLattice) hij x

/-- The 2-shift of a tracial λ-lattice preserves the trace. -/
theorem tr_twoShift {T : _root_.LambdaLattice 𝔄} (hij : i ≤ j) (x : T.alg i j) :
    T.tr (twoShift T.toCommutingSquareLattice hij x) = T.tr x := by
  rw [twoShift_eq_shift, _root_.LambdaLattice.tr_shift]

/-! ### An example -/

open TensorTower

/-- In the tensor λ-lattice a matrix unit slides along the word by two sites. -/
theorem siteUnit_mul_jonesWord {n : ℕ} [NeZero n] {a : ℕ} (hia : i ≤ a) (haj : a + 1 ≤ j)
    (k l : Fin n) {T : CommutingSquareLattice (TensorTower n)}
    (hT : T = (_root_.LambdaLattice.tensorLattice n).toCommutingSquareLattice) :
    siteUnit (a + 2) k l * jonesWord T i (j + 1) = jonesWord T i (j + 1) * siteUnit a k l := by
  have he : ∀ m, T.e (m + 1) = jonesAt m (m + 1) := fun m => by
    rw [hT]
    exact jones_of_pos (Nat.le_add_left 1 m)
  have hloc : ∀ b, siteUnit b k l ∈ T.alg b (b + 1) := fun b => by
    rw [hT]
    show siteUnit b k l ∈ loc n (Finset.Ico b (b + 1))
    rw [Nat.Ico_succ_singleton]
    exact siteUnit_mem_loc b k l
  induction j, haj using Nat.le_induction with
  | base =>
    have h1 : siteUnit (a + 2) k l * jonesWord T i (a + 1) =
        jonesWord T i (a + 1) * siteUnit (a + 2) k l :=
      ((jonesWord_comm' (L := T) (by omega) (hloc (a + 2))).eq).symm
    rw [jonesWord_succ (by omega), ← mul_assoc, h1, mul_assoc, he (a + 1),
      siteUnit_mul_jonesAt_transpose (by omega), ← he (a + 1), jonesWord_succ hia, he a,
      ← mul_assoc, mul_assoc _ (jonesAt a (a + 1)), jonesAt_mul_siteUnit_transpose (by omega),
      mul_assoc, mul_assoc, ← T.e_mul_comm_of_mem (by omega) (hloc a)]
    simp only [mul_assoc]
  | succ j hj ih =>
    rw [jonesWord_succ (by omega), ← mul_assoc, ih, mul_assoc, mul_assoc,
      T.e_mul_comm_of_mem (by omega) (hloc a)]

/-- In the tensor λ-lattice every operator slides along the word by two sites. -/
theorem shift_shift_mul_jonesWord {n : ℕ} [NeZero n] {S : Finset ℕ} (hS : S ⊆ Finset.Ico i j)
    {y : TensorTower n} (hy : y ∈ loc n S) {T : CommutingSquareLattice (TensorTower n)}
    (hT : T = (_root_.LambdaLattice.tensorLattice n).toCommutingSquareLattice) :
    TensorTower.shift n (TensorTower.shift n y) * jonesWord T i (j + 1) =
      jonesWord T i (j + 1) * y := by
  induction S using Finset.induction_on generalizing y with
  | empty =>
    have h0 : y ∈ interval n 0 0 := by rwa [interval, Finset.Ico_self]
    rw [interval_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at h0
    obtain ⟨c, rfl⟩ := h0
    rw [AlgHomClass.commutes, AlgHomClass.commutes, Algebra.commutes]
  | insert a S ha ih =>
    obtain ⟨z, hz, rfl⟩ := exists_eq_sum_mul_siteUnit (Finset.mem_insert_self a S) hy
    rw [Finset.insert_subset_iff, Finset.mem_Ico] at hS
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have h1 : TensorTower.shift n (TensorTower.shift n (siteUnit a k l)) = siteUnit (a + 2) k l :=
      (congrArg _ (relabel_siteUnit succEmb a k l)).trans (relabel_siteUnit succEmb (a + 1) k l)
    rw [map_mul, map_mul, h1, mul_assoc, siteUnit_mul_jonesWord hS.1.1 hS.1.2 k l hT, ← mul_assoc,
      ih hS.2 (by simpa [Finset.erase_insert ha] using hz k l), mul_assoc]

/-- In the tensor λ-lattice, where `A i j` is the algebra of the sites `i, …, j - 1` of an infinite
tensor power of `M_n(ℂ)`, the 2-shift moves every operator by two sites. -/
theorem tensor {n : ℕ} [NeZero n] (hij : i ≤ j)
    (x : (_root_.LambdaLattice.tensorLattice n).toCommutingSquareLattice.alg i j) :
    (twoShift (_root_.LambdaLattice.tensorLattice n).toCommutingSquareLattice hij x :
      TensorTower n) = TensorTower.shift n (TensorTower.shift n x) := by
  refine slide_eq hij ?_ (shift_shift_mul_jonesWord subset_rfl x.2 rfl)
  have h := relabel_mem_loc succEmb (relabel_mem_loc succEmb x.2)
  rw [show ((Finset.Ico i j).map succEmb).map succEmb = Finset.Ico (i + 2) (j + 2) by
    rw [show (Finset.Ico i j).map succEmb = _ from Finset.map_add_right_Ico i j 1]
    exact Finset.map_add_right_Ico (i + 1) (j + 1) 1] at h
  exact interval_mono (i + 2) (j + 2) (i + 1) (j + 2) (by omega) le_rfl h

end Published2.LambdaLattice.TwoShiftSanity
