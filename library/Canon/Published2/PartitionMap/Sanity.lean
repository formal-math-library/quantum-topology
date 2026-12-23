/-
Tests for the maps between tensor powers defined by partitions.
-/
import Canon.Lemmas.TemperleyLieb.BendStack
import Canon.Published2.PartitionMap

/-!
# Tests for the maps of partitions

The coarsest and the finest partition, the cap of two points, the identity diagram; the laws for
turning a partition upside down, for two Temperley–Lieb diagrams side by side, and for stacking two
diagrams, where each erased circle gives the number of basis vectors as a factor.
-/

namespace Published2.PartitionMap.Sanity

open TemperleyLiebB Sum

variable {ι : Type*} {k l m n p m' n' : ℕ}

/-- Labels fit the partition of a diagram when the two ends of each arc have equal labels. -/
theorem fits_arcs_iff (D : TemperleyLiebB.Diagram m n) (c : Fin m ⊕ Fin n → ι) :
    Fits (arcs D) c ↔ ∀ x, c (D.1 x) = c x := by
  constructor
  · intro h x
    exact (h x _ (Or.inr rfl)).symm
  · rintro h x y (rfl | rfl)
    · rfl
    · exact (h x).symm

/-- Value. Labels fit the partition with one block when they are all equal. -/
theorem fits_top_iff {X : Type*} (c : X → ι) : Fits ⊤ c ↔ ∀ x y, c x = c y :=
  ⟨fun h x y => h x y trivial, fun h x y _ => h x y⟩

/-- Value. All labels fit the partition into single points. -/
theorem fits_bot {X : Type*} (c : X → ι) : Fits ⊥ c := by
  intro x y h
  exact congrArg c h

/-- Value. Points in different blocks may have equal labels. -/
theorem fits_equal : Fits (⊥ : Setoid (Fin 2)) ![0, 0] := by
  rintro x y rfl
  rfl

/-- A failure. Two different labels do not fit a block of two points. -/
theorem not_fits : ¬ Fits (⊤ : Setoid (Fin 2)) ![0, 1] := by
  intro h
  exact absurd (h 0 1 trivial) (by decide)

/-- The entries of the map of a partition. -/
theorem matrix_eq_one_iff [DecidableEq ι] (π : Setoid (Fin k ⊕ Fin l)) (a : Fin k → ι)
    (b : Fin l → ι) : matrix ℤ π a b = 1 ↔ Fits π (Sum.elim a b) := by
  classical
  unfold matrix
  by_cases h : Fits π (Sum.elim a b) <;> simp [h]

/-- Value. The identity diagram gives the identity map. -/
theorem matrix_id (R : Type*) [Zero R] [One R] [DecidableEq (Fin n → ι)] :
    matrix (ι := ι) R (arcs (Diagram.id n)) = 1 := by
  classical
  ext a b
  have h : Fits (arcs (Diagram.id n)) (Sum.elim a b) ↔ a = b := by
    rw [fits_arcs_iff]
    refine ⟨fun h => funext fun i => (h (inl i)).symm, ?_⟩
    rintro rfl (i | i) <;> rfl
  simp only [matrix, Matrix.one_apply, h]

/-- Value. The map of one block of two points on one edge sends `e_i ⊗ e_j` to `1` if `i = j` and
to `0` otherwise. -/
theorem matrix_cap (R : Type*) [Zero R] [One R] [DecidableEq ι] (a : Fin 2 → ι) (b : Fin 0 → ι) :
    matrix R (⊤ : Setoid (Fin 2 ⊕ Fin 0)) a b = if a 0 = a 1 then 1 else 0 := by
  classical
  have h : Fits (⊤ : Setoid (Fin 2 ⊕ Fin 0)) (Sum.elim a b) ↔ a 0 = a 1 := by
    rw [fits_top_iff]
    refine ⟨fun h => h (inl 0) (inl 1), fun h => ?_⟩
    have key : ∀ i : Fin 2, a i = a 0 := fun i => by fin_cases i <;> simp [h]
    rintro (x | x) (y | y)
    · exact (key x).trans (key y).symm
    · exact y.elim0
    · exact x.elim0
    · exact x.elim0
  simp only [matrix, h]

/-- Value. The diagram with an arc on each edge, at two pairs of letters: the coefficient is `1`
when the letters on each edge agree, also if they differ from those on the other edge. -/
theorem matrix_cupCap : matrix ℤ (arcs (Diagram.cupCap (n := 2) 0 (by decide))) ![0, 0] ![1, 1] = 1 ∧
    matrix ℤ (arcs (Diagram.cupCap (n := 2) 0 (by decide))) ![0, 1] ![0, 1] = 0 := by
  classical
  constructor
  · refine if_pos ((fits_arcs_iff _ _).2 ?_)
    decide
  · refine if_neg fun h => ?_
    exact absurd ((fits_arcs_iff _ _).1 h (inl 0)) (by decide)

/-- Turning a partition upside down transposes its matrix. -/
theorem matrix_comap_swap (R : Type*) [Zero R] [One R] (π : Setoid (Fin k ⊕ Fin l)) :
    matrix (ι := ι) R (π.comap Sum.swap) = (matrix R π).transpose := by
  classical
  ext b a
  have e : ∀ x, Sum.elim b a (Sum.swap x) = Sum.elim a b x := by rintro (x | x) <;> rfl
  have h : Fits (π.comap Sum.swap) (Sum.elim b a) ↔ Fits π (Sum.elim a b) := by
    constructor
    · intro h x y hxy
      rw [← e, ← e]
      exact h x.swap y.swap (by rwa [Setoid.comap_rel, Sum.swap_swap, Sum.swap_swap])
    · intro h x y hxy
      have := h x.swap y.swap hxy
      rwa [← e, ← e, Sum.swap_swap, Sum.swap_swap] at this
  simp only [matrix, Matrix.transpose_apply, h]

/-- The matrix of a diagram is the colouring matrix that the lemmas of the library use. -/
theorem matrix_eq_colMatrix (D : TemperleyLiebB.Diagram m n) :
    matrix (ι := ι) ℕ (arcs D) = colMatrix ι D.1 := by
  classical
  ext a b
  exact if_congr (fits_arcs_iff D _) rfl rfl

/-- Two diagrams side by side give the tensor product of their maps. -/
theorem matrix_tensor (D : TemperleyLiebB.Diagram m n) (E : TemperleyLiebB.Diagram m' n')
    (a : Fin m → ι) (a' : Fin m' → ι) (b : Fin n → ι) (b' : Fin n' → ι) :
    matrix ℕ (arcs (D.tensor E)) (Fin.append a a') (Fin.append b b') =
      matrix ℕ (arcs D) a b * matrix ℕ (arcs E) a' b' := by
  simp only [matrix_eq_colMatrix]
  refine (colMatrix_tensorPartner ι D.1 E.1 _ _).trans ?_
  congr 2 <;> funext i <;> simp

/-- Stacking two diagrams composes their maps, and each circle that is erased in the middle gives a
factor: the number of basis vectors. -/
theorem matrix_mul [Fintype ι] [Nonempty ι] (D : TemperleyLiebB.Diagram l m)
    (E : TemperleyLiebB.Diagram m p) :
    matrix (ι := ι) ℕ (arcs D) * matrix ℕ (arcs E) =
      Fintype.card ι ^ D.loops E • matrix ℕ (arcs (D.comp E)) := by
  simp only [matrix_eq_colMatrix]
  exact colMatrix_mul D.isPairing E.isPairing

end Published2.PartitionMap.Sanity
