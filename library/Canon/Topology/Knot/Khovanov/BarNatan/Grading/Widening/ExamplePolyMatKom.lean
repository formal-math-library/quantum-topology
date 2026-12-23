import Canon.Topology.Knot.Khovanov.BarNatan.Grading.Sanity

noncomputable section

namespace BarNatanGradingExamples

open CategoryTheory Polynomial BarNatanGradingSanity

/-- A polynomial lies in the degree-`d` part of `ℤ[x]` iff its coefficients vanish at every
exponent other than `d`.
Catalogue: qt-def-graded-category. -/
theorem poly_mem_homDeg_iff {d : ℤ} (p : ℤ[X]) :
    p ∈ polyHomGrading.homDeg (SingleObj.star ℤ[X]) (SingleObj.star ℤ[X]) d ↔
      ∀ n : ℕ, (n : ℤ) ≠ d → p.coeff n = 0 :=
  Iff.rfl

/-- The degree-`1` part of `ℤ[x]` is `ℤ x`: a polynomial has degree `1` iff it is `c x`.
Catalogue: qt-def-graded-category. -/
theorem poly_mem_homDeg_one_iff (p : ℤ[X]) :
    p ∈ polyHomGrading.homDeg (SingleObj.star ℤ[X]) (SingleObj.star ℤ[X]) 1 ↔
      p = C (p.coeff 1) * X := by
  rw [poly_mem_homDeg_iff]
  constructor
  · intro h
    ext n
    rw [coeff_C_mul_X]
    split_ifs with hn
    · rw [hn]
    · exact h n (by omega)
  · intro h n hn
    rw [h, coeff_C_mul_X, if_neg (by omega)]

/-- A polynomial is `c x` for its own coefficient `c` at `x¹` iff it is `c x` for some integer
`c`.
Catalogue: qt-def-graded-category. -/
theorem poly_eq_C_mul_X_iff (p : ℤ[X]) : p = C (p.coeff 1) * X ↔ ∃ c : ℤ, p = C c * X := by
  refine ⟨fun h => ⟨_, h⟩, fun ⟨c, h⟩ => ?_⟩
  rw [h, coeff_C_mul_X, if_pos rfl]

/-- The variable `x` has degree `1`.
Catalogue: qt-def-graded-category. -/
theorem poly_X_mem_one :
    (X : ℤ[X]) ∈ polyHomGrading.homDeg (SingleObj.star ℤ[X]) (SingleObj.star ℤ[X]) 1 :=
  fun n hn => by
    rw [coeff_X, if_neg]
    simp only [Set.mem_ofPred_eq] at hn
    omega

/-- The variable `x` does not have degree `0`: its coefficient at `x¹` is `1`.
Catalogue: qt-def-graded-category. -/
theorem poly_X_not_mem_zero :
    (X : ℤ[X]) ∉ polyHomGrading.homDeg (SingleObj.star ℤ[X]) (SingleObj.star ℤ[X]) 0 :=
  fun h => by simpa using h 1 (by simp)

/-- The constant `1` does not have degree `1`: its coefficient at `x⁰` is `1`.
Catalogue: qt-def-graded-category. -/
theorem poly_one_not_mem_one :
    (1 : ℤ[X]) ∉ polyHomGrading.homDeg (SingleObj.star ℤ[X]) (SingleObj.star ℤ[X]) 1 :=
  fun h => by simpa using h 0 (by simp)

/-- The object `⋆ ⊕ ⋆` of `Mat(ℤ[x])`: the formal direct sum of two copies of the one object. -/
def starTwo : Mat_ (SingleObj ℤ[X]) where
  ι := Fin 2
  X _ := SingleObj.star ℤ[X]

/-- The `2 × 2` matrix `(x, 2x; 0, -x)`, an endomorphism of `⋆ ⊕ ⋆` in `Mat(ℤ[x])`. -/
def matDegOne : starTwo ⟶ starTwo :=
  fun i j => (!![X, 2 * X; 0, -X] i j : ℤ[X])

/-- The `2 × 2` matrix `(1, x; 0, 1)`, an endomorphism of `⋆ ⊕ ⋆` in `Mat(ℤ[x])`. -/
def matMixed : starTwo ⟶ starTwo :=
  fun i j => (!![1, X; 0, 1] i j : ℤ[X])

/-- The value of the grading of `Mat(ℤ[x])` at `⋆ ⊕ ⋆` in degree `1`: a `2 × 2` matrix has
degree `1` iff every entry is an integer multiple of `x`.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem mat_mem_homDeg_one_iff (f : starTwo ⟶ starTwo) :
    f ∈ Mat_.homDeg polyHomGrading.homDeg starTwo starTwo 1 ↔
      ∀ i j, ∃ c : ℤ, (f i j : ℤ[X]) = C c * X := by
  exact forall_congr' fun i => forall_congr' fun j =>
    (poly_mem_homDeg_one_iff (f i j)).trans (poly_eq_C_mul_X_iff (f i j))

/-- The matrix `(x, 2x; 0, -x)` has degree `1` in `Mat(ℤ[x])` and not degree `0`.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem matDegOne_mem_one_not_mem_zero :
    matDegOne ∈ Mat_.homDeg polyHomGrading.homDeg starTwo starTwo 1 ∧
      matDegOne ∉ Mat_.homDeg polyHomGrading.homDeg starTwo starTwo 0 := by
  refine ⟨(mat_mem_homDeg_one_iff _).2 fun (i j : Fin 2) => ?_,
    fun h => poly_X_not_mem_zero (h (0 : Fin 2) (0 : Fin 2))⟩
  fin_cases i <;> fin_cases j
  · exact ⟨1, by simp [matDegOne]⟩
  · exact ⟨2, by simp [matDegOne]⟩
  · exact ⟨0, by simp [matDegOne]⟩
  · exact ⟨-1, by simp [matDegOne]⟩

/-- The matrix `(1, x; 0, 1)` has neither degree `0` (the entry `x`) nor degree `1` (the
entry `1`): a matrix is homogeneous only when all its entries are, of one degree.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem matMixed_not_mem_zero_not_mem_one :
    matMixed ∉ Mat_.homDeg polyHomGrading.homDeg starTwo starTwo 0 ∧
      matMixed ∉ Mat_.homDeg polyHomGrading.homDeg starTwo starTwo 1 :=
  ⟨fun h => poly_X_not_mem_zero (h (0 : Fin 2) (1 : Fin 2)),
    fun h => poly_one_not_mem_one (h (0 : Fin 2) (0 : Fin 2))⟩

/-- The cochain complex `⋯ → ⋆ --0--> ⋆ --x--> ⋆ --0--> ⋆ → ⋯` over `ℤ[x]`: the one object in
every height, the differential from height `0` to height `1` is `x`, every other one is `0`. -/
def complexX : CochainComplex (SingleObj ℤ[X]) ℤ where
  X _ := SingleObj.star ℤ[X]
  d i j := (if i = 0 ∧ j = 1 then X else 0 : ℤ[X])
  shape i j h := by
    refine if_neg fun hij => h ?_
    obtain ⟨rfl, rfl⟩ := hij
    rfl
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    rw [SingleObj.comp_as_mul]
    by_cases hi : i = 0
    · rw [if_neg (show ¬ (j = 0 ∧ k = 1) by omega)]
      exact @zero_mul ℤ[X] _ _
    · rw [if_neg (show ¬ (i = 0 ∧ j = 1) by omega)]
      exact @mul_zero ℤ[X] _ _

/-- Multiplication by `x` in every height, a chain map `complexX → complexX` (`ℤ[x]` is
commutative). -/
def chainX : complexX ⟶ complexX where
  f _ := (X : ℤ[X])
  comm' i j _ := by
    rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul]
    exact @mul_comm ℤ[X] _ _ _

/-- The chain map `complexX → complexX` that is `x` at heights `0` and `1` and `1` elsewhere. -/
def chainMixed : complexX ⟶ complexX where
  f r := (if r = 0 ∨ r = 1 then X else 1 : ℤ[X])
  comm' i j hij := by
    change i + 1 = j at hij
    subst hij
    rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul]
    by_cases hi : i = 0
    · subst hi
      rfl
    · have hd : (complexX.d i (i + 1) : ℤ[X]) = 0 := if_neg (by omega)
      rw [hd]
      exact (@zero_mul ℤ[X] _ _).trans (@mul_zero ℤ[X] _ _).symm

/-- Multiplication by `x` is a chain map of degree `1` in `Kom(ℤ[x])` and not of degree `0`.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem chainX_mem_one_not_mem_zero :
    chainX ∈ CochainComplex.homDeg polyHomGrading.homDeg complexX complexX 1 ∧
      chainX ∉ CochainComplex.homDeg polyHomGrading.homDeg complexX complexX 0 :=
  ⟨fun _ => poly_X_mem_one, fun h => poly_X_not_mem_zero (h 0)⟩

/-- The chain map that is `x` at heights `0`, `1` and `1` elsewhere has neither degree `0` (its
component at height `0`) nor degree `1` (its component at height `2`): a chain map is
homogeneous only when every component is, of one degree.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem chainMixed_not_mem_zero_not_mem_one :
    chainMixed ∉ CochainComplex.homDeg polyHomGrading.homDeg complexX complexX 0 ∧
      chainMixed ∉ CochainComplex.homDeg polyHomGrading.homDeg complexX complexX 1 :=
  ⟨fun h => poly_X_not_mem_zero (h 0), fun h => poly_one_not_mem_one (h 2)⟩

/-- In `Kom(Mat(ℤ[x]))`, graded by `Mat_.homDeg polyHomGrading.homDeg` in each height, the image
of multiplication by `x` under `C → Mat(C)` has degree `1` and not degree `0`.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem chainX_mat_mem_one_not_mem_zero :
    ((Mat_.embedding _).mapHomologicalComplex _).map chainX ∈
        CochainComplex.homDeg (Mat_.homDeg polyHomGrading.homDeg)
          (((Mat_.embedding _).mapHomologicalComplex _).obj complexX)
          (((Mat_.embedding _).mapHomologicalComplex _).obj complexX) 1 ∧
      ((Mat_.embedding _).mapHomologicalComplex _).map chainX ∉
        CochainComplex.homDeg (Mat_.homDeg polyHomGrading.homDeg)
          (((Mat_.embedding _).mapHomologicalComplex _).obj complexX)
          (((Mat_.embedding _).mapHomologicalComplex _).obj complexX) 0 :=
  ⟨fun _ _ _ => poly_X_mem_one,
    fun h => poly_X_not_mem_zero (h 0 PUnit.unit PUnit.unit)⟩

end BarNatanGradingExamples
