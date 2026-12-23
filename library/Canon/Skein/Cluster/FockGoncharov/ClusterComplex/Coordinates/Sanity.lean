import Canon.Skein.Cluster.FockGoncharov.ClusterComplex.Coordinates

noncomputable section

namespace ClusterEnsemble.CoordinatesSanity

open ClusterEnsemble Seed

/-- Linear `A₃`: `ε = [[0,1,0],[-1,0,1],[0,-1,0]]`, nothing frozen.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a3 : Seed (Fin 3) where
  frozen := ∅
  ε := !![0, 1, 0; -1, 0, 1; 0, -1, 0]
  ε_int i j _ := ⟨(!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ) i j, by
    fin_cases i <;> fin_cases j <;> simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The mutable index `i` of `a3`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a3k (i : Fin 3) : {k // k ∉ a3.frozen} := ⟨i, fun h => h⟩

/-- `A₁`: one mutable vertex, `ε = 0`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a1 : Seed (Fin 1) where
  frozen := ∅
  ε := 0
  ε_int _ _ _ := ⟨0, by simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew _ _ := by simp

/-- The mutable index of `a1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a1k : {k // k ∉ a1.frozen} := ⟨0, fun h => h⟩

/-- Formula (13) for `a3` in the direction `1` at `x = (1, 2, 3)`: `(2/3, 1/2, 9)`. A reading
with the exponent `+ε_ak` would give `X'_0 = 3/2`, `X'_2 = 1`; with `sgn` dropped `X'_0 = 1/3`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem xMutation_a3 :
    xMutation ℚ (1 : Fin 3) (a3.ε, ![1, 2, 3]) = ![2 / 3, 1 / 2, 9] := by
  funext a
  fin_cases a <;> norm_num [xMutation, a3]

/-- In the good branch the pair is mutated: matrix by `μ_1`, coordinates by formula (13).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formulas (12), (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem xSeedMutation_a3 :
    (xSeedMutation ℚ (1 : Fin 3) (a3.ε, ![1, 2, 3])).2 = ![2 / 3, 1 / 2, 9] := by
  rw [← xMutation_a3]
  refine if_pos ⟨fun a => ?_, by norm_num, by norm_num⟩
  fin_cases a
  · exact ⟨1, by simp [a3]⟩
  · exact ⟨0, by simp [a3]⟩
  · exact ⟨-1, by simp [a3]⟩

/-- The junk branch: at `x_1 = −1` the coordinates are left unchanged (the factor
`1 + x_1^{−sgn ε_01} = 1 + (−1)⁻¹` vanishes).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem xSeedMutation_a3_junk :
    (xSeedMutation ℚ (1 : Fin 3) (a3.ε, ![1, -1, 3])).2 = ![1, -1, 3] :=
  if_neg fun h => h.2.2 (by norm_num)

/-- Applying the mutation of pairs twice returns the pair (the printed ⸢involutive⸣).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (12), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem xSeedMutation_a3_twice :
    xSeedMutation ℚ (1 : Fin 3) (xSeedMutation ℚ (1 : Fin 3) (a3.ε, ![1, 2, 3])) =
      (a3.ε, ![1, 2, 3]) :=
  Function.Involutive.toPerm_involutive _ _

/-- `s_1` acts on the initial pair of `a3` by `μ_1`: the coordinates become `(2/3, 1/2, 9)`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Lemma 2.13, pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem xSeedAction_a3 :
    (a3.xSeedAction ℚ (a3.mutationCoxeterMatrix.simple (a3k 1)) (a3.ε, ![1, 2, 3])).2 =
      ![2 / 3, 1 / 2, 9] := by
  rw [xSeedAction_simple]
  exact xSeedMutation_a3

/-- The X-coordinates of `a3` with initial values `(1, 2, 3)` at the simplex `s_1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Lemma 2.13 and Remark, pdf p. 21–22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem xAssignmentOf_a3_simple :
    a3.xAssignmentOf ℚ ![1, 2, 3] (a3.mutationCoxeterMatrix.simple (a3k 1)) =
      ![2 / 3, 1 / 2, 9] := by
  rw [← one_mul (a3.mutationCoxeterMatrix.simple (a3k 1)), xAssignmentOf_mul_simple,
    xAssignmentOf_one]
  have h1 : a3.exchangeMatrixAt 1 = a3.ε := by
    simp only [exchangeMatrixAt, inv_one, map_one, Equiv.Perm.one_apply]
  rw [h1]
  exact xSeedMutation_a3

/-- The positive rationals form a cone: `xAssignmentOf` of `a3` at positive initial values is an
X-coordinate assignment (a non-degenerate one: every direction of `a3` is mutable).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Remark, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem isXAssignment_a3 : a3.IsXAssignment (a3.xAssignmentOf ℚ ![1, 2, 3]) :=
  (a3.isXAssignment_xAssignmentOf ℚ (Set.Ioi 0) (by simp) (by simp)
    (fun _ hx _ hy => Set.mem_Ioi.2 (mul_pos hx hy)) (fun _ hx => Set.mem_Ioi.2 (inv_pos.2 hx))
    (fun _ hx => Set.mem_Ioi.2 (add_pos one_pos hx))
    (fun j => by fin_cases j <;> norm_num)).1

/-- Across the face `1` twice: back at the initial simplex, the initial values.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Lemma 2.13, pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem xAssignmentOf_a3_back :
    a3.xAssignmentOf ℚ ![1, 2, 3] (a3.mutationCoxeterMatrix.simple (a3k 1) *
      a3.mutationCoxeterMatrix.simple (a3k 1)) = ![1, 2, 3] := by
  rw [← pow_two, show a3.mutationCoxeterMatrix.simple (a3k 1) ^ 2 = 1 from
    a3.mutationCoxeterMatrix.toCoxeterSystem.simple_sq _, xAssignmentOf_one]

/-- Any X-assignment of `a3` with values `(1, 2, 3)` at `1` has `(2/3, 1/2, 9)` at `s_1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Remark, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem isXAssignment_a3_unique {X : a3.Simplex → Fin 3 → ℚ} (hX : a3.IsXAssignment X)
    (h1 : X 1 = ![1, 2, 3]) :
    X (a3.mutationCoxeterMatrix.simple (a3k 1)) = ![2 / 3, 1 / 2, 9] := by
  rw [IsXAssignment.eq_of_initial a3 hX isXAssignment_a3 (by rw [h1, xAssignmentOf_one]),
    xAssignmentOf_a3_simple]

/-- `A₁`: an A-assignment with `A = 2` at the initial vertex takes the value `1` across the face
(`A A' = 1 + 1`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (14) and the sentence after it, pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_aAssignment_across {A : a1.Vertex → ℚ} (hA : a1.IsAAssignment A)
    (h1 : A (a1.vertex 1 0) = 2) :
    A (a1.vertex (a1.mutationCoxeterMatrix.simple a1k) 0) = 1 := by
  have h := hA.2 1 a1k
  have hε : a1.exchangeMatrixAt 1 = 0 := by
    simp only [exchangeMatrixAt, inv_one, map_one, Equiv.Perm.one_apply]
    rfl
  simp only [one_mul, hε, Matrix.zero_apply, Int.floor_zero, neg_zero, Int.toNat_zero,
    pow_zero, Finset.prod_const_one] at h
  change A (a1.vertex (a1.mutationCoxeterMatrix.simple a1k) 0) * A (a1.vertex 1 0) = 1 + 1 at h
  rw [h1] at h
  linarith

/-- Two A-assignments of `A₁` with the same initial value agree everywhere.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Remark, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_aAssignment_unique {A A' : a1.Vertex → ℚ} (hA : a1.IsAAssignment A)
    (hA' : a1.IsAAssignment A') (h1 : A (a1.vertex 1 0) = A' (a1.vertex 1 0)) : A = A' :=
  IsAAssignment.eq_of_initial a1 hA hA' fun j => by fin_cases j; exact h1

/-- `(X_0 + 1)/X_1` is subtraction-free: it lies in the positive cone of `Frac ℤ[Fin 2]`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
⸢positive rational maps⸣, pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem positiveCone_mem_example :
    algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
        (MvPolynomial.X 0 + 1) /
      algebraMap (MvPolynomial (Fin 2) ℤ) _ (MvPolynomial.X 1) ∈ positiveCone (Fin 2) := by
  obtain ⟨-, h1, hmul, hinv, hadd, hX⟩ := positiveCone_props (Fin 2)
  have h := hmul _ (hadd _ (hX 0)) _ (hinv _ (hX 1))
  rwa [map_add, map_one, add_comm, div_eq_mul_inv]

/-- `−1` is not subtraction-free: the positive cone is not all of `Frac ℤ[Fin 2]` minus `0`
(a reading ⸢every non-zero element⸣ would put `−1` in, and `1 + (−1) = 0` would break the law).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
⸢positive rational maps⸣, pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem neg_one_not_mem_positiveCone :
    (-1 : FractionRing (MvPolynomial (Fin 2) ℤ)) ∉ positiveCone (Fin 2) := by
  rintro ⟨p, q, -, hq, hp', hq', h⟩
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℤ)
    (FractionRing (MvPolynomial (Fin 2) ℤ))
  have hQ : algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ)) q ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 hq
  rw [eq_div_iff hQ, neg_one_mul, ← map_neg] at h
  have hpq : -q = p := hinj h
  apply hq
  ext m
  have h1 := hp' m
  have h2 := hq' m
  rw [← hpq, MvPolynomial.coeff_neg] at h1
  rw [MvPolynomial.coeff_zero]
  linarith

/-- The generic X-coordinates of `a3` across the face `1`: `X'_1 = X_1⁻¹` and
`X'_0 = X_0 (1 + X_1⁻¹)⁻¹` (formula (13) with `ε_01 = 1`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (13), pdf p. 8; §2.4, 'Variants' paragraph, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem genericXAssignment_a3 :
    a3.genericXAssignment (a3.mutationCoxeterMatrix.simple (a3k 1)) 1 =
        (algebraMap (MvPolynomial (Fin 3) ℤ) _ (MvPolynomial.X 1))⁻¹ ∧
      a3.genericXAssignment (a3.mutationCoxeterMatrix.simple (a3k 1)) 0 =
        algebraMap (MvPolynomial (Fin 3) ℤ) _ (MvPolynomial.X 0) *
          (1 + (algebraMap (MvPolynomial (Fin 3) ℤ) _ (MvPolynomial.X 1))⁻¹)⁻¹ := by
  obtain ⟨h0, -, -, -, hadd, hX⟩ := positiveCone_props (Fin 3)
  have hne : ∀ y ∈ positiveCone (Fin 3), y ≠ 0 := fun y hy h => h0 (h ▸ hy)
  have h1 : a3.exchangeMatrixAt 1 = a3.ε := by
    simp only [exchangeMatrixAt, inv_one, map_one, Equiv.Perm.one_apply]
  rw [genericXAssignment, ← one_mul (a3.mutationCoxeterMatrix.simple (a3k 1)),
    xAssignmentOf_mul_simple, xAssignmentOf_one, h1]
  have hgood : (∀ a, ∃ z : ℤ, a3.ε a 1 = z) ∧
      algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
        (MvPolynomial.X 1) ≠ 0 ∧
      1 + algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
        (MvPolynomial.X 1) ≠ 0 := by
    refine ⟨fun a => ?_, hne _ (hX 1), hne _ (hadd _ (hX 1))⟩
    fin_cases a
    · exact ⟨1, by simp [a3]⟩
    · exact ⟨0, by simp [a3]⟩
    · exact ⟨-1, by simp [a3]⟩
  have hsnd : (xSeedMutation (FractionRing (MvPolynomial (Fin 3) ℤ)) ((a3k 1 : Fin 3))
      (a3.ε, fun j => algebraMap (MvPolynomial (Fin 3) ℤ) _ (MvPolynomial.X j))).2 =
      xMutation _ (1 : Fin 3)
        (a3.ε, fun j => algebraMap (MvPolynomial (Fin 3) ℤ) _ (MvPolynomial.X j)) :=
    if_pos hgood
  rw [hsnd]
  constructor
  · simp [xMutation]
  · simp [xMutation, a3]

/-- Formula (14) for `a3` in the direction `1` at `a = (2, 3, 5)`: the row `ε_1· = (−1, 0, 1)`
gives `∏ a_b^{[ε_1b]₊} + ∏ a_b^{[−ε_1b]₊} = a_2 + a_0 = 7`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (14), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem aNumerator_a3 : aNumerator ℚ (1 : Fin 3) (a3.ε, ![2, 3, 5]) = 7 := by
  have ht : (-1 : ℤ).toNat = 0 := rfl
  simp [aNumerator, a3, Fin.prod_univ_three, ht]
  change (2 : ℚ) ^ Int.toNat (-1) * 5 + 2 = 7
  rw [ht]
  norm_num

/-- `a'_1 = 7/3`, the other coordinates unchanged. A reading `a'_k = N·a_k` would give `21`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (14), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem aMutation_a3 : aMutation ℚ (1 : Fin 3) (a3.ε, ![2, 3, 5]) = ![2, 7 / 3, 5] := by
  funext b
  fin_cases b
  · exact aMutation_of_ne ℚ (by decide) _
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, aMutation_self, aNumerator_a3]
    norm_num
  · exact aMutation_of_ne ℚ (by decide) _

/-- The good branch of the mutation of A-pairs at `a = (2, 3, 5)`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formulas (12), (14), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem aSeedMutation_a3 :
    (aSeedMutation ℚ (1 : Fin 3) (a3.ε, ![2, 3, 5])).2 = ![2, 7 / 3, 5] := by
  rw [← aMutation_a3]
  refine if_pos ⟨fun b => ?_, by simp [a3], by norm_num, by rw [aNumerator_a3]; norm_num⟩
  fin_cases b
  · exact ⟨-1, by simp [a3]⟩
  · exact ⟨0, by simp [a3]⟩
  · exact ⟨1, by simp [a3]⟩

/-- The junk branch: at `a_1 = 0` the A-coordinates are left unchanged.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (14), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem aSeedMutation_a3_junk :
    (aSeedMutation ℚ (1 : Fin 3) (a3.ε, ![2, 0, 5])).2 = ![2, 0, 5] :=
  if_neg fun h => h.2.2.1 (by simp)

/-- `s_1` acts on the initial A-pair of `a3` by `μ_1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Lemma 2.13, pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem aSeedAction_a3 :
    (a3.aSeedAction ℚ (a3.mutationCoxeterMatrix.simple (a3k 1)) (a3.ε, ![2, 3, 5])).2 =
      ![2, 7 / 3, 5] := by
  rw [aSeedAction_simple]
  exact aSeedMutation_a3

/-- The A-coordinates of `a3` with initial values `(2, 3, 5)`: `7/3` at the new vertex of `s_1`,
and at its vertex decorated `0`, shared with the initial simplex, the initial value.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Remark, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem aAssignmentOf_a3 :
    a3.aAssignmentOf ℚ ![2, 3, 5] (a3.vertex (a3.mutationCoxeterMatrix.simple (a3k 1)) 1) =
        7 / 3 ∧
      a3.aAssignmentOf ℚ ![2, 3, 5] (a3.vertex (a3.mutationCoxeterMatrix.simple (a3k 1)) 0) =
        a3.aAssignmentOf ℚ ![2, 3, 5] (a3.vertex 1 0) := by
  have hs : (a3.mutationCoxeterMatrix.simple (a3k 1))⁻¹ =
      a3.mutationCoxeterMatrix.simple (a3k 1) :=
    a3.mutationCoxeterMatrix.toCoxeterSystem.inv_simple _
  refine ⟨?_, ?_⟩
  · rw [aAssignmentOf_vertex, hs, aSeedAction_a3]
    rfl
  · rw [← one_mul (a3.mutationCoxeterMatrix.simple (a3k 1)),
      vertex_mul_simple_of_ne a3 1 (a3k 1) (by decide)]

/-- `aAssignmentOf` of `a3` at positive initial values is an A-coordinate assignment (every
direction of `a3` mutable: the exchange relations are not vacuous).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Remark, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem isAAssignment_a3 : a3.IsAAssignment (a3.aAssignmentOf ℚ ![2, 3, 5]) :=
  (a3.isAAssignment_aAssignmentOf ℚ (Set.Ioi 0) (by simp) (by simp)
    (fun _ hx _ hy => Set.mem_Ioi.2 (mul_pos hx hy)) (fun _ hx => Set.mem_Ioi.2 (inv_pos.2 hx))
    (fun _ hx _ hy => Set.mem_Ioi.2 (add_pos hx hy))
    (fun j => by fin_cases j <;> norm_num)).1

/-- The generic A-coordinate of `a3` at the new vertex of `s_1`: `(X_2 + X_0)/X_1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (14), pdf p. 8; §2.4, 'Variants' paragraph, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem genericAAssignment_a3 :
    a3.genericAAssignment (a3.vertex (a3.mutationCoxeterMatrix.simple (a3k 1)) 1) =
      (algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
          (MvPolynomial.X 2) +
        algebraMap (MvPolynomial (Fin 3) ℤ) _ (MvPolynomial.X 0)) /
        algebraMap (MvPolynomial (Fin 3) ℤ) _ (MvPolynomial.X 1) := by
  obtain ⟨h0, -, -, -, -, hX⟩ := positiveCone_props (Fin 3)
  have hne : ∀ y ∈ positiveCone (Fin 3), y ≠ 0 := fun y hy h => h0 (h ▸ hy)
  have hs : (a3.mutationCoxeterMatrix.simple (a3k 1))⁻¹ =
      a3.mutationCoxeterMatrix.simple (a3k 1) :=
    a3.mutationCoxeterMatrix.toCoxeterSystem.inv_simple _
  set x : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ) :=
    fun j => algebraMap (MvPolynomial (Fin 3) ℤ) _ (MvPolynomial.X j) with hx
  have hN : aNumerator _ (1 : Fin 3) (a3.ε, x) = x 2 + x 0 := by
    have hf : ⌊(-1 : ℚ)⌋ = -1 := by norm_num [Int.floor_eq_iff]
    have ht : (-1 : ℤ).toNat = 0 := rfl
    simp [aNumerator, a3, Fin.prod_univ_three, hf, ht]
  rw [genericAAssignment, aAssignmentOf_vertex, hs, aSeedAction_simple]
  have hgood : (∀ b, ∃ z : ℤ, a3.ε 1 b = z) ∧ a3.ε 1 1 = 0 ∧ x 1 ≠ 0 ∧
      aNumerator _ (1 : Fin 3) (a3.ε, x) ≠ 0 := by
    refine ⟨fun b => ?_, by simp [a3], hne _ (hX 1), ?_⟩
    · fin_cases b
      · exact ⟨-1, by simp [a3]⟩
      · exact ⟨0, by simp [a3]⟩
      · exact ⟨1, by simp [a3]⟩
    · rw [hN]
      exact hne _ (positiveCone_add (Fin 3) _ (hX 2) _ (hX 0))
  have hsnd : (aSeedMutation (FractionRing (MvPolynomial (Fin 3) ℤ)) ((a3k 1 : Fin 3))
      (a3.ε, x)).2 = aMutation _ (1 : Fin 3) (a3.ε, x) := if_pos hgood
  change (aSeedMutation _ ((a3k 1 : Fin 3)) (a3.ε, x)).2 1 = _
  rw [hsnd, aMutation_self, hN]

open scoped Classical in
/-- `A₁`: the generic A-coordinate across the face is `2/X_0` (`A A' = 1 + 1`), and the swap of
the two vertices of `S` is not in `∆_A` (`2/X_0 ≠ X_0`): `∆_A` is read through the one generic
assignment, and it is not all of the vertex permutations.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (14) and the sentence after it, pdf p. 8; §2.4, Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_swap_not_mem_coordinateStabilizerA :
    Equiv.swap (a1.vertex 1 0) (a1.vertex (a1.mutationCoxeterMatrix.simple a1k) 0) ∉
      a1.coordinateStabilizerA := by
  set F := FractionRing (MvPolynomial (Fin 1) ℤ)
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) F
  obtain ⟨h0, -, -, -, -, hX⟩ := positiveCone_props (Fin 1)
  have hx0 : algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0) ≠ 0 :=
    fun h => h0 (h ▸ hX 0)
  have htwo : (2 : F) ≠ 0 := by
    rw [show (2 : F) = algebraMap (MvPolynomial (Fin 1) ℤ) F 2 from (map_ofNat _ 2).symm]
    exact (map_ne_zero_iff _ hinj).2 two_ne_zero
  have hs : (a1.mutationCoxeterMatrix.simple a1k)⁻¹ = a1.mutationCoxeterMatrix.simple a1k :=
    a1.mutationCoxeterMatrix.toCoxeterSystem.inv_simple _
  set x : Fin 1 → F :=
    fun j => algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X j) with hxdef
  have hN : aNumerator F (0 : Fin 1) (a1.ε, x) = 2 := by
    simp [aNumerator, a1]
    norm_num
  have hgood : (∀ b, ∃ z : ℤ, a1.ε 0 b = z) ∧ a1.ε 0 0 = 0 ∧ x 0 ≠ 0 ∧
      aNumerator F (0 : Fin 1) (a1.ε, x) ≠ 0 :=
    ⟨fun b => ⟨0, by simp [a1]⟩, by simp [a1], hx0, by rw [hN]; exact htwo⟩
  have hval : a1.genericAAssignment (a1.vertex (a1.mutationCoxeterMatrix.simple a1k) 0) =
      2 / x 0 := by
    rw [genericAAssignment, aAssignmentOf_vertex, hs, aSeedAction_simple]
    have hsnd : (aSeedMutation F ((a1k : Fin 1)) (a1.ε, x)).2 =
        aMutation F (0 : Fin 1) (a1.ε, x) :=
      if_pos hgood
    change (aSeedMutation F ((a1k : Fin 1)) (a1.ε, x)).2 0 = _
    rw [hsnd, aMutation_self, hN]
  have hinit : a1.genericAAssignment (a1.vertex 1 0) = x 0 := a1.genericAAssignment_spec.1.2 0
  rw [mem_coordinateStabilizerA_iff]
  rintro ⟨-, h⟩
  have h1 := h (a1.vertex 1 0)
  rw [Equiv.swap_apply_left, hval, hinit, div_eq_iff hx0] at h1
  have h2 : algebraMap (MvPolynomial (Fin 1) ℤ) F 2 =
      algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0 * MvPolynomial.X 0) := by
    rw [map_mul, map_ofNat]
    exact h1
  have h3 := congrArg MvPolynomial.constantCoeff (hinj h2)
  simp only [map_mul, MvPolynomial.constantCoeff_X, mul_zero] at h3
  rw [map_ofNat] at h3
  norm_num at h3

end ClusterEnsemble.CoordinatesSanity
