import Canon.Skein.QuantumTorus.ChekhovFockTriangulated
import Canon.Skein.QuantumTorus.Based

noncomputable section

namespace ChekhovFockTriangulatedWeylExample

open LinearMap.BilinForm CombinatorialTriangulation

variable {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E]

/-- The defining relation `Z_a Z_b = ω^{B(a,b)} Z_{a+b}` of the quantum torus `T_ω(E)`. -/
theorem monomial_mul (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (a b : E) :
    QuantumTorus.monomial R ω B a * QuantumTorus.monomial R ω B b =
      ((ω ^ B a b : Rˣ) : R) • QuantumTorus.monomial R ω B (a + b) := by
  have h := RingQuot.mkAlgHom_rel R (s := fun x y : FreeAlgebra R E =>
    (∃ a b, x = .ι R a * .ι R b ∧ y = algebraMap R _ ↑(ω ^ B a b) * .ι R (a + b)) ∨
      (x = .ι R 0 ∧ y = 1)) (Or.inl ⟨a, b, rfl, rfl⟩)
  rw [map_mul, map_mul, AlgHom.commutes] at h
  rw [Algebra.smul_def]
  exact h

/-- The unit relation `Z_0 = 1` of the quantum torus `T_ω(E)`. -/
theorem monomial_zero (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) :
    QuantumTorus.monomial R ω B 0 = 1 :=
  (RingQuot.mkAlgHom_rel R (s := fun x y : FreeAlgebra R E =>
    (∃ a b, x = .ι R a * .ι R b ∧ y = algebraMap R _ ↑(ω ^ B a b) * .ι R (a + b)) ∨
      (x = .ι R 0 ∧ y = 1)) (Or.inr ⟨rfl, rfl⟩)).trans (map_one _)

/-- For a skew form `B` the monomials satisfy `Z_a Z_b = ω^{2 B(a,b)} Z_b Z_a`: the hypothesis of
the Weyl ordering, with `a_12 = B(a, b)`, holds for every pair of monomials. -/
theorem monomial_comm (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (hB : ∀ a b, B b a = -B a b)
    (a b : E) :
    QuantumTorus.monomial R ω B a * QuantumTorus.monomial R ω B b =
      ((ω ^ (2 * B a b) : Rˣ) : R) •
        (QuantumTorus.monomial R ω B b * QuantumTorus.monomial R ω B a) := by
  rw [monomial_mul, monomial_mul, smul_smul, ← Units.val_mul, ← zpow_add, hB, add_comm b]
  congr 3
  ring

/-- The ordered product of monomials:
`Z_{v_1} ⋯ Z_{v_k} = ω^{Σ_{i<j} B(v_i, v_j)} Z_{v_1 + ⋯ + v_k}`. -/
theorem prod_ofFn_monomial (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) :
    ∀ {k : ℕ} (v : Fin k → E),
      (List.ofFn fun i => QuantumTorus.monomial R ω B (v i)).prod =
        ((ω ^ (∑ i, ∑ j, if i < j then B (v i) (v j) else 0) : Rˣ) : R) •
          QuantumTorus.monomial R ω B (∑ i, v i) := by
  intro k
  induction k with
  | zero => intro v; simp [monomial_zero]
  | succ k ih =>
    intro v
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => v i.succ),
      mul_smul_comm, monomial_mul, smul_smul, ← Units.val_mul, ← zpow_add,
      Fin.sum_univ_succ (f := v)]
    congr 3
    simp only [Fin.sum_univ_succ, if_false, Fin.succ_pos, if_true, Fin.succ_lt_succ_iff,
      Fin.not_lt_zero, map_sum, zero_add]
    ring

/-- The Weyl ordering of monomials is the monomial of the sum: if `a_ij = B(v_i, v_j)` for
`i < j`, then `[Z_{v_1} ⋯ Z_{v_k}] = Z_{v_1 + ⋯ + v_k}` in `T_ω(E)`. When `B` is skew the
monomials satisfy `Z_{v_i} Z_{v_j} = ω^{2 a_ij} Z_{v_j} Z_{v_i}`, the hypothesis of the Weyl
ordering, so this is the ordering in its intended regime, for every `k`.
See more: bonahon-wong-quantum-traces, Weyl quantum ordering.
Catalogue: qt-def-weyl-quantization-ordering. -/
theorem weylOrder_monomials (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) {k : ℕ} (v : Fin k → E)
    (a : Fin k → Fin k → ℤ) (ha : ∀ i j, i < j → a i j = B (v i) (v j)) :
    weylOrder ω (fun i => QuantumTorus.monomial R ω B (v i)) a =
      QuantumTorus.monomial R ω B (∑ i, v i) := by
  have hs : (∑ i, ∑ j, if i < j then a i j else 0) =
      ∑ i, ∑ j, if i < j then B (v i) (v j) else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      split_ifs with h
      · exact ha i j h
      · rfl
  have hIoi : (∑ i, ∑ j ∈ Finset.Ioi i, a i j) = ∑ i, ∑ j, if i < j then a i j else 0 :=
    Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
  rw [weylOrder, Skein.weylOrdering, hIoi, prod_ofFn_monomial, smul_smul, ← Units.val_mul, ← zpow_add, hs,
    neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- In the triangle algebra `T^q_T` the generators `X_1, X_0` satisfy `X_1 X_0 = q² X_0 X_1`, the
hypothesis of the Weyl ordering with `ω = q`, `a_12 = 1` (library sides counter-clockwise;
BW p. 6 index clockwise, `X_{j1}X_{j2} = q²X_{j2}X_{j1}`), and `[X_1 X_0] = Z_{e_0 + e_1}`.
See more: bonahon-wong-quantum-traces, Weyl quantum ordering.
Catalogue: qt-def-weyl-quantization-ordering. -/
theorem weylOrder_triangle_pair (q : Rˣ) :
    (QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 1 1) *
        QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1) : TriangleAlgebra R q) =
      ((q ^ (2 * 1) : Rˣ) : R) • (QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1) *
        QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 1 1)) ∧
    weylOrder q ![(QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 1 1) :
        TriangleAlgebra R q), QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1)]
      (fun _ _ => 1) =
      QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1 + Pi.single 1 1) := by
  have h10 : triangleAlgebraForm (Pi.single 1 1) (Pi.single 0 1) = 1 := by
    simp [triangleAlgebraForm, Fin.sum_univ_three]
  have h01 : triangleAlgebraForm (Pi.single 0 1) (Pi.single 1 1) = -1 := by
    simp [triangleAlgebraForm, Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · rw [monomial_mul, monomial_mul, h10, h01, smul_smul, ← Units.val_mul, ← zpow_natCast,
      ← zpow_add, add_comm (Pi.single 1 1)]
    norm_num
  · have hv : ![(QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 1 1) :
        TriangleAlgebra R q), QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1)] =
        fun i => QuantumTorus.monomial R q triangleAlgebraForm
          (![Pi.single 1 1, Pi.single 0 1] i) := by
      funext i; fin_cases i <;> rfl
    rw [hv, weylOrder_monomials q triangleAlgebraForm _ _ fun i j h => ?_]
    · simp [Fin.sum_univ_two, add_comm]
    · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | simp [h10]

/-- The hypothesis of the Weyl ordering at the three generators of the triangle algebra, for every
pair: `X_i X_j = q^{2 a_ij} X_j X_i` with `a = ((0, -1, 1), (1, 0, -1), (-1, 1, 0))`. -/
theorem triangle_generators_comm (q : Rˣ) (i j : Fin 3) :
    (QuantumTorus.monomial R q triangleAlgebraForm (Pi.single i 1) *
        QuantumTorus.monomial R q triangleAlgebraForm (Pi.single j 1) : TriangleAlgebra R q) =
      ((q ^ (2 * (![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] : Fin 3 → Fin 3 → ℤ) i j) : Rˣ) : R) •
        (QuantumTorus.monomial R q triangleAlgebraForm (Pi.single j 1) *
          QuantumTorus.monomial R q triangleAlgebraForm (Pi.single i 1)) := by
  have hB : ∀ a b, triangleAlgebraForm b a = -triangleAlgebraForm a b := fun a b => by
    simp [triangleAlgebraForm, Fin.sum_univ_three]
    ring
  have hM : triangleAlgebraForm (Pi.single i 1) (Pi.single j 1) =
      ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] i j := by
    fin_cases i <;> fin_cases j <;> simp [triangleAlgebraForm, Fin.sum_univ_three]
  rw [monomial_comm q triangleAlgebraForm hB, hM]

/-- The three generators of the triangle algebra in their counter-clockwise order: with the
exponents `a_01 = -1`, `a_02 = 1`, `a_12 = -1` (all non-zero; `X_i X_j = q^{2 a_ij} X_j X_i`), the
Weyl ordering is `[X_0 X_1 X_2] = Z_{(1,1,1)}`.
See more: bonahon-wong-quantum-traces, Weyl quantum ordering.
Catalogue: qt-def-weyl-quantization-ordering. -/
theorem weylOrder_triangle_generators (q : Rˣ) :
    weylOrder q ![(QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1) :
        TriangleAlgebra R q), QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 1 1),
        QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 2 1)]
      ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] =
      QuantumTorus.monomial R q triangleAlgebraForm (fun _ => 1) := by
  have hv : ![(QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1) :
        TriangleAlgebra R q), QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 1 1),
        QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 2 1)] =
      fun i => QuantumTorus.monomial R q triangleAlgebraForm (Pi.single i 1) := by
    funext i; fin_cases i <;> rfl
  have hsum : (∑ i : Fin 3, (Pi.single i 1 : Fin 3 → ℤ)) = fun _ => 1 := by
    funext j; fin_cases j <;> simp
  rw [hv, weylOrder_monomials q triangleAlgebraForm _ _ fun i j h => ?_, hsum]
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) |
    simp [triangleAlgebraForm, Fin.sum_univ_three]

/-- The plain product of the three generators: `X_0 X_1 X_2 = q⁻¹ Z_{(1,1,1)}`. -/
theorem triangle_generators_prod (q : Rˣ) :
    (QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1) *
        QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 1 1) *
        QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 2 1) : TriangleAlgebra R q) =
      ((q⁻¹ : Rˣ) : R) • QuantumTorus.monomial R q triangleAlgebraForm (fun _ => 1) := by
  have h01 : triangleAlgebraForm (Pi.single 0 1) (Pi.single 1 1) = -1 := by
    simp [triangleAlgebraForm, Fin.sum_univ_three]
  have h2 : triangleAlgebraForm (Pi.single 0 1 + Pi.single 1 1) (Pi.single 2 1) = 0 := by
    simp [triangleAlgebraForm, Fin.sum_univ_three]
  have hs : (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 : Fin 3 → ℤ) = fun _ => 1 := by
    funext j; fin_cases j <;> simp
  rw [monomial_mul, smul_mul_assoc, monomial_mul, smul_smul, h01, h2, hs, zpow_zero, Units.val_one,
    mul_one, zpow_neg_one]

/-- The coefficient of `Z_k` in `c Z_k` is `c`, read in the preferred base of `T_ω(E)`. -/
theorem basis_repr_smul_monomial (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (c : R) (k : E) :
    (QuantumTorus.basis (R := R) ω B).repr (c • QuantumTorus.monomial R ω B k) k = c := by
  have hb : QuantumTorus.basis (R := R) ω B k = QuantumTorus.monomial R ω B k := by
    rw [QuantumTorus.basis, Module.Basis.coe_mk]
  rw [← hb, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

/-- Non-degeneracy: over a nontrivial ring with `q ≠ 1` the Weyl ordering of the three
generators is not their plain product, `[X_0 X_1 X_2] = Z_{(1,1,1)} ≠ q⁻¹ Z_{(1,1,1)}`.
Catalogue: qt-def-weyl-quantization-ordering. -/
theorem weylOrder_triangle_generators_ne_prod [Nontrivial R] (q : Rˣ) (hq : q ≠ 1) :
    weylOrder q ![(QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1) :
        TriangleAlgebra R q), QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 1 1),
        QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 2 1)]
      ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] ≠
    QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1) *
      QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 1 1) *
      QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 2 1) := by
  intro h
  rw [weylOrder_triangle_generators, triangle_generators_prod] at h
  have h1 := congrArg (fun x => (QuantumTorus.basis (R := R) q triangleAlgebraForm).repr x
    (fun _ => 1)) h
  simp only at h1
  rw [basis_repr_smul_monomial, ← one_smul R (QuantumTorus.monomial R q triangleAlgebraForm _),
    basis_repr_smul_monomial] at h1
  exact hq (inv_eq_one.mp (Units.val_eq_one.mp h1.symm))

/-- Non-degeneracy of the pair: over a nontrivial ring with `q² ≠ 1` the generators `X_0, X_1`
of the triangle algebra do not commute, so the hypothesis of the Weyl ordering discharged in
`weylOrder_triangle_pair` is not the commutative case. -/
theorem triangle_pair_not_comm [Nontrivial R] (q : Rˣ) (hq : q ^ 2 ≠ 1) :
    (QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 1 1) *
        QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1) : TriangleAlgebra R q) ≠
      QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1) *
        QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 1 1) := by
  intro h
  have h10 : triangleAlgebraForm (Pi.single 1 1) (Pi.single 0 1) = 1 := by
    simp [triangleAlgebraForm, Fin.sum_univ_three]
  have h01 : triangleAlgebraForm (Pi.single 0 1) (Pi.single 1 1) = -1 := by
    simp [triangleAlgebraForm, Fin.sum_univ_three]
  rw [monomial_mul, monomial_mul, h10, h01, add_comm (Pi.single 1 1)] at h
  have h1 := congrArg (fun x => (QuantumTorus.basis (R := R) q triangleAlgebraForm).repr x
    (Pi.single 0 1 + Pi.single 1 1)) h
  simp only [basis_repr_smul_monomial] at h1
  apply hq
  have h2 : q = q⁻¹ := by
    rw [zpow_one, zpow_neg_one] at h1
    exact Units.ext h1
  calc q ^ 2 = q * q := pow_two q
    _ = q * q⁻¹ := by rw [← h2]
    _ = 1 := mul_inv_cancel q

/-- The number `2` as a unit of `ℚ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- At `R = ℚ`, `q = 2`: `[X_0 X_1 X_2] = Z_{(1,1,1)}`, and it differs from `X_0 X_1 X_2`. -/
theorem weylOrder_triangle_generators_rat :
    weylOrder two ![(QuantumTorus.monomial ℚ two triangleAlgebraForm (Pi.single 0 1) :
        TriangleAlgebra ℚ two), QuantumTorus.monomial ℚ two triangleAlgebraForm (Pi.single 1 1),
        QuantumTorus.monomial ℚ two triangleAlgebraForm (Pi.single 2 1)]
      ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] =
      QuantumTorus.monomial ℚ two triangleAlgebraForm (fun _ => 1) ∧
    weylOrder two ![(QuantumTorus.monomial ℚ two triangleAlgebraForm (Pi.single 0 1) :
        TriangleAlgebra ℚ two), QuantumTorus.monomial ℚ two triangleAlgebraForm (Pi.single 1 1),
        QuantumTorus.monomial ℚ two triangleAlgebraForm (Pi.single 2 1)]
      ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] ≠
    QuantumTorus.monomial ℚ two triangleAlgebraForm (Pi.single 0 1) *
      QuantumTorus.monomial ℚ two triangleAlgebraForm (Pi.single 1 1) *
      QuantumTorus.monomial ℚ two triangleAlgebraForm (Pi.single 2 1) := by
  refine ⟨weylOrder_triangle_generators two, weylOrder_triangle_generators_ne_prod two ?_⟩
  intro h
  have h2 := congrArg Units.val h
  simp [two] at h2

end ChekhovFockTriangulatedWeylExample
