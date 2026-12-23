import Canon.RepresentationTheory.QuantumGroup.Forms.RankOneLusztig

noncomputable section

open TensorProduct

namespace QuantumGroup.RankOneLusztig.Sanity

open QuantumGroup.RankOneHopf

local notation "𝐄" => UqAt.gen (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ) (Gen.E 0)
local notation "𝐅" => UqAt.gen (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ) (Gen.F 0)
local notation "𝐊" => UqAt.gen (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ) (Gen.K 0)
local notation "𝐋" => UqAt.gen (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ) (Gen.Kinv 0)
local notation "𝐝" => Uvrat.dividedPower ℂ (CartanMatrix.A 1) (1 : Fin 1 → ℕ)

/-- The Cartan datum of `sl₂` has `a_00 = 2`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem cartan_two : CartanMatrix.A 1 0 0 = 2 := by
  simp [CartanMatrix.A]

/-- The symmetriser of `sl₂` is `d_0 = 1 ≠ 0`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem d_ne_zero : (1 : Fin 1 → ℕ) 0 ≠ 0 := one_ne_zero

/-- `v_0 = v^{d_0} = v` in `ℂ(v)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem param_eq : ((ratParam ℂ ^ (1 : Fin 1 → ℕ) 0 : (RatFunc ℂ)ˣ) : RatFunc ℂ) = RatFunc.X := by
  simp [ratParam]

/-- `E^{(0)} = 1`, `E^{(1)} = E` (and the same for `F`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem dividedPower_zero_one :
    𝐝 (.E 0) 0 = 1 ∧ 𝐝 (.E 0) 1 = 𝐄 ∧ 𝐝 (.F 0) 0 = 1 ∧ 𝐝 (.F 0) 1 = 𝐅 := by
  simp [Uvrat.dividedPower, balancedFactorial, balancedInt]

/-- The formula `comul_dividedPower_E` at `r = 2`:
`Δ E^{(2)} = E^{(2)} ⊗ 1 + v E K ⊗ E + K² ⊗ E^{(2)}`, the middle coefficient being `v^{ab} = v`
at `a = b = 1` (from `Δ(E)² = E² ⊗ 1 + (1 + v²) E K ⊗ E + K² ⊗ E²` and `[2] = v + v⁻¹`).
EGNO's convention, or `v⁻¹`, `v²`, `1` in place of `v`, fail it.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119; Habiro–Lê, Unified
quantum invariants for integral homology spheres associated with simple Lie algebras, 3.1.4,
pdf p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem comul_E_two :
    Coalgebra.comul (R := RatFunc ℂ) (𝐝 (.E 0) 2) =
      𝐝 (.E 0) 2 ⊗ₜ 1 + (RatFunc.X : RatFunc ℂ) • ((𝐄 * 𝐊) ⊗ₜ 𝐄) + (𝐊 ^ 2) ⊗ₜ 𝐝 (.E 0) 2 := by
  obtain ⟨h0, h1, -, -⟩ := dividedPower_zero_one
  rw [comul_dividedPower_E 0 cartan_two d_ne_zero 2, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [param_eq, h0, h1, zero_mul, mul_zero, pow_zero, one_smul, mul_one, one_mul,
    zero_add, pow_one]
  have hK : ∀ n : ℕ, 𝐝 (.K 0) n = 𝐊 ^ n := fun _ => rfl
  simp only [hK, pow_zero, pow_one, mul_one]
  abel

/-- The coproduct of the divided power `F^{(2)}`:
`Δ F^{(2)} = F^{(2)} ⊗ K⁻² + v F ⊗ F K⁻¹ + 1 ⊗ F^{(2)}`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119; Habiro–Lê, Unified
quantum invariants for integral homology spheres associated with simple Lie algebras, 3.1.4,
pdf p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem comul_F_two :
    Coalgebra.comul (R := RatFunc ℂ) (𝐝 (.F 0) 2) =
      𝐝 (.F 0) 2 ⊗ₜ (𝐋 ^ 2) + (RatFunc.X : RatFunc ℂ) • (𝐅 ⊗ₜ (𝐅 * 𝐋)) + 1 ⊗ₜ 𝐝 (.F 0) 2 := by
  obtain ⟨-, -, h0, h1⟩ := dividedPower_zero_one
  rw [comul_dividedPower_F 0 cartan_two d_ne_zero 2, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [param_eq, h0, h1, zero_mul, mul_zero, pow_zero, one_smul, mul_one, one_mul,
    zero_add, pow_one]
  have hK : ∀ n : ℕ, 𝐝 (.Kinv 0) n = 𝐋 ^ n := fun _ => rfl
  simp only [hK, pow_zero, pow_one, mul_one]
  abel

/-- The antipode of a divided power: `S(E^{(2)}) = v² K⁻² E^{(2)}` (from `S(E) = −K⁻¹ E` and
`E K⁻¹ = v² K⁻¹ E`). With `S(E) = −E K⁻¹`, as we read EGNO, one gets `v⁻² E^{(2)} K⁻² = v⁶ K⁻² E^{(2)}` instead;
a sign `−` (from reading `(−1)^r` as `−1`) is also incorrect.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119; Habiro–Lê, Unified
quantum invariants for integral homology spheres associated with simple Lie algebras, 3.1.4,
pdf p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem antipode_E_two :
    HopfAlgebra.antipode (RatFunc ℂ) (𝐝 (.E 0) 2) =
      ((RatFunc.X : RatFunc ℂ) ^ 2) • (𝐋 ^ 2 * 𝐝 (.E 0) 2) := by
  have n5 (x : UqAt (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ)) : (-x) ^ 2 = x ^ 2 :=
    neg_sq x
  have hs : (((ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) ^ CartanMatrix.A 1 0 0 : (RatFunc ℂ)ˣ) :
      RatFunc ℂ) = RatFunc.X ^ 2 := by
    rw [scalar_eq_sq _ 0 cartan_two, param_eq]
  show antipodeLin _ _ _ ((balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) 2)⁻¹ • 𝐄 ^ 2) = _
  rw [map_smul, antipodeLin_pow, antipodeLin_gen]
  simp only [antipodeGen, MulOpposite.unop_op]
  rw [n5, sq, mul_assoc, ← mul_assoc 𝐄, E_mul_Kinv, hs]
  simp only [Uvrat.dividedPower, sq, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc,
    mul_comm]

/-- Lusztig's form is closed under `Δ`, applied at a concrete element of `U_v^L(sl₂)`:
`Δ(E^{(2)} F^{(3)} + v⁻¹ K)` lies in the `k`-span of `U_v^L ⊗ U_v^L`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem comul_mem_span_example :
    Coalgebra.comul (R := RatFunc ℂ) (𝐝 (.E 0) 2 * 𝐝 (.F 0) 3 +
        (((ratParam ℂ)⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ) • 𝐝 (.K 0) 1) ∈
      Submodule.span ℂ (Set.image2
        (fun x y : Uvrat ℂ (CartanMatrix.A 1) 1 => x ⊗ₜ[RatFunc ℂ] y)
        (lusztigForm ℂ (CartanMatrix.A 1) 1) (lusztigForm ℂ (CartanMatrix.A 1) 1)) := by
  refine comul_mem_span (fun i => by fin_cases i; exact cartan_two)
    (fun i => by fin_cases i; exact d_ne_zero) ?_
  exact add_mem (mul_mem (dividedPower_mem _ _) (dividedPower_mem _ _))
    (smul_mem (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) (dividedPower_mem _ _))

/-- The antipode keeps Lusztig's form, applied at a concrete element of `U_v^L(sl₂)`:
`S(F^{(2)} E^{(3)} K⁻¹)` lies in `U_v^L(sl₂)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem antipode_mem_example :
    HopfAlgebra.antipode (RatFunc ℂ) (𝐝 (.F 0) 2 * 𝐝 (.E 0) 3 * 𝐝 (.Kinv 0) 1) ∈
      lusztigForm ℂ (CartanMatrix.A 1) 1 :=
  antipode_mem (mul_mem (mul_mem (dividedPower_mem _ _) (dividedPower_mem _ _))
    (dividedPower_mem _ _))

/-- The counit on `U_v^L(sl₂)`: `ε(E^{(2)} + v K) = v`, an element of `k[v, v⁻¹]`, as the closure
theorem says.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem counit_example :
    Coalgebra.counit (R := RatFunc ℂ) (𝐝 (.E 0) 2 + (RatFunc.X : RatFunc ℂ) • 𝐝 (.K 0) 1) =
        RatFunc.X ∧
      Coalgebra.counit (R := RatFunc ℂ) (𝐝 (.E 0) 2 + (RatFunc.X : RatFunc ℂ) • 𝐝 (.K 0) 1) ∈
        Algebra.adjoin ℂ ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc ℂ)) := by
  refine ⟨?_, counit_mem (add_mem (dividedPower_mem _ _)
    (smul_mem (Subgroup.mem_zpowers _) (dividedPower_mem _ _)))⟩
  show counitAlgHom _ _ _ _ = _
  simp only [Uvrat.dividedPower, map_add, map_smul, map_pow, counitAlgHom_gen, counitGen]
  simp

/-- The balanced binomial `[2]! / ([1]! [1]!) = [2] = v + v⁻¹` at `v`, an element of `k[v, v⁻¹]` (a
reading with the unbalanced `[2]_{v²} = 1 + v²` gives another value).
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.2, p. 36.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem balancedBinomial_example :
    balancedFactorial (ratParam ℂ ^ 1) (1 + 1) * (balancedFactorial (ratParam ℂ ^ 1) 1)⁻¹ *
        (balancedFactorial (ratParam ℂ ^ 1) 1)⁻¹ = RatFunc.X + RatFunc.X⁻¹ ∧
      balancedFactorial (ratParam ℂ ^ 1) (1 + 1) * (balancedFactorial (ratParam ℂ ^ 1) 1)⁻¹ *
        (balancedFactorial (ratParam ℂ ^ 1) 1)⁻¹ ∈
        Algebra.adjoin ℂ ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc ℂ)) := by
  refine ⟨?_, balancedBinomial_mem 1 one_ne_zero 1 1⟩
  norm_num [balancedFactorial, Finset.prod_range_succ, balancedInt, Finset.sum_range_succ,
    ratParam]

/-- On the lattice of `V_3` (`sl₂`, `f_j = e_j / [j]!`): `F^{(2)} f_1 = [3] f_3` with
`[3]! / ([1]! [2]!) = [3] = v² + 1 + v⁻²`, a Laurent polynomial (an unbalanced reading gives
`1 + v² + v⁴`; the undivided `F²` gives `F² f_1 = [2] [3] f_3`).
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem rep_dividedPower_F_example :
    RankOneWeylRep.rep (CartanMatrix.A 1) 1 0 cartan_two d_ne_zero 3 (𝐝 (.F 0) 2)
        ((balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) 1)⁻¹ • Pi.single 1 1) =
      (balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) (1 + 2) *
          (balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) 1)⁻¹ *
          (balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) 2)⁻¹) •
        ((balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) (1 + 2))⁻¹ • Pi.single 3 1) ∧
      balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) (1 + 2) *
          (balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) 1)⁻¹ *
          (balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) 2)⁻¹ =
        RatFunc.X ^ 2 + 1 + RatFunc.X⁻¹ ^ 2 := by
  refine ⟨rep_dividedPower_F 0 cartan_two d_ne_zero 3 1 2 (by norm_num), ?_⟩
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have h3 : (1 : RatFunc ℂ) + RatFunc.X ^ 2 ≠ 0 := by
    intro h'
    have hp : ((1 : RatFunc ℂ) + RatFunc.X ^ 2) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (1 + Polynomial.X ^ 2) := by
      simp [RatFunc.algebraMap_X]
    have hz : (1 + Polynomial.X ^ 2 : Polynomial ℂ) = 0 :=
      RatFunc.algebraMap_injective ℂ (by rw [← hp, h', map_zero])
    have := congrArg (Polynomial.eval 0) hz
    norm_num at this
  norm_num [balancedFactorial, Finset.prod_range_succ, balancedInt, Finset.sum_range_succ,
    ratParam]
  have h2 : (RatFunc.X : RatFunc ℂ) + RatFunc.X⁻¹ ≠ 0 := by
    intro h
    apply h3
    have e : (RatFunc.X : RatFunc ℂ) * (RatFunc.X + RatFunc.X⁻¹) = 1 + RatFunc.X ^ 2 := by
      field_simp
      ring
    rw [h, mul_zero] at e
    exact e.symm
  rw [mul_right_comm, mul_inv_cancel₀ h2, one_mul]

/-- On the lattice of `V_3` (`sl₂`): `E^{(2)} f_2 = [3] f_0` with `[3]! / ([1]! [2]!) = [3] =
v² + 1 + v⁻²` (here `j = 0`, `r = 2`, `m = 1`; from `E e_1 = [1][3] e_0`, `E e_2 = [2][2] e_1`:
`E² e_2 = [2]² [3] e_0`, and `f_2 = e_2 / [2]`). The undivided `E² f_2 = [2][3] f_0` fails it.
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem rep_dividedPower_E_example :
    RankOneWeylRep.rep (CartanMatrix.A 1) 1 0 cartan_two d_ne_zero (0 + 2 + 1) (𝐝 (.E 0) 2)
        ((balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) (0 + 2))⁻¹ •
          Pi.single ⟨0 + 2, by omega⟩ 1) =
      (balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) (1 + 2) *
          (balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) 1)⁻¹ *
          (balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) 2)⁻¹) •
        ((balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) 0)⁻¹ •
          Pi.single ⟨0, by omega⟩ 1) ∧
      balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) (1 + 2) *
          (balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) 1)⁻¹ *
          (balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) 2)⁻¹ =
        RatFunc.X ^ 2 + 1 + RatFunc.X⁻¹ ^ 2 :=
  ⟨rep_dividedPower_E 0 cartan_two d_ne_zero 0 2 1, rep_dividedPower_F_example.2⟩

/-- The ends of `V_2` (`sl₂`): `F^{(1)} f_2 = 0` and `E^{(1)} f_0 = 0` (a reading with cyclic
indices, `F e_n = e_0`, fails it).
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem rep_dividedPower_ends_example :
    RankOneWeylRep.rep (CartanMatrix.A 1) 1 0 cartan_two d_ne_zero 2 (𝐝 (.F 0) 1)
        ((balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) 2)⁻¹ • Pi.single 2 1) = 0 ∧
      RankOneWeylRep.rep (CartanMatrix.A 1) 1 0 cartan_two d_ne_zero 2 (𝐝 (.E 0) 1)
        ((balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) 0)⁻¹ • Pi.single 0 1) = 0 :=
  ⟨rep_dividedPower_F_eq_zero 0 cartan_two d_ne_zero 2 2 1 (by norm_num) (by norm_num),
    rep_dividedPower_E_eq_zero 0 cartan_two d_ne_zero 2 0 1 (by norm_num) (by norm_num)⟩

/-- The lattice of `V_3` (`sl₂`) is stable under `U_v^L`, applied at `x = E^{(2)} F^{(3)}` and the
lattice vector `f_1`.
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem rep_mem_lattice_example :
    RankOneWeylRep.rep (CartanMatrix.A 1) 1 0 cartan_two d_ne_zero 3 (𝐝 (.E 0) 2 * 𝐝 (.F 0) 3)
        (((ratParam ℂ ^ (0 : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ) •
          ((balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) ((1 : Fin 4) : ℕ))⁻¹ •
            Pi.single (1 : Fin 4) (1 : RatFunc ℂ))) ∈
      Submodule.span ℂ (Set.range fun p : ℤ × Fin (3 + 1) =>
        ((ratParam ℂ ^ p.1 : (RatFunc ℂ)ˣ) : RatFunc ℂ) •
          ((balancedFactorial (ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) (p.2 : ℕ))⁻¹ •
            Pi.single p.2 (1 : RatFunc ℂ))) :=
  rep_mem_lattice 0 cartan_two d_ne_zero 3 (mul_mem (dividedPower_mem _ _) (dividedPower_mem _ _))
    (Submodule.subset_span ⟨((0 : ℤ), (1 : Fin 4)), rfl⟩)

end QuantumGroup.RankOneLusztig.Sanity
