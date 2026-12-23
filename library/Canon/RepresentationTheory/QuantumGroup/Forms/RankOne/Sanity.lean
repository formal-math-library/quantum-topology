import Canon.RepresentationTheory.QuantumGroup.Forms.RankOne

noncomputable section

open TensorProduct CategoryTheory

namespace QuantumGroup.RankOneHopf.Sanity

local notation "𝐄" => UqAt.gen (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ) (Gen.E 0)
local notation "𝐅" => UqAt.gen (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ) (Gen.F 0)
local notation "𝐊" => UqAt.gen (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ) (Gen.K 0)
local notation "𝐋" => UqAt.gen (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ) (Gen.Kinv 0)

/-- At `sl₂` over `ℂ(v)`, `q = v`, the scalar `q_i^{a_ii}` of `K E K⁻¹ = q_i^{a_ii} E` is `v²`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem scalar_eq :
    (((ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) ^ CartanMatrix.A 1 0 0 : (RatFunc ℂ)ˣ) : RatFunc ℂ) =
      RatFunc.X ^ 2 := by
  simp [ratParam, CartanMatrix.A]

/-- The coproduct of `E²` in the rational form of `U_q(sl₂)`:
`Δ(E²) = E² ⊗ 1 + (1 + v²) E K ⊗ E + K² ⊗ E²` (the `q`-binomial `[2]`, before division; the
printed `Δ E^{(r)} = Σ q^{ab} E^{(a)} K^b ⊗ E^{(b)}` at `r = 2`). EGNO's convention gives
`E² ⊗ K² + (1 + v²) E ⊗ E K + 1 ⊗ E²` instead.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem comulAlgHom_E_sq :
    comulAlgHom (CartanMatrix.A 1) 1 (ratParam ℂ) (𝐄 * 𝐄) =
      (𝐄 * 𝐄) ⊗ₜ 1 + (1 + RatFunc.X ^ 2 : RatFunc ℂ) • ((𝐄 * 𝐊) ⊗ₜ 𝐄) + (𝐊 * 𝐊) ⊗ₜ (𝐄 * 𝐄) := by
  rw [map_mul, comulAlgHom_gen]
  simp only [comulGen, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    K_mul_E, scalar_eq, ← smul_tmul', add_smul, one_smul]
  abel

/-- Through the bialgebra instance and the instance `IsStandardHopf`:
`Δ(K E) = K E ⊗ K + K² ⊗ K E` in the rational form of `U_q(sl₂)`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem comul_K_mul_E :
    Coalgebra.comul (R := RatFunc ℂ) (𝐊 * 𝐄) = (𝐊 * 𝐄) ⊗ₜ 𝐊 + (𝐊 * 𝐊) ⊗ₜ (𝐊 * 𝐄) := by
  rw [← Bialgebra.comulAlgHom_apply, map_mul, Bialgebra.comulAlgHom_apply,
    Bialgebra.comulAlgHom_apply,
    (UqAt.IsStandardHopf.isGroupLikeElem_K (A := CartanMatrix.A 1) (d := 1)
      (q := ratParam ℂ) 0).comul_eq_tmul_self,
    UqAt.IsStandardHopf.comul_E (A := CartanMatrix.A 1) (d := 1) (q := ratParam ℂ) 0]
  simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The counit on a word of weight zero plus `K²`: `ε(E F − F E + K K) = 1` (`ε(E) = ε(F) = 0`,
`ε(K) = 1`).
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem counitAlgHom_value :
    counitAlgHom (CartanMatrix.A 1) 1 (ratParam ℂ) (𝐄 * 𝐅 - 𝐅 * 𝐄 + 𝐊 * 𝐊) = 1 := by
  simp only [map_add, map_sub, map_mul, counitAlgHom_gen, counitGen]
  ring

/-- The antipode reverses the product: `S(E K) = S(K) S(E) = −K⁻¹ K⁻¹ E`. EGNO's convention
gives `−K⁻¹ E K⁻¹ = −v² K⁻² E` instead.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem antipodeLin_E_mul_K :
    antipodeLin (CartanMatrix.A 1) 1 (ratParam ℂ) (𝐄 * 𝐊) = -(𝐋 * (𝐋 * 𝐄)) := by
  have n2 (x y : UqAt (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ)) : x * -y = -(x * y) :=
    mul_neg x y
  rw [antipodeLin_mul, antipodeLin_gen, antipodeLin_gen]
  simp only [antipodeGen, MulOpposite.unop_op, n2]

/-- The antipode as an algebra map to the opposite algebra: `S(F E) = S(E) S(F) = E F`
(`K⁻¹ E F K = E F`: `E F` has weight zero).
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem antipodeAlgHom_F_mul_E :
    (antipodeAlgHom (CartanMatrix.A 1) 1 (ratParam ℂ) (𝐅 * 𝐄)).unop = 𝐄 * 𝐅 := by
  have n5 (x y : UqAt (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ)) : -x * -y = x * y :=
    neg_mul_neg x y
  show antipodeLin _ _ _ (𝐅 * 𝐄) = _
  rw [antipodeLin_mul, antipodeLin_gen, antipodeLin_gen]
  simp only [antipodeGen, MulOpposite.unop_op]
  rw [n5, ← mul_assoc, mul_assoc _ 𝐄, mul_assoc, ← K_mul_E_mul_F, ← mul_assoc, Kinv_mul_K,
    one_mul]

/-- `S²` is conjugation by `K⁻¹` in Lusztig's convention: `S²(E) = K⁻¹ E K`. EGNO's convention
gives `K E K⁻¹`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem antipode_antipode_E :
    HopfAlgebra.antipode (RatFunc ℂ) (HopfAlgebra.antipode (RatFunc ℂ) 𝐄) = 𝐋 * 𝐄 * 𝐊 := by
  have n1 (x y : UqAt (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ)) : -x * y = -(x * y) :=
    neg_mul x y
  have nn (x : UqAt (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ)) : - -x = x := neg_neg x
  show antipodeLin _ _ _ (antipodeLin _ _ _ 𝐄) = _
  rw [antipodeLin_gen]
  simp only [antipodeGen, MulOpposite.unop_op, map_neg, antipodeLin_mul, antipodeLin_gen, n1,
    nn, mul_assoc]

/-- `S²(E) = v⁻² E` in the rational form: the value of the conjugation `K⁻¹ E K`. EGNO's
convention gives `v² E`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem antipode_antipode_E_eq_smul :
    HopfAlgebra.antipode (RatFunc ℂ) (HopfAlgebra.antipode (RatFunc ℂ) 𝐄) =
      (RatFunc.X ^ 2 : RatFunc ℂ)⁻¹ • 𝐄 := by
  have hX : (RatFunc.X ^ 2 : RatFunc ℂ) ≠ 0 := pow_ne_zero 2 RatFunc.X_ne_zero
  have h : 𝐊 * 𝐄 = (RatFunc.X ^ 2 : RatFunc ℂ) • (𝐄 * 𝐊) := by rw [K_mul_E, scalar_eq]
  rw [antipode_antipode_E, mul_assoc]
  have h' : 𝐄 * 𝐊 = (RatFunc.X ^ 2 : RatFunc ℂ)⁻¹ • (𝐊 * 𝐄) := by
    rw [h, smul_smul, inv_mul_cancel₀ hX, one_smul]
  rw [h', mul_smul_comm, ← mul_assoc, Kinv_mul_K, one_mul]

/-- `S² = Ad K⁻¹` applied to `F` in the rational form: `S²(F) = K⁻¹ F K = v² F`. EGNO's
convention (`S² = Ad K`) gives `v⁻² F`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §§3.1.4–3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem antipode_antipode_F :
    HopfAlgebra.antipode (RatFunc ℂ) (HopfAlgebra.antipode (RatFunc ℂ) 𝐅) =
      (RatFunc.X ^ 2 : RatFunc ℂ) • 𝐅 := by
  have hc : (((ratParam ℂ ^ (1 : Fin 1 → ℕ) 0) ^ (-CartanMatrix.A 1 0 0) : (RatFunc ℂ)ˣ) :
      RatFunc ℂ) = (RatFunc.X ^ 2 : RatFunc ℂ)⁻¹ := by
    simp [ratParam, CartanMatrix.A]
  have hX : (RatFunc.X ^ 2 : RatFunc ℂ) ≠ 0 := pow_ne_zero 2 RatFunc.X_ne_zero
  have h : 𝐊 * 𝐅 = (RatFunc.X ^ 2 : RatFunc ℂ)⁻¹ • (𝐅 * 𝐊) := by rw [K_mul_F, hc]
  have h' : 𝐅 * 𝐊 = (RatFunc.X ^ 2 : RatFunc ℂ) • (𝐊 * 𝐅) := by
    rw [h, smul_smul, mul_inv_cancel₀ hX, one_smul]
  rw [antipode_antipode 0, mul_assoc, h', mul_smul_comm, ← mul_assoc, Kinv_mul_K, one_mul]

/-- The rational form `U_v^rat(sl₂) = Uvrat ℂ (CartanMatrix.A 1) 1` over `ℂ(v)` is a Hopf algebra
(EGNO's `U_v^rat(sl₂)`, p. 101; Habiro–Lê's `U_q` over `ℂ(v)`).
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
abbrev hopfAlgebra_uvrat : HopfAlgebra (RatFunc ℂ) (Uvrat ℂ (CartanMatrix.A 1) 1) := inferInstance

/-- At the root of unity `q = e^{πi/3}` over `ℂ` the rank-one presentation carries the pinned
Hopf structure, so the standing category `C_q(sl₂)` of type I modules is right rigid.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §§3.1.4–3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
abbrev rightRigid_rootOfUnity :
    RightRigidCategory (CqHopf (CartanMatrix.A 1) 1 (QuantumSl2.qRootUnit 3)) := inferInstance

/-- The pin at the rational form: `UqAt.IsStandardHopf` holds for `Uvrat ℂ (CartanMatrix.A 1) 1`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §§3.1.4–3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem isStandardHopf_uvrat :
    UqAt.IsStandardHopf (CartanMatrix.A 1) (1 : Fin 1 → ℕ) (ratParam ℂ) := inferInstance

local notation "𝐭" => ((ratParam ℂ ^ (1 : Fin 1 → ℕ) 0 : (RatFunc ℂ)ˣ) : RatFunc ℂ)

/-- The parameter `t = v^{d_i}` of `sl₂` is `v`.
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem t_eq : 𝐭 = RatFunc.X := by simp [ratParam]

/-- `a_ii = 2` at `sl₂`.
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem cartan_diag : CartanMatrix.A 1 0 0 = 2 := by simp [CartanMatrix.A]

/-- `v − v⁻¹ ≠ 0` in `ℂ(v)`.
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem X_sub_inv_ne_zero : (RatFunc.X : RatFunc ℂ) - RatFunc.X⁻¹ ≠ 0 := by
  simpa [ratParam] using RankOneWeyl.ratParam_pow_sub_inv_ne_zero (k := ℂ) 1 one_ne_zero

/-- In `V_2`, the middle vector `e_1` has weight `0`: `wt = v^{2−2} = 1`.
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem wt_two_one : RankOneWeylRep.wt (RatFunc.X : RatFunc ℂ) 2 1 = 1 := by
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  simp [RankOneWeylRep.wt, hX]

/-- In `V_2`, `E e_1 = [1][2] e_0` with `[1][2] = v + v⁻¹`.
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem ecoef_two_zero :
    RankOneWeylRep.ecoef (RatFunc.X : RatFunc ℂ) 2 0 = RatFunc.X + RatFunc.X⁻¹ := by
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hs := X_sub_inv_ne_zero
  unfold RankOneWeylRep.ecoef
  rw [div_eq_iff (pow_ne_zero 2 hs)]
  simp only [zero_add, Nat.sub_zero, pow_one]
  field_simp
  ring

/-- `E e_1 = (v + v⁻¹) e_0` in `V_2`.
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Eop_two_single_one :
    RankOneWeylRep.Eop (RatFunc.X : RatFunc ℂ) 2 (Pi.single 1 1) =
      (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℂ) • Pi.single 0 1 := by
  funext j
  rw [RankOneWeylRep.Eop_apply]
  fin_cases j <;> simp [ecoef_two_zero]

/-- `F e_1 = e_2` in `V_2`.
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Fop_two_single_one :
    RankOneWeylRep.Fop (k := ℂ) 2 (Pi.single 1 1) = Pi.single 2 1 := by
  funext j
  rw [RankOneWeylRep.Fop_apply]
  fin_cases j <;> simp

/-- `K e_2 = v⁻² e_2` and `K⁻¹ e_2 = v² e_2` in `V_2` (weight `−2`).
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Kop_Kinvop_two_single_two :
    RankOneWeylRep.Kop (RatFunc.X : RatFunc ℂ) 2 (Pi.single 2 1) =
        (RatFunc.X ^ 2 : RatFunc ℂ)⁻¹ • Pi.single 2 1 ∧
      RankOneWeylRep.Kinvop (RatFunc.X : RatFunc ℂ) 2 (Pi.single 2 1) =
        (RatFunc.X ^ 2 : RatFunc ℂ) • Pi.single 2 1 := by
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  constructor <;> funext j <;>
    simp only [RankOneWeylRep.Kop_apply, RankOneWeylRep.Kinvop_apply, Pi.smul_apply,
      smul_eq_mul] <;> fin_cases j <;> simp [RankOneWeylRep.wt] <;> field_simp

/-- Through the representation: `E F e_0 = (v + v⁻¹) e_0` in `V_2` (`F e_0 = e_1`).
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem rep_two_EF :
    RankOneWeylRep.rep (CartanMatrix.A 1) (1 : Fin 1 → ℕ) 0 cartan_diag one_ne_zero 2 (𝐄 * 𝐅)
      (Pi.single 0 1) = (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℂ) • Pi.single 0 1 := by
  rw [map_mul, Module.End.mul_apply, RankOneWeylRep.rep_gen, RankOneWeylRep.rep_gen]
  simp only [RankOneWeylRep.opGen, t_eq]
  have h1 : RankOneWeylRep.Fop (k := ℂ) 2 (Pi.single 0 1) = Pi.single 1 1 := by
    funext j
    rw [RankOneWeylRep.Fop_apply]
    fin_cases j <;> simp
  rw [h1, Eop_two_single_one]

/-- `F² ∉ annE` and `F³ ∈ annE` for `V_2`: `F² e_0 = e_2 ≠ 0`, `F³ e_0 = 0`.
See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem annE_two :
    𝐅 ^ 2 ∉ RankOneWeylRep.annE (k := ℂ) (A := CartanMatrix.A 1) (d := 1) 0 cartan_diag
      one_ne_zero 2 ∧
    𝐅 ^ 3 ∈ RankOneWeylRep.annE (k := ℂ) (A := CartanMatrix.A 1) (d := 1) 0 cartan_diag
      one_ne_zero 2 := by
  constructor
  · intro h
    change RankOneWeylRep.rep _ _ 0 cartan_diag one_ne_zero 2 (𝐅 ^ 2) (Pi.single 0 1) = 0 at h
    rw [map_pow, RankOneWeylRep.rep_gen, RankOneWeylRep.opGen,
      RankOneWeylRep.Fop_pow_single_zero 2 2 (by norm_num)] at h
    have := congrFun h 2
    simp at this
  · change RankOneWeylRep.rep _ _ 0 cartan_diag one_ne_zero 2 (𝐅 ^ 3) (Pi.single 0 1) = 0
    rw [map_pow, RankOneWeylRep.rep_gen, RankOneWeylRep.opGen,
      RankOneWeylRep.Fop_pow_succ_single_zero]

end QuantumGroup.RankOneHopf.Sanity
