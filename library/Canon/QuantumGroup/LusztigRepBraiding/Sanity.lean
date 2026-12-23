/-
Tests for the data of the braiding and of the ribbon structure of `Rep_q(G)` and for the
braidings and ribbon structures of `Rep_q(G)` that belong to them.
-/
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.Lemmas.Checks.QuantumGroup.BraidingForm
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraid
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraidElt
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiBraiding
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiActionRankOne
import Canon.QuantumGroup.LusztigRepQuasiRBraiding
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidedSl2
import Canon.Lemmas.QuantumGroup.LusztigRep.ExtendBraiding
import Canon.Lemmas.QuantumGroup.VermaWeightSpace
import Canon.Lemmas.QuantumGroup.ReductiveTwoRho
import Canon.Lemmas.RootSystem.CartanAdjugate

namespace QuantumGroup

namespace RibbonDatum

universe u

open CategoryTheory MonoidalCategory TensorProduct ReductiveDatum RestrictedUq

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (D : RibbonDatum G k q)

/-- The map `q^B` is symmetric. -/
theorem bicharacter_symm (x y : Λ) : D.bicharacter x y = D.bicharacter y x := by
  rw [bicharacter, bicharacter, D.form_symm]

/-- The map `q^B` is multiplicative in the first variable. -/
theorem bicharacter_add_left (x x' y : Λ) :
    D.bicharacter (x + x') y = D.bicharacter x y * D.bicharacter x' y := by
  rw [bicharacter, bicharacter, bicharacter, map_add, AddMonoidHom.add_apply, zpow_add]

/-- The map `q^B` is multiplicative in the second variable. -/
theorem bicharacter_add_right (x y y' : Λ) :
    D.bicharacter x (y + y') = D.bicharacter x y * D.bicharacter x y' := by
  rw [bicharacter, bicharacter, bicharacter, map_add, zpow_add]

/-- `q^B (x, α_i) = q ^ (d_i ⟨x, α_i^∨⟩)` for every weight `x` and every simple root. -/
theorem bicharacter_root_right (x : Λ) (i : I) :
    D.bicharacter x (G.root i) = q ^ ((G.cartan.d i : ℤ) * G.coroot i x) := by
  rw [bicharacter, D.form_root, zpow_mul, D.qRoot_zpow, rootPairing, AddMonoidHom.smul_apply,
    smul_eq_mul]

/-- `B(α_i, α_j) = α_i · α_j`, the entry `d_i a_ij` of the symmetrised Cartan matrix, multiplied
by `d`. -/
theorem form_root_root (i j : I) :
    D.form (G.root i) (G.root j) = D.denom * ((G.cartan.d j : ℤ) * G.cartan.cartan j i) := by
  rw [D.form_root, G.rootPairing_root]

/-- `B(α_i, α_i) = α_i · α_i` is not zero: the integer `d` is not zero and the symmetrizer is
positive. -/
theorem form_root_self_ne_zero (i : I) : D.form (G.root i) (G.root i) ≠ 0 := by
  rw [form_root_root, G.cartan.cartan_diag]
  exact mul_ne_zero D.denom_ne_zero
    (mul_ne_zero (Int.natCast_ne_zero.mpr (G.cartan.d_pos i).ne') two_ne_zero)

/-- `q^B (α_i, α_j) = q ^ (α_i · α_j)`. -/
theorem bicharacter_root_root (i j : I) :
    D.bicharacter (G.root i) (G.root j) = q ^ ((G.cartan.d j : ℤ) * G.cartan.cartan j i) := by
  rw [bicharacter_root_right, G.coroot_root]

/-- The sum of the positive roots pairs to `2` with every simple coroot:
`⟨2ρ, α_j^∨⟩ = 2`. -/
theorem coroot_twoRho (G : ReductiveDatum I Λ) (j : I) : G.coroot j G.twoRho = 2 :=
  G.coroot_sum_twoRho_smul_root j

/-- `q^B (α_i, 2ρ) = q ^ (α_i · α_i)`. -/
theorem bicharacter_root_twoRho (i : I) :
    D.bicharacter (G.root i) G.twoRho = q ^ (2 * (G.cartan.d i : ℤ)) := by
  rw [bicharacter_symm, bicharacter_root_right, coroot_twoRho, mul_comm]

end General

section Existence

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k]

/-- For a semisimple group, whose simple roots span a subgroup of finite index of the weight
lattice, the form `B` is unique once `d` is fixed: two data with the same `d` have the same
form. -/
theorem form_eq_of_denom_eq {q q' : kˣ} (D : RibbonDatum G k q) (D' : RibbonDatum G k q')
    (hG : ∀ y : Λ, ∃ n : ℤ, n ≠ 0 ∧ n • y ∈ AddSubgroup.closure (Set.range G.root))
    (h : D.denom = D'.denom) : D.form = D'.form := by
  ext x y
  obtain ⟨n, hn, hy⟩ := hG y
  have key : ∀ z ∈ AddSubgroup.closure (Set.range G.root), D.form x z = D'.form x z := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rw [D.form_root, D'.form_root, h]
    | zero => rw [map_zero, map_zero]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | neg a _ ha => rw [map_neg, map_neg, ha]
  have h1 := key _ hy
  rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at h1
  exact mul_left_cancel₀ hn h1

variable (k) in
/-- A form `B` exists whenever `det(a)`, the determinant of the Cartan matrix, divides `d`: for
every connected reductive group, every nonzero multiple `d = m det(a)` and every unit `s` of `k`
there are data with this `d`, with the root `s` of `q = s ^ d` and with `φ = 0`.  The form is
`d B(x, y) = m ∑ i j, ⟨x, α_i^∨⟩ d_i adj(a)_ij ⟨y, α_j^∨⟩`. -/
theorem exists_of_det_dvd [DecidableEq I] (G : ReductiveDatum I Λ) (s : kˣ) {m : ℤ}
    (hm : m ≠ 0) :
    ∃ D : RibbonDatum G k (s ^ (m * G.cartan.cartan.det)),
      D.denom = m * G.cartan.cartan.det ∧ D.qRoot = s ∧ D.parity = 0 := by
  set A := G.cartan.cartan with hA
  set M : Matrix I I ℤ := Matrix.diagonal (fun i => (G.cartan.d i : ℤ)) * A.adjugate with hM
  have hdet : A.det ≠ 0 := G.isFiniteType.det_cartan_pos.ne'
  have hMsymm : ∀ i j, M i j = M j i := G.isFiniteType.diagonal_mul_adjugate_apply_comm
  have hMA : M * A = A.det • Matrix.diagonal (fun i => (G.cartan.d i : ℤ)) :=
    G.cartan.diagonal_mul_adjugate_mul
  let b : I → I → Λ →+ Λ →+ ℤ := fun i j =>
    ((AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ).comp (G.coroot i)).compl₂ (G.coroot j)
  have hb : ∀ i j x y, b i j x y = G.coroot i x * G.coroot j y := fun i j x y => rfl
  let f : Λ →+ Λ →+ ℤ := m • ∑ i, ∑ j, M i j • b i j
  have hf : ∀ x y, f x y = m * ∑ i, ∑ j, M i j * (G.coroot i x * G.coroot j y) := by
    intro x y
    simp only [f, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply, smul_eq_mul, hb]
  refine ⟨{ denom := m * A.det
            denom_ne_zero := mul_ne_zero hm hdet
            form := f
            form_symm := fun x y => ?_
            form_root := fun x i => ?_
            qRoot := s
            qRoot_zpow := rfl
            parity := 0
            parity_root := fun _ => rfl }, rfl, rfl, rfl⟩
  · rw [hf, hf, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hMsymm j i, mul_comm (G.coroot j x)]
  · rw [hf]
    have h1 : ∀ a, ∑ j, M a j * (G.coroot a x * G.coroot j (G.root i)) =
        G.coroot a x * (M * A) a i := by
      intro a
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [G.coroot_root]
      ring
    simp only [h1, hMA, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun a _ ha => by rw [if_neg ha, mul_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, ReductiveDatum.rootPairing,
      AddMonoidHom.smul_apply, smul_eq_mul]
    ring

end Existence

section Examples

variable (k : Type u) [CommRing k]

/-- The data of `SL₂`, whose weight lattice is `ℤ` with simple root `2`: `d = 2` and
`B(x, y) = x y / 2`, with any square root `s` of `q` and any homomorphism `φ : ℤ → ℤ/2`, the
zero one or the reduction modulo `2`. -/
theorem exists_sl2 (s : kˣ) (φ : ℤ →+ ZMod 2) :
    ∃ D : RibbonDatum sl2 k (s ^ 2),
      D.denom = 2 ∧ D.qRoot = s ∧ (∀ x y, D.form x y = x * y) ∧ D.parity = φ :=
  ⟨{  denom := 2
      denom_ne_zero := two_ne_zero
      form := AddMonoidHom.mul
      form_symm := fun x y => mul_comm x y
      form_root := fun x i => by
        change x * 2 = 2 * (((1 : ℕ) : ℤ) • x)
        rw [Nat.cast_one, one_smul, mul_comm]
      qRoot := s
      qRoot_zpow := zpow_ofNat s 2
      parity := φ
      parity_root := fun i => by
        change φ (1 + 1) = 0
        rw [map_add]
        exact CharTwo.add_self_eq_zero _ }, rfl, rfl, fun _ _ => rfl, rfl⟩

variable {k} in
/-- For `SL₂` the form is fixed by `d`: `B(x, y) = x y / 2`. -/
theorem two_mul_form_sl2 {q : kˣ} (D : RibbonDatum sl2 k q) (x y : ℤ) :
    2 * D.form x y = D.denom * (x * y) := by
  have h1 : D.form x y = x * y * D.form 1 1 := by
    have hx : D.form x = x • D.form 1 := by
      rw [← map_zsmul, smul_eq_mul, mul_one]
    have hy : D.form 1 y = y • D.form 1 1 := by
      rw [← map_zsmul, smul_eq_mul, mul_one]
    rw [hx, AddMonoidHom.smul_apply, hy, smul_eq_mul, smul_eq_mul, mul_assoc]
  have h2 : D.form 1 (1 + 1) = D.denom := by
    have h := D.form_root 1 0
    change D.form 1 (1 + 1) = D.denom * (((1 : ℕ) : ℤ) • (1 : ℤ)) at h
    rw [h, Nat.cast_one, one_smul, mul_one]
  rw [map_add] at h2
  rw [h1, ← h2]
  ring

variable {k} in
/-- For `SL₂` the integer `d` is even: `B` has values in `(1/d)ℤ` and `B(1, 1) = 1/2`. -/
theorem even_denom_sl2 {q : kˣ} (D : RibbonDatum sl2 k q) : Even D.denom := by
  have h := two_mul_form_sl2 D 1 1
  rw [mul_one, mul_one] at h
  exact ⟨D.form 1 1, by rw [← h, two_mul]⟩

/-- The data of `PGL₂`, whose weight lattice is `ℤ` with simple root `1`: `d = 1` is possible,
with `B(x, y) = 2 x y`. -/
theorem exists_pgl2 (q : kˣ) :
    ∃ D : RibbonDatum pgl2 k q,
      D.denom = 1 ∧ D.qRoot = q ∧ ∀ x y, D.form x y = 2 * (x * y) :=
  ⟨{  denom := 1
      denom_ne_zero := one_ne_zero
      form := (2 : ℤ) • AddMonoidHom.mul
      form_symm := fun x y => by
        change (2 : ℤ) • (x * y) = (2 : ℤ) • (y * x)
        rw [mul_comm]
      form_root := fun x i => by
        change (2 : ℤ) • (x * 1) = 1 * (((1 : ℕ) : ℤ) • (x • (2 : ℤ)))
        rw [Nat.cast_one, one_smul, one_mul, mul_one, smul_eq_mul, smul_eq_mul, mul_comm]
      qRoot := q
      qRoot_zpow := zpow_one q
      parity := 0
      parity_root := fun _ => rfl }, rfl, rfl, fun _ _ => rfl⟩

variable {k} in
/-- For `PGL₂` the homomorphism `φ` is zero: the simple root generates the weight lattice. -/
theorem parity_pgl2 {q : kˣ} (D : RibbonDatum pgl2 k q) : D.parity = 0 :=
  AddMonoidHom.ext_int (D.parity_root 0)

/-- The data of `SL₃`, whose weight lattice is `ℤ²` in the coordinates on the fundamental
weights: `d = 3` and `3 B(x, y) = 2 x₀ y₀ + x₀ y₁ + x₁ y₀ + 2 x₁ y₁`, three times the inverse of
the Cartan matrix, with any cube root `s` of `q` and `φ = 0`. -/
theorem exists_sl3 (s : kˣ) :
    ∃ D : RibbonDatum sl3 k (s ^ 3), D.denom = 3 ∧ D.qRoot = s ∧ D.parity = 0 ∧
      ∀ x y, D.form x y = 2 * (x 0 * y 0) + x 0 * y 1 + x 1 * y 0 + 2 * (x 1 * y 1) :=
  ⟨{  denom := 3
      denom_ne_zero := by decide
      form := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
          (fun y => 2 * (x 0 * y 0) + x 0 * y 1 + x 1 * y 0 + 2 * (x 1 * y 1))
          (fun y y' => by
            rw [Pi.add_apply, Pi.add_apply]
            ring))
        (fun x x' => AddMonoidHom.ext fun y => by
          change 2 * ((x + x') 0 * y 0) + (x + x') 0 * y 1 + (x + x') 1 * y 0 +
              2 * ((x + x') 1 * y 1) =
            2 * (x 0 * y 0) + x 0 * y 1 + x 1 * y 0 + 2 * (x 1 * y 1) +
              (2 * (x' 0 * y 0) + x' 0 * y 1 + x' 1 * y 0 + 2 * (x' 1 * y 1))
          rw [Pi.add_apply, Pi.add_apply]
          ring)
      form_symm := fun x y => by
        change 2 * (x 0 * y 0) + x 0 * y 1 + x 1 * y 0 + 2 * (x 1 * y 1) =
          2 * (y 0 * x 0) + y 0 * x 1 + y 1 * x 0 + 2 * (y 1 * x 1)
        ring
      form_root := fun x i => by
        fin_cases i
        · change 2 * (x 0 * 2) + x 0 * -1 + x 1 * 2 + 2 * (x 1 * -1) =
            3 * (((1 : ℕ) : ℤ) • x 0)
          rw [Nat.cast_one, one_smul]
          ring
        · change 2 * (x 0 * -1) + x 0 * 2 + x 1 * -1 + 2 * (x 1 * 2) =
            3 * (((1 : ℕ) : ℤ) • x 1)
          rw [Nat.cast_one, one_smul]
          ring
      qRoot := s
      qRoot_zpow := zpow_ofNat s 3
      parity := 0
      parity_root := fun _ => rfl }, rfl, rfl, rfl, fun _ _ => rfl⟩

variable {k} in
/-- For `SL₃` the integer `d` is divisible by three: `B` has values in `(1/d)ℤ` and the two
fundamental weights have `B(ϖ_0, ϖ_1) = 1/3`. -/
theorem three_dvd_denom_sl3 {q : kˣ} (D : RibbonDatum sl3 k q) : (3 : ℤ) ∣ D.denom := by
  have h0 : sl3.root 0 = (2 : ℤ) • Pi.single 0 1 - Pi.single 1 1 := by decide
  have h1 : sl3.root 1 = (2 : ℤ) • Pi.single 1 1 - Pi.single 0 1 := by decide
  have f0 := D.form_root (Pi.single 0 1) 0
  have f1 := D.form_root (Pi.single 0 1) 1
  have r0 : sl3.rootPairing 0 (Pi.single 0 1) = 1 := by decide
  have r1 : sl3.rootPairing 1 (Pi.single 0 1) = 0 := by decide
  rw [h0, map_sub, map_zsmul, smul_eq_mul, r0, mul_one] at f0
  rw [h1, map_sub, map_zsmul, smul_eq_mul, r1, mul_zero] at f1
  exact ⟨D.form (Pi.single 0 1) (Pi.single 1 1), by linarith⟩

variable {k} in
/-- For `SL₃` the homomorphism `φ` is zero: the quotient of the weight lattice by the root
lattice has order three. -/
theorem parity_sl3 {q : kˣ} (D : RibbonDatum sl3 k q) : D.parity = 0 := by
  have h0 : sl3.root 0 = (2 : ℤ) • Pi.single 0 1 - Pi.single 1 1 := by decide
  have h1 : sl3.root 1 = (2 : ℤ) • Pi.single 1 1 - Pi.single 0 1 := by decide
  have two : ∀ a : ZMod 2, (2 : ℤ) • a = 0 := by decide
  have p0 := D.parity_root 0
  have p1 := D.parity_root 1
  rw [h0, map_sub, map_zsmul, two, zero_sub, neg_eq_zero] at p0
  rw [h1, map_sub, map_zsmul, two, zero_sub, neg_eq_zero] at p1
  refine AddMonoidHom.ext fun x => ?_
  have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
    funext i
    fin_cases i
    · change x 0 = x 0 • (1 : ℤ) + x 1 • (0 : ℤ)
      rw [smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
    · change x 1 = x 0 • (0 : ℤ) + x 1 • (1 : ℤ)
      rw [smul_eq_mul, smul_eq_mul, mul_one, mul_zero, zero_add]
  rw [hx, map_add, map_zsmul, map_zsmul, p0, p1, smul_zero, smul_zero, add_zero]
  rfl

/-- The data of a torus: any nonzero `d`, any symmetric form with values in `(1/d)ℤ`, any `d`-th
root of `q` and any homomorphism `φ`. -/
theorem exists_torus {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (d : ℤ) (hd : d ≠ 0) (B : Λ →+ Λ →+ ℤ) (hB : ∀ x y, B x y = B y x) (s : kˣ)
    (φ : Λ →+ ZMod 2) :
    ∃ D : RibbonDatum (torus Λ) k (s ^ d),
      D.denom = d ∧ D.form = B ∧ D.qRoot = s ∧ D.parity = φ :=
  ⟨{  denom := d
      denom_ne_zero := hd
      form := B
      form_symm := hB
      form_root := fun _ i => i.elim0
      qRoot := s
      qRoot_zpow := rfl
      parity := φ
      parity_root := fun i => i.elim0 }, rfl, rfl, rfl, rfl⟩

end Examples

section Braiding

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (D : RibbonDatum G k q)

/-- On the tensors `a ⊗ w` of the trivial object with any object, a map with the values of the
braiding of `q^B` is the exchange of the factors. -/
theorem isBraidingAt_trivial (Y : LusztigRep G k q)
    (c : k ⊗[k] Y.V →ₗ[k] Y.V ⊗[k] k)
    (h : D.IsBraidingAt (LusztigRep.trivial G k q) Y c) (a : k) (w : Y.V) :
    c (a ⊗ₜ[k] w) = w ⊗ₜ[k] a := by
  have key : c ∘ₗ TensorProduct.mk k k Y.V a = (TensorProduct.mk k Y.V k).flip a := by
    refine Y.linearMap_ext fun y v hv => ?_
    have h1 := h 0 y a v (by
      change a ∈ singleDegree k k (0 : Λ) 0
      rw [singleDegree_self]
      exact Submodule.mem_top) hv (fun i n hn => by
      change RestrictedUq.trivialRep G.latticeDatum k q (E G.latticeDatum k q i n) a = 0
      rw [RestrictedUq.trivialRep_E, if_neg hn, LinearMap.zero_apply])
    rw [bicharacter, map_zero, AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul] at h1
    exact h1
  exact LinearMap.congr_fun key w

end Braiding

section Nondegenerate

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (D : RibbonDatum G k q)

/-- A weight that is orthogonal to all weights is killed by every simple coroot, because
`d B(x, α_i) = d d_i ⟨x, α_i^∨⟩` with `d` and `d_i` nonzero: the radical of the form `B` consists
of characters of the centre. -/
theorem coroot_eq_zero_of_form_eq_zero {x : Λ} (hx : ∀ y : Λ, D.form x y = 0) (i : I) :
    G.coroot i x = 0 := by
  have h := D.form_root x i
  rw [hx, rootPairing, AddMonoidHom.smul_apply, smul_eq_mul] at h
  have hd : ((G.cartan.d i : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (G.cartan.d_pos i).ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left D.denom_ne_zero)).resolve_left hd

/-- **For a semisimple group the form `B` is nondegenerate**: if the simple coroots separate the
weights, so that `⟨x, α_i^∨⟩ = 0` for all `i` only when `x = 0`, then only the weight `0` is
orthogonal to all weights, for all data. -/
theorem form_nondegenerate_of_coroot (hG : ∀ x : Λ, (∀ i, G.coroot i x = 0) → x = 0) :
    ∀ x : Λ, (∀ y : Λ, D.form x y = 0) → x = 0 :=
  fun x hx => hG x (D.coroot_eq_zero_of_form_eq_zero hx)

end Nondegenerate

section NondegenerateExamples

variable {k : Type u} [CommRing k] {q : kˣ}

/-- For `SL₂` the form of all data is nondegenerate. -/
theorem form_nondegenerate_sl2 (D : RibbonDatum sl2 k q) :
    ∀ x : ℤ, (∀ y : ℤ, D.form x y = 0) → x = 0 :=
  D.form_nondegenerate_of_coroot fun _ h => h 0

/-- For `PGL₂` the form of all data is nondegenerate. -/
theorem form_nondegenerate_pgl2 (D : RibbonDatum pgl2 k q) :
    ∀ x : ℤ, (∀ y : ℤ, D.form x y = 0) → x = 0 :=
  D.form_nondegenerate_of_coroot fun x h => by
    have h0 : x * 2 = 0 := h 0
    exact (mul_eq_zero.mp h0).resolve_right two_ne_zero

/-- For the simply connected group of every normalised Cartan datum of finite type the form of
all data is nondegenerate: the simple coroots are the coordinates of the weight lattice. -/
theorem form_nondegenerate_simplyConnected {I : Type*} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (hN : C.IsNormalized)
    (D : RibbonDatum (simplyConnected C hC hN) k q) :
    ∀ x : I → ℤ, (∀ y : I → ℤ, D.form x y = 0) → x = 0 :=
  D.form_nondegenerate_of_coroot fun _ h => funext h

/-- For a torus with the zero form, a map has the values of the braiding of `q^B` exactly when it
is the exchange of the factors. -/
theorem isBraidingAt_torus_iff_of_form_eq_zero {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (D : RibbonDatum (torus Λ) k q) (hB : D.form = 0)
    (X Y : LusztigRep (torus Λ) k q) (c : X.V ⊗[k] Y.V →ₗ[k] Y.V ⊗[k] X.V) :
    D.IsBraidingAt X Y c ↔ c = (TensorProduct.comm k X.V Y.V).toLinearMap := by
  have hb : ∀ x y : Λ, ((D.bicharacter x y : kˣ) : k) = 1 := fun x y => by
    rw [bicharacter, hB, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, zpow_zero,
      Units.val_one]
  constructor
  · intro h
    refine TensorProduct.ext (X.linearMap_ext fun x v hv => Y.linearMap_ext fun y w hw => ?_)
    have h1 := h x y v w hv hw (fun i => i.elim0)
    rw [hb, one_smul] at h1
    exact h1
  · rintro rfl x y v w - - -
    rw [hb, one_smul]
    rfl

end NondegenerateExamples

section SimpleRoots

/-- **For a semisimple group the values of the form on the pairs of simple roots suffice.**  If
every weight has a nonzero multiple in the span of the simple roots, the data are a nonzero integer
`d`, a symmetric form `B` with values in `(1/d)ℤ` and with `B(α_j, α_i) = α_i · α_j`, a `d`-th root
of `q` and a homomorphism `φ` that vanishes on the simple roots. -/
theorem exists_iff_of_semisimple {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k]
    {q : kˣ} (hG : ∀ x : Λ, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ AddSubgroup.closure (Set.range G.root))
    {d : ℤ} {B : Λ →+ Λ →+ ℤ} {s : kˣ} {φ : Λ →+ ZMod 2} :
    (∃ D : RibbonDatum G k q, D.denom = d ∧ D.form = B ∧ D.qRoot = s ∧ D.parity = φ) ↔
      d ≠ 0 ∧ (∀ x y, B x y = B y x) ∧
        (∀ i j, B (G.root j) (G.root i) = d * G.cartan.pairing i j) ∧ s ^ d = q ∧
          ∀ i, φ (G.root i) = 0 := by
  constructor
  · rintro ⟨D, rfl, rfl, rfl, rfl⟩
    exact ⟨D.denom_ne_zero, D.form_symm, fun i j => D.form_root_root j i, D.qRoot_zpow,
      D.parity_root⟩
  · rintro ⟨hd, hs, hB, hq, hφ⟩
    exact ⟨⟨d, hd, B, hs, Checks.BraidingForm.apply_root_of_semisimple hG B d hB, s, hq, φ, hφ⟩,
      rfl, rfl, rfl, rfl⟩

/-- **For `GL₂`, which is not semisimple, they do not suffice**, and such a form gives no braiding.
There is a symmetric form `B` on the weights, with `B(α, α) = α · α` on the simple root, which is
the form of no data.  Over every field with `q ^ 2 ≠ 1` there are objects `X` and `Y` for which no
morphism `X ⊗ Y ⟶ Y ⊗ X` sends `v ⊗ w` to `q ^ B(x, y) • w ⊗ v` for all `v` of degree `x` killed by
the divided powers `E^(n)` and all `w` of degree `y`. -/
theorem exists_form_ne_gl2 :
    ∃ B : ℤ × ℤ →+ ℤ × ℤ →+ ℤ, (∀ x y, B x y = B y x) ∧
      (∀ i j, B (gl2.root j) (gl2.root i) = gl2.cartan.pairing i j) ∧
      ∀ (k : Type u) [Field k] (q : kˣ), (∀ D : RibbonDatum gl2 k q, D.form ≠ B) ∧
        (q ^ 2 ≠ 1 → ∃ X Y : LusztigRep gl2 k q, ¬ ∃ c : X ⊗ Y ⟶ Y ⊗ X,
          ∀ (x y : ℤ × ℤ) (v : X.V) (w : Y.V), v ∈ X.weight x → w ∈ Y.weight y →
            (∀ i n, n ≠ 0 → X.ρ (E gl2.latticeDatum k q i n) v = 0) →
              c.1 (v ⊗ₜ[k] w) = ((q ^ B x y : kˣ) : k) • w ⊗ₜ[k] v) := by
  obtain ⟨B, hs, hB, h1, h⟩ := Checks.BraidingForm.exists_form_gl2
  refine ⟨B, hs, hB, fun k _ q => ⟨fun D hD => (h1 0).2 ?_, fun hq => ?_⟩⟩
  · rw [← hD, D.form_root, rootPairing, AddMonoidHom.smul_apply, (h1 0).1, smul_zero, mul_zero]
  · obtain ⟨X, Y, hXY⟩ := h k q hq
    exact ⟨X, Y, fun ⟨c, hc⟩ => hXY ⟨c, fun x y v w hv hw => hc x y v w hv.1 hw hv.2⟩⟩

end SimpleRoots

section VectorBraiding

variable {k : Type u} [CommRing k] {q : kˣ} (D : RibbonDatum sl2 k q)

/-- For `SL₂`, `B(x, y) = x y B(1, 1)`. -/
theorem form_sl2 (x y : ℤ) : D.form x y = x * y * D.form 1 1 := by
  have hx : D.form x = x • D.form 1 := by
    rw [← map_zsmul, smul_eq_mul, mul_one]
  have hy : D.form 1 y = y • D.form 1 1 := by
    rw [← map_zsmul, smul_eq_mul, mul_one]
  rw [hx, AddMonoidHom.smul_apply, hy, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- For `SL₂`, `q^B (x, y) = σ ^ (x y)` with `σ = q^B (1, 1)`. -/
theorem bicharacter_sl2 (x y : ℤ) : D.bicharacter x y = D.bicharacter 1 1 ^ (x * y) := by
  rw [bicharacter, bicharacter, form_sl2, ← zpow_mul, mul_comm]

/-- For `SL₂`, `σ = q^B (1, 1)` is a square root of `q`: the image of `q ^ (1/2)`. -/
theorem bicharacter_one_one_sq : D.bicharacter 1 1 ^ 2 = q := by
  have h := bicharacter_root_right D 1 0
  change D.bicharacter 1 (1 + 1) = q ^ (((1 : ℕ) : ℤ) * (1 : ℤ)) at h
  rw [bicharacter_add_right, Nat.cast_one, one_mul, zpow_one] at h
  rw [sq, h]

/-- The R-matrix of `SL₂` on the tensor square of the vector representation, followed by the
exchange of the factors, has the values of the braiding of `q^B`. -/
theorem isBraidingAt_vectorBraid :
    D.IsBraidingAt (LusztigRep.sl2Vector k q) (LusztigRep.sl2Vector k q)
      (LusztigRep.vectorBraid k (D.bicharacter 1 1)) := fun x y v w hv hw hE => by
  rw [bicharacter_sl2 D x y]
  exact LusztigRep.vectorBraid_tmul q _ 0 hv hw (hE 0 1 one_ne_zero)

/-- A morphism of the tensor square of the vector representation of `SL₂` with the values of the
braiding of `q^B` is the R-matrix followed by the exchange of the factors: on this object the
values on highest weight vectors fix the braiding. -/
theorem eq_vectorBraid_of_isBraidingAt
    (c : LusztigRep.sl2Vector k q ⊗ LusztigRep.sl2Vector k q ⟶
      LusztigRep.sl2Vector k q ⊗ LusztigRep.sl2Vector k q)
    (h : D.IsBraidingAt (LusztigRep.sl2Vector k q) (LusztigRep.sl2Vector k q) c.1) :
    c.1 = LusztigRep.vectorBraid k (D.bicharacter 1 1) := by
  have hE : ∀ (i : Fin 1) (n : ℕ), n ≠ 0 →
      (LusztigRep.sl2Vector k q).ρ (E sl2.latticeDatum k q i n) (Pi.single 0 1) = 0 :=
    fun i n hn => LusztigRep.sl2Vector_E_single_zero k q i hn
  have h00 := h 1 1 (Pi.single 0 1) (Pi.single 0 1)
    (LusztigRep.sl2Vector_single_zero_mem k q 1) (LusztigRep.sl2Vector_single_zero_mem k q 1) hE
  have h01 := h 1 (-1) (Pi.single 0 1) (Pi.single 1 1)
    (LusztigRep.sl2Vector_single_zero_mem k q 1) (LusztigRep.sl2Vector_single_one_mem k q 1) hE
  rw [bicharacter_sl2 D 1 (-1), mul_neg, mul_one, zpow_neg, zpow_one] at h01
  exact LusztigRep.eq_vectorBraid (bicharacter_one_one_sq D) c h00 h01

/-- The exchange of the factors on the tensor square of the vector representation of `SL₂` does
not have the values of the braiding of `q^B`, unless the image `σ` of `q ^ (1/2)` is `1`. -/
theorem bicharacter_eq_one_of_isBraidingAt_comm
    (h : D.IsBraidingAt (LusztigRep.sl2Vector k q) (LusztigRep.sl2Vector k q)
      (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap) :
    ((D.bicharacter 1 1 : kˣ) : k) = 1 := by
  have h00 := h 1 1 (Pi.single 0 1) (Pi.single 0 1)
    (LusztigRep.sl2Vector_single_zero_mem k q 1) (LusztigRep.sl2Vector_single_zero_mem k q 1)
    (fun i n hn => LusztigRep.sl2Vector_E_single_zero k q i hn)
  rw [LinearEquiv.coe_coe, TensorProduct.comm_tmul] at h00
  exact (LusztigRep.smul_tmul_single_zero_injective k ((one_smul k _).trans h00)).symm

end VectorBraiding

section VectorTwist

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- On the trivial object a map with the values of the ribbon structure of `φ` is the
identity. -/
theorem isTwistAt_trivial (D : RibbonDatum G k q) (t : k →ₗ[k] k)
    (h : D.IsTwistAt (LusztigRep.trivial G k q) t) : t = LinearMap.id := by
  refine LinearMap.ext fun a => ?_
  have e : ((-1) ^ (D.parity 0).val * D.bicharacter 0 (0 + G.twoRho) : kˣ) = 1 := by
    rw [bicharacter, map_zero D.form, AddMonoidHom.zero_apply, zpow_zero, mul_one, map_zero,
      ZMod.val_zero, pow_zero]
  have h1 : t a = (((-1) ^ (D.parity 0).val * D.bicharacter 0 (0 + G.twoRho) : kˣ) : k) • a :=
    h 0 a (by
      change a ∈ singleDegree k k (0 : Λ) 0
      rw [singleDegree_self]
      exact Submodule.mem_top) (fun i n hn => by
      change RestrictedUq.trivialRep G.latticeDatum k q (E G.latticeDatum k q i n) a = 0
      rw [RestrictedUq.trivialRep_E, if_neg hn, LinearMap.zero_apply])
  rw [e, Units.val_one, one_smul] at h1
  exact h1

/-- For `SL₂` the sum of the positive roots is the simple root, the weight `2`. -/
theorem twoRho_sl2 : sl2.twoRho = 2 :=
  sl2_sum_twoRho_smul_root

variable (D : RibbonDatum sl2 k q)

/-- On the vector representation of `SL₂` the multiplication by `(-1) ^ φ(1) * σ ^ 3`, where
`σ = q^B (1, 1)` is the image of `q ^ (1/2)`, has the values of the ribbon structure of `φ`. -/
theorem isTwistAt_sl2Vector :
    D.IsTwistAt (LusztigRep.sl2Vector k q)
      ((((-1) ^ (D.parity 1).val * D.bicharacter 1 1 ^ 3 : kˣ) : k) • LinearMap.id) :=
  fun x v hv hE => by
  have hv0 := LusztigRep.sl2Vector_eq_smul_single_zero 0 (hE 0 1 one_ne_zero)
  by_cases hx : x = 1
  · rw [hx, twoRho_sl2, bicharacter_sl2 D 1 (1 + 2)]
    rfl
  · rw [hv0, (LusztigRep.sl2Vector_mem_weight_iff.mp hv).1 hx, zero_smul, map_zero, smul_zero]

/-- An endomorphism of the vector representation of `SL₂` with the values of the ribbon structure
of `φ` is the multiplication by `(-1) ^ φ(1) * σ ^ 3`. -/
theorem eq_smul_id_of_isTwistAt (t : LusztigRep.sl2Vector k q ⟶ LusztigRep.sl2Vector k q)
    (h : D.IsTwistAt (LusztigRep.sl2Vector k q) t.1) :
    t.1 = (((-1) ^ (D.parity 1).val * D.bicharacter 1 1 ^ 3 : kˣ) : k) • LinearMap.id := by
  refine LusztigRep.sl2Vector_hom_eq_smul_id t _ ?_
  have h1 := h 1 (Pi.single 0 1) (LusztigRep.sl2Vector_single_zero_mem k q 1)
    (fun i n hn => LusztigRep.sl2Vector_E_single_zero k q i hn)
  rw [twoRho_sl2, bicharacter_sl2 D 1 (1 + 2)] at h1
  exact h1

end VectorTwist

section TwistValues

variable (k : Type u) [CommRing k]

/-- For `SL₂` with `d = 2`, a square root `s` of `q` and `φ = 0`, the multiplication by
`s ^ 3 = q ^ (3/2)` on the vector representation has the values of the ribbon structure. -/
theorem exists_isTwistAt_sl2Vector (s : kˣ) :
    ∃ D : RibbonDatum sl2 k (s ^ 2), D.denom = 2 ∧ D.qRoot = s ∧ D.parity = 0 ∧
      D.IsTwistAt (LusztigRep.sl2Vector k (s ^ 2)) (((s : k) ^ 3) • LinearMap.id) := by
  obtain ⟨D, hd, hs, hf, hp⟩ := exists_sl2 k s 0
  refine ⟨D, hd, hs, hp, ?_⟩
  have h := isTwistAt_sl2Vector D
  have e : ((-1) ^ (D.parity 1).val * D.bicharacter 1 1 ^ 3 : kˣ) = s ^ 3 := by
    rw [hp, AddMonoidHom.zero_apply, ZMod.val_zero, pow_zero, one_mul, bicharacter, hs, hf,
      mul_one, zpow_one]
  rwa [e, Units.val_pow_eq_pow_val] at h

/-- For `SL₂` with `d = 2`, a square root `s` of `q` and the nonzero `φ`, the reduction modulo
`2`, the multiplication by `-s ^ 3 = -q ^ (3/2)` on the vector representation has the values of
the ribbon structure. -/
theorem exists_isTwistAt_sl2Vector_neg (s : kˣ) :
    ∃ D : RibbonDatum sl2 k (s ^ 2), D.denom = 2 ∧ D.qRoot = s ∧ D.parity 1 = 1 ∧
      D.IsTwistAt (LusztigRep.sl2Vector k (s ^ 2)) ((-(s : k) ^ 3) • LinearMap.id) := by
  obtain ⟨D, hd, hs, hf, hp⟩ := exists_sl2 k s (Int.castAddHom (ZMod 2))
  have hp1 : D.parity 1 = 1 := by
    rw [hp]
    exact Int.cast_one
  refine ⟨D, hd, hs, hp1, ?_⟩
  have h := isTwistAt_sl2Vector D
  have e : (((-1) ^ (D.parity 1).val * D.bicharacter 1 1 ^ 3 : kˣ) : k) = -(s : k) ^ 3 := by
    rw [hp1, bicharacter, hs, hf, mul_one, zpow_one, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    change (-1 : k) ^ 1 * (s : k) ^ 3 = _
    rw [pow_one, neg_one_mul]
  rwa [e] at h

end TwistValues

end RibbonDatum

namespace FreeLusztigRep

universe u

open CategoryTheory MonoidalCategory TensorProduct ReductiveDatum RestrictedUq

section Unit

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (D : RibbonDatum G k q) [BraidedCategory (FreeLusztigRep G k q)]

/-- The braiding of `q^B` of the unit object with any object is the exchange of the factors. -/
theorem IsRMatrixBraiding.braiding_unit (h : IsRMatrixBraiding D) (Y : FreeLusztigRep G k q)
    (a : k) (w : Y.obj.V) :
    (β_ (𝟙_ (FreeLusztigRep G k q)) Y).hom.hom.1 (a ⊗ₜ[k] w) = w ⊗ₜ[k] a :=
  D.isBraidingAt_trivial Y.obj _ (h (𝟙_ (FreeLusztigRep G k q)) Y) a w

variable [RightRigidCategory (FreeLusztigRep G k q)] (θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 _)

/-- The ribbon structure of `φ` is a twist: `θ_(X ⊗ Y) = (θ_X ⊗ θ_Y) ∘ c_(Y,X) ∘ c_(X,Y)`. -/
theorem IsRibbonTwist.isTwist (h : IsRibbonTwist D θ) : TensorCat.IsTwist θ :=
  h.1.1

/-- The ribbon structure of `φ` is the identity on the unit object. -/
theorem IsRibbonTwist.app_unit (h : IsRibbonTwist D θ) :
    (θ.hom.app (𝟙_ (FreeLusztigRep G k q))).hom.1 = LinearMap.id :=
  D.isTwistAt_trivial _ (h.2 (𝟙_ (FreeLusztigRep G k q)))

end Unit

section Vector

variable {k : Type u} [CommRing k] {q : kˣ} (D : RibbonDatum sl2 k q)
  [BraidedCategory (FreeLusztigRep sl2 k q)]

/-- For `SL₂` the braiding of `q^B` on the tensor square of the vector representation is the
R-matrix followed by the exchange of the factors. -/
theorem IsRMatrixBraiding.braiding_sl2Vector (h : IsRMatrixBraiding D) :
    (β_ (sl2Vect k q) (sl2Vect k q)).hom.hom.1 =
      LusztigRep.vectorBraid k (D.bicharacter 1 1) :=
  D.eq_vectorBraid_of_isBraidingAt _ (h (sl2Vect k q) (sl2Vect k q))

/-- **Example 1.19 of the source**: for `SL₂` the braiding of `q^B` on the tensor square of the
vector representation, with basis `v₊ = e_0`, `v₋ = e_1`, is the R-matrix
`σ⁻¹ (q, 0, 0, 0; 0, 1, 0, 0; 0, q - q⁻¹, 1, 0; 0, 0, 0, q)` in the basis `v₋ ⊗ v₋`, `v₋ ⊗ v₊`,
`v₊ ⊗ v₋`, `v₊ ⊗ v₊`, followed by the exchange of the factors; here `σ = q^B (1, 1)` is the
image of `q ^ (1/2)`. -/
theorem IsRMatrixBraiding.braiding_sl2Vector_tmul (h : IsRMatrixBraiding D) :
    (β_ (sl2Vect k q) (sl2Vect k q)).hom.hom.1
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((((D.bicharacter 1 1)⁻¹ : kˣ) : k) * (q : k)) •
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) ∧
    (β_ (sl2Vect k q) (sl2Vect k q)).hom.hom.1
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (((D.bicharacter 1 1)⁻¹ : kˣ) : k) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) +
          ((q : k) - ((q⁻¹ : kˣ) : k)) •
            (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) ∧
    (β_ (sl2Vect k q) (sl2Vect k q)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (((D.bicharacter 1 1)⁻¹ : kˣ) : k) •
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) ∧
    (β_ (sl2Vect k q) (sl2Vect k q)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((((D.bicharacter 1 1)⁻¹ : kˣ) : k) * (q : k)) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) := by
  have hb := IsRMatrixBraiding.braiding_sl2Vector D h
  have hσ := D.bicharacter_one_one_sq
  have hq : (q : k) = ((D.bicharacter 1 1 : kˣ) : k) ^ 2 := by
    rw [← Units.val_pow_eq_pow_val, hσ]
  have e : (((D.bicharacter 1 1)⁻¹ : kˣ) : k) * (q : k) = ((D.bicharacter 1 1 : kˣ) : k) := by
    rw [hq, sq, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]
    exact (LinearMap.congr_fun hb _).trans (LusztigRep.vectorBraid_one_one k _)
  · refine (LinearMap.congr_fun hb _).trans ((LusztigRep.vectorBraid_one_zero k _).trans ?_)
    rw [hσ]
  · exact (LinearMap.congr_fun hb _).trans (LusztigRep.vectorBraid_zero_one k _)
  · rw [e]
    exact (LinearMap.congr_fun hb _).trans (LusztigRep.vectorBraid_zero_zero k _)

/-- For `SL₂` a braiding is the braiding of `q^B` for at most one value of
`σ = q^B (1, 1)`: the braiding determines the image of `q ^ (1/2)`. -/
theorem IsRMatrixBraiding.bicharacter_eq (D' : RibbonDatum sl2 k q)
    (h : IsRMatrixBraiding D) (h' : IsRMatrixBraiding D') :
    D.bicharacter 1 1 = D'.bicharacter 1 1 :=
  LusztigRep.vectorBraid_injective k
    ((IsRMatrixBraiding.braiding_sl2Vector D h).symm.trans
      (IsRMatrixBraiding.braiding_sl2Vector D' h'))

variable [RightRigidCategory (FreeLusztigRep sl2 k q)] (θ : 𝟭 (FreeLusztigRep sl2 k q) ≅ 𝟭 _)

/-- For `SL₂` the ribbon structure of `φ` multiplies the vector representation by
`(-1) ^ φ(1) * σ ^ 3`, where `σ` is the image of `q ^ (1/2)`: by `q ^ (3/2)` for `φ = 0` and by
`-q ^ (3/2)` for the nonzero `φ`. -/
theorem IsRibbonTwist.app_sl2Vector (h : IsRibbonTwist D θ) :
    (θ.hom.app (sl2Vect k q)).hom.1 =
      (((-1) ^ (D.parity 1).val * D.bicharacter 1 1 ^ 3 : kˣ) : k) • LinearMap.id :=
  D.eq_smul_id_of_isTwistAt _ (h.2 (sl2Vect k q))

/-- For `SL₂` the ribbon structure of `φ`, for the braiding of `q^B`, multiplies the highest
weight vector `v₊ ⊗ v₊` of the tensor square of the vector representation by
`σ ^ 8 = q ^ 4`: the twist of the module of highest weight `2`. -/
theorem IsRibbonTwist.app_tensor_sl2Vector (hβ : IsRMatrixBraiding D) (h : IsRibbonTwist D θ) :
    (θ.hom.app (sl2Vect k q ⊗ sl2Vect k q)).hom.1
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((D.bicharacter 1 1 ^ 8 : kˣ) : k) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) := by
  have hb : (β_ (sl2Vect k q) (sl2Vect k q)).hom.hom.1
      ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((D.bicharacter 1 1 : kˣ) : k) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) :=
    (LinearMap.congr_fun (IsRMatrixBraiding.braiding_sl2Vector D hβ) _).trans
      (LusztigRep.vectorBraid_zero_zero k _)
  have ht := IsRibbonTwist.app_sl2Vector D θ h
  have hbal := congrArg (fun f => f.hom.1
    ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)))
    (h.1.1 (sl2Vect k q) (sl2Vect k q))
  refine hbal.trans ?_
  change TensorProduct.map (θ.hom.app (sl2Vect k q)).hom.1 (θ.hom.app (sl2Vect k q)).hom.1
    ((β_ (sl2Vect k q) (sl2Vect k q)).hom.hom.1
      ((β_ (sl2Vect k q) (sl2Vect k q)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)))) = _
  have ha : ((-1) ^ (D.parity 1).val * D.bicharacter 1 1 ^ 3 : kˣ) *
      ((-1) ^ (D.parity 1).val * D.bicharacter 1 1 ^ 3) = D.bicharacter 1 1 ^ 6 := by
    rw [mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, ← pow_add]
  have h2 : (β_ (sl2Vect k q) (sl2Vect k q)).hom.hom.1
      ((β_ (sl2Vect k q) (sl2Vect k q)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k))) =
      (((D.bicharacter 1 1 : kˣ) : k) * ((D.bicharacter 1 1 : kˣ) : k)) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) :=
    (congrArg _ hb).trans ((map_smul _ _ _).trans ((congrArg _ hb).trans (smul_smul _ _ _)))
  have e8 : D.bicharacter 1 1 * D.bicharacter 1 1 * D.bicharacter 1 1 ^ 6 =
      D.bicharacter 1 1 ^ 8 := by
    rw [← sq, ← pow_add]
  have hm : TensorProduct.map
      ((((-1) ^ (D.parity 1).val * D.bicharacter 1 1 ^ 3 : kˣ) : k) •
        (LinearMap.id : (Fin 2 → k) →ₗ[k] (Fin 2 → k)))
      ((((-1) ^ (D.parity 1).val * D.bicharacter 1 1 ^ 3 : kˣ) : k) •
        (LinearMap.id : (Fin 2 → k) →ₗ[k] (Fin 2 → k)))
      ((((D.bicharacter 1 1 : kˣ) : k) * ((D.bicharacter 1 1 : kˣ) : k)) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k))) =
      ((D.bicharacter 1 1 ^ 8 : kˣ) : k) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) := by
    rw [map_smul, TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.id_apply,
      TensorProduct.smul_tmul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
      ← Units.val_mul, ha, e8]
  exact (congrArg _ h2).trans
    ((congrArg (fun t : (Fin 2 → k) →ₗ[k] (Fin 2 → k) => TensorProduct.map t t
      ((((D.bicharacter 1 1 : kˣ) : k) * ((D.bicharacter 1 1 : kˣ) : k)) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)))) ht).trans hm)

end Vector

/-- For a torus a ribbon twist of the data multiplies every vector of degree `x` by
`(-1) ^ φ(x) * q^B (x, x)`. -/
theorem IsRibbonTwist.app_torus {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {k : Type u} [CommRing k] {q : kˣ} {D : RibbonDatum (torus Λ) k q}
    [BraidedCategory (FreeLusztigRep (torus Λ) k q)]
    [RightRigidCategory (FreeLusztigRep (torus Λ) k q)]
    {θ : 𝟭 (FreeLusztigRep (torus Λ) k q) ≅ 𝟭 _}
    (h : IsRibbonTwist D θ) (X : FreeLusztigRep (torus Λ) k q) {x : Λ} {v : X.obj.V}
    (hv : v ∈ X.obj.weight x) :
    (θ.hom.app X).hom.1 v = (((-1) ^ (D.parity x).val * D.bicharacter x x : kˣ) : k) • v := by
  have h' := h.2 X x v hv (fun i => i.elim0)
  have h0 : (torus Λ).twoRho = 0 := Fintype.sum_empty _
  rwa [h0, add_zero] at h'

section Lusztig

open CategoryTheory MonoidalCategory TensorProduct ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- For every commutative ring and every unit there is exactly one quasi-R-matrix, so that the
formula of `IsLusztigBraiding` is about exactly one family. -/
theorem existsUnique_quasiR :
    ∃! Θ, RestrictedUq.IsQuasiRMatrix G.cartan k q Θ := by
  classical
  obtain ⟨Θ, hΘ⟩ := RestrictedUq.exists_isQuasiRMatrix (B := k) (ζ := q) G.isFiniteType
  exact ⟨Θ, hΘ, fun Θ' hΘ' => hΘ'.eq G.isFiniteType hΘ⟩

/-- Over every ring the sum over `ν` in the formula of the braiding has only finitely many terms
that are not zero on the objects that are free of finite rank. -/
theorem finite_flipAction (X Y : FreeLusztigRep G k q)
    {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
      RestrictedUq (RootDatum.rootLattice G.cartan) k q}
    (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ) :
    {ν | LusztigRep.flipAction X.obj Y.obj (Θ ν) ≠ 0}.Finite :=
  finite_setOf_flipAction_ne_zero X Y hΘ

/-- Over a field in which `q` is not a root of unity the sum over `ν` in the formula of the
braiding has only finitely many terms that are not zero, on every vector of all objects. -/
theorem finite_flipAction_apply {k : Type u} [Field k] {q : kˣ}
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (X Y : LusztigRep G k q) (t : X.V ⊗[k] Y.V)
    {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
      RestrictedUq (RootDatum.rootLattice G.cartan) k q}
    (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ) :
    {ν | LusztigRep.flipAction X Y (Θ ν) t ≠ 0}.Finite :=
  LusztigRep.finite_setOf_flipAction_apply_ne_zero hq hΘ t

/-- The factor in `U⁺` acts on the first module: `F_i ⊗ E_i` kills `v ⊗ w` when `E_i v = 0`. -/
theorem flipAction_F_tmul_E_eq_zero (X Y : LusztigRep G k q) (i : I) (v : X.V)
    (w : Y.V) (hv : X.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) :
    LusztigRep.flipAction X Y (RestrictedUq.F (RootDatum.rootLattice G.cartan) k q i 1 ⊗ₜ[k]
      RestrictedUq.E (RootDatum.rootLattice G.cartan) k q i 1) (v ⊗ₜ[k] w) = 0 := by
  rw [LusztigRep.flipAction_tmul, TensorProduct.map_tmul, RestrictedUq.ofRootLattice_E, hv,
    TensorProduct.zero_tmul]

/-- In the formula of Lusztig's braiding of `q^B` the term `F_i ⊗ E_i` of the quasi-R-matrix gives
nothing on `v ⊗ w` when `E_i v = 0`. -/
theorem lusztigBraidingTerm_eq_zero (D : RibbonDatum G k q) (X Y : LusztigRep G k q) (i : I)
    (x y : Λ) (v : X.V) (w : Y.V) (hv : X.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) :
    (((D.bicharacter x y)⁻¹ : kˣ) : k) • LusztigRep.flipAction X Y
      (RestrictedUq.F (RootDatum.rootLattice G.cartan) k q i 1 ⊗ₜ[k]
        RestrictedUq.E (RootDatum.rootLattice G.cartan) k q i 1) (v ⊗ₜ[k] w) = 0 := by
  rw [flipAction_F_tmul_E_eq_zero X Y i v w hv, smul_zero]

/-- For every braiding there is exactly one automorphism of the identity functor that is the one
of `φ`: the twist made from the pivotal structure `(-1) ^ φ K_2ρ` and the Drinfeld morphism. -/
theorem existsUnique_isDrinfeldTwist (D : RibbonDatum G k q)
    [BraidedCategory (FreeLusztigRep G k q)] :
    ∃! θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 _, IsDrinfeldTwist D θ :=
  ⟨twist D.parity D.parity_root, isDrinfeldTwist_twist D, fun _ h => h.eq_twist⟩

/-- Over a domain with `2 ≠ 0` in which `q` is not a root of unity, Lusztig's braiding is the
one with the values `q^B (x, y)` on highest weight vectors. -/
theorem isLusztigBraiding_iff_of_isDomain [IsDomain k] (h2 : (2 : k) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (D : RibbonDatum G k q)
    [BraidedCategory (FreeLusztigRep G k q)] :
    IsLusztigBraiding D ↔ IsRMatrixBraiding D :=
  ⟨fun h => h.isRMatrixBraiding, fun h => h.isLusztigBraiding h2 hq⟩

/-- Over a domain with `2 ≠ 0` in which `q` is not a root of unity there is a braiding of the
representations of `SL₂` of finite rank given by Lusztig's formula. -/
theorem exists_isLusztigBraidingInvAt_sl2 [IsDomain k] (h2 : (2 : k) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (D : RibbonDatum sl2 k q) :
    ∃ C : BraidedCategory (FreeLusztigRep sl2 k q), letI := C;
      ∃ Θ, RestrictedUq.IsQuasiRMatrix sl2.cartan k q Θ ∧ ∀ X Y : FreeLusztigRep sl2 k q,
        LusztigRep.IsLusztigBraidingInvAt D Θ X.obj Y.obj (β_ X Y).inv.hom.1 :=
  ⟨braidedCategory hq (ReductiveDatum.isBraidingForm_zpow D.qRoot_zpow D.form_root D.form_symm),
    letI := braidedCategory hq
      (ReductiveDatum.isBraidingForm_zpow D.qRoot_zpow D.form_root D.form_symm)
    IsRMatrixBraiding.isLusztigBraiding h2 hq fun X Y _ _ _ _ hv hw hE =>
      braidedCategory_hom_tmul_zpow_of_forall_E_eq_zero hq D.qRoot_zpow D.form_symm D.form_root
        X Y hv (fun i => hE i 1 one_ne_zero) hw⟩

/-- In rank one the inverse of Lusztig's braiding is the braiding by the product formula of the
quasi-R-matrix, `LusztigRep.quasiRBraiding`, read in this tensor product, that is conjugated by
the exchange of the factors. -/
theorem IsLusztigBraiding.inv_eq_comm_quasiRBraiding [Unique I] {D : RibbonDatum G k q}
    [BraidedCategory (FreeLusztigRep G k q)] (h : IsLusztigBraiding D)
    (X Y : FreeLusztigRep G k q) :
    (β_ X Y).inv.hom.1 =
      (TensorProduct.comm k Y.obj.V X.obj.V).toLinearMap ∘ₗ
        LusztigRep.quasiRBraiding D Y.obj X.obj [default] ∘ₗ
          (TensorProduct.comm k Y.obj.V X.obj.V).toLinearMap := by
  have : Module.Finite k X.obj.V := X.property.1
  have : Module.Finite k Y.obj.V := Y.property.1
  obtain ⟨Θ, hΘ, h⟩ := h
  refine TensorProduct.ext (Y.obj.linearMap_ext fun y w hw => X.obj.linearMap_ext
    fun x v hv => ?_)
  change (β_ X Y).inv.hom.1 (w ⊗ₜ[k] v) = TensorProduct.comm k Y.obj.V X.obj.V
    (LusztigRep.quasiR Y.obj X.obj [default] (LusztigRep.bidegreeScale Y.obj X.obj
      (fun μ ν => (((D.bicharacter μ ν)⁻¹ : kˣ) : k)) (w ⊗ₜ[k] v)))
  refine (h X Y x y v w hv hw).trans ?_
  rw [← finsum_flipAction_apply X Y hΘ,
    finsum_flipAction_eq_comm_quasiR X Y hΘ, LusztigRep.bidegreeScale_tmul _ hw hv, map_smul,
    map_smul, RibbonDatum.bicharacter_symm D y x]
  rfl

variable {D : RibbonDatum sl2 k q}

/-- For `SL₂` the quasi-R-matrix sends `v₋ ⊗ v₊` to `v₋ ⊗ v₊ - (q - q⁻¹) v₊ ⊗ v₋`. -/
theorem finsum_flipAction_sl2Vect
    {Θ : (Fin 1 →₀ ℤ) → RestrictedUq (RootDatum.rootLattice sl2.cartan) k q ⊗[k]
      RestrictedUq (RootDatum.rootLattice sl2.cartan) k q}
    (hΘ : RestrictedUq.IsQuasiRMatrix sl2.cartan k q Θ) :
    ∑ᶠ ν, LusztigRep.flipAction (sl2Vect k q).obj (sl2Vect k q).obj (Θ ν)
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k) -
        ((q : k) - ((q⁻¹ : kˣ) : k)) •
          (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) := by
  rw [← finsum_flipAction_apply _ _ hΘ, finsum_flipAction_eq_sum _ _ hΘ,
    finsum_eq_sum_of_support_subset _ (s := Finset.range 2) fun n hn => by
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra h
      refine hn ?_
      have hE : (sl2Vect k q).obj.ρ (RestrictedUq.E sl2.latticeDatum k q default n) = 0 :=
        LusztigRep.sl2Vector_rho_E_of_two_le k q (not_lt.mp h)
      simp only
      rw [hE, TensorProduct.map_zero_left, smul_zero],
    Finset.sum_range_succ, Finset.sum_range_one]
  change quasiRTermCoeff (q ^ 1) 0 •
      ((LusztigRep.sl2Vector k q).ρ (RestrictedUq.E sl2.latticeDatum k q 0 0) (Pi.single 1 1) ⊗ₜ[k]
        (LusztigRep.sl2Vector k q).ρ (RestrictedUq.F sl2.latticeDatum k q 0 0) (Pi.single 0 1)) +
    quasiRTermCoeff (q ^ 1) 1 •
      ((LusztigRep.sl2Vector k q).ρ (RestrictedUq.E sl2.latticeDatum k q 0 1) (Pi.single 1 1) ⊗ₜ[k]
        (LusztigRep.sl2Vector k q).ρ (RestrictedUq.F sl2.latticeDatum k q 0 1) (Pi.single 0 1)) = _
  rw [LusztigRep.sl2Vector_E_single_one, LusztigRep.sl2Vector_F_single_zero, RestrictedUq.E_zero,
    RestrictedUq.F_zero, map_one, Module.End.one_apply, Module.End.one_apply,
    quasiRTermCoeff_zero, one_smul, quasiRTermCoeff_one, pow_one]
  exact (congrArg (_ + ·) (neg_smul ((q : k) - ((q⁻¹ : kˣ) : k))
    ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))).trans
      (sub_eq_add_neg _ _).symm

/-- For `SL₂` the twist of `φ` of a braiding of `q^B` is `(-1) ^ φ(1) * σ ^ 3` on the vector
representation. -/
theorem IsDrinfeldTwist.app_sl2Vect [BraidedCategory (FreeLusztigRep sl2 k q)]
    (hc : IsRMatrixBraiding D) {θ : 𝟭 (FreeLusztigRep sl2 k q) ≅ 𝟭 _}
    (h : IsDrinfeldTwist D θ) :
    (θ.hom.app (sl2Vect k q)).hom.1 =
      (((-1) ^ (D.parity 1).val * D.bicharacter 1 1 ^ 3 : kˣ) : k) • LinearMap.id :=
  D.eq_smul_id_of_isTwistAt _ (h.isTwistAt hc (sl2Vect k q))

end Lusztig

end FreeLusztigRep

namespace LusztigRibbonData

universe u

open CategoryTheory MonoidalCategory TensorProduct ReductiveDatum RestrictedUq

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {D : RibbonDatum G k q} (R : LusztigRibbonData D)

/-- The braiding of the structure multiplies `v ⊗ w` by `q^B (x, y)` and exchanges the factors
when `v` is a highest weight vector of degree `x` and `w` has degree `y`. -/
theorem isRMatrixBraiding : letI := R.braided; FreeLusztigRep.IsRMatrixBraiding D :=
  letI := R.braided
  (FreeLusztigRep.isLusztigBraiding_restrict R.isLusztigBraiding).isRMatrixBraiding

/-- The braiding of the structure has these values on all objects of `Rep_q(G)`, also those that
are not finitely generated. -/
theorem isBraidingAt (X Y : LusztigRep G k q) :
    letI := R.braided
    D.IsBraidingAt X Y (β_ X Y).hom.1 :=
  letI := R.braided
  R.isLusztigBraiding.isBraidingAt X Y

/-- The twist of the structure is a ribbon structure with the values
`(-1) ^ φ(x) * q^B (x, x + 2ρ)` on highest weight vectors of degree `x`. -/
theorem isRibbonTwist : letI := R.braided; FreeLusztigRep.IsRibbonTwist D R.twist :=
  letI := R.braided
  ⟨R.isRibbon, R.isDrinfeldTwist.isTwistAt R.isRMatrixBraiding⟩

/-- **The structure is unique**, over every commutative ring: two structures for the same data
are equal. -/
theorem eq_of_data (R R' : LusztigRibbonData D) : R = R' := by
  obtain ⟨hb, θ, hr, ht⟩ := R
  obtain ⟨hb', θ', hr', ht'⟩ := R'
  obtain rfl := LusztigRep.IsLusztigBraiding.braidedCategory_eq _ _ hb hb'
  obtain rfl : θ = θ' := ht.eq_twist.trans ht'.eq_twist.symm
  rfl

/-- The twist of the structure is a twist of its braiding:
`θ_(X ⊗ Y) = (θ_X ⊗ θ_Y) ∘ c_(Y,X) ∘ c_(X,Y)`. -/
theorem isTwist_twist : letI := R.braided; TensorCat.IsTwist R.twist :=
  R.isRibbon.1

/-- The braiding of the unit object with any object is the exchange of the factors. -/
theorem braiding_unit (Y : FreeLusztigRep G k q) (a : k) (w : Y.obj.V) :
    letI := R.braided
    (β_ (𝟙_ (FreeLusztigRep G k q)) Y).hom.hom.1 (a ⊗ₜ[k] w) = w ⊗ₜ[k] a :=
  letI := R.braided
  FreeLusztigRep.IsRMatrixBraiding.braiding_unit D R.isRMatrixBraiding Y a w

/-- The twist is the identity on the unit object. -/
theorem twist_app_unit :
    (R.twist.hom.app (𝟙_ (FreeLusztigRep G k q))).hom.1 = LinearMap.id :=
  letI := R.braided
  FreeLusztigRep.IsRibbonTwist.app_unit D R.twist R.isRibbonTwist

end General

section Vector

variable {k : Type u} [CommRing k] {q : kˣ} {D : RibbonDatum sl2 k q} (R : LusztigRibbonData D)

/-- **Example 1.19 of the source**: for `SL₂` the braiding of the structure on the tensor square
of the vector representation is the R-matrix
`σ⁻¹ (q, 0, 0, 0; 0, 1, 0, 0; 0, q - q⁻¹, 1, 0; 0, 0, 0, q)` followed by the exchange of the
factors, where `σ = q^B (1, 1)` is the image of `q ^ (1/2)`. -/
theorem braiding_sl2Vector :
    letI := R.braided
    (β_ (FreeLusztigRep.sl2Vect k q) (FreeLusztigRep.sl2Vect k q)).hom.hom.1 =
      LusztigRep.vectorBraid k (D.bicharacter 1 1) :=
  letI := R.braided
  FreeLusztigRep.IsRMatrixBraiding.braiding_sl2Vector D R.isRMatrixBraiding

/-- For `SL₂` the braiding of the structure on the tensor square of the vector representation
multiplies `v₊ ⊗ v₊` by `σ` and sends `v₋ ⊗ v₊` to `σ⁻¹ (v₊ ⊗ v₋ + (q - q⁻¹) v₋ ⊗ v₊)`. -/
theorem braiding_sl2Vector_tmul :
    letI := R.braided
    (β_ (FreeLusztigRep.sl2Vect k q) (FreeLusztigRep.sl2Vect k q)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((((D.bicharacter 1 1)⁻¹ : kˣ) : k) * (q : k)) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) ∧
    (β_ (FreeLusztigRep.sl2Vect k q) (FreeLusztigRep.sl2Vect k q)).hom.hom.1
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (((D.bicharacter 1 1)⁻¹ : kˣ) : k) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) +
          ((q : k) - ((q⁻¹ : kˣ) : k)) •
            (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) :=
  letI := R.braided
  ⟨(FreeLusztigRep.IsRMatrixBraiding.braiding_sl2Vector_tmul D R.isRMatrixBraiding).2.2.2,
    (FreeLusztigRep.IsRMatrixBraiding.braiding_sl2Vector_tmul D R.isRMatrixBraiding).2.1⟩

/-- **Example 1.19 of the source, as a matrix**: for `SL₂` the braiding of the structure on the
tensor square of the vector representation is the matrix
`σ⁻¹ (q, 0, 0, 0; 0, 1, 0, 0; 0, q - q⁻¹, 1, 0; 0, 0, 0, q)` in the basis `v₋ ⊗ v₋`, `v₋ ⊗ v₊`,
`v₊ ⊗ v₋`, `v₊ ⊗ v₊` of `sl2VectTensorBasis`, followed by the exchange of the factors; here
`σ = q^B (1, 1)` is the image of `q ^ (1/2)`. -/
theorem braiding_sl2Vector_eq_comm_comp_toLin :
    letI := R.braided
    (β_ (FreeLusztigRep.sl2Vect k q) (FreeLusztigRep.sl2Vect k q)).hom.hom.1 =
      (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
        Matrix.toLin (sl2VectTensorBasis k) (sl2VectTensorBasis k)
          ((((D.bicharacter 1 1)⁻¹ : kˣ) : k) • !![(q : k), 0, 0, 0; 0, 1, 0, 0;
            0, (q : k) - ((q⁻¹ : kˣ) : k), 1, 0; 0, 0, 0, (q : k)]) :=
  FreeLusztigRep.braiding_sl2Vect_eq_comm_comp_toLin
    (letI := R.braided; inferInstance) (χ := D.bicharacter)
    R.isRMatrixBraiding rfl
    (by rw [D.bicharacter_sl2 1 (-1), mul_neg, mul_one, zpow_neg, zpow_one])
    D.bicharacter_one_one_sq

/-- For `SL₂` the braiding of the structure is not the exchange of the factors on the tensor
square of the vector representation, unless the image `σ` of `q ^ (1/2)` is `1`. -/
theorem bicharacter_eq_one_of_braiding_eq_comm
    (h : letI := R.braided
      (β_ (FreeLusztigRep.sl2Vect k q) (FreeLusztigRep.sl2Vect k q)).hom.hom.1 =
        (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap) :
    ((D.bicharacter 1 1 : kˣ) : k) = 1 :=
  letI := R.braided
  D.bicharacter_eq_one_of_isBraidingAt_comm
    (h ▸ R.isRMatrixBraiding (FreeLusztigRep.sl2Vect k q) (FreeLusztigRep.sl2Vect k q))

/-- For `SL₂` two structures with the same braiding have the same image of `q ^ (1/2)`: the
braiding determines the map `q^B`. -/
theorem bicharacter_eq_of_braided_eq {D' : RibbonDatum sl2 k q} (R' : LusztigRibbonData D')
    (h : R.braided = R'.braided) : D.bicharacter 1 1 = D'.bicharacter 1 1 := by
  have h1 := R.isRMatrixBraiding
  have h2 := R'.isRMatrixBraiding
  rw [← h] at h2
  let := R.braided
  exact FreeLusztigRep.IsRMatrixBraiding.bicharacter_eq D D' h1 h2

/-- For `SL₂` the twist of the structure multiplies the vector representation by
`(-1) ^ φ(1) * σ ^ 3`: by `q ^ (3/2)` for `φ = 0` and by `-q ^ (3/2)` for the nonzero `φ`. -/
theorem twist_app_sl2Vector :
    (R.twist.hom.app (FreeLusztigRep.sl2Vect k q)).hom.1 =
      (((-1) ^ (D.parity 1).val * D.bicharacter 1 1 ^ 3 : kˣ) : k) • LinearMap.id :=
  letI := R.braided
  FreeLusztigRep.IsRibbonTwist.app_sl2Vector D R.twist R.isRibbonTwist

/-- For `SL₂` the twist of the structure multiplies the highest weight vector `v₊ ⊗ v₊` of the
tensor square of the vector representation by `σ ^ 8 = q ^ 4`, for both values of `φ`: the
twist of the module of highest weight `2`. -/
theorem twist_app_tensor_sl2Vector :
    (R.twist.hom.app (FreeLusztigRep.sl2Vect k q ⊗ FreeLusztigRep.sl2Vect k q)).hom.1
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((D.bicharacter 1 1 ^ 8 : kˣ) : k) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) :=
  letI := R.braided
  FreeLusztigRep.IsRibbonTwist.app_tensor_sl2Vector D R.twist R.isRMatrixBraiding R.isRibbonTwist

end Vector

section Torus

variable {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {k : Type u}
  [CommRing k] {q : kˣ} {D : RibbonDatum (torus Λ) k q} (R : LusztigRibbonData D)

/-- **The case of a torus**, where there are no roots: the braiding of the structure is the
exchange of the factors multiplied by `q^B`, on all tensors of homogeneous vectors. -/
theorem braiding_torus (X Y : FreeLusztigRep (torus Λ) k q) {x y : Λ} {v : X.obj.V}
    {w : Y.obj.V} (hv : v ∈ X.obj.weight x) (hw : w ∈ Y.obj.weight y) :
    letI := R.braided
    (β_ X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((D.bicharacter x y : kˣ) : k) • w ⊗ₜ[k] v :=
  letI := R.braided
  R.isRMatrixBraiding X Y x y v w hv hw (fun i => i.elim0)

/-- For a torus the twist of the structure multiplies every vector of degree `x` by
`(-1) ^ φ(x) * q^B (x, x)`: the sum of the positive roots is zero. -/
theorem twist_torus (X : FreeLusztigRep (torus Λ) k q) {x : Λ} {v : X.obj.V}
    (hv : v ∈ X.obj.weight x) :
    (R.twist.hom.app X).hom.1 v =
      (((-1) ^ (D.parity x).val * D.bicharacter x x : kˣ) : k) • v :=
  letI := R.braided
  FreeLusztigRep.IsRibbonTwist.app_torus R.isRibbonTwist X hv

/-- **The case of a torus, all objects**: the same on objects of any rank. -/
theorem braiding_torus_all (X Y : LusztigRep (torus Λ) k q) {x y : Λ} {v : X.V} {w : Y.V}
    (hv : v ∈ X.weight x) (hw : w ∈ Y.weight y) :
    letI := R.braided
    (β_ X Y).hom.1 (v ⊗ₜ[k] w) = ((D.bicharacter x y : kˣ) : k) • w ⊗ₜ[k] v :=
  R.isBraidingAt X Y x y v w hv hw (fun i => i.elim0)

/-- For a torus with the zero form the braiding of the structure is the exchange of the
factors. -/
theorem braiding_torus_of_form_eq_zero (hB : D.form = 0) (X Y : FreeLusztigRep (torus Λ) k q) :
    letI := R.braided
    (β_ X Y).hom.hom.1 = (TensorProduct.comm k X.obj.V Y.obj.V).toLinearMap :=
  letI := R.braided
  (D.isBraidingAt_torus_iff_of_form_eq_zero hB X.obj Y.obj _).mp (R.isRMatrixBraiding X Y)

/-- For a torus with the zero form the braiding of the structure is symmetric: the double
braiding of any two objects is the identity, so that every object is transparent. -/
theorem braiding_braiding_torus_of_form_eq_zero (hB : D.form = 0)
    (X Y : FreeLusztigRep (torus Λ) k q) :
    letI := R.braided
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  letI := R.braided
  ObjectProperty.hom_ext _ (LusztigRep.hom_ext (by
    change (β_ Y X).hom.hom.1 ∘ₗ (β_ X Y).hom.hom.1 = LinearMap.id
    rw [R.braiding_torus_of_form_eq_zero hB X Y, R.braiding_torus_of_form_eq_zero hB Y X]
    exact TensorProduct.ext' fun v w => rfl))

/-- For a torus with the zero form and the zero homomorphism `φ` the twist of the structure is
the identity. -/
theorem twist_torus_of_form_eq_zero (hB : D.form = 0) (hφ : D.parity = 0)
    (X : FreeLusztigRep (torus Λ) k q) : (R.twist.hom.app X).hom.1 = LinearMap.id := by
  refine X.obj.linearMap_ext fun x v hv => ?_
  rw [R.twist_torus X hv, RibbonDatum.bicharacter, hB, hφ, AddMonoidHom.zero_apply,
    AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, ZMod.val_zero, pow_zero, zpow_zero, mul_one,
    Units.val_one, one_smul, LinearMap.id_apply]

end Torus

section Existence

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}
  (D : RibbonDatum G k q)

/-- Over a field in which `2 ≠ 0` and `q` is not a root of unity, a braiding of the objects of
finite dimension and a ribbon structure with the values of the data on highest weight vectors
are the restrictions of the structure: the braiding extends to all of `Rep_q(G)`. -/
theorem exists_eq_of_field (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    [B : BraidedCategory (FreeLusztigRep G k q)] (hB : FreeLusztigRep.IsRMatrixBraiding D)
    {θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 _} (hθ : FreeLusztigRep.IsRibbonTwist D θ) :
    ∃ R : LusztigRibbonData D,
      (letI := R.braided;
        ObjectProperty.fullBraidedSubcategory (LusztigRep.isFiniteFree G k q)) = B ∧
      R.twist = θ := by
  have hθ' : FreeLusztigRep.IsDrinfeldTwist D θ := by
    rw [FreeLusztigRep.natIso_eq_of_isDomain h2 hq θ
      (FreeLusztigRep.twist D.parity D.parity_root)
      (fun x => (((-1) ^ (D.parity x).val * D.bicharacter x (x + G.twoRho) : kˣ) : k))
      hθ.2 fun X => (FreeLusztigRep.isDrinfeldTwist_twist D).isTwistAt hB X]
    exact FreeLusztigRep.isDrinfeldTwist_twist D
  obtain ⟨B', hB'⟩ := LusztigRep.exists_braidedCategory hq D (hB.isLusztigBraiding h2 hq)
  have hr := @FreeLusztigRep.isLusztigBraiding_restrict _ _ _ _ _ _ G k _ q D B' hB'
  have h : (letI := B';
      ObjectProperty.fullBraidedSubcategory (LusztigRep.isFiniteFree G k q)) = B :=
    FreeLusztigRep.IsLusztigBraiding.braidedCategory_eq _ _ hr (hB.isLusztigBraiding h2 hq)
  subst h
  exact ⟨{ braided := B', isLusztigBraiding := hB', twist := θ, isRibbon := hθ.1,
           isDrinfeldTwist := hθ' }, rfl, rfl⟩

/-- **The structure exists** over a field in which `2 ≠ 0` and `q` is not a root of unity, for
every connected reductive group and all data. -/
theorem nonempty_of_field (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    Nonempty (LusztigRibbonData D) := by
  let := FreeLusztigRep.braidedCategory hq
    (ReductiveDatum.isBraidingForm_zpow D.qRoot_zpow D.form_root D.form_symm)
  have hB : FreeLusztigRep.IsRMatrixBraiding D := fun X Y _ _ _ _ hv hw hE =>
    FreeLusztigRep.braidedCategory_hom_tmul_zpow_of_forall_E_eq_zero hq D.qRoot_zpow
      D.form_symm D.form_root X Y hv (fun i => hE i 1 one_ne_zero) hw
  obtain ⟨R, -⟩ := exists_eq_of_field D h2 hq hB
    ⟨FreeLusztigRep.isRibbon_twist_braidedCategory_zpow hq D.qRoot_zpow D.form_symm D.form_root
      D.parity D.parity_root h2, (FreeLusztigRep.isDrinfeldTwist_twist D).isTwistAt hB⟩
  exact ⟨R⟩

end Existence

section RatFunc

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- The variable `A` of the field `ℚ(A)`, as a unit. -/
noncomputable abbrev ratFuncVar : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- In `ℚ(A)`, for data whose root of `q` is the variable `A`, `q = A ^ d` is not a root of
unity. -/
theorem ratFunc_pow_ne_one {q : (RatFunc ℚ)ˣ} (D : RibbonDatum G (RatFunc ℚ) q)
    (hD : D.qRoot = ratFuncVar) (n : ℕ) (hn : n ≠ 0) : q ^ n ≠ 1 := by
  intro h
  refine ratFuncUnit_pow_ne_one (D.denom.natAbs * n)
    (mul_ne_zero (Int.natAbs_ne_zero.mpr D.denom_ne_zero) hn) ?_
  have h1 : ratFuncVar ^ (D.denom * n) = 1 := by
    rw [zpow_mul, ← hD, D.qRoot_zpow, zpow_natCast, h]
  rcases Int.natAbs_eq D.denom with hd | hd
  · rw [← zpow_natCast, Nat.cast_mul, ← hd, h1]
  · rw [hd, neg_mul, zpow_neg, inv_eq_one] at h1
    rw [← zpow_natCast, Nat.cast_mul, h1]

/-- **The generic parameter**: over the field `ℚ(A)` of rational functions in `A = q^(1/d)` the
braided monoidal and ribbon structure of `Rep_q(G)` exists and is unique, for every connected
reductive group and all data whose root of `q` is the variable. -/
theorem nonempty_and_subsingleton_ratFunc {q : (RatFunc ℚ)ˣ} (D : RibbonDatum G (RatFunc ℚ) q)
    (hD : D.qRoot = ratFuncVar) :
    Nonempty (LusztigRibbonData D) ∧ Subsingleton (LusztigRibbonData D) :=
  ⟨nonempty_of_field D (by norm_num) (ratFunc_pow_ne_one D hD), ⟨eq_of_data⟩⟩

/-- Data of `SL₂` over `ℚ(A)` with `d = 2`, `q = A ^ 2` and root of `q` the variable, for both
homomorphisms `φ`: the structure exists. -/
theorem exists_sl2_ratFunc (φ : ℤ →+ ZMod 2) :
    ∃ (q : (RatFunc ℚ)ˣ) (D : RibbonDatum sl2 (RatFunc ℚ) q), q = ratFuncVar ^ 2 ∧
      D.qRoot = ratFuncVar ∧
      D.parity = φ ∧ Nonempty (LusztigRibbonData D) := by
  obtain ⟨D, -, hs, -, hp⟩ := RibbonDatum.exists_sl2 (RatFunc ℚ) ratFuncVar φ
  exact ⟨_, D, rfl, hs, hp, (nonempty_and_subsingleton_ratFunc D hs).1⟩

/-- **`SL₃` at `q = A ^ 3`**: data of `SL₃` over `ℚ(A)` with `d = 3`, `q = A ^ 3` and root of `q`
the variable, for which the braided monoidal and ribbon structure of `Rep_q(SL₃)` exists and is
unique. -/
theorem exists_sl3_ratFunc :
    ∃ (q : (RatFunc ℚ)ˣ) (D : RibbonDatum sl3 (RatFunc ℚ) q), q = ratFuncVar ^ 3 ∧
      D.qRoot = ratFuncVar ∧
      Nonempty (LusztigRibbonData D) ∧ Subsingleton (LusztigRibbonData D) := by
  obtain ⟨D, -, hs, -, -⟩ := RibbonDatum.exists_sl3 (RatFunc ℚ) ratFuncVar
  exact ⟨_, D, rfl, hs, nonempty_and_subsingleton_ratFunc D hs⟩

/-- **A torus with a degenerate form**: over `ℚ(A)` the multiplicative group has data with
`d = 1`, `q = A` and zero form, so that the weight `1` is orthogonal to all weights.  The
structure exists for these data; its braiding is the exchange of the factors on all objects and
its twist is the identity. -/
theorem exists_torus_ratFunc_form_degenerate :
    ∃ (q : (RatFunc ℚ)ˣ) (D : RibbonDatum (torus ℤ) (RatFunc ℚ) q), q = ratFuncVar ∧
      D.qRoot = ratFuncVar ∧ (¬ ∀ x : ℤ, (∀ y : ℤ, D.form x y = 0) → x = 0) ∧
        Nonempty (LusztigRibbonData D) ∧
          ∀ R : LusztigRibbonData D,
            (∀ X Y : LusztigRep (torus ℤ) (RatFunc ℚ) q,
              letI := R.braided
              (β_ X Y).hom.1 = (TensorProduct.comm (RatFunc ℚ) X.V Y.V).toLinearMap) ∧
              ∀ X : FreeLusztigRep (torus ℤ) (RatFunc ℚ) q,
                (R.twist.hom.app X).hom.1 = LinearMap.id := by
  obtain ⟨D, -, hB, hs, hφ⟩ := RibbonDatum.exists_torus (RatFunc ℚ) (Λ := ℤ) 1 one_ne_zero 0
    (fun _ _ => rfl) ratFuncVar 0
  refine ⟨_, D, zpow_one _, hs, fun h => one_ne_zero (h 1 fun y => ?_),
    (nonempty_and_subsingleton_ratFunc D hs).1, fun R => ⟨fun X Y => ?_,
      fun X => R.twist_torus_of_form_eq_zero hB hφ X⟩⟩
  · rw [hB]
    rfl
  · exact (D.isBraidingAt_torus_iff_of_form_eq_zero hB X Y _).mp (R.isBraidingAt X Y)

/-- **A torus with a nondegenerate form**: over `ℚ(A)` the multiplicative group has data with
`d = 1`, `q = A` and the form `B(x, y) = x y`, for which only the weight `0` is orthogonal to
all weights; the structure exists.  Nondegeneracy of the form is a condition on the data,
which a group that is not semisimple can satisfy. -/
theorem exists_torus_ratFunc_form_nondegenerate :
    ∃ (q : (RatFunc ℚ)ˣ) (D : RibbonDatum (torus ℤ) (RatFunc ℚ) q), q = ratFuncVar ∧
      D.qRoot = ratFuncVar ∧ (∀ x : ℤ, (∀ y : ℤ, D.form x y = 0) → x = 0) ∧
        Nonempty (LusztigRibbonData D) := by
  obtain ⟨D, -, hB, hs, -⟩ := RibbonDatum.exists_torus (RatFunc ℚ) (Λ := ℤ) 1 one_ne_zero
    AddMonoidHom.mul (fun x y => mul_comm x y) ratFuncVar 0
  refine ⟨_, D, zpow_one _, hs, fun x h => ?_, (nonempty_and_subsingleton_ratFunc D hs).1⟩
  have h1 := h 1
  rw [hB] at h1
  exact (mul_one x).symm.trans h1

end RatFunc

end LusztigRibbonData

end QuantumGroup
