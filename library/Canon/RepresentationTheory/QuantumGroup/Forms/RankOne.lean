import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Canon.RepresentationTheory.QuantumGroup.CqTensor
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.StandardHopf
import Mathlib.RingTheory.HopfAlgebra.Basic

noncomputable section

open FreeAlgebra TensorProduct

namespace QuantumGroup.RankOneHopf

universe u

variable {k : Type u} [CommRing k] {I : Type} {A : Matrix I I ℤ} {d : I → ℕ} {q : kˣ}

/-- `K_i K_i⁻¹ = 1` in `U_q(g)`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem K_mul_Kinv (i : I) : UqAt.gen A d q (.K i) * UqAt.gen A d q (.Kinv i) = 1 := by
  simpa only [UqAt.gen, map_mul, map_one] using
    RingQuot.mkAlgHom_rel k (UqAt.Rel.K_Kinv (A := A) (d := d) (q := q) i)

/-- `K_i⁻¹ K_i = 1` in `U_q(g)`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Kinv_mul_K (i : I) : UqAt.gen A d q (.Kinv i) * UqAt.gen A d q (.K i) = 1 := by
  simpa only [UqAt.gen, map_mul, map_one] using
    RingQuot.mkAlgHom_rel k (UqAt.Rel.Kinv_K (A := A) (d := d) (q := q) i)

/-- `K_i E_i = q_i^{a_ii} E_i K_i` in `U_q(g)`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem K_mul_E (i : I) : UqAt.gen A d q (.K i) * UqAt.gen A d q (.E i) =
    (((q ^ d i) ^ A i i : kˣ) : k) • (UqAt.gen A d q (.E i) * UqAt.gen A d q (.K i)) := by
  simpa only [UqAt.gen, map_mul, map_smul] using
    RingQuot.mkAlgHom_rel k (UqAt.Rel.K_E (A := A) (d := d) (q := q) i i)

/-- `K_i F_i = q_i^{-a_ii} F_i K_i` in `U_q(g)`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem K_mul_F (i : I) : UqAt.gen A d q (.K i) * UqAt.gen A d q (.F i) =
    (((q ^ d i) ^ (-A i i) : kˣ) : k) • (UqAt.gen A d q (.F i) * UqAt.gen A d q (.K i)) := by
  simpa only [UqAt.gen, map_mul, map_smul] using
    RingQuot.mkAlgHom_rel k (UqAt.Rel.K_F (A := A) (d := d) (q := q) i i)

/-- `(q_i − q_i⁻¹)(E_i F_i − F_i E_i) = K_i − K_i⁻¹` in `U_q(g)`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem E_F_comm (i : I) : (((q ^ d i : kˣ) : k) - (((q ^ d i)⁻¹ : kˣ) : k)) •
    (UqAt.gen A d q (.E i) * UqAt.gen A d q (.F i) -
      UqAt.gen A d q (.F i) * UqAt.gen A d q (.E i)) =
    UqAt.gen A d q (.K i) - UqAt.gen A d q (.Kinv i) := by
  simpa only [UqAt.gen, map_mul, map_smul, map_sub] using
    RingQuot.mkAlgHom_rel k (UqAt.Rel.E_F (A := A) (d := d) (q := q) i)

/-- The scalars `q_i^{a_ii}` and `q_i^{-a_ii}` of the relations `K E K⁻¹`, `K F K⁻¹` are inverse.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem scalar_neg_mul (i : I) :
    (((q ^ d i) ^ (-A i i) : kˣ) : k) * (((q ^ d i) ^ A i i : kˣ) : k) = 1 := by
  rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]

/-- The scalars `q_i^{a_ii}` and `q_i^{-a_ii}` of the relations `K E K⁻¹`, `K F K⁻¹` are inverse,
in the other order.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem scalar_mul_neg (i : I) :
    (((q ^ d i) ^ A i i : kˣ) : k) * (((q ^ d i) ^ (-A i i) : kˣ) : k) = 1 := by
  rw [mul_comm, scalar_neg_mul]

/-- `E_i K_i⁻¹ = q_i^{a_ii} K_i⁻¹ E_i` in `U_q(g)`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem E_mul_Kinv (i : I) : UqAt.gen A d q (.E i) * UqAt.gen A d q (.Kinv i) =
    (((q ^ d i) ^ A i i : kˣ) : k) • (UqAt.gen A d q (.Kinv i) * UqAt.gen A d q (.E i)) := by
  calc UqAt.gen A d q (.E i) * UqAt.gen A d q (.Kinv i) =
        UqAt.gen A d q (.Kinv i) * (UqAt.gen A d q (.K i) * UqAt.gen A d q (.E i)) *
          UqAt.gen A d q (.Kinv i) := by
        rw [← mul_assoc, Kinv_mul_K, one_mul]
    _ = _ := by
        rw [K_mul_E, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, K_mul_Kinv, mul_one]

/-- `K_i` commutes with `E_i F_i` in `U_q(g)`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem K_mul_E_mul_F (i : I) :
    UqAt.gen A d q (.K i) * (UqAt.gen A d q (.E i) * UqAt.gen A d q (.F i)) =
      UqAt.gen A d q (.E i) * UqAt.gen A d q (.F i) * UqAt.gen A d q (.K i) := by
  rw [← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc, K_mul_F, mul_smul_comm, smul_smul,
    mul_comm, scalar_neg_mul, one_smul, mul_assoc]

variable [Subsingleton I]

variable (A d q) in
/-- The coproduct on generators, in Lusztig's convention: `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`,
`Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `Δ K_i^{±1} = K_i^{±1} ⊗ K_i^{±1}`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def comulGen : Gen I → UqAt A d q ⊗[k] UqAt A d q
  | .E i => UqAt.gen A d q (.E i) ⊗ₜ 1 + UqAt.gen A d q (.K i) ⊗ₜ UqAt.gen A d q (.E i)
  | .F i => UqAt.gen A d q (.F i) ⊗ₜ UqAt.gen A d q (.Kinv i) + 1 ⊗ₜ UqAt.gen A d q (.F i)
  | .K i => UqAt.gen A d q (.K i) ⊗ₜ UqAt.gen A d q (.K i)
  | .Kinv i => UqAt.gen A d q (.Kinv i) ⊗ₜ UqAt.gen A d q (.Kinv i)

variable (A d q) in
/-- The coproduct `Δ : U_q → U_q ⊗ U_q` in rank one, lifted from the free algebra.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def comulAlgHom : UqAt A d q →ₐ[k] UqAt A d q ⊗[k] UqAt A d q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (comulGen A d q), by
    intro a b h
    cases h with
    | K_Kinv i =>
      simp [comulGen, Algebra.TensorProduct.tmul_mul_tmul, K_mul_Kinv,
        Algebra.TensorProduct.one_def]
    | Kinv_K i =>
      simp [comulGen, Algebra.TensorProduct.tmul_mul_tmul, Kinv_mul_K,
        Algebra.TensorProduct.one_def]
    | K_K i j =>
      obtain rfl : j = i := Subsingleton.elim _ _
      rfl
    | K_E i j =>
      obtain rfl : j = i := Subsingleton.elim _ _
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGen, mul_add, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K_mul_E, tmul_smul,
        ← smul_tmul', smul_add]
    | K_F i j =>
      obtain rfl : j = i := Subsingleton.elim _ _
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGen, mul_add, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K_mul_F, K_mul_Kinv, Kinv_mul_K,
        tmul_smul, ← smul_tmul', smul_add]
    | E_F i =>
      simp only [map_mul, map_smul, map_sub, FreeAlgebra.lift_ι_apply, comulGen]
      have key : (UqAt.gen A d q (.E i) ⊗ₜ[k] (1 : UqAt A d q) +
            UqAt.gen A d q (.K i) ⊗ₜ[k] UqAt.gen A d q (.E i)) *
          (UqAt.gen A d q (.F i) ⊗ₜ[k] UqAt.gen A d q (.Kinv i) +
            (1 : UqAt A d q) ⊗ₜ[k] UqAt.gen A d q (.F i)) -
          (UqAt.gen A d q (.F i) ⊗ₜ[k] UqAt.gen A d q (.Kinv i) +
            (1 : UqAt A d q) ⊗ₜ[k] UqAt.gen A d q (.F i)) *
          (UqAt.gen A d q (.E i) ⊗ₜ[k] (1 : UqAt A d q) +
            UqAt.gen A d q (.K i) ⊗ₜ[k] UqAt.gen A d q (.E i)) =
          (UqAt.gen A d q (.E i) * UqAt.gen A d q (.F i) -
              UqAt.gen A d q (.F i) * UqAt.gen A d q (.E i)) ⊗ₜ[k] UqAt.gen A d q (.Kinv i) +
            UqAt.gen A d q (.K i) ⊗ₜ[k] (UqAt.gen A d q (.E i) * UqAt.gen A d q (.F i) -
              UqAt.gen A d q (.F i) * UqAt.gen A d q (.E i)) := by
        simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          E_mul_Kinv, K_mul_F, smul_tmul', tmul_smul, smul_smul, scalar_mul_neg, one_smul,
          tmul_sub, sub_tmul]
        abel
      rw [key, smul_add, smul_tmul', ← tmul_smul, E_F_comm, tmul_sub, sub_tmul]
      abel
    | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

/-- The counit on generators: `ε(E_i) = ε(F_i) = 0`, `ε(K_i^{±1}) = 1`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def counitGen : Gen I → k
  | .E _ => 0
  | .F _ => 0
  | .K _ => 1
  | .Kinv _ => 1

variable (A d q) in
/-- The counit `ε : U_q → k` in rank one, lifted from the free algebra.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def counitAlgHom : UqAt A d q →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k counitGen, by
    intro a b h
    cases h with
    | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h
    | _ => simp [counitGen]⟩

variable (A d q) in
/-- The antipode on generators, valued in the opposite algebra: `S(E_i) = −K_i⁻¹ E_i`,
`S(F_i) = −F_i K_i`, `S(K_i^{±1}) = K_i^{∓1}`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def antipodeGen : Gen I → (UqAt A d q)ᵐᵒᵖ
  | .E i => .op (-(UqAt.gen A d q (.Kinv i) * UqAt.gen A d q (.E i)))
  | .F i => .op (-(UqAt.gen A d q (.F i) * UqAt.gen A d q (.K i)))
  | .K i => .op (UqAt.gen A d q (.Kinv i))
  | .Kinv i => .op (UqAt.gen A d q (.K i))

variable (A d q) in
/-- The antipode `S : U_q → U_qᵐᵒᵖ` in rank one, lifted from the free algebra.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def antipodeAlgHom : UqAt A d q →ₐ[k] (UqAt A d q)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (antipodeGen A d q), by
    intro a b h
    apply MulOpposite.unop_injective
    have n1 (x y : UqAt A d q) : -x * y = -(x * y) := neg_mul x y
    have n2 (x y : UqAt A d q) : x * -y = -(x * y) := mul_neg x y
    have n3 (c : k) (x : UqAt A d q) : c • -x = -(c • x) := smul_neg c x
    have n4 (x y : UqAt A d q) : -x = -y ↔ x = y := neg_inj
    have n5 (x y : UqAt A d q) : -x * -y = x * y := neg_mul_neg x y
    have n6 (x y : UqAt A d q) : -(x - y) = y - x := neg_sub x y
    cases h with
    | K_Kinv i => simp [antipodeGen, K_mul_Kinv]
    | Kinv_K i => simp [antipodeGen, Kinv_mul_K]
    | K_K i j =>
      obtain rfl : j = i := Subsingleton.elim _ _
      rfl
    | K_E i j =>
      obtain rfl : j = i := Subsingleton.elim _ _
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, antipodeGen,
        MulOpposite.unop_smul, MulOpposite.unop_mul, MulOpposite.unop_op]
      rw [n1, n2, n3, n4]
      simp only [mul_assoc, E_mul_Kinv, mul_smul_comm]
    | K_F i j =>
      obtain rfl : j = i := Subsingleton.elim _ _
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, antipodeGen,
        MulOpposite.unop_smul, MulOpposite.unop_mul, MulOpposite.unop_op]
      rw [n1, n2, n3, n4, mul_assoc, K_mul_Kinv, mul_one, ← mul_smul_comm, ← K_mul_F,
        ← mul_assoc, Kinv_mul_K, one_mul]
    | E_F i =>
      simp only [map_mul, map_smul, map_sub, FreeAlgebra.lift_ι_apply, antipodeGen,
        MulOpposite.unop_smul, MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op]
      rw [n5, n5]
      have h1 : UqAt.gen A d q (.F i) * UqAt.gen A d q (.K i) *
          (UqAt.gen A d q (.Kinv i) * UqAt.gen A d q (.E i)) =
          UqAt.gen A d q (.F i) * UqAt.gen A d q (.E i) := by
        rw [mul_assoc, ← mul_assoc (UqAt.gen A d q (.K i)), K_mul_Kinv, one_mul]
      have h2 : UqAt.gen A d q (.Kinv i) * UqAt.gen A d q (.E i) *
          (UqAt.gen A d q (.F i) * UqAt.gen A d q (.K i)) =
          UqAt.gen A d q (.E i) * UqAt.gen A d q (.F i) := by
        rw [← mul_assoc, mul_assoc _ (UqAt.gen A d q (.E i)), mul_assoc,
          ← K_mul_E_mul_F, ← mul_assoc, Kinv_mul_K, one_mul]
      rw [h1, h2, ← n6 (UqAt.gen A d q (.E i) * UqAt.gen A d q (.F i)), n3, E_F_comm, n6]
    | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

omit [Subsingleton I] in
/-- Two algebra maps out of `U_q(g)` that agree on the generators are equal.

See more: none.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra k B] {f g : UqAt A d q →ₐ[k] B}
    (h : ∀ g', f (UqAt.gen A d q g') = g (UqAt.gen A d q g')) : f = g :=
  RingQuot.ringQuot_ext' k f g (FreeAlgebra.hom_ext (funext h))

/-- `Δ` on a generator is the value of the table `comulGen`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem comulAlgHom_gen (g : Gen I) :
    comulAlgHom A d q (UqAt.gen A d q g) = comulGen A d q g := by
  simp [comulAlgHom, UqAt.gen]

/-- `ε` on a generator is the value of the table `counitGen`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem counitAlgHom_gen (g : Gen I) :
    counitAlgHom A d q (UqAt.gen A d q g) = counitGen g := by
  simp [counitAlgHom, UqAt.gen]

/-- `U_q(g)` in rank one is a bialgebra: `Δ` is coassociative and `ε` is its counit, checked on
generators.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
instance bialgebra : Bialgebra k (UqAt A d q) :=
  Bialgebra.ofAlgHom (comulAlgHom A d q) (counitAlgHom A d q)
    (algHom_ext fun g => by
      cases g <;> simp [comulAlgHom_gen, comulGen, Algebra.TensorProduct.one_def, tmul_add,
        add_tmul, add_assoc])
    (algHom_ext fun g => by cases g <;> simp [comulAlgHom_gen, comulGen, counitAlgHom_gen,
      counitGen])
    (algHom_ext fun g => by cases g <;> simp [comulAlgHom_gen, comulGen, counitAlgHom_gen,
      counitGen])

variable (A d q) in
/-- The antipode of `U_q(g)` in rank one as a linear endomorphism.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def antipodeLin : UqAt A d q →ₗ[k] UqAt A d q :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (antipodeAlgHom A d q).toLinearMap

/-- The antipode reverses products.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem antipodeLin_mul (x y : UqAt A d q) :
    antipodeLin A d q (x * y) = antipodeLin A d q y * antipodeLin A d q x := by
  simp [antipodeLin]

/-- The antipode on a generator is the value of the table `antipodeGen`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem antipodeLin_gen (g : Gen I) :
    antipodeLin A d q (UqAt.gen A d q g) = (antipodeGen A d q g).unop := by
  simp [antipodeLin, antipodeAlgHom, UqAt.gen]

/-- The antipode fixes `1`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem antipodeLin_one : antipodeLin A d q (1 : UqAt A d q) = 1 := by
  simp [antipodeLin]

/-- The antipode law `m ∘ (S ⊗ id) ∘ Δ = η ∘ ε`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem mul_antipode_rTensor_comul :
    LinearMap.mul' k (UqAt A d q) ∘ₗ (antipodeLin A d q).rTensor (UqAt A d q) ∘ₗ
        Coalgebra.comul =
      Algebra.linearMap k (UqAt A d q) ∘ₗ Coalgebra.counit := by
  set S := antipodeLin A d q
  let m (z : UqAt A d q) := LinearMap.mul' k _ ∘ₗ map (LinearMap.mulRight k z ∘ₗ S) .id
  have hm (z a b : UqAt A d q) : m z (a ⊗ₜ b) = S a * z * b := by simp [m]
  have key (u v : UqAt A d q ⊗[k] UqAt A d q) : m 1 (u * v) = m (m 1 u) v := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => induction u using TensorProduct.induction_on with
      | zero => simp [hm]
      | tmul c e =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, hm, S, antipodeLin_mul, mul_one,
          mul_assoc]
      | add u u' hu hu' => simp only [add_mul, map_add, hu, hu', hm, mul_add]
    | add v v' hv hv' => simp only [mul_add, map_add, hv, hv']
  have hsc (c : k) (w : UqAt A d q ⊗[k] UqAt A d q) : m (algebraMap k _ c) w = c • m 1 w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp only [hm, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc]
    | add w w' hw hw' => simp only [map_add, hw, hw', smul_add]
  have P (x : UqAt A d q) : m 1 (comulAlgHom A d q x) = algebraMap k _ (counitAlgHom A d q x) := by
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
    induction y using FreeAlgebra.induction with
    | grade0 r => simp [hm, S, antipodeLin, Algebra.TensorProduct.algebraMap_apply]
    | grade1 g =>
      have hg := comulAlgHom_gen (A := A) (d := d) (q := q) g
      have hc := counitAlgHom_gen (A := A) (d := d) (q := q) g
      simp only [UqAt.gen] at hg hc
      rw [hg, hc]
      have n1 (x y : UqAt A d q) : -x * y = -(x * y) := neg_mul x y
      have n7 (x : UqAt A d q) : -x + x = 0 := neg_add_cancel x
      cases g <;>
        simp [hm, S, comulGen, counitGen, antipodeLin_gen, antipodeGen, Kinv_mul_K, K_mul_Kinv,
          mul_assoc, antipodeLin_one, n1, n7]
    | mul a b ha hb => simp only [map_mul]; rw [key, ha, hsc, hb, Algebra.smul_def]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hF (w : UqAt A d q ⊗[k] UqAt A d q) : LinearMap.mul' k _ (S.rTensor _ w) = m 1 w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hm]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  exact LinearMap.ext fun x => (hF _).trans (P x)

/-- The antipode law `m ∘ (id ⊗ S) ∘ Δ = η ∘ ε`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem mul_antipode_lTensor_comul :
    LinearMap.mul' k (UqAt A d q) ∘ₗ (antipodeLin A d q).lTensor (UqAt A d q) ∘ₗ
        Coalgebra.comul =
      Algebra.linearMap k (UqAt A d q) ∘ₗ Coalgebra.counit := by
  set S := antipodeLin A d q
  let m (z : UqAt A d q) := LinearMap.mul' k _ ∘ₗ map (LinearMap.mulRight k z) S
  have hm (z a b : UqAt A d q) : m z (a ⊗ₜ b) = a * z * S b := by simp [m]
  have key (u v : UqAt A d q ⊗[k] UqAt A d q) : m 1 (u * v) = m (m 1 v) u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul c e => induction v using TensorProduct.induction_on with
      | zero => simp [hm]
      | tmul a b =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, hm, S, antipodeLin_mul, mul_one,
          mul_assoc]
      | add v v' hv hv' => simp only [mul_add, map_add, hv, hv', hm, add_mul]
    | add u u' hu hu' => simp only [add_mul, map_add, hu, hu']
  have hsc (c : k) (w : UqAt A d q ⊗[k] UqAt A d q) : m (algebraMap k _ c) w = c • m 1 w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp only [hm, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc]
    | add w w' hw hw' => simp only [map_add, hw, hw', smul_add]
  have P (x : UqAt A d q) : m 1 (comulAlgHom A d q x) = algebraMap k _ (counitAlgHom A d q x) := by
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
    induction y using FreeAlgebra.induction with
    | grade0 r => simp [hm, S, antipodeLin, Algebra.TensorProduct.algebraMap_apply]
    | grade1 g =>
      have hg := comulAlgHom_gen (A := A) (d := d) (q := q) g
      have hc := counitAlgHom_gen (A := A) (d := d) (q := q) g
      simp only [UqAt.gen] at hg hc
      rw [hg, hc]
      have n2 (x y : UqAt A d q) : x * -y = -(x * y) := mul_neg x y
      have n8 (x : UqAt A d q) : x + -x = 0 := add_neg_cancel x
      cases g <;>
        simp [hm, S, comulGen, counitGen, antipodeLin_gen, antipodeGen, Kinv_mul_K, K_mul_Kinv,
          ← mul_assoc, antipodeLin_one, n2, n8]
    | mul a b ha hb =>
      simp only [map_mul]; rw [key, hb, hsc, ha, Algebra.smul_def]; exact Algebra.commutes _ _
    | add a b ha hb => simp only [map_add, ha, hb]
  have hF (w : UqAt A d q ⊗[k] UqAt A d q) : LinearMap.mul' k _ (S.lTensor _ w) = m 1 w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hm]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  exact LinearMap.ext fun x => (hF _).trans (P x)

/-- `U_q(g)` in rank one is a Hopf algebra, with Lusztig's coproduct and the antipode
`S(E) = −K⁻¹ E`, `S(F) = −F K`, `S(K) = K⁻¹`; over `k(v)` at `q = v` this is the library's
`Uvrat`, the source's `U_q`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
instance hopfAlgebra : HopfAlgebra k (UqAt A d q) where
  antipode := antipodeLin A d q
  mul_antipode_rTensor_comul := mul_antipode_rTensor_comul
  mul_antipode_lTensor_comul := mul_antipode_lTensor_comul

/-- `S²` is conjugation by `K⁻¹` in rank one, in Lusztig's convention:
`S²(x) = K_i⁻¹ x K_i` (on generators `S²(E) = K⁻¹ E K`, `S²(F) = K⁻¹ F K`).

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem antipode_antipode (i : I) (x : UqAt A d q) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) =
      UqAt.gen A d q (.Kinv i) * x * UqAt.gen A d q (.K i) := by
  have n1 (x y : UqAt A d q) : -x * y = -(x * y) := neg_mul x y
  have n2 (x y : UqAt A d q) : x * -y = -(x * y) := mul_neg x y
  have nn (x : UqAt A d q) : - -x = x := neg_neg x
  have hA (x : UqAt A d q) : UqAt.gen A d q (.Kinv i) * (UqAt.gen A d q (.K i) * x) = x := by
    rw [← mul_assoc, Kinv_mul_K, one_mul]
  have hB (x : UqAt A d q) : UqAt.gen A d q (.K i) * (UqAt.gen A d q (.Kinv i) * x) = x := by
    rw [← mul_assoc, K_mul_Kinv, one_mul]
  show antipodeLin A d q (antipodeLin A d q x) = _
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (UqAt.Rel A d q) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, antipodeLin_one,
      mul_smul_comm, smul_mul_assoc, mul_one, Kinv_mul_K]
  | grade1 g =>
    have hg : RingQuot.mkAlgHom k (UqAt.Rel A d q) (ι k g) = UqAt.gen A d q g := rfl
    rw [hg]
    cases g with
    | E j =>
      obtain rfl : j = i := Subsingleton.elim _ _
      simp only [antipodeLin_gen, antipodeGen, MulOpposite.unop_op, map_neg, antipodeLin_mul,
        n1, nn, mul_assoc]
    | F j =>
      obtain rfl : j = i := Subsingleton.elim _ _
      simp only [antipodeLin_gen, antipodeGen, MulOpposite.unop_op, map_neg, antipodeLin_mul,
        n2, nn, mul_assoc]
    | K j =>
      obtain rfl : j = i := Subsingleton.elim _ _
      simp only [antipodeLin_gen, antipodeGen, MulOpposite.unop_op, mul_assoc, hA]
    | Kinv j =>
      obtain rfl : j = i := Subsingleton.elim _ _
      simp only [antipodeLin_gen, antipodeGen, MulOpposite.unop_op, Kinv_mul_K, mul_assoc,
        mul_one]
  | mul a b ha hb =>
    simp only [map_mul, antipodeLin_mul] at ha hb ⊢
    rw [ha, hb]
    simp only [mul_assoc, hB]
  | add a b ha hb =>
    simp only [map_add, ha, hb, mul_add, add_mul]

/-- The Hopf structure of `U_q(g)` in rank one, over a field, satisfies
`UqAt.IsStandardHopf`: the presentation's algebra structure, `K^{±1}` grouplike,
`Δ E = E ⊗ 1 + K ⊗ E`, `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`, `ε(E) = ε(F) = 0`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §3.1.4–§3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
instance isStandardHopf {K : Type u} [Field K] (p : Kˣ) :
    UqAt.IsStandardHopf A d p where
  algebra_eq := rfl
  isGroupLikeElem_K i := ⟨by
      show counitAlgHom A d p _ = 1
      rw [counitAlgHom_gen]; rfl, by
      show comulAlgHom A d p _ = _
      rw [comulAlgHom_gen]; rfl⟩
  isGroupLikeElem_Kinv i := ⟨by
      show counitAlgHom A d p _ = 1
      rw [counitAlgHom_gen]; rfl, by
      show comulAlgHom A d p _ = _
      rw [comulAlgHom_gen]; rfl⟩
  comul_E i := by
    show comulAlgHom A d p _ = _
    rw [comulAlgHom_gen]; rfl
  comul_F i := by
    show comulAlgHom A d p _ = _
    rw [comulAlgHom_gen]; rfl
  counit_E i := by
    show counitAlgHom A d p _ = 0
    rw [counitAlgHom_gen]; rfl
  counit_F i := by
    show counitAlgHom A d p _ = 0
    rw [counitAlgHom_gen]; rfl

end QuantumGroup.RankOneHopf

namespace QuantumGroup.RankOneWeyl

open QuantumGroup.RankOneHopf

variable {k : Type} [Field k] {I : Type} {A : Matrix I I ℤ} {d : I → ℕ}

/-- `v^m − v^{−m} ≠ 0` in `k(v)` for `m ≠ 0`: the bracket relation `(v_i − v_i⁻¹)[E, F] = K − K⁻¹`
of the rational form can be divided by `v_i − v_i⁻¹`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem ratParam_pow_sub_inv_ne_zero (m : ℕ) (hm : m ≠ 0) :
    ((ratParam k ^ m : (RatFunc k)ˣ) : RatFunc k) -
      (((ratParam k ^ m)⁻¹ : (RatFunc k)ˣ) : RatFunc k) ≠ 0 := by
  intro h
  have hu : ratParam k ^ m = (ratParam k ^ m)⁻¹ := Units.ext (sub_eq_zero.mp h)
  have h2 : ratParam k ^ (m * 2) = 1 := by
    rw [pow_mul, sq]
    nth_rewrite 2 [hu]
    exact mul_inv_cancel _
  have h3 : ((ratParam k ^ (m * 2) : (RatFunc k)ˣ) : RatFunc k) = 1 := by rw [h2]; rfl
  have h4 : (RatFunc.X : RatFunc k) ^ (m * 2) = 1 := by simpa [ratParam] using h3
  have h5 : (Polynomial.X ^ (m * 2) : Polynomial k) = 1 :=
    RatFunc.algebraMap_injective (K := k) (by simpa [RatFunc.algebraMap_X] using h4)
  have h6 := congrArg Polynomial.natDegree h5
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h6
  omega

end QuantumGroup.RankOneWeyl

namespace QuantumGroup.RankOneWeylRep

open QuantumGroup.RankOneWeyl

variable {k : Type} [Field k]

/-- The weight `t^{n−2j}` (as `t^n / t^{2j}`) of the `j`-th basis vector of the
`(n + 1)`-dimensional module `V_n`. At `t = 0`, Lean's `x / 0 = 0`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def wt (t : RatFunc k) (n j : ℕ) : RatFunc k := t ^ n / t ^ (2 * j)

/-- The coefficient `[j + 1]_t [n − j]_t` of `E e_{j+1} = [j+1][n−j] e_j` in `V_n`, with
`[m]_t = (t^m − t^{−m}) / (t − t⁻¹)`.
Is 0 where `t − t⁻¹ = 0`; `n − j` truncates for `j > n`; neither reached in `rep`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def ecoef (t : RatFunc k) (n j : ℕ) : RatFunc k :=
  (t ^ (j + 1) - (t ^ (j + 1))⁻¹) * (t ^ (n - j) - (t ^ (n - j))⁻¹) / (t - t⁻¹) ^ 2

/-- The action of `K` on `V_n = k(v)^{n+1}`: `K e_j = t^{n−2j} e_j`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def Kop (t : RatFunc k) (n : ℕ) : Module.End (RatFunc k) (Fin (n + 1) → RatFunc k) :=
  LinearMap.pi fun j => wt t n j • LinearMap.proj j

/-- The action of `K⁻¹` on `V_n`: `K⁻¹ e_j = t^{2j−n} e_j`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def Kinvop (t : RatFunc k) (n : ℕ) : Module.End (RatFunc k) (Fin (n + 1) → RatFunc k) :=
  LinearMap.pi fun j => (wt t n j)⁻¹ • LinearMap.proj j

/-- The action of `F` on `V_n`: `F e_j = e_{j+1}`, `F e_n = 0`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def Fop (n : ℕ) : Module.End (RatFunc k) (Fin (n + 1) → RatFunc k) :=
  LinearMap.pi fun j : Fin (n + 1) =>
    if h : 0 < (j : ℕ) then LinearMap.proj ⟨(j : ℕ) - 1, by omega⟩ else 0

/-- The action of `E` on `V_n`: `E e_{j+1} = [j+1][n−j] e_j`, `E e_0 = 0`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def Eop (t : RatFunc k) (n : ℕ) : Module.End (RatFunc k) (Fin (n + 1) → RatFunc k) :=
  LinearMap.pi fun j : Fin (n + 1) =>
    if h : (j : ℕ) < n then ecoef t n j • LinearMap.proj ⟨(j : ℕ) + 1, by omega⟩ else 0

/-- `K` on `V_n`, coordinatewise.

See more: none.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Kop_apply (t : RatFunc k) (n : ℕ) (f : Fin (n + 1) → RatFunc k) (j : Fin (n + 1)) :
    Kop t n f j = wt t n j * f j := by
  simp [Kop]

/-- `K⁻¹` on `V_n`, coordinatewise.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Kinvop_apply (t : RatFunc k) (n : ℕ) (f : Fin (n + 1) → RatFunc k) (j : Fin (n + 1)) :
    Kinvop t n f j = (wt t n j)⁻¹ * f j := by
  simp [Kinvop]

/-- `F` on `V_n`, coordinatewise.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Fop_apply (n : ℕ) (f : Fin (n + 1) → RatFunc k) (j : Fin (n + 1)) :
    Fop n f j = if h : 0 < (j : ℕ) then f ⟨(j : ℕ) - 1, by omega⟩ else 0 := by
  simp only [Fop, LinearMap.pi_apply]
  split_ifs <;> simp

/-- `E` on `V_n`, coordinatewise.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Eop_apply (t : RatFunc k) (n : ℕ) (f : Fin (n + 1) → RatFunc k) (j : Fin (n + 1)) :
    Eop t n f j = if h : (j : ℕ) < n then ecoef t n j * f ⟨(j : ℕ) + 1, by omega⟩ else 0 := by
  simp only [Eop, LinearMap.pi_apply]
  split_ifs <;> simp

variable {t : RatFunc k} (ht : t ≠ 0) (hs : t - t⁻¹ ≠ 0)
include ht

/-- The weights are nonzero.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem wt_ne_zero (n j : ℕ) : wt t n j ≠ 0 := by
  unfold wt; exact div_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ ht)

/-- Consecutive weights differ by `t²`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem wt_succ (n j : ℕ) : wt t n j = t ^ 2 * wt t n (j + 1) := by
  unfold wt; field_simp; ring

include hs

/-- The identity behind the bracket relation on `V_n`:
`(t − t⁻¹)([j+1][n−j] − [j][n−j+1]) = t^{n−2j} − t^{2j−n}`, boundary terms read as `0`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem bracket (n : ℕ) (j : Fin (n + 1)) :
    (t - t⁻¹) * ((if (j : ℕ) < n then ecoef t n j else 0) -
      (if 0 < (j : ℕ) then ecoef t n ((j : ℕ) - 1) else 0)) = wt t n j - (wt t n j)⁻¹ := by
  obtain ⟨j, hj⟩ := j
  simp only
  have ht2 : t ^ 2 - 1 ≠ 0 := by
    intro h; apply hs; field_simp; linear_combination h
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [wt]
    · simp only [hn0, if_true, lt_irrefl, if_false, sub_zero, ecoef, wt, Nat.sub_zero, zero_add,
        pow_one, mul_zero, pow_zero, div_one]
      field_simp
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rcases Nat.lt_or_ge (j + 1) n with hjn | hjn
    · obtain ⟨m, rfl⟩ : ∃ m, n = j + 2 + m := ⟨n - j - 2, by omega⟩
      have e1 : j + 2 + m - (j + 1) = m + 1 := by omega
      have e2 : j + 2 + m - j = m + 2 := by omega
      have e3 : j + 1 - 1 = j := by omega
      simp only [hjn, if_true, hj0, ecoef, wt, e1, e2, e3]
      field_simp
      ring
    · have hn : n = j + 1 := by omega
      subst hn
      have e3 : j + 1 - 1 = j := by omega
      have e4 : j + 1 - j = 1 := by omega
      simp only [lt_irrefl, if_false, hj0, if_true, ecoef, wt, zero_sub, e3, e4, pow_one]
      field_simp
      ring

omit ht hs

variable {I : Type} [Subsingleton I] {A : Matrix I I ℤ} {d : I → ℕ}

/-- The generator table of the representation `V_n`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def opGen (t : RatFunc k) (n : ℕ) : Gen I → Module.End (RatFunc k) (Fin (n + 1) → RatFunc k)
  | .E _ => Eop t n
  | .F _ => Fop n
  | .K _ => Kop t n
  | .Kinv _ => Kinvop t n

/-- Index arithmetic in `Fin (n + 1)`: `(j − 1) + 1 = j` for `j > 0`.

See more: none; plumbing for `rep`.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem fin_pred_succ (n : ℕ) (j : Fin (n + 1)) (h : 0 < (j : ℕ)) (h' : (j : ℕ) - 1 + 1 < n + 1) :
    (⟨(j : ℕ) - 1 + 1, h'⟩ : Fin (n + 1)) = j := by
  ext; simp; omega

/-- Index arithmetic in `Fin (n + 1)`: `(j + 1) − 1 = j`.

See more: none; plumbing for `rep`.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem fin_succ_pred (n : ℕ) (j : Fin (n + 1)) (h' : (j : ℕ) + 1 - 1 < n + 1) :
    (⟨(j : ℕ) + 1 - 1, h'⟩ : Fin (n + 1)) = j := by
  ext; simp

variable (A d) in
/-- The `(n + 1)`-dimensional representation `V_n` of the rational form in rank one
(`a_ii = 2`, `d_i ≠ 0`, `t = v^{d_i}`): `K e_j = t^{n−2j} e_j`, `F e_j = e_{j+1}`,
`E e_{j+1} = [j+1][n−j] e_j`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def rep (i : I) (hA : A i i = 2) (hd : d i ≠ 0) (n : ℕ) :
    Uvrat k A d →ₐ[RatFunc k] Module.End (RatFunc k) (Fin (n + 1) → RatFunc k) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k)
      (opGen (I := I) ((ratParam k ^ d i : (RatFunc k)ˣ) : RatFunc k) n), by
    have ht : ((ratParam k ^ d i : (RatFunc k)ˣ) : RatFunc k) ≠ 0 := Units.ne_zero _
    have hs : ((ratParam k ^ d i : (RatFunc k)ˣ) : RatFunc k) -
        ((ratParam k ^ d i : (RatFunc k)ˣ) : RatFunc k)⁻¹ ≠ 0 := by
      have := ratParam_pow_sub_inv_ne_zero (k := k) (d i) hd
      rwa [Units.val_inv_eq_inv_val] at this
    have hc2 : ((((ratParam k ^ d i) ^ (2 : ℤ)) : (RatFunc k)ˣ) : RatFunc k) =
        ((ratParam k ^ d i : (RatFunc k)ˣ) : RatFunc k) ^ 2 := by
      rw [Units.val_zpow_eq_zpow_val]; norm_num
    have hcm2 : ((((ratParam k ^ d i) ^ (-2 : ℤ)) : (RatFunc k)ˣ) : RatFunc k) =
        (((ratParam k ^ d i : (RatFunc k)ˣ) : RatFunc k) ^ 2)⁻¹ := by
      rw [Units.val_zpow_eq_zpow_val, zpow_neg]; norm_num
    intro a b h
    cases h with
    | K_Kinv i' =>
      obtain rfl := Subsingleton.elim i' i
      refine LinearMap.ext fun f => funext fun j => ?_
      simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, opGen, Module.End.mul_apply,
        Module.End.one_apply, Kop_apply, Kinvop_apply]
      rw [← mul_assoc, mul_inv_cancel₀ (wt_ne_zero ht _ _), one_mul]
    | Kinv_K i' =>
      obtain rfl := Subsingleton.elim i' i
      refine LinearMap.ext fun f => funext fun j => ?_
      simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, opGen, Module.End.mul_apply,
        Module.End.one_apply, Kop_apply, Kinvop_apply]
      rw [← mul_assoc, inv_mul_cancel₀ (wt_ne_zero ht _ _), one_mul]
    | K_K i' j' =>
      obtain rfl := Subsingleton.elim i' i
      obtain rfl := Subsingleton.elim j' i'
      rfl
    | K_E i' j' =>
      obtain rfl := Subsingleton.elim i' i
      obtain rfl := Subsingleton.elim j' i'
      refine LinearMap.ext fun f => funext fun j => ?_
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, opGen, Module.End.mul_apply,
        LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Kop_apply, Eop_apply, hA, hc2]
      split_ifs with hj
      · rw [wt_succ ht n j]
        ring
      · simp
    | K_F i' j' =>
      obtain rfl := Subsingleton.elim i' i
      obtain rfl := Subsingleton.elim j' i'
      refine LinearMap.ext fun f => funext fun j => ?_
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, opGen, Module.End.mul_apply,
        LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Kop_apply, Fop_apply, hA, hcm2]
      split_ifs with hj
      · have hw := wt_succ ht n ((j : ℕ) - 1)
        rw [show (j : ℕ) - 1 + 1 = j by omega] at hw
        simp only [hw]
        field_simp
      · simp
    | E_F i' =>
      obtain rfl := Subsingleton.elim i' i
      refine LinearMap.ext fun f => funext fun j => ?_
      have hb := bracket ht hs n j
      simp only [map_mul, map_smul, map_sub, FreeAlgebra.lift_ι_apply, opGen,
        Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sub_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, Kop_apply, Kinvop_apply, Eop_apply, Fop_apply,
        Units.val_inv_eq_inv_val]
      by_cases h1 : (j : ℕ) < n <;> by_cases h2 : 0 < (j : ℕ)
      · have e2 : ∀ h : (j : ℕ) - 1 + 1 < n + 1, f ⟨(j : ℕ) - 1 + 1, h⟩ = f j := fun h => by
          rw [fin_pred_succ n j h2]
        simp [h1, h2, e2, show (j : ℕ) - 1 < n by omega] at hb ⊢
        linear_combination (f j) * hb
      · simp [h1, h2] at hb ⊢
        linear_combination (f j) * hb
      · have e2 : ∀ h : (j : ℕ) - 1 + 1 < n + 1, f ⟨(j : ℕ) - 1 + 1, h⟩ = f j := fun h => by
          rw [fin_pred_succ n j h2]
        simp [h1, h2, e2, show (j : ℕ) - 1 < n by omega] at hb ⊢
        linear_combination (f j) * hb
      · simp [h1, h2] at hb ⊢
        linear_combination (f j) * hb
    | E_F_ne i' j' h => exact absurd (Subsingleton.elim i' j') h
    | serre_E i' j' h => exact absurd (Subsingleton.elim i' j') h
    | serre_F i' j' h => exact absurd (Subsingleton.elim i' j') h⟩

/-- `F e_j = e_{j+1}` in `V_n` for `j < n`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Fop_single (n j : ℕ) (hj : j + 1 < n + 1) :
    Fop (k := k) n (Pi.single ⟨j, by omega⟩ 1) = Pi.single ⟨j + 1, hj⟩ 1 := by
  funext x
  rw [Fop_apply]
  by_cases hxj : (x : ℕ) = j + 1
  · have hx : x = ⟨j + 1, hj⟩ := Fin.ext hxj
    subst hx
    simp
  · rw [Pi.single_eq_of_ne (fun h => hxj (by rw [h]))]
    split_ifs with hx0
    · exact Pi.single_eq_of_ne (fun h => hxj (by
        have := congrArg Fin.val h; simp only at this; omega)) _
    · rfl

/-- `F e_n = 0` in `V_n`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Fop_single_last (n : ℕ) :
    Fop (k := k) n (Pi.single ⟨n, by omega⟩ 1) = 0 := by
  funext x
  rw [Fop_apply]
  split_ifs with hx
  · simp only [Pi.single_apply, Fin.ext_iff, Pi.zero_apply]
    split_ifs <;> first | rfl | omega
  · rfl

/-- `F^j e_0 = e_j` in `V_n` for `j ≤ n`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Fop_pow_single_zero (n j : ℕ) (hj : j < n + 1) :
    (Fop (k := k) n ^ j) (Pi.single 0 1) = Pi.single ⟨j, hj⟩ 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih (by omega), Fop_single n j hj]

/-- `F^{n+1} e_0 = 0` in `V_n`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Fop_pow_succ_single_zero (n : ℕ) :
    (Fop (k := k) n ^ (n + 1)) (Pi.single 0 1) = 0 := by
  rw [pow_succ', Module.End.mul_apply, Fop_pow_single_zero n n (by omega), Fop_single_last]

section Ann

variable (i : I) (hA : A i i = 2) (hd : d i ≠ 0) (l : I → ℕ)
include hA hd

/-- The representation `V_n` on a generator is the table `opGen`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem rep_gen (n : ℕ) (g : Gen I) :
    rep A d i hA hd n (UqAt.gen A d (ratParam k) g) =
      opGen (I := I) ((ratParam k ^ d i : (RatFunc k)ˣ) : RatFunc k) n g := by
  simp [rep, UqAt.gen]

/-- The left ideal of the elements of `U_v^rat` that kill `e_0 ∈ V_n`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
def annE (n : ℕ) : Submodule (Uvrat k A d) (Uvrat k A d) where
  carrier := {x | rep A d i hA hd n x (Pi.single 0 1) = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply] at ha hb ⊢
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, Module.End.mul_apply] at hx ⊢
    rw [hx, map_zero]

end Ann

end QuantumGroup.RankOneWeylRep
