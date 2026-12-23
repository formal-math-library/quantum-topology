/-
The quantized enveloping algebra `U_{q²}(𝔰𝔩₂)` as a Hopf algebra given by generators and relations.
-/
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Fin.VecNotation

/-!
# The quantized enveloping algebra `U_{q²}(𝔰𝔩₂)`

For a commutative ring `k` and a unit `q` of `k`, the Hopf algebra `QuantumGroup.Carrier k q` is
the free associative unital `k`-algebra on four letters `K`, `K⁻¹`, `E`, `F` modulo the two-sided
ideal of the relations

`K K⁻¹ = K⁻¹ K = 1`, `K E = q⁴ E K`, `K F = q⁻⁴ F K`, `(q² - q⁻²) (E F - F E) = K - K⁻¹`,

with the comultiplication that is the algebra map with `Δ K = K ⊗ K`, `Δ E = 1 ⊗ E + E ⊗ K`,
`Δ F = K⁻¹ ⊗ F + F ⊗ 1`, and the antipode that is the algebra antihomomorphism with `S K = K⁻¹`,
`S E = -E K⁻¹`, `S F = -K F`.  The counit, which these determine, sends `K` to `1` and `E`, `F`
to `0`.

When `q² - q⁻²` is invertible, as it is in a field of rational functions in a square root of
`q`, the last relation is `E F - F E = (K - K⁻¹) / (q² - q⁻²)`.

The two scalars `q⁴` and `q² - q⁻²` of the relations are `QuantumGroup.UqSqSlTwo.weightScalar`
and `QuantumGroup.UqSqSlTwo.bracketScalar`; the algebra and its structure maps are built for
these two as they stand, and nothing else depends on their values.

## Main definitions

* `QuantumGroup.Carrier k q`: the Hopf algebra `U_{q²}(𝔰𝔩₂)`, as an object of `HopfAlgCat k`.
* `QuantumGroup.UqSqSlTwo.Carrier k q`: its underlying algebra.
* `QuantumGroup.UqSqSlTwo.lift`: the universal property of the algebra.
* `QuantumGroup.UqSqSlTwo.comul`, `counit`, `antipode`: the structure maps.
-/

noncomputable section

open TensorProduct

universe u

namespace QuantumGroup

namespace UqSqSlTwo

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The letter `K` of the free algebra on four letters. -/
abbrev letterK : FreeAlgebra k (Fin 4) := FreeAlgebra.ι k 0

/-- The letter `K⁻¹` of the free algebra on four letters. -/
abbrev letterKinv : FreeAlgebra k (Fin 4) := FreeAlgebra.ι k 1

/-- The letter `E` of the free algebra on four letters. -/
abbrev letterE : FreeAlgebra k (Fin 4) := FreeAlgebra.ι k 2

/-- The letter `F` of the free algebra on four letters. -/
abbrev letterF : FreeAlgebra k (Fin 4) := FreeAlgebra.ι k 3

variable {k} in
/-- The scalar `q⁴` of the relations `K E = q⁴ E K` and `K F = q⁻⁴ F K`. -/
def weightScalar : kˣ :=
  q ^ 4

/-- The scalar `q² - q⁻²` of the relation `(q² - q⁻²) (E F - F E) = K - K⁻¹`. -/
def bracketScalar : k :=
  (q : k) ^ 2 - ((q⁻¹ : kˣ) : k) ^ 2

/-- The defining relations of `U_{q²}(𝔰𝔩₂)`, each as the pair of its two sides: `K K⁻¹ = 1`,
`K⁻¹ K = 1`, `K E = q⁴ E K`, `K F = q⁻⁴ F K` and `(q² - q⁻²) (E F - F E) = K - K⁻¹`. -/
def relators : List (FreeAlgebra k (Fin 4) × FreeAlgebra k (Fin 4)) :=
  [(letterK k * letterKinv k, 1),
    (letterKinv k * letterK k, 1),
    (letterK k * letterE k, (weightScalar q : k) • (letterE k * letterK k)),
    (letterK k * letterF k, (↑(weightScalar q)⁻¹ : k) • (letterF k * letterK k)),
    (bracketScalar k q • (letterE k * letterF k - letterF k * letterE k),
      letterK k - letterKinv k)]

/-- Two elements of the free algebra are related when they are the two sides of a defining
relation. -/
def Rel (a b : FreeAlgebra k (Fin 4)) : Prop :=
  (a, b) ∈ relators k q

/-- The underlying algebra of `U_{q²}(𝔰𝔩₂)` over `k`: the free associative unital algebra on the
letters `K`, `K⁻¹`, `E`, `F` modulo the two-sided ideal of the relations `K K⁻¹ = K⁻¹ K = 1`,
`K E = q⁴ E K`, `K F = q⁻⁴ F K` and `(q² - q⁻²) (E F - F E) = K - K⁻¹`, and no others. -/
abbrev Carrier : Type u :=
  RingQuot (Rel k q)

variable {k q}

/-- The generator `K`. -/
abbrev K : Carrier k q := RingQuot.mkAlgHom k (Rel k q) (letterK k)

/-- The generator `K⁻¹`. -/
abbrev Kinv : Carrier k q := RingQuot.mkAlgHom k (Rel k q) (letterKinv k)

/-- The generator `E`. -/
abbrev E : Carrier k q := RingQuot.mkAlgHom k (Rel k q) (letterE k)

/-- The generator `F`. -/
abbrev F : Carrier k q := RingQuot.mkAlgHom k (Rel k q) (letterF k)

/-- A condition holds for the two sides of every defining relation if and only if it holds for
each of the five. -/
theorem forall_mem_relators {P : FreeAlgebra k (Fin 4) × FreeAlgebra k (Fin 4) → Prop} :
    (∀ p ∈ relators k q, P p) ↔
      P (letterK k * letterKinv k, 1) ∧ P (letterKinv k * letterK k, 1) ∧
        P (letterK k * letterE k, (weightScalar q : k) • (letterE k * letterK k)) ∧
        P (letterK k * letterF k, (↑(weightScalar q)⁻¹ : k) • (letterF k * letterK k)) ∧
        P (bracketScalar k q •
          (letterE k * letterF k - letterF k * letterE k), letterK k - letterKinv k) := by
  simp [relators]

/-- Four elements of a `k`-algebra respect the defining relations if and only if they satisfy
the five equations. -/
theorem respects_iff {A : Type*} [Ring A] [Algebra k A] (x : Fin 4 → A) :
    (∀ p ∈ relators k q, FreeAlgebra.lift k x p.1 = FreeAlgebra.lift k x p.2) ↔
      x 0 * x 1 = 1 ∧ x 1 * x 0 = 1 ∧ x 0 * x 2 = (weightScalar q : k) • (x 2 * x 0) ∧
        x 0 * x 3 = (↑(weightScalar q)⁻¹ : k) • (x 3 * x 0) ∧
        bracketScalar k q • (x 2 * x 3 - x 3 * x 2) = x 0 - x 1 := by
  rw [forall_mem_relators]
  simp

/-- The universal property of `U_{q²}(𝔰𝔩₂)`: four elements of a `k`-algebra that respect the
defining relations are the images of `K`, `K⁻¹`, `E`, `F` under an algebra map. -/
def lift {A : Type*} [Ring A] [Algebra k A] (x : Fin 4 → A)
    (h : ∀ p ∈ relators k q, FreeAlgebra.lift k x p.1 = FreeAlgebra.lift k x p.2) :
    Carrier k q →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k x, fun _ _ hab => h _ hab⟩

section lift

variable {A : Type*} [Ring A] [Algebra k A] (x : Fin 4 → A)
  (h : ∀ p ∈ relators k q, FreeAlgebra.lift k x p.1 = FreeAlgebra.lift k x p.2)

@[simp] theorem lift_K : lift x h K = x 0 := by simp [lift]

@[simp] theorem lift_Kinv : lift x h Kinv = x 1 := by simp [lift]

@[simp] theorem lift_E : lift x h E = x 2 := by simp [lift]

@[simp] theorem lift_F : lift x h F = x 3 := by simp [lift]

end lift

/-- Two algebra maps out of `U_{q²}(𝔰𝔩₂)` that agree on `K`, `K⁻¹`, `E`, `F` are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra k A] {f g : Carrier k q →ₐ[k] A}
    (hK : f K = g K) (hKinv : f Kinv = g Kinv) (hE : f E = g E) (hF : f F = g F) : f = g :=
  RingQuot.ringQuot_ext' k f g <| FreeAlgebra.hom_ext <| funext fun i =>
    match i with
    | 0 => hK
    | 1 => hKinv
    | 2 => hE
    | 3 => hF

/-- Induction on `U_{q²}(𝔰𝔩₂)`: a property of scalars and of `K`, `K⁻¹`, `E`, `F` that passes to
products and sums holds for every element. -/
theorem induction_on {P : Carrier k q → Prop} (x : Carrier k q)
    (scalar : ∀ r, P (algebraMap k _ r)) (hK : P K) (hKinv : P Kinv) (hE : P E) (hF : P F)
    (mul : ∀ a b, P a → P b → P (a * b)) (add : ∀ a b, P a → P b → P (a + b)) : P x := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k q) x
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact scalar r
  | grade1 i =>
    match i with
    | 0 => exact hK
    | 1 => exact hKinv
    | 2 => exact hE
    | 3 => exact hF
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

/-- The two sides of a defining relation have the same class. -/
theorem mk_eq_of_mem {p : FreeAlgebra k (Fin 4) × FreeAlgebra k (Fin 4)} (hp : p ∈ relators k q) :
    RingQuot.mkAlgHom k (Rel k q) p.1 = RingQuot.mkAlgHom k (Rel k q) p.2 :=
  RingQuot.mkAlgHom_rel k hp

theorem K_mul_Kinv : (K * Kinv : Carrier k q) = 1 := by
  simpa only [map_mul, map_one] using
    (forall_mem_relators.1 fun p hp => mk_eq_of_mem (k := k) (q := q) hp).1

theorem Kinv_mul_K : (Kinv * K : Carrier k q) = 1 := by
  simpa only [map_mul, map_one] using
    (forall_mem_relators.1 fun p hp => mk_eq_of_mem (k := k) (q := q) hp).2.1

theorem K_mul_E : (K * E : Carrier k q) = (weightScalar q : k) • (E * K) := by
  simpa only [map_mul, map_smul] using
    (forall_mem_relators.1 fun p hp => mk_eq_of_mem (k := k) (q := q) hp).2.2.1

theorem K_mul_F : (K * F : Carrier k q) = (↑(weightScalar q)⁻¹ : k) • (F * K) := by
  simpa only [map_mul, map_smul] using
    (forall_mem_relators.1 fun p hp => mk_eq_of_mem (k := k) (q := q) hp).2.2.2.1

theorem smul_E_mul_F_sub :
    bracketScalar k q • (E * F - F * E : Carrier k q) = K - Kinv := by
  simpa only [map_mul, map_smul, map_sub] using
    (forall_mem_relators.1 fun p hp => mk_eq_of_mem (k := k) (q := q) hp).2.2.2.2

theorem E_mul_Kinv : (E * Kinv : Carrier k q) = (weightScalar q : k) • (Kinv * E) := by
  calc (E * Kinv : Carrier k q) = Kinv * (K * E) * Kinv := by
        rw [← mul_assoc, Kinv_mul_K, one_mul]
    _ = (weightScalar q : k) • (Kinv * E) := by
        rw [K_mul_E, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, K_mul_Kinv, mul_one]

theorem Kinv_mul_K_mul (x : Carrier k q) : Kinv * (K * x) = x := by
  rw [← mul_assoc, Kinv_mul_K, one_mul]

/-! ### The comultiplication -/

variable (k q) in
/-- The values of the comultiplication on `K`, `K⁻¹`, `E`, `F`, in this order. -/
def comulGen : Fin 4 → Carrier k q ⊗[k] Carrier k q :=
  ![K ⊗ₜ K, Kinv ⊗ₜ Kinv, 1 ⊗ₜ E + E ⊗ₜ K, Kinv ⊗ₜ F + F ⊗ₜ 1]

theorem comulGen_respects : ∀ p ∈ relators k q,
    FreeAlgebra.lift k (comulGen k q) p.1 = FreeAlgebra.lift k (comulGen k q) p.2 := by
  refine (respects_iff (comulGen k q)).2 ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (K ⊗ₜ[k] K : Carrier k q ⊗[k] Carrier k q) * Kinv ⊗ₜ[k] Kinv = 1
    rw [Algebra.TensorProduct.tmul_mul_tmul, K_mul_Kinv, Algebra.TensorProduct.one_def]
  · change (Kinv ⊗ₜ[k] Kinv : Carrier k q ⊗[k] Carrier k q) * K ⊗ₜ[k] K = 1
    rw [Algebra.TensorProduct.tmul_mul_tmul, Kinv_mul_K, Algebra.TensorProduct.one_def]
  · change (K ⊗ₜ[k] K : Carrier k q ⊗[k] Carrier k q) * (1 ⊗ₜ[k] E + E ⊗ₜ[k] K) =
      (weightScalar q : k) • ((1 ⊗ₜ[k] E + E ⊗ₜ[k] K) * K ⊗ₜ[k] K)
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K_mul_E,
      tmul_smul, ← smul_tmul', smul_add]
  · change (K ⊗ₜ[k] K : Carrier k q ⊗[k] Carrier k q) * (Kinv ⊗ₜ[k] F + F ⊗ₜ[k] 1) =
      (↑(weightScalar q)⁻¹ : k) • ((Kinv ⊗ₜ[k] F + F ⊗ₜ[k] 1) * K ⊗ₜ[k] K)
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K_mul_F,
      K_mul_Kinv, Kinv_mul_K, tmul_smul, ← smul_tmul', smul_add]
  · change bracketScalar k q •
        (((1 : Carrier k q) ⊗ₜ[k] (E : Carrier k q) + E ⊗ₜ[k] K) *
            (Kinv ⊗ₜ[k] F + F ⊗ₜ[k] 1) -
          (Kinv ⊗ₜ[k] F + F ⊗ₜ[k] 1) * (1 ⊗ₜ[k] E + E ⊗ₜ[k] K)) =
      K ⊗ₜ[k] K - Kinv ⊗ₜ[k] Kinv
    have key : ((1 : Carrier k q) ⊗ₜ[k] (E : Carrier k q) + E ⊗ₜ[k] K) *
          (Kinv ⊗ₜ[k] F + F ⊗ₜ[k] 1) -
        (Kinv ⊗ₜ[k] F + F ⊗ₜ[k] 1) * (1 ⊗ₜ[k] E + E ⊗ₜ[k] K) =
        (Kinv : Carrier k q) ⊗ₜ[k] (E * F - F * E : Carrier k q) +
          (E * F - F * E : Carrier k q) ⊗ₜ[k] (K : Carrier k q) := by
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        E_mul_Kinv, K_mul_F, smul_tmul', tmul_smul, smul_smul, Units.inv_mul, one_smul,
        tmul_sub, sub_tmul]
      abel
    rw [key, smul_add, ← tmul_smul, smul_tmul', smul_E_mul_F_sub, tmul_sub, sub_tmul]
    abel

variable (k q) in
/-- The comultiplication `Δ` of `U_{q²}(𝔰𝔩₂)`: the algebra map with `Δ K = K ⊗ K`,
`Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`, `Δ E = 1 ⊗ E + E ⊗ K` and `Δ F = K⁻¹ ⊗ F + F ⊗ 1`. -/
def comul : Carrier k q →ₐ[k] Carrier k q ⊗[k] Carrier k q :=
  lift (comulGen k q) comulGen_respects

@[simp] theorem comul_K : comul k q K = K ⊗ₜ K := lift_K _ _

@[simp] theorem comul_Kinv : comul k q Kinv = Kinv ⊗ₜ Kinv := lift_Kinv _ _

@[simp] theorem comul_E : comul k q E = 1 ⊗ₜ E + E ⊗ₜ K := lift_E _ _

@[simp] theorem comul_F : comul k q F = Kinv ⊗ₜ F + F ⊗ₜ 1 := lift_F _ _

/-! ### The counit -/

variable (k) in
/-- The values of the counit on `K`, `K⁻¹`, `E`, `F`, in this order. -/
def counitGen : Fin 4 → k :=
  ![1, 1, 0, 0]

theorem counitGen_respects : ∀ p ∈ relators k q,
    FreeAlgebra.lift k (counitGen k) p.1 = FreeAlgebra.lift k (counitGen k) p.2 := by
  rw [respects_iff]
  simp [counitGen]

variable (k q) in
/-- The counit `ε` of `U_{q²}(𝔰𝔩₂)`: the algebra map with `ε K = ε K⁻¹ = 1` and
`ε E = ε F = 0`. -/
def counit : Carrier k q →ₐ[k] k :=
  lift (counitGen k) counitGen_respects

@[simp] theorem counit_K : counit k q K = 1 := lift_K _ _

@[simp] theorem counit_Kinv : counit k q Kinv = 1 := lift_Kinv _ _

@[simp] theorem counit_E : counit k q E = 0 := lift_E _ _

@[simp] theorem counit_F : counit k q F = 0 := lift_F _ _

theorem comul_coassoc :
    (Algebra.TensorProduct.assoc k k k (Carrier k q) (Carrier k q)
        (Carrier k q)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comul k q) (AlgHom.id k (Carrier k q))).comp (comul k q)) =
      (Algebra.TensorProduct.map (AlgHom.id k (Carrier k q)) (comul k q)).comp (comul k q) := by
  apply algHom_ext <;>
    simp [Algebra.TensorProduct.one_def, tmul_add, add_tmul, add_assoc]

theorem counit_rTensor_comul :
    (Algebra.TensorProduct.map (counit k q) (AlgHom.id k (Carrier k q))).comp (comul k q) =
      (Algebra.TensorProduct.lid k (Carrier k q)).symm.toAlgHom := by
  apply algHom_ext <;> simp

theorem counit_lTensor_comul :
    (Algebra.TensorProduct.map (AlgHom.id k (Carrier k q)) (counit k q)).comp (comul k q) =
      (Algebra.TensorProduct.rid k k (Carrier k q)).symm.toAlgHom := by
  apply algHom_ext <;> simp

variable (k q) in
/-- `U_{q²}(𝔰𝔩₂)` as a bialgebra, under `Δ` and `ε`. -/
@[reducible]
def bialgebra : Bialgebra k (Carrier k q) :=
  Bialgebra.ofAlgHom (comul k q) (counit k q) comul_coassoc counit_rTensor_comul
    counit_lTensor_comul

/-! ### The antipode -/

variable (k q) in
/-- The values of the antipode on `K`, `K⁻¹`, `E`, `F`, in this order, in the opposite
algebra. -/
def antipodeGen : Fin 4 → (Carrier k q)ᵐᵒᵖ :=
  ![.op Kinv, .op K, .op (-(E * Kinv)), .op (-(K * F))]

theorem antipodeGen_respects : ∀ p ∈ relators k q,
    FreeAlgebra.lift k (antipodeGen k q) p.1 = FreeAlgebra.lift k (antipodeGen k q) p.2 := by
  have hnm (x y : Carrier k q) : -x * y = -(x * y) := neg_mul x y
  have hmn (x y : Carrier k q) : x * -y = -(x * y) := mul_neg x y
  have hsn (c : k) (x : Carrier k q) : c • -x = -(c • x) := smul_neg c x
  have hni (x y : Carrier k q) : -x = -y ↔ x = y := neg_inj
  have hnn (x y : Carrier k q) : -x * -y = x * y := neg_mul_neg x y
  rw [respects_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply MulOpposite.unop_injective
  · exact K_mul_Kinv
  · exact Kinv_mul_K
  · change -(E * Kinv) * Kinv = (weightScalar q : k) • (Kinv * -(E * Kinv) : Carrier k q)
    rw [hnm, hmn, hsn, hni]
    conv_lhs => rw [E_mul_Kinv]
    rw [smul_mul_assoc, mul_assoc]
  · change -(K * F) * Kinv = (↑(weightScalar q)⁻¹ : k) • (Kinv * -(K * F) : Carrier k q)
    rw [hnm, hmn, hsn, hni, Kinv_mul_K_mul, K_mul_F, smul_mul_assoc, mul_assoc, K_mul_Kinv,
      mul_one]
  · change bracketScalar k q •
        (-(K * F) * -(E * Kinv) - -(E * Kinv) * -(K * F) : Carrier k q) = Kinv - K
    rw [hnn, hnn]
    have h1 : (K * F * (E * Kinv) : Carrier k q) = F * E := by
      rw [K_mul_F, E_mul_Kinv, smul_mul_smul_comm, Units.inv_mul, one_smul, mul_assoc,
        ← mul_assoc K, K_mul_Kinv, one_mul]
    have h2 : (E * Kinv * (K * F) : Carrier k q) = E * F := by
      rw [mul_assoc, Kinv_mul_K_mul]
    rw [h1, h2, ← neg_sub (E * F : Carrier k q), smul_neg, smul_E_mul_F_sub, neg_sub]

variable (k q) in
/-- The antipode of `U_{q²}(𝔰𝔩₂)` as an algebra map to the opposite algebra, that is, as an
algebra antihomomorphism: `S K = K⁻¹`, `S K⁻¹ = K`, `S E = -E K⁻¹` and `S F = -K F`. -/
def antipodeHom : Carrier k q →ₐ[k] (Carrier k q)ᵐᵒᵖ :=
  lift (antipodeGen k q) antipodeGen_respects

variable (k q) in
/-- The antipode `S` of `U_{q²}(𝔰𝔩₂)` as a linear map. -/
def antipode : Carrier k q →ₗ[k] Carrier k q :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (antipodeHom k q).toLinearMap

theorem antipode_apply (x : Carrier k q) : antipode k q x = (antipodeHom k q x).unop := rfl

@[simp] theorem antipode_K : antipode k q K = Kinv :=
  congrArg MulOpposite.unop (lift_K _ _)

@[simp] theorem antipode_Kinv : antipode k q Kinv = K :=
  congrArg MulOpposite.unop (lift_Kinv _ _)

@[simp] theorem antipode_E : antipode k q E = -(E * Kinv) :=
  congrArg MulOpposite.unop (lift_E _ _)

@[simp] theorem antipode_F : antipode k q F = -(K * F) :=
  congrArg MulOpposite.unop (lift_F _ _)

theorem antipode_mul (x y : Carrier k q) :
    antipode k q (x * y) = antipode k q y * antipode k q x := by
  simp [antipode_apply]

@[simp] theorem antipode_one : antipode k q (1 : Carrier k q) = 1 := by
  simp [antipode_apply]

@[simp] theorem antipode_algebraMap (r : k) :
    antipode k q (algebraMap k (Carrier k q) r) = algebraMap k (Carrier k q) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]

/-- The antipode law `μ (S ⊗ id) Δ = η ε`, on elements. -/
theorem mul_antipode_rTensor_comul (x : Carrier k q) :
    LinearMap.mul' k (Carrier k q) ((antipode k q).rTensor (Carrier k q) (comul k q x)) =
      algebraMap k (Carrier k q) (counit k q x) := by
  let m (z : Carrier k q) :=
    LinearMap.mul' k (Carrier k q) ∘ₗ map (LinearMap.mulRight k z ∘ₗ antipode k q) .id
  have hm (z a b : Carrier k q) : m z (a ⊗ₜ b) = antipode k q a * z * b := by simp [m]
  have key (u v : Carrier k q ⊗[k] Carrier k q) : m 1 (u * v) = m (m 1 u) v := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction u using TensorProduct.induction_on with
      | zero => simp [hm]
      | tmul c d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, hm, antipode_mul, mul_one, mul_assoc]
      | add u u' hu hu' => simp only [add_mul, map_add, hu, hu', hm, mul_add]
    | add v v' hv hv' => simp only [mul_add, map_add, hv, hv']
  have hsc (c : k) (w : Carrier k q ⊗[k] Carrier k q) :
      m (algebraMap k _ c) w = c • m 1 w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp only [hm, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc]
    | add w w' hw hw' => simp only [map_add, hw, hw', smul_add]
  have hF (w : Carrier k q ⊗[k] Carrier k q) :
      LinearMap.mul' k (Carrier k q) ((antipode k q).rTensor (Carrier k q) w) = m 1 w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hm]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  rw [hF]
  have hnm (x y : Carrier k q) : -x * y = -(x * y) := neg_mul x y
  induction x using induction_on with
  | scalar r => simp [hm, Algebra.TensorProduct.algebraMap_apply]
  | hK => rw [comul_K, hm, antipode_K, mul_one, Kinv_mul_K, counit_K, map_one]
  | hKinv => rw [comul_Kinv, hm, antipode_Kinv, mul_one, K_mul_Kinv, counit_Kinv, map_one]
  | hE =>
    rw [comul_E, map_add, hm, hm, antipode_one, antipode_E, one_mul, one_mul, mul_one, hnm,
      mul_assoc, Kinv_mul_K, mul_one, add_neg_cancel, counit_E, map_zero]
  | hF =>
    rw [comul_F, map_add, hm, hm, antipode_Kinv, antipode_F, mul_one, mul_one, mul_one,
      add_neg_cancel, counit_F, map_zero]
  | mul a b ha hb => rw [map_mul, key, ha, hsc, hb, Algebra.smul_def, map_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- The antipode law `μ (id ⊗ S) Δ = η ε`, on elements. -/
theorem mul_antipode_lTensor_comul (x : Carrier k q) :
    LinearMap.mul' k (Carrier k q) ((antipode k q).lTensor (Carrier k q) (comul k q x)) =
      algebraMap k (Carrier k q) (counit k q x) := by
  let m (z : Carrier k q) :=
    LinearMap.mul' k (Carrier k q) ∘ₗ map (LinearMap.mulRight k z) (antipode k q)
  have hm (z a b : Carrier k q) : m z (a ⊗ₜ b) = a * z * antipode k q b := by simp [m]
  have key (u v : Carrier k q ⊗[k] Carrier k q) : m 1 (u * v) = m (m 1 v) u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      induction v using TensorProduct.induction_on with
      | zero => simp [hm]
      | tmul a b =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, hm, antipode_mul, mul_one, mul_assoc]
      | add v v' hv hv' => simp only [mul_add, map_add, hv, hv', hm, add_mul]
    | add u u' hu hu' => simp only [add_mul, map_add, hu, hu']
  have hsc (c : k) (w : Carrier k q ⊗[k] Carrier k q) :
      m (algebraMap k _ c) w = c • m 1 w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp only [hm, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc]
    | add w w' hw hw' => simp only [map_add, hw, hw', smul_add]
  have hF (w : Carrier k q ⊗[k] Carrier k q) :
      LinearMap.mul' k (Carrier k q) ((antipode k q).lTensor (Carrier k q) w) = m 1 w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hm]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  rw [hF]
  have hmn (x y : Carrier k q) : x * -y = -(x * y) := mul_neg x y
  induction x using induction_on with
  | scalar r => simp [hm, Algebra.TensorProduct.algebraMap_apply]
  | hK => rw [comul_K, hm, antipode_K, mul_one, K_mul_Kinv, counit_K, map_one]
  | hKinv => rw [comul_Kinv, hm, antipode_Kinv, mul_one, Kinv_mul_K, counit_Kinv, map_one]
  | hE =>
    rw [comul_E, map_add, hm, hm, antipode_K, antipode_E, one_mul, one_mul, mul_one,
      neg_add_cancel, counit_E, map_zero]
  | hF =>
    rw [comul_F, map_add, hm, hm, antipode_one, antipode_F, mul_one, mul_one, mul_one, hmn,
      Kinv_mul_K_mul, neg_add_cancel, counit_F, map_zero]
  | mul a b ha hb =>
    rw [map_mul, key, hb, hsc, ha, Algebra.smul_def, map_mul, map_mul]
    exact Algebra.commutes _ _
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

variable (k q) in
/-- The Hopf algebra structure of `U_{q²}(𝔰𝔩₂)`: the comultiplication `Δ`, the counit `ε` and the
antipode `S`. -/
instance hopfAlgebra : HopfAlgebra k (Carrier k q) :=
  { bialgebra k q with
    antipode := antipode k q
    mul_antipode_rTensor_comul := LinearMap.ext mul_antipode_rTensor_comul
    mul_antipode_lTensor_comul := LinearMap.ext mul_antipode_lTensor_comul }

end UqSqSlTwo

/-- The Hopf algebra `U_{q²}(𝔰𝔩₂)`, the quantized enveloping algebra of `𝔰𝔩₂`: the algebra
presented by generators `K`, `K⁻¹`, `E`, `F` and the relations `K K⁻¹ = K⁻¹ K = 1`,
`K E = q⁴ E K`, `K F = q⁻⁴ F K`, `(q² - q⁻²) (E F - F E) = K - K⁻¹`, with the comultiplication
`Δ K = K ⊗ K`, `Δ E = 1 ⊗ E + E ⊗ K`, `Δ F = K⁻¹ ⊗ F + F ⊗ 1`, the counit `ε K = 1`,
`ε E = ε F = 0` and the antipode `S K = K⁻¹`, `S E = -E K⁻¹`, `S F = -K F`.

The source works over the field `ℚ(q^{1/2})`, where `q² - q⁻²` is invertible and the last
relation reads `E F - F E = (K - K⁻¹) / (q² - q⁻²)`; here `k` is any commutative ring and `q`
any unit of `k`, and the relation is imposed with the denominator cleared.

See more: costantino-le-stated-skein p.30
See more: costantino-le-stated-skein p.30
Convention: any commutative ring `k` and unit `q` of `k` replace `ℚ(q^{1/2})` and `q = (q^{1/2})²`; the last relation is imposed as `(q² - q⁻²)(E F - F E) = K - K⁻¹`, the source's relation wherever `q² - q⁻²` is invertible. -/
abbrev UqSqSlTwo (k : Type u) [CommRing k] (q : kˣ) : HopfAlgCat.{u} k :=
  HopfAlgCat.of k (UqSqSlTwo.Carrier k q)

end QuantumGroup

end
