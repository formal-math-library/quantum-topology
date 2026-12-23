import Canon.Other.Proofs.QuantumGroup.RootDatum
import Canon.Other.Proofs.QuantumGroup.Serre
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Field.Basic

/-!
# The Drinfeld–Jimbo quantum group

For a root datum `R` of a Cartan datum with lattice `X`, a field `k` and a unit `q` of `k`, the
quantum group `U_q(R)` is presented by generators `E i`, `F i` (`i : I`) and `K γ` (`γ : X`).

## Main definitions

* `Canon.QuantumGroup R q`: the algebra, with generators `E`, `F`, `K` and `Ki i = K (α_i)`.
* `Canon.QuantumGroup.lift`: its universal property.
* `Canon.QuantumGroup.negativePart`, `zeroPart`, `positivePart`: the subalgebras of the triangular
  decomposition.
-/

noncomputable section

namespace Canon

namespace RootDatum

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] (R : RootDatum D X)
  {k : Type*} [Field k] (q : kˣ) {A : Type*} [Ring A] [Algebra k A]

/-- The defining relations of the quantum group of `R` at `q`, read at elements `e i`, `f i`,
`κ γ` of an algebra: the pairs (left-hand side, right-hand side).




-/
inductive QuantumGroupRel (e f : I → A) (κ : X → A) : A → A → Prop
  | K_zero : QuantumGroupRel e f κ (κ 0) 1
  | K_add (γ δ : X) : QuantumGroupRel e f κ (κ γ * κ δ) (κ (γ + δ))
  | K_mul_E (γ : X) (i : I) : QuantumGroupRel e f κ (κ γ * e i)
      (((q ^ ((D.d i : ℤ) * R.coroot i γ) : kˣ) : k) • (e i * κ γ))
  | K_mul_F (γ : X) (i : I) : QuantumGroupRel e f κ (κ γ * f i)
      (((q ^ (-((D.d i : ℤ) * R.coroot i γ)) : kˣ) : k) • (f i * κ γ))
  | E_mul_F_self (i : I) : QuantumGroupRel e f κ (e i * f i - f i * e i)
      ((((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ))⁻¹ •
        (κ (R.root i) - κ (-R.root i)))
  | E_mul_F_ne (i j : I) (h : i ≠ j) : QuantumGroupRel e f κ (e i * f j) (f j * e i)
  | serre_E (i j : I) (h : i ≠ j) : QuantumGroupRel e f κ (D.quantumSerre q e i j) 0
  | serre_F (i j : I) (h : i ≠ j) : QuantumGroupRel e f κ (D.quantumSerre q f i j) 0

lemma QuantumGroupRel.map {B : Type*} [Ring B] [Algebra k B] (φ : A →ₐ[k] B) {e f : I → A}
    {κ : X → A} {a b : A} (h : R.QuantumGroupRel q e f κ a b) :
    R.QuantumGroupRel q (fun i => φ (e i)) (fun i => φ (f i)) (fun γ => φ (κ γ)) (φ a) (φ b) := by
  cases h <;> simp only [map_mul, map_sub, map_smul, map_zero, map_one,
    CartanDatum.map_quantumSerre]
  all_goals constructor
  all_goals assumption

/-- The free algebra on the symbols `E i`, `F i`, `K γ`. -/
abbrev QuantumGroupFree (_R : RootDatum D X) (k : Type*) [Field k] : Type _ :=
  FreeAlgebra k (I ⊕ I ⊕ X)

/-- The defining relations, read on the symbols of the free algebra. -/
def freeRel : R.QuantumGroupFree k → R.QuantumGroupFree k → Prop :=
  R.QuantumGroupRel q (fun i => FreeAlgebra.ι k (Sum.inl i))
    (fun i => FreeAlgebra.ι k (Sum.inr (Sum.inl i)))
    (fun γ => FreeAlgebra.ι k (Sum.inr (Sum.inr γ)))

end RootDatum

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X]
  {k : Type*} [Field k]

/-- The Drinfeld–Jimbo quantum group of a root datum at a unit `q` of a field `k`: the unital
`k`-algebra on generators `E i`, `F i`, `K γ` subject to the defining relations.




-/
def QuantumGroup (R : RootDatum D X) (q : kˣ) : Type _ := RingQuot (R.freeRel q)

namespace QuantumGroup

variable {R : RootDatum D X} {q : kˣ}

instance : Ring (QuantumGroup R q) := inferInstanceAs (Ring (RingQuot (R.freeRel q)))

instance : Algebra k (QuantumGroup R q) := inferInstanceAs (Algebra k (RingQuot (R.freeRel q)))

variable (R q) in
/-- The quotient map from the free algebra. -/
def mk : R.QuantumGroupFree k →ₐ[k] QuantumGroup R q :=
  RingQuot.mkAlgHom k (R.freeRel q)

/-- The generator `E_i`.


-/
def E (i : I) : QuantumGroup R q := mk R q (FreeAlgebra.ι k (Sum.inl i))

/-- The generator `F_i`.


-/
def F (i : I) : QuantumGroup R q := mk R q (FreeAlgebra.ι k (Sum.inr (Sum.inl i)))

/-- The generator `K_γ`, for `γ` in the lattice.


-/
def K (γ : X) : QuantumGroup R q := mk R q (FreeAlgebra.ι k (Sum.inr (Sum.inr γ)))

/-- The element `K_i`, which is `K_γ` at the simple root `γ = α_i`.


-/
def Ki (i : I) : QuantumGroup R q := K (R.root i)

lemma mk_rel {a b : R.QuantumGroupFree k} (h : R.freeRel q a b) : mk R q a = mk R q b :=
  RingQuot.mkAlgHom_rel k h

/-- The generators satisfy the defining relations. -/
lemma eq_of_rel {a b : QuantumGroup R q}
    (h : R.QuantumGroupRel q (E (R := R) (q := q)) F K a b) : a = b := by
  cases h with
  | K_zero => simpa [K] using mk_rel (R := R) (q := q) .K_zero
  | K_add γ δ => simpa [K] using mk_rel (R := R) (q := q) (.K_add γ δ)
  | K_mul_E γ i => simpa [K, E] using mk_rel (R := R) (q := q) (.K_mul_E γ i)
  | K_mul_F γ i => simpa [K, F] using mk_rel (R := R) (q := q) (.K_mul_F γ i)
  | E_mul_F_self i => simpa [K, E, F] using mk_rel (R := R) (q := q) (.E_mul_F_self i)
  | E_mul_F_ne i j h => simpa [E, F] using mk_rel (R := R) (q := q) (.E_mul_F_ne i j h)
  | serre_E i j h =>
    change D.quantumSerre q (fun l => mk R q (FreeAlgebra.ι k (Sum.inl l))) i j = 0
    simpa [CartanDatum.map_quantumSerre] using mk_rel (R := R) (q := q) (.serre_E i j h)
  | serre_F i j h =>
    change D.quantumSerre q (fun l => mk R q (FreeAlgebra.ι k (Sum.inr (Sum.inl l)))) i j = 0
    simpa [CartanDatum.map_quantumSerre] using mk_rel (R := R) (q := q) (.serre_F i j h)

variable {A : Type*} [Ring A] [Algebra k A]

/-- Elements of an algebra that satisfy the defining relations give a unique homomorphism from the
quantum group. -/
def lift (e f : I → A) (κ : X → A)
    (h : ∀ ⦃a b⦄, R.QuantumGroupRel q e f κ a b → a = b) : QuantumGroup R q →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (Sum.elim e (Sum.elim f κ)), fun a b hab => by
    simpa using h (by simpa using hab.map R q (FreeAlgebra.lift k (Sum.elim e (Sum.elim f κ))))⟩

variable (e f : I → A) (κ : X → A) (h : ∀ ⦃a b⦄, R.QuantumGroupRel q e f κ a b → a = b)

@[simp] lemma lift_E (i : I) : lift e f κ h (E i) = e i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)

@[simp] lemma lift_F (i : I) : lift e f κ h (F i) = f i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)

@[simp] lemma lift_K (γ : X) : lift e f κ h (K γ) = κ γ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)

/-- Two homomorphisms that agree on all generators are equal. -/
@[ext] lemma algHom_ext {φ ψ : QuantumGroup R q →ₐ[k] A} (hE : ∀ i, φ (E i) = ψ (E i))
    (hF : ∀ i, φ (F i) = ψ (F i)) (hK : ∀ γ, φ (K γ) = ψ (K γ)) : φ = ψ := by
  refine RingQuot.ringQuot_ext' k φ ψ (FreeAlgebra.hom_ext ?_)
  funext x
  rcases x with i | i | γ
  exacts [hE i, hF i, hK γ]

@[simp] lemma K_zero : (K 0 : QuantumGroup R q) = 1 := eq_of_rel .K_zero

lemma K_mul_K (γ δ : X) : (K γ : QuantumGroup R q) * K δ = K (γ + δ) :=
  eq_of_rel (.K_add γ δ)

lemma K_mul_E (γ : X) (i : I) : (K γ : QuantumGroup R q) * E i =
    ((q ^ ((D.d i : ℤ) * R.coroot i γ) : kˣ) : k) • (E i * K γ) :=
  eq_of_rel (.K_mul_E γ i)

lemma K_mul_F (γ : X) (i : I) : (K γ : QuantumGroup R q) * F i =
    ((q ^ (-((D.d i : ℤ) * R.coroot i γ)) : kˣ) : k) • (F i * K γ) :=
  eq_of_rel (.K_mul_F γ i)

lemma E_mul_F_self (i : I) : (E i : QuantumGroup R q) * F i - F i * E i =
    (((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ))⁻¹ • (Ki i - K (-R.root i)) :=
  eq_of_rel (.E_mul_F_self i)

lemma E_mul_F_of_ne {i j : I} (h : i ≠ j) : (E i : QuantumGroup R q) * F j = F j * E i :=
  eq_of_rel (.E_mul_F_ne i j h)

lemma quantumSerre_E {i j : I} (h : i ≠ j) :
    D.quantumSerre q (E (R := R) (q := q)) i j = 0 :=
  eq_of_rel (.serre_E i j h)

lemma quantumSerre_F {i j : I} (h : i ≠ j) :
    D.quantumSerre q (F (R := R) (q := q)) i j = 0 :=
  eq_of_rel (.serre_F i j h)

lemma Ki_eq (i : I) : (Ki i : QuantumGroup R q) = K (R.root i) := rfl

lemma K_comm (γ δ : X) : (K γ : QuantumGroup R q) * K δ = K δ * K γ := by
  rw [K_mul_K, K_mul_K, add_comm]

@[simp] lemma K_mul_K_neg (γ : X) : (K γ : QuantumGroup R q) * K (-γ) = 1 := by
  rw [K_mul_K, add_neg_cancel, K_zero]

@[simp] lemma K_neg_mul_K (γ : X) : (K (-γ) : QuantumGroup R q) * K γ = 1 := by
  rw [K_mul_K, neg_add_cancel, K_zero]

/-- The defining relation `K_i E_j = q_i ^ a_ij • E_j K_i`. -/
lemma Ki_mul_E (i j : I) : (Ki i : QuantumGroup R q) * E j =
    (((q ^ D.d i) ^ D.a i j : kˣ) : k) • (E j * Ki i) := by
  rw [Ki_eq, K_mul_E, R.coroot_root, ← D.symmetrizable i j, zpow_mul, zpow_natCast]

/-- The defining relation `K_i F_j = q_i ^ (-a_ij) • F_j K_i`. -/
lemma Ki_mul_F (i j : I) : (Ki i : QuantumGroup R q) * F j =
    (((q ^ D.d i) ^ (-D.a i j) : kˣ) : k) • (F j * Ki i) := by
  rw [Ki_eq, K_mul_F, R.coroot_root, ← D.symmetrizable i j, ← mul_neg, zpow_mul, zpow_natCast]

/-- The generators generate the quantum group as an algebra. -/
lemma adjoin_generators :
    Algebra.adjoin k (Set.range (E (R := R) (q := q)) ∪ Set.range F ∪ Set.range K) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (R.freeRel q) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | grade1 g =>
    apply Algebra.subset_adjoin
    rcases g with i | i | γ
    exacts [Or.inl (Or.inl ⟨i, rfl⟩), Or.inl (Or.inr ⟨i, rfl⟩), Or.inr ⟨γ, rfl⟩]
  | mul a b ha hb =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ (ha trivial) (hb trivial)
  | add a b ha hb =>
    rw [map_add]
    exact Subalgebra.add_mem _ (ha trivial) (hb trivial)

variable (R q)

/-- The subalgebra `U⁻` generated by the `F i`.


-/
def negativePart : Subalgebra k (QuantumGroup R q) := Algebra.adjoin k (Set.range F)

/-- The subalgebra `U⁰` generated by the `K γ`, for all `γ` in the lattice.


-/
def zeroPart : Subalgebra k (QuantumGroup R q) := Algebra.adjoin k (Set.range K)

/-- The subalgebra `U⁺` generated by the `E i`.


-/
def positivePart : Subalgebra k (QuantumGroup R q) := Algebra.adjoin k (Set.range E)

end QuantumGroup

end Canon
