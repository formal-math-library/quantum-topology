/-
Tests for the Drinfeld double of a quantum Borel subalgebra and the root vectors.
-/
import Canon.QuantumGroup.BorelDouble
import Canon.QuantumGroup.UqSln
import Canon.Lemmas.QuantumGroup.BorelDouble.Standard
import Canon.Lemmas.QuantumGroup.ClusterRealisation.DoublePBW
import Canon.Lemmas.QuantumGroup.GeneratorNonzero
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `D_q(𝔟)`

The defining relations hold between the generators and present the algebra; the two-dimensional
representation of `D_q(𝔟)` for `sl₂` is built; the quotient map onto `U_q(sl_(n+1))` is universal
among the maps that send every `K i K' i` to `1`, and is not injective; for `q ^ 2 ≠ 1` the
quotient is the standard `U_q` of type A with `E i`, `F i` rescaled by `q - q⁻¹`, in particular
that of Khovanov and Lauda at the indeterminate of `ℚ(q)`; the root vectors of two and of three
nodes are written out, obey the recursion in the last index and q-commute with the simple ones.
-/

namespace QuantumGroup.BorelDouble.Sanity

open BorelDouble

variable (k : Type) [Field k] (q : kˣ) (n : ℕ)

/-- Related elements of the free algebra have the same image. -/
theorem mk_eq_of_rel {a b : FreeAlgebra k (Gen n)} (h : Rel k q n a b) :
    mk k q n a = mk k q n b :=
  RingQuot.mkAlgHom_rel k h

/-- A map out of the algebra, on the image of an element of the free algebra. -/
theorem lift_mk {B : Type*} [Semiring B] [Algebra k B] (f : FreeAlgebra k (Gen n) →ₐ[k] B)
    (w : ∀ ⦃a b⦄, Rel k q n a b → f a = f b) (a : FreeAlgebra k (Gen n)) :
    (RingQuot.liftAlgHom k ⟨f, w⟩ : BorelDouble k q n →ₐ[k] B) (mk k q n a) = f a :=
  RingQuot.liftAlgHom_mkAlgHom_apply k f w a

/-- `K i` and `K' i` are invertible. -/
theorem K_inverse (i : Fin n) :
    K k q n i * Kinv k q n i = 1 ∧ Kinv k q n i * K k q n i = 1 ∧
      K' k q n i * K'inv k q n i = 1 ∧ K'inv k q n i * K' k q n i = 1 :=
  ⟨by simpa [K, Kinv] using mk_eq_of_rel k q n (Rel.K_Kinv (k := k) (q := q) i),
    by simpa [K, Kinv] using mk_eq_of_rel k q n (Rel.Kinv_K (k := k) (q := q) i),
    by simpa [K', K'inv] using mk_eq_of_rel k q n (Rel.K'_K'inv (k := k) (q := q) i),
    by simpa [K', K'inv] using mk_eq_of_rel k q n (Rel.K'inv_K' (k := k) (q := q) i)⟩

/-- The `K`s and `K'`s commute with one another, for every `q`. -/
theorem K_commute (i j : Fin n) :
    Commute (K k q n i) (K k q n j) ∧ Commute (K' k q n i) (K' k q n j) ∧
      Commute (K k q n i) (K' k q n j) :=
  ⟨by simpa [K, Commute, SemiconjBy] using mk_eq_of_rel k q n (Rel.K_K (k := k) (q := q) i j),
    by simpa [K', Commute, SemiconjBy] using mk_eq_of_rel k q n (Rel.K'_K' (k := k) (q := q) i j),
    by simpa [K, K', Commute, SemiconjBy] using
      mk_eq_of_rel k q n (Rel.K_K' (k := k) (q := q) i j)⟩

/-- `K i E j = q ^ a i j E j K i`. -/
theorem K_mul_E (i j : Fin n) :
    K k q n i * E k q n j =
      ((q ^ CartanMatrix.A n i j : kˣ) : k) • (E k q n j * K k q n i) := by
  simpa [K, E] using mk_eq_of_rel k q n (Rel.K_E (k := k) (q := q) i j)

/-- `K' i E j = q ^ (- a i j) E j K' i`: the opposite power. -/
theorem K'_mul_E (i j : Fin n) :
    K' k q n i * E k q n j =
      ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (E k q n j * K' k q n i) := by
  simpa [K', E] using mk_eq_of_rel k q n (Rel.K'_E (k := k) (q := q) i j)

/-- `[E i, F i] = (q - q⁻¹) (K i - K' i)`. -/
theorem E_mul_F_sub (i : Fin n) :
    E k q n i * F k q n i - F k q n i * E k q n i =
      ((q : k) - (q⁻¹ : kˣ)) • (K k q n i - K' k q n i) := by
  simpa [K, K', E, F] using mk_eq_of_rel k q n (Rel.E_F (k := k) (q := q) i)

/-- The quantum Serre relation of two neighbours. -/
theorem serre_E_rel (i j : Fin n) (h : CartanMatrix.A n i j = -1) :
    E k q n i ^ 2 * E k q n j + E k q n j * E k q n i ^ 2 =
      ((q : k) + (q⁻¹ : kˣ)) • (E k q n i * E k q n j * E k q n i) := by
  simpa [E] using mk_eq_of_rel k q n (Rel.serre_E (k := k) (q := q) i j h)

/-- Nodes that are not neighbours give commuting generators. -/
theorem comm_E_rel (i j : Fin n) (h : CartanMatrix.A n i j = 0) :
    E k q n i * E k q n j = E k q n j * E k q n i := by
  simpa [E] using mk_eq_of_rel k q n (Rel.comm_E (k := k) (q := q) i j h)

/-- `E i` and `F j` commute for different nodes. -/
theorem E_F_ne_rel (i j : Fin n) (h : i ≠ j) :
    E k q n i * F k q n j = F k q n j * E k q n i := by
  simpa [E, F] using mk_eq_of_rel k q n (Rel.E_F_ne (k := k) (q := q) i j h)

/-- The values of the generators in a character: `K i` and `K' i` go to a common nonzero scalar. -/
noncomputable def characterGen (c : kˣ) : Gen n → k
  | .E _ => 0
  | .F _ => 0
  | .K _ => (c : k)
  | .Kinv _ => (c⁻¹ : kˣ)
  | .K' _ => (c : k)
  | .K'inv _ => (c⁻¹ : kˣ)

/-- Every nonzero scalar gives a character with `K i, K' i ↦ c`: the algebra is not trivial and
`K' i` is not the inverse of `K i` in it. -/
theorem exists_character (c : kˣ) :
    ∃ χ : BorelDouble k q n →ₐ[k] k,
      ∀ i, χ (E k q n i) = 0 ∧ χ (K k q n i) = c ∧ χ (K k q n i * K' k q n i) = c * c := by
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (characterGen k n c), ?_⟩, fun i => ?_⟩
  · intro a b h
    cases h <;> simp [characterGen]
  · simp only [E, K, K', ← map_mul]
    refine ⟨(lift_mk k q n _ _ _).trans ?_, (lift_mk k q n _ _ _).trans ?_,
      (lift_mk k q n _ _ _).trans ?_⟩ <;> simp [characterGen]

/-- The values of the generators in the natural representation of `sl₂`, for `q = 2`. -/
def naturalGen : Gen 1 → Matrix (Fin 2) (Fin 2) ℚ
  | .E _ => !![0, 3/2; 0, 0]
  | .F _ => !![0, 0; 3/2, 0]
  | .K _ => !![2, 0; 0, 1/2]
  | .Kinv _ => !![1/2, 0; 0, 2]
  | .K' _ => !![1/2, 0; 0, 2]
  | .K'inv _ => !![2, 0; 0, 1/2]

/-- The natural representation of `sl₂` is one of `D_q(𝔟)` for `n = 1`, so `E` and `F` are not
zero and do not commute; in the normalisation of p.9 they act as `q - q⁻¹` times matrix units. -/
theorem exists_natural_representation :
    ∃ ρ : BorelDouble ℚ (Units.mk0 2 two_ne_zero) 1 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      ρ (E _ _ _ 0) = !![0, 3/2; 0, 0] ∧ ρ (F _ _ _ 0) = !![0, 0; 3/2, 0] ∧
        ρ (K _ _ _ 0) = !![2, 0; 0, 1/2] := by
  refine ⟨RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ naturalGen, ?_⟩, ?_⟩
  · intro a b h
    cases h
    case E_F_ne i j hij => exact absurd (Subsingleton.elim i j) hij
    case serre_E i j hij => simp [Subsingleton.elim i j, CartanMatrix.A] at hij
    case serre_F i j hij => simp [Subsingleton.elim i j, CartanMatrix.A] at hij
    case comm_E i j hij => simp [Subsingleton.elim i j, CartanMatrix.A] at hij
    case comm_F i j hij => simp [Subsingleton.elim i j, CartanMatrix.A] at hij
    all_goals ext r s
    all_goals fin_cases r <;> fin_cases s
    all_goals simp [naturalGen, Matrix.mul_apply, Fin.sum_univ_two, CartanMatrix.A,
      Fin.fin_one_eq_zero]
    all_goals norm_num
  · simp only [E, F, K]
    refine ⟨(lift_mk _ _ _ _ _ _).trans ?_, (lift_mk _ _ _ _ _ _).trans ?_,
      (lift_mk _ _ _ _ _ _).trans ?_⟩ <;> simp [naturalGen]

/-- Matrices that satisfy the other relations at `q = 1` but not the quantum Serre relation of
the `E`s are the images of the generators under no algebra map. -/
theorem no_representation_serre_E :
    ¬ ∃ ρ : BorelDouble ℚ (1 : ℚˣ) 2 →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ,
      ρ (E _ _ _ 0) = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0] ∧
        ρ (E _ _ _ 1) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] := by
  rintro ⟨ρ, h0, h1⟩
  have h := congrArg ρ (serre_E_rel ℚ 1 2 0 1 (by decide))
  simp only [map_add, map_mul, map_pow, map_smul, h0, h1] at h
  revert h
  decide +kernel

/-- The same for the quantum Serre relation of the `F`s, which is imposed on its own. -/
theorem no_representation_serre_F :
    ¬ ∃ ρ : BorelDouble ℚ (1 : ℚˣ) 2 →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ,
      ρ (F _ _ _ 0) = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0] ∧
        ρ (F _ _ _ 1) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] := by
  rintro ⟨ρ, h0, h1⟩
  have h := congrArg ρ (mk_eq_of_rel ℚ 1 2
    (Rel.serre_F (k := ℚ) (q := 1) (n := 2) 0 1 (by decide)))
  simp only [map_add, map_mul, map_pow, map_smul] at h
  change ρ (F _ _ _ 0) ^ 2 * ρ (F _ _ _ 1) + ρ (F _ _ _ 1) * ρ (F _ _ _ 0) ^ 2 =
    _ • (ρ (F _ _ _ 0) * ρ (F _ _ _ 1) * ρ (F _ _ _ 0)) at h
  rw [h0, h1] at h
  revert h
  decide +kernel

/-- A `K'` that rescales `E` in the direction of `K` is no image: at `q = 2` no algebra map sends
`E` to a matrix unit and `K'` to `diag (2, 1/2)`. -/
theorem no_representation_K'_E :
    ¬ ∃ ρ : BorelDouble ℚ (Units.mk0 2 two_ne_zero) 1 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      ρ (E _ _ _ 0) = !![0, 1; 0, 0] ∧ ρ (K' _ _ _ 0) = !![2, 0; 0, 1/2] := by
  rintro ⟨ρ, h0, h1⟩
  have h := congrArg ρ (K'_mul_E ℚ (Units.mk0 2 two_ne_zero) 1 0 0)
  simp only [map_mul, map_smul, h0, h1] at h
  revert h
  decide +kernel

/-- Where `E` and `F` vanish and `q ≠ q⁻¹`, `K` and `K'` agree: at `q = 2` no character sends
them to `2` and `3`. -/
theorem no_character_commutator :
    ¬ ∃ χ : BorelDouble ℚ (Units.mk0 2 two_ne_zero) 1 →ₐ[ℚ] ℚ,
      χ (E _ _ _ 0) = 0 ∧ χ (F _ _ _ 0) = 0 ∧ χ (K _ _ _ 0) = 2 ∧ χ (K' _ _ _ 0) = 3 := by
  rintro ⟨χ, h0, h1, h2, h3⟩
  have h := congrArg χ (E_mul_F_sub ℚ (Units.mk0 2 two_ne_zero) 1 0)
  simp [h0, h1, h2, h3] at h
  norm_num at h

/-- Nodes that are not neighbours: matrix units that do not commute are no images of their `E`s,
already at `q = 1`. -/
theorem no_representation_comm_E :
    ¬ ∃ ρ : BorelDouble ℚ (1 : ℚˣ) 3 →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ,
      ρ (E _ _ _ 0) = !![0, 1, 0; 0, 0, 0; 0, 0, 0] ∧
        ρ (E _ _ _ 2) = !![0, 0, 0; 0, 0, 1; 0, 0, 0] := by
  rintro ⟨ρ, h0, h1⟩
  have h := congrArg ρ (comm_E_rel ℚ 1 3 0 2 (by decide))
  simp only [map_mul, h0, h1] at h
  revert h
  decide +kernel

/-- At `q = 1` two matrices that do not commute are no images of `K' 1` and `K' 2`. -/
theorem no_representation_K'_commute :
    ¬ ∃ ρ : BorelDouble ℚ (1 : ℚˣ) 2 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      ρ (K' _ _ _ 0) = !![1, 1; 0, 1] ∧ ρ (K' _ _ _ 1) = !![1, 0; 1, 1] := by
  rintro ⟨ρ, h0, h1⟩
  have h := congrArg ρ (K_commute ℚ 1 2 0 1).2.1.eq
  simp only [map_mul, h0, h1] at h
  revert h
  decide +kernel

/-- Poincaré–Birkhoff–Witt for `sl₂`: at `q = 4` the ordered monomials `E^a K^i K'^j F^b` are
linearly independent in `D_q(𝔟)`, so no further relation holds among them. -/
theorem linearIndependent_ordered_monomials :
    let q : ℚˣ := Units.mk0 2 two_ne_zero ^ 2
    LinearIndependent ℚ fun x : ℕ × (ℕ × ℕ) × ℕ =>
      E ℚ q 1 0 ^ x.1 * (K ℚ q 1 0 ^ x.2.1.1 * K' ℚ q 1 0 ^ x.2.1.2) * F ℚ q 1 0 ^ x.2.2 :=
  ClusterRealisation.linearIndependent_double_one
    (v := (Units.mk0 2 two_ne_zero : ℚˣ)) (by norm_num) (by norm_num)

/-- For every rank at `q = 4` the algebra embeds in the quantum torus of the punctured disc, as
the source asserts. -/
theorem exists_injective_to_discTorus [NeZero n] :
    ∃ ι : BorelDouble ℚ (Units.mk0 2 two_ne_zero ^ 2 : ℚˣ) n →ₐ[ℚ]
      ClusterRealisation.DiscTorus ℚ (Units.mk0 2 two_ne_zero : ℚˣ) n, Function.Injective ι :=
  ClusterRealisation.exists_injective_algHom_discTorus (by norm_num) (by norm_num)

/-- The quotient map sends `K i K' i` to `1`. -/
theorem toUq_K_mul_K' (i : Fin n) : toUq k q n (K k q n i * K' k q n i) = 1 :=
  (RingQuot.mkAlgHom_rel k ⟨i, rfl, rfl⟩).trans (map_one _)

/-- The quotient map is onto. -/
theorem toUq_surjective : Function.Surjective (toUq k q n) :=
  RingQuot.mkAlgHom_surjective k _

/-- The quotient map is universal: an algebra map that sends every `K i K' i` to `1` factors
uniquely through it. -/
theorem toUq_factors {B : Type} [Ring B] [Algebra k B] (f : BorelDouble k q n →ₐ[k] B)
    (hf : ∀ i, f (K k q n i * K' k q n i) = 1) :
    ∃! g : UqSlSucc k q n →ₐ[k] B, g.comp (toUq k q n) = f := by
  have w : ∀ ⦃a b : BorelDouble k q n⦄, (∃ i, a = K k q n i * K' k q n i ∧ b = 1) → f a = f b := by
    rintro _ _ ⟨i, rfl, rfl⟩
    rw [hf, map_one]
  exact ⟨RingQuot.liftAlgHom k ⟨f, w⟩,
    AlgHom.ext fun x => RingQuot.liftAlgHom_mkAlgHom_apply k f w x,
    fun g hg => RingQuot.ringQuot_ext' k g _
      (hg.trans (AlgHom.ext fun x => (RingQuot.liftAlgHom_mkAlgHom_apply k f w x).symm))⟩

/-- The quotient map is not injective: `K i K' i ≠ 1`. -/
theorem toUq_not_injective :
    ¬ Function.Injective (toUq ℚ (Units.mk0 2 two_ne_zero) 1) := by
  intro h
  obtain ⟨χ, hχ⟩ := exists_character ℚ (Units.mk0 2 two_ne_zero) 1 (Units.mk0 2 two_ne_zero)
  have h' := h ((toUq_K_mul_K' ℚ (Units.mk0 2 two_ne_zero) 1 0).trans (map_one _).symm)
  have h'' := (hχ 0).2.2
  rw [h', map_one, Units.val_mk0] at h''
  norm_num at h''

variable {A : Type} [Ring A] [Algebra k A]

/-- A root vector of one node is the generator. -/
theorem rootVector_self (Es : Fin n → A) (i : Fin n) :
    intervalRootVectorE q Es i i = Es i ∧ intervalRootVectorF q Es i i = Es i := by
  have h : ((List.finRange n).filter fun l => i < l ∧ l ≤ i) = [] :=
    List.filter_eq_nil_iff.2 fun l _ => by simp
  rw [intervalRootVectorE, intervalRootVectorF, h]
  simp

/-- In a commutative algebra the root vectors are the products times powers of
`(1 - q) / (q - q⁻¹)`, and the nodes outside the interval do not enter. -/
theorem rootVector_values :
    intervalRootVectorE (Units.mk0 2 two_ne_zero : ℚˣ) (![3, 5, 7] : Fin 3 → ℚ) 0 1 = -10 ∧
      intervalRootVectorE (Units.mk0 2 two_ne_zero : ℚˣ) (![3, 5, 7] : Fin 3 → ℚ) 0 2 = 140 / 3 ∧
      intervalRootVectorF (Units.mk0 2 two_ne_zero : ℚˣ) (![3, 5, 7] : Fin 3 → ℚ) 0 1 = 5 ∧
      intervalRootVectorF (Units.mk0 2 two_ne_zero : ℚˣ) (![3, 5, 7] : Fin 3 → ℚ) 1 2 = 35 / 3 := by
  decide +kernel

/-- The root vectors of two nodes: `(E₁ E₂ - q E₂ E₁) / (q - q⁻¹)` and
`(F₂ F₁ - q⁻¹ F₁ F₂) / (q - q⁻¹)`. -/
theorem rootVector_two (Es : Fin 3 → A) :
    intervalRootVectorE q Es 0 1 =
        ((q : k) - (q⁻¹ : kˣ))⁻¹ • (Es 0 * Es 1 - (q : k) • (Es 1 * Es 0)) ∧
      intervalRootVectorF q Es 0 1 =
        ((q : k) - (q⁻¹ : kˣ))⁻¹ • (Es 1 * Es 0 - ((q⁻¹ : kˣ) : k) • (Es 0 * Es 1)) := by
  have h : ((List.finRange 3).filter fun l => (0 : Fin 3) < l ∧ l ≤ 1) = [1] := by decide
  rw [intervalRootVectorE, intervalRootVectorF, h]
  simp

/-- The root vector of three nodes is built from the left. -/
theorem intervalRootVectorE_three (Es : Fin 3 → A) :
    intervalRootVectorE q Es 0 2 = ((q : k) - (q⁻¹ : kˣ))⁻¹ •
      (intervalRootVectorE q Es 0 1 * Es 2 - (q : k) • (Es 2 * intervalRootVectorE q Es 0 1)) := by
  have h : ((List.finRange 3).filter fun l => (0 : Fin 3) < l ∧ l ≤ 2) = [1, 2] := by decide
  have h' : ((List.finRange 3).filter fun l => (0 : Fin 3) < l ∧ l ≤ 1) = [1] := by decide
  rw [intervalRootVectorE, intervalRootVectorE, h, h']
  simp

/-- An algebra map carries root vectors to root vectors. -/
theorem map_intervalRootVectorE {B : Type} [Ring B] [Algebra k B] (f : A →ₐ[k] B) (Es : Fin n → A)
    (i j : Fin n) : f (intervalRootVectorE q Es i j) = intervalRootVectorE q (f ∘ Es) i j := by
  simp only [intervalRootVectorE, List.foldl_map]
  generalize ((List.finRange n).filter fun l => i < l ∧ l ≤ j) = L
  have h : ∀ a : A,
      f (L.foldl (fun r l => ((q : k) - (q⁻¹ : kˣ))⁻¹ • (r * Es l - (q : k) • (Es l * r))) a) =
        L.foldl (fun r l =>
          ((q : k) - (q⁻¹ : kˣ))⁻¹ • (r * (f ∘ Es) l - (q : k) • ((f ∘ Es) l * r))) (f a) := by
    induction L with
    | nil => intro a; rfl
    | cons b L ih =>
      intro a
      rw [List.foldl_cons, List.foldl_cons, ih, map_smul, map_sub, map_smul, map_mul, map_mul]
      rfl
  exact h _

/-- Outside the domain, at `q = 1`, the root vector of two nodes is `0`. -/
theorem intervalRootVectorE_comm (Es : Fin 2 → A) :
    intervalRootVectorE (1 : kˣ) Es 0 1 = 0 := by
  have h' : ((List.finRange 2).filter fun l => (0 : Fin 2) < l ∧ l ≤ 1) = [1] := by decide
  rw [intervalRootVectorE, h']
  simp

/-- The value `v = 2` of the square root of `q` over `ℚ`, so that `q = 4`. -/
def vTwo : ℚˣ :=
  Units.mk0 2 (by norm_num)

/-- The relations are no more than the source's: in `D_q(𝔟)` of `sl₂` at `q = 4` the monomials
`E ^ a K ^ i K' ^ j F ^ b` are linearly independent. -/
theorem linearIndependent_monomial_four :
    LinearIndependent ℚ fun x : ℕ × (ℕ × ℕ) × ℕ =>
      E ℚ (vTwo ^ 2) 1 0 ^ x.1 *
        (K ℚ (vTwo ^ 2) 1 0 ^ x.2.1.1 * K' ℚ (vTwo ^ 2) 1 0 ^ x.2.1.2) *
        F ℚ (vTwo ^ 2) 1 0 ^ x.2.2 :=
  ClusterRealisation.linearIndependent_double_one (by norm_num [vTwo]) (by norm_num [vTwo])

/-- For every rank `n ≥ 1`, `D_q(𝔟)` at `q = 4` has an injective algebra map into the quantum
torus of the punctured disc. -/
theorem exists_injective_algHom_discTorus_four (n : ℕ) [NeZero n] :
    ∃ ι : BorelDouble ℚ (vTwo ^ 2) n →ₐ[ℚ] ClusterRealisation.DiscTorus ℚ vTwo n,
      Function.Injective ι :=
  ClusterRealisation.exists_injective_algHom_discTorus (by norm_num [vTwo]) (by norm_num [vTwo])

end QuantumGroup.BorelDouble.Sanity

namespace QuantumGroup.BorelDoubleSanity

open BorelDouble

variable {k : Type} [Field k] {q : kˣ} {n : ℕ}

/-- Relations: `K i F j = q ^ (- a i j) F j K i` and `K' i F j = q ^ a i j F j K' i`. -/
theorem K_mul_F (i j : Fin n) :
    K k q n i * F k q n j = ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (F k q n j * K k q n i) ∧
      K' k q n i * F k q n j =
        ((q ^ CartanMatrix.A n i j : kˣ) : k) • (F k q n j * K' k q n i) :=
  ⟨by simpa [K, F] using mk_eq_of_rel (.K_F (k := k) (q := q) i j),
    by simpa [K', F] using mk_eq_of_rel (.K'_F (k := k) (q := q) i j)⟩

/-- Relations: the quantum Serre relations of neighbours. -/
theorem serre {i j : Fin n} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    E k q n i ^ 2 * E k q n j - ((q : k) + (q⁻¹ : kˣ)) • (E k q n i * E k q n j * E k q n i) +
        E k q n j * E k q n i ^ 2 = 0 ∧
      F k q n i ^ 2 * F k q n j - ((q : k) + (q⁻¹ : kˣ)) • (F k q n i * F k q n j * F k q n i) +
        F k q n j * F k q n i ^ 2 = 0 := by
  have hE := mk_eq_of_rel (.serre_E (k := k) (q := q) i j (cartan_adjacent h))
  have hF := mk_eq_of_rel (.serre_F (k := k) (q := q) i j (cartan_adjacent h))
  simp only [map_add, map_mul, map_pow, map_smul] at hE hF
  constructor <;> rw [sub_add_eq_add_sub, sub_eq_zero]
  exacts [hE, hF]

/-- The presentation: elements `e i`, `f i` and units `κ i`, `κ' i` of an algebra that satisfy
the relations are the images of the generators under exactly one algebra map. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra k B] (e f : Fin n → B)
    (κ κ' : Fin n → Bˣ) (hκ : ∀ i j, Commute (κ i : B) (κ j))
    (hκ' : ∀ i j, Commute (κ' i : B) (κ' j)) (hκκ' : ∀ i j, Commute (κ i : B) (κ' j))
    (hκe : ∀ i j, (κ i : B) * e j = ((q ^ CartanMatrix.A n i j : kˣ) : k) • (e j * κ i))
    (hκf : ∀ i j, (κ i : B) * f j = ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (f j * κ i))
    (hκ'e : ∀ i j, (κ' i : B) * e j = ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (e j * κ' i))
    (hκ'f : ∀ i j, (κ' i : B) * f j = ((q ^ CartanMatrix.A n i j : kˣ) : k) • (f j * κ' i))
    (hef : ∀ i, e i * f i - f i * e i = ((q : k) - (q⁻¹ : kˣ)) • ((κ i : B) - κ' i))
    (hef' : ∀ i j, i ≠ j → e i * f j = f j * e i)
    (hse : ∀ i j : Fin n, CartanMatrix.A n i j = -1 →
      e i ^ 2 * e j + e j * e i ^ 2 = ((q : k) + (q⁻¹ : kˣ)) • (e i * e j * e i))
    (hsf : ∀ i j : Fin n, CartanMatrix.A n i j = -1 →
      f i ^ 2 * f j + f j * f i ^ 2 = ((q : k) + (q⁻¹ : kˣ)) • (f i * f j * f i))
    (hce : ∀ i j : Fin n, CartanMatrix.A n i j = 0 → e i * e j = e j * e i)
    (hcf : ∀ i j : Fin n, CartanMatrix.A n i j = 0 → f i * f j = f j * f i) :
    ∃! φ : BorelDouble k q n →ₐ[k] B, ∀ i, φ (E k q n i) = e i ∧ φ (F k q n i) = f i ∧
      φ (K k q n i) = κ i ∧ φ (K' k q n i) = κ' i :=
  BorelDouble.existsUnique_algHom e f κ κ' hκ hκ' hκκ' hκe hκf hκ'e hκ'f hef hef' hse hsf hce hcf

/-- For `n = 2` and `q = 2` the symmetric square of the natural representation of `sl₃`, on the
basis `11, 12, 22, 13, 23, 33`, is one of `D_q(𝔟)`; in it `E₁ E₂ E₁` is not zero, so the quantum
Serre relation is not vacuous. -/
theorem exists_symmetricSquare_representation :
    ∃ ρ : BorelDouble ℚ (Units.mk0 2 two_ne_zero) 2 →ₐ[ℚ] Matrix (Fin 6) (Fin 6) ℚ,
      ρ (E _ _ _ 0) = !![0, 15/4, 0, 0, 0, 0; 0, 0, 15/4, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 3/2, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0] ∧
        ρ (E _ _ _ 1) = !![0, 0, 0, 0, 0, 0; 0, 0, 0, 15/4, 0, 0; 0, 0, 0, 0, 15/4, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 15/4; 0, 0, 0, 0, 0, 0] ∧
        ρ (E _ _ _ 0) * ρ (E _ _ _ 1) * ρ (E _ _ _ 0) ≠ 0 := by
  let κ : Fin 2 → (Matrix (Fin 6) (Fin 6) ℚ)ˣ :=
    ![⟨Matrix.diagonal ![4, 1, 1/4, 2, 1/2, 1], Matrix.diagonal ![1/4, 1, 4, 1/2, 2, 1], by decide +kernel, by decide +kernel⟩,
      ⟨Matrix.diagonal ![1, 2, 4, 1/2, 1, 1/4], Matrix.diagonal ![1, 1/2, 1/4, 2, 1, 4], by decide +kernel, by decide +kernel⟩]
  obtain ⟨ρ, hρ, -⟩ := existsUnique_algHom (k := ℚ) (q := Units.mk0 2 two_ne_zero) (n := 2)
    (B := Matrix (Fin 6) (Fin 6) ℚ) ![!![0, 15/4, 0, 0, 0, 0; 0, 0, 15/4, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 3/2, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0], !![0, 0, 0, 0, 0, 0; 0, 0, 0, 15/4, 0, 0; 0, 0, 0, 0, 15/4, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 15/4; 0, 0, 0, 0, 0, 0]]
    ![!![0, 0, 0, 0, 0, 0; 3/2, 0, 0, 0, 0, 0; 0, 3/2, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 3/2, 0, 0; 0, 0, 0, 0, 0, 0], !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 3/5, 0, 0, 0, 0; 0, 0, 3/2, 0, 0, 0; 0, 0, 0, 0, 3/2, 0]] κ (fun i => (κ i)⁻¹)
    (by unfold Commute SemiconjBy; decide +kernel) (by unfold Commute SemiconjBy; decide +kernel)
    (by unfold Commute SemiconjBy; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro i j h; revert h; fin_cases i <;> fin_cases j <;> decide +kernel)
    (by intro i j h; revert h; fin_cases i <;> fin_cases j <;> decide +kernel)
    (by intro i j h; revert h; fin_cases i <;> fin_cases j <;> decide +kernel)
    (by intro i j h; revert h; fin_cases i <;> fin_cases j <;> decide +kernel)
  refine ⟨ρ, (hρ 0).1, (hρ 1).1, ?_⟩
  rw [(hρ 0).1, (hρ 1).1]
  decide +kernel

/-- For `q ^ 2 ≠ 1` the quotient by `K i K' i = 1` is the standard `U_q` of type A on the root
lattice: its `E i`, `F i` are `q - q⁻¹` times the standard ones. -/
theorem exists_uq_algEquiv (hc : (q : k) - (q⁻¹ : kˣ) ≠ 0) :
    ∃ Φ : Uq k q (RootDatum.rootLattice (CartanDatum.typeA n)) ≃ₐ[k] UqSlSucc k q n, ∀ i,
      ((q : k) - (q⁻¹ : kˣ)) • Φ (Uq.E k q _ i) = toUq k q n (E k q n i) ∧
      ((q : k) - (q⁻¹ : kˣ)) • Φ (Uq.F k q _ i) = toUq k q n (F k q n i) ∧
      Φ (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA n)) (Finsupp.single i 1)) =
        toUq k q n (K k q n i) :=
  BorelDouble.exists_uq_algEquiv hc

/-- The indeterminate of `ℚ(q)` is not its own inverse. -/
theorem genericParameter_sub_inv_ne_zero :
    ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      ((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) ≠ 0 := by
  intro h
  have h2 : (RatFunc.X : RatFunc ℚ) * RatFunc.X = 1 := by
    rw [sub_eq_zero] at h
    have e := congrArg (((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) * ·) h
    exact e.trans (genericParameter ℚ).mul_inv
  rw [← RatFunc.algebraMap_X, ← map_mul, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h2
  have := congrArg (Polynomial.eval 0) (RatFunc.algebraMap_injective ℚ h2)
  simp at this

/-- At the indeterminate of `ℚ(q)` the algebra `UqSlSucc` is `U_q(sl_(n+1))` of Khovanov and
Lauda. -/
theorem uqSlSucc_equiv_uqslnGeneric :
    Nonempty (UqslnGeneric (n + 1) ≃ₐ[RatFunc ℚ] UqSlSucc (RatFunc ℚ) (genericParameter ℚ) n) :=
  let ⟨Φ, _⟩ := exists_uq_algEquiv (n := n) genericParameter_sub_inv_ne_zero
  ⟨Φ⟩

/-- `U_q(sl₂)` is not trivial: for `q = 2` the image of `E` is not zero and does not commute
with that of `F`. -/
theorem uqSlSucc_ne_zero :
    toUq ℚ (Units.mk0 2 two_ne_zero) 1 (E _ _ _ 0) ≠ 0 ∧
      toUq ℚ (Units.mk0 2 two_ne_zero) 1 (E _ _ _ 0 * F _ _ _ 0) ≠
        toUq ℚ (Units.mk0 2 two_ne_zero) 1 (F _ _ _ 0 * E _ _ _ 0) := by
  have hR : (RootDatum.rootLattice (CartanDatum.typeA 1)).root 0 ≠
      -(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0 := by
    intro h
    have h' := DFunLike.congr_fun h 0
    simp [RootDatum.rootLattice] at h'
  have hq : (((Units.mk0 2 two_ne_zero : ℚˣ) ^ (CartanDatum.typeA 1).d 0 : ℚˣ) : ℚ) -
      (((Units.mk0 2 two_ne_zero : ℚˣ) ^ (CartanDatum.typeA 1).d 0)⁻¹ : ℚˣ) ≠ 0 := by
    simp [CartanDatum.typeA, CartanDatum.ofSymm]
    norm_num
  have hc : ((Units.mk0 2 two_ne_zero : ℚˣ) : ℚ) - ((Units.mk0 2 two_ne_zero : ℚˣ)⁻¹ : ℚˣ) ≠ 0 := by
    norm_num
  obtain ⟨Φ, hΦ⟩ := exists_uq_algEquiv (n := 1) hc
  rw [map_mul, map_mul, ← (hΦ 0).1, ← (hΦ 0).2.1]
  refine ⟨smul_ne_zero hc ((map_ne_zero_iff Φ Φ.injective).2
    (Uq.E_ne_zero_of_root_ne_neg _ _ _ 0 hq hR)), fun h => Uq.E_mul_F_ne _ _ _ 0 hq hR ?_⟩
  rw [smul_mul_smul_comm, smul_mul_smul_comm] at h
  exact Φ.injective (by
    rw [map_mul, map_mul]
    exact smul_right_injective _ (mul_ne_zero hc hc) h)

/-- The generators form six families indexed by the nodes. -/
def genEquiv : Gen n ≃ Fin 6 × Fin n where
  toFun
    | .E i => (0, i)
    | .F i => (1, i)
    | .K i => (2, i)
    | .Kinv i => (3, i)
    | .K' i => (4, i)
    | .K'inv i => (5, i)
  invFun p := ![Gen.E p.2, .F p.2, .K p.2, .Kinv p.2, .K' p.2, .K'inv p.2] p.1
  left_inv g := by cases g <;> rfl
  right_inv p := by
    obtain ⟨a, i⟩ := p
    fin_cases a <;> rfl

variable {A : Type*} [Ring A] [Algebra k A]

/-- The nodes above `i` up to the successor of `j`. -/
theorem filter_succ {i j l : Fin n} (hij : i ≤ j) (hl : (j : ℕ) + 1 = l) :
    ((List.finRange n).filter fun m => i < m ∧ m ≤ l) =
      ((List.finRange n).filter fun m => i < m ∧ m ≤ j) ++ [l] := by
  have hlt := fun p : Fin n → Bool => (List.pairwise_lt_finRange n).filter p
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (hlt _) ?_ fun m => ?_
  · refine List.pairwise_append.2 ⟨hlt _, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    rw [List.mem_singleton.1 hb, Fin.lt_def]
    have := Fin.le_def.1 ha.2.2
    omega
  · simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_singleton, Fin.lt_def, Fin.le_def, Fin.ext_iff]
    have := Fin.le_def.1 hij
    omega

/-- The defining recursion in the last index. -/
theorem intervalRootVector_succ (e f : Fin n → A) {i j l : Fin n} (hij : i ≤ j)
    (hl : (j : ℕ) + 1 = l) :
    intervalRootVectorE q e i l = ((q : k) - (q⁻¹ : kˣ))⁻¹ •
        (intervalRootVectorE q e i j * e l - (q : k) • (e l * intervalRootVectorE q e i j)) ∧
      intervalRootVectorF q f i l = ((q : k) - (q⁻¹ : kˣ))⁻¹ •
        (f l * intervalRootVectorF q f i j -
          ((q⁻¹ : kˣ) : k) • (intervalRootVectorF q f i j * f l)) := by
  unfold intervalRootVectorE intervalRootVectorF
  rw [filter_succ hij hl]
  simp

/-- The root vectors of neighbours q-commute with the simple ones:
`E_i E_(il) = q⁻¹ E_(il) E_i` and `F_i F_(il) = q⁻¹ F_(il) F_i` for `l = i + 1`. -/
theorem simple_mul_intervalRootVector {i l : Fin n} (hl : (i : ℕ) + 1 = l) :
    E k q n i * intervalRootVectorE q (E k q n) i l =
        ((q⁻¹ : kˣ) : k) • (intervalRootVectorE q (E k q n) i l * E k q n i) ∧
      F k q n i * intervalRootVectorF q (F k q n) i l =
        ((q⁻¹ : kˣ) : k) • (intervalRootVectorF q (F k q n) i l * F k q n i) := by
  obtain ⟨hE, hF⟩ := intervalRootVector_succ (q := q) (E k q n) (F k q n) le_rfl hl
  have hEi : ∀ x : Fin n → BorelDouble k q n, intervalRootVectorE q x i i = x i ∧
      intervalRootVectorF q x i i = x i := fun x => by
    have : ((List.finRange n).filter fun m => i < m ∧ m ≤ i) = [] :=
      List.filter_eq_nil_iff.2 fun m _ => by simp only [decide_eq_true_eq]; omega
    unfold intervalRootVectorE intervalRootVectorF
    rw [this]
    exact ⟨rfl, rfl⟩
  rw [hE, hF, (hEi _).1, (hEi _).2]
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [smul_comm ((q⁻¹ : kˣ) : k), smul_comm ((q⁻¹ : kˣ) : k)]
  obtain ⟨sE, sF⟩ := serre (k := k) (q := q) (i := i) (j := l) (Or.inl hl)
  simp only [sq, mul_assoc] at sE sF
  refine ⟨congrArg _ ?_, congrArg _ ?_⟩
  · rw [← sub_eq_zero, ← sE]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc,
      Units.inv_mul]
    module
  · have h0 : ((q⁻¹ : kˣ) : k) * ((q⁻¹ : kˣ) : k) = ((q⁻¹ : kˣ) : k) * ((q : k) + (q⁻¹ : kˣ)) - 1 := by
      rw [mul_add, Units.inv_mul]
      ring
    rw [← sub_eq_zero, ← smul_zero (-((q⁻¹ : kˣ) : k)), ← sF]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc, h0]
    module

/-- A root vector is a q-commutator in any algebra: `[[x, y], z] = [x, [y, z]]` when `x` and `z`
commute. -/
theorem qBracket_assoc (c : k) {x y z : A} (h : x * z = z * x) :
    (x * y - c • (y * x)) * z - c • (z * (x * y - c • (y * x))) =
      x * (y * z - c • (z * y)) - c • ((y * z - c • (z * y)) * x) := by
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc, h]
  rw [← mul_assoc z x y, ← h, mul_assoc]
  module

/-- The root vectors on one node. -/
theorem intervalRootVector_self (e : Fin n → A) (i : Fin n) :
    intervalRootVectorE q e i i = e i ∧ intervalRootVectorF q e i i = e i := by
  have h : ((List.finRange n).filter fun m => i < m ∧ m ≤ i) = [] :=
    List.filter_eq_nil_iff.2 fun m _ => by simp only [decide_eq_true_eq]; omega
  unfold intervalRootVectorE intervalRootVectorF
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The root vectors of an interval commute with the simple ones beyond its neighbours. -/
theorem intervalRootVector_commute {i m : Fin n} : ∀ (d : ℕ) {j : Fin n},
    (i : ℕ) + d = j → (j : ℕ) + 1 < m →
      Commute (intervalRootVectorE q (E k q n) i j) (E k q n m) ∧
        Commute (intervalRootVectorF q (F k q n) i j) (F k q n m) := by
  have far : ∀ a : Fin n, (a : ℕ) + 1 < m →
      Commute (E k q n a) (E k q n m) ∧ Commute (F k q n a) (F k q n m) := fun a ha =>
    ⟨by simpa [E, Commute, SemiconjBy] using
      mk_eq_of_rel (.comm_E (k := k) (q := q) a m (cartan_far (Or.inl ha))),
    by simpa [F, Commute, SemiconjBy] using
      mk_eq_of_rel (.comm_F (k := k) (q := q) a m (cartan_far (Or.inl ha)))⟩
  intro d
  induction d with
  | zero =>
    intro j hd hm
    obtain rfl : i = j := Fin.ext (by omega)
    rw [(intervalRootVector_self (q := q) (E k q n) i).1, (intervalRootVector_self (q := q) _ i).2]
    exact far i hm
  | succ d ih =>
    intro j hd hm
    obtain ⟨hE, hF⟩ := intervalRootVector_succ (q := q) (E k q n) (F k q n) (i := i)
      (j := ⟨(i : ℕ) + d, by omega⟩) (l := j) (Fin.le_def.2 (Nat.le_add_right _ _)) hd
    obtain ⟨h₁, h₂⟩ := ih (j := ⟨(i : ℕ) + d, by omega⟩) rfl (show (i : ℕ) + d + 1 < m by omega)
    obtain ⟨g₁, g₂⟩ := far j hm
    rw [hE, hF]
    exact ⟨((h₁.mul_left g₁).sub_left ((g₁.mul_left h₁).smul_left _)).smul_left _,
      ((g₂.mul_left h₂).sub_left ((h₂.mul_left g₂).smul_left _)).smul_left _⟩

/-- The choice of the last simple root is harmless: in the double every splitting of an interval
`i … l` into `i … j` and `j + 1 … l` that the ordering allows gives the same root vectors. -/
theorem intervalRootVector_split {i j j' : Fin n} (hij : i ≤ j) (hj : (j : ℕ) + 1 = j') :
    ∀ (d : ℕ) {l : Fin n}, (j' : ℕ) + d = l →
      intervalRootVectorE q (E k q n) i l = ((q : k) - (q⁻¹ : kˣ))⁻¹ •
          (intervalRootVectorE q (E k q n) i j * intervalRootVectorE q (E k q n) j' l -
            (q : k) • (intervalRootVectorE q (E k q n) j' l * intervalRootVectorE q (E k q n) i j)) ∧
        intervalRootVectorF q (F k q n) i l = ((q : k) - (q⁻¹ : kˣ))⁻¹ •
          (intervalRootVectorF q (F k q n) j' l * intervalRootVectorF q (F k q n) i j -
            ((q⁻¹ : kˣ) : k) •
              (intervalRootVectorF q (F k q n) i j * intervalRootVectorF q (F k q n) j' l)) := by
  intro d
  induction d with
  | zero =>
    intro l hl
    obtain rfl : j' = l := Fin.ext (by omega)
    rw [(intervalRootVector_self (q := q) (E k q n) j').1,
      (intervalRootVector_self (q := q) (F k q n) j').2]
    exact intervalRootVector_succ _ _ hij hj
  | succ d ih =>
    intro l hl
    have hij' := Fin.le_def.1 hij
    obtain ⟨a, b⟩ := intervalRootVector_succ (q := q) (E k q n) (F k q n) (i := i)
      (j := ⟨(j' : ℕ) + d, by omega⟩) (l := l)
      (Fin.le_def.2 (show (i : ℕ) ≤ j' + d by omega)) (show (j' : ℕ) + d + 1 = l by omega)
    obtain ⟨a', b'⟩ := intervalRootVector_succ (q := q) (E k q n) (F k q n) (i := j')
      (j := ⟨(j' : ℕ) + d, by omega⟩) (l := l) (Fin.le_def.2 (Nat.le_add_right _ _))
      (show (j' : ℕ) + d + 1 = l by omega)
    obtain ⟨h₁, h₂⟩ := ih (l := ⟨(j' : ℕ) + d, by omega⟩) rfl
    obtain ⟨c₁, c₂⟩ := intervalRootVector_commute (k := k) (q := q) (i := i) (m := l)
      ((j : ℕ) - i) (j := j) (by omega) (by omega)
    rw [a, b, a', b', h₁, h₂]
    simp only [mul_smul_comm, smul_mul_assoc]
    rw [smul_comm (q : k), ← smul_sub, smul_comm ((q⁻¹ : kˣ) : k), ← smul_sub,
      smul_comm (q : k), ← smul_sub, smul_comm ((q⁻¹ : kˣ) : k), ← smul_sub]
    refine ⟨congrArg _ (congrArg _ (qBracket_assoc _ c₁.eq)), congrArg _ (congrArg _ ?_)⟩
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc]
    rw [← mul_assoc (F k q n l), ← mul_assoc (intervalRootVectorF q (F k q n) i j) (F k q n l),
      c₂.eq]
    simp only [mul_assoc]
    module

end QuantumGroup.BorelDoubleSanity
