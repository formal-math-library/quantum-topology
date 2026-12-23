import Canon.Skein.Cluster.QuantumEnsemble.Torus
import Canon.Skein.Cluster.Double.Basic.Sanity
import Canon.Cluster.QuantumTorusCat
import Canon.Lemmas.QuantumTorus.InverseParameter
import Canon.Lemmas.QuantumTorus.MutationEquiv
import Canon.RingTheory.QuantumTorus.Domain
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.PrimeField
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Tests of skew fields of fractions and of regular functions

A skew field of fractions of a ring `A` is a skew field `K` with an injective homomorphism
`A → K` whose image generates `K` as a skew field.

* Examples: a skew field is a skew field of fractions of itself; the rational numbers are one of
  the integers, and so is the Ore localisation of the integers.
* A ring with a skew field of fractions is not zero and has no zero divisors, so `ℤ × ℤ` has
  none. A homomorphism from the skew field of fractions is determined by its values on the ring.
  If the ring is commutative, so is its skew field of fractions; if the ring is a skew field, it
  is all of it, so the complex numbers are not a field of fractions of the real numbers.
* An Ore domain has one skew field of fractions only, its Ore localisation, and every element of
  it is a left fraction; the Ore localisation of the integers is the field of rational numbers.
* A ring that is not commutative: the integer quaternions satisfy the Ore condition, their Ore
  localisation is the skew field of rational quaternions, and it is not commutative.
* The source's rings: the quantum torus algebra of every feed is an Ore domain and has a skew
  field of fractions, which is not commutative for the feed of type `A₂`.

A regular function of a system of such skew fields over the feeds is an element of the skew field of
one feed that is Laurent in the chart of every transformation.

* On the cluster `X`-variety of a feed on one vertex all Laurent polynomials are regular; on the
  projective line only the constants are.
* On the classical double the regular functions are the ring of functions that the double has, and a
  coordinate `B_k` is not among them if the row of `k` is not zero.

The quantum double of a feed has the coordinates `X_a` and `B_a`, with `X_a B_a = q_a² B_a X_a`.

* Every mutation of a feed has exactly one mutation of the quantum doubles, over each domain and for
  each parameter `q`. It carries the new coordinate `X_k` to the inverse of the old one.
* So the quantum doubles of the feeds are such a system. If the matrix of a feed is zero, all
  Laurent elements are regular functions; if the row of `k` is not zero, the coordinate `B_k` is
  not.
-/

noncomputable section

namespace SkewFractionFieldSanity

/-! ### Examples -/

/-- A skew field is a skew field of fractions of itself. -/
def self (R K : Type) [CommRing R] [DivisionRing K] [Algebra R K] : SkewFractionField R K where
  K := K
  ι := AlgHom.id R K
  injective := Function.injective_id
  closure_eq := by
    rw [show Set.range (AlgHom.id R K) = Set.univ from Set.range_id]
    exact Subfield.closure_univ

/-- The rational numbers are a field of fractions of the integers. -/
def rat : SkewFractionField ℤ ℤ where
  K := ℚ
  ι := Algebra.ofId ℤ ℚ
  injective := (algebraMap ℤ ℚ).injective_int
  closure_eq := Subsingleton.elim _ _

/-- The Ore localisation of the integers at the integers other than zero is a field of fractions
of the integers. -/
def oreInt : SkewFractionField ℤ ℤ :=
  SkewFractionField.oreLocalization ℤ ℤ

/-- The map of the opposite of a skew field of fractions is the opposite of its map. -/
theorem op_ι {R A : Type} [CommRing R] [Ring A] [Algebra R A] (F : SkewFractionField R A)
    (a : Aᵐᵒᵖ) : F.op.ι a = MulOpposite.op (F.ι a.unop) :=
  rfl

/-! ### Properties -/

section Properties

variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]

/-- A ring with a skew field of fractions is not the zero ring. -/
theorem one_ne_zero (F : SkewFractionField R A) : (1 : A) ≠ 0 := fun h => by
  have h' := congrArg F.ι h
  rw [map_one, map_zero] at h'
  exact _root_.one_ne_zero h'

/-- A ring with a skew field of fractions has no zero divisors. -/
theorem eq_zero_or_eq_zero_of_mul_eq_zero (F : SkewFractionField R A) {a b : A}
    (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have h' : F.ι a * F.ι b = 0 := by rw [← map_mul, h, map_zero]
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact Or.inl (F.injective (h0.trans (map_zero F.ι).symm))
  · exact Or.inr (F.injective (h0.trans (map_zero F.ι).symm))

/-- Two ring homomorphisms from a skew field of fractions of `A` to a skew field are equal as
soon as they agree on `A`: the ring generates its skew field of fractions. -/
theorem ringHom_ext (F : SkewFractionField R A) {L : Type} [DivisionRing L] (f g : F.K →+* L)
    (h : ∀ a, f (F.ι a) = g (F.ι a)) : f = g := by
  ext x
  have hx : x ∈ Subfield.closure (Set.range F.ι) := F.closure_eq ▸ Subfield.mem_top x
  induction hx using Subfield.closure_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact h a
  | one => rw [map_one, map_one]
  | add _ _ _ _ h1 h2 => rw [map_add, map_add, h1, h2]
  | neg _ _ h1 => rw [map_neg, map_neg, h1]
  | inv _ _ h1 => rw [map_inv₀, map_inv₀, h1]
  | mul _ _ _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]

/-- A skew field of fractions of a commutative ring is commutative. -/
theorem mul_comm_of_comm (F : SkewFractionField R A) (hA : ∀ a b : A, a * b = b * a)
    (x y : F.K) : x * y = y * x := by
  have key : ∀ z : F.K, (∀ a, Commute (F.ι a) z) → ∀ w, Commute w z := by
    intro z hz w
    have hw : w ∈ Subfield.closure (Set.range F.ι) := F.closure_eq ▸ Subfield.mem_top w
    induction hw using Subfield.closure_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact hz a
    | one => exact Commute.one_left z
    | add _ _ _ _ h1 h2 => exact h1.add_left h2
    | neg _ _ h1 => exact h1.neg_left
    | inv _ _ h1 => exact h1.inv_left₀
    | mul _ _ _ _ h1 h2 => exact h1.mul_left h2
  have h1 : ∀ a b, Commute (F.ι a) (F.ι b) := fun a b => by
    change F.ι a * F.ι b = F.ι b * F.ι a
    rw [← map_mul, ← map_mul, hA]
  exact (key y (fun a => (key (F.ι a) (fun b => h1 b a) y).symm) x).eq

/-- If every element of the ring other than zero is invertible, the ring is all of its skew
field of fractions. -/
theorem surjective_of_isUnit (F : SkewFractionField R A) (hA : ∀ a : A, a ≠ 0 → IsUnit a) :
    Function.Surjective F.ι := by
  intro x
  have hx : x ∈ Subfield.closure (Set.range F.ι) := F.closure_eq ▸ Subfield.mem_top x
  induction hx using Subfield.closure_induction with
  | mem y hy => exact hy
  | one => exact ⟨1, map_one _⟩
  | add _ _ _ _ h1 h2 =>
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    exact ⟨a + b, map_add _ _ _⟩
  | neg _ _ h1 =>
    obtain ⟨a, rfl⟩ := h1
    exact ⟨-a, map_neg _ _⟩
  | inv _ _ h1 =>
    obtain ⟨a, rfl⟩ := h1
    by_cases ha : a = 0
    · exact ⟨0, by rw [ha, map_zero, inv_zero]⟩
    · obtain ⟨u, rfl⟩ := hA a ha
      exact ⟨(u⁻¹ : Aˣ), eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])⟩
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    exact ⟨a * b, map_mul _ _ _⟩

end Properties

/-! ### The examples again, and what is not a skew field of fractions -/

/-- The Ore localisation of the integers is commutative. -/
theorem mul_comm_oreInt (x y : oreInt.K) : x * y = y * x :=
  mul_comm_of_comm oreInt mul_comm x y

/-- The ring `ℤ × ℤ` has zero divisors: it has no skew field of fractions. -/
theorem isEmpty_int_prod_int : IsEmpty (SkewFractionField ℤ (ℤ × ℤ)) :=
  ⟨fun F => by
    rcases eq_zero_or_eq_zero_of_mul_eq_zero F (a := (1, 0)) (b := (0, 1)) (by simp) with h | h
    · simp [Prod.ext_iff] at h
    · simp [Prod.ext_iff] at h⟩

/-- The zero ring has no skew field of fractions. -/
theorem isEmpty_punit : IsEmpty (SkewFractionField ℤ PUnit) :=
  ⟨fun F => one_ne_zero F (Subsingleton.elim _ _)⟩

/-- The complex numbers are not a field of fractions of the real numbers, which are a field
already. -/
theorem not_exists_ringEquiv_complex :
    ¬ ∃ F : SkewFractionField ℝ ℝ, Nonempty (F.K ≃+* ℂ) := by
  rintro ⟨F, ⟨e⟩⟩
  obtain ⟨r, hr⟩ := surjective_of_isUnit F (fun a ha => isUnit_iff_ne_zero.mpr ha)
    (e.symm Complex.I)
  have h : r * r = -1 := F.injective <| e.injective <| by
    rw [map_mul, hr, map_mul, RingEquiv.apply_symm_apply, Complex.I_mul_I, map_neg, map_neg,
      map_one, map_one]
  nlinarith [mul_self_nonneg r]

/-! ### The skew field of fractions of an Ore domain is its Ore localisation -/

section Ore

variable {R A : Type} [CommRing R] [Ring A] [Algebra R A] [Nontrivial A] [NoZeroDivisors A]
  [OreLocalization.OreSet (nonZeroDivisors A)]

/-- The elements other than zero of an Ore domain are invertible in a skew field of fractions
of it. -/
def unitsHom (F : SkewFractionField R A) : nonZeroDivisors A →* F.Kˣ where
  toFun s := Units.mk0 (F.ι (s : A)) fun h =>
    nonZeroDivisors.ne_zero s.2 (F.injective (h.trans (map_zero F.ι).symm))
  map_one' := Units.ext (map_one F.ι)
  map_mul' s t := Units.ext (map_mul F.ι (s : A) (t : A))

omit [NoZeroDivisors A] [OreLocalization.OreSet (nonZeroDivisors A)] in
/-- The unit of the skew field of fractions that comes from `s` is the image of `s`. -/
theorem coe_unitsHom (F : SkewFractionField R A) (s : nonZeroDivisors A) :
    (F.ι : A →+* F.K) (s : A) = ((unitsHom F s : F.Kˣ) : F.K) :=
  rfl

/-- The homomorphism from the Ore localisation of an Ore domain to a skew field of fractions
of it: the fraction `s⁻¹ r` goes to `(ι s)⁻¹ * ι r`. -/
def oreLift (F : SkewFractionField R A) : OreLocalization (nonZeroDivisors A) A →+* F.K :=
  OreLocalization.universalHom (F.ι : A →+* F.K) (unitsHom F) (coe_unitsHom F)

omit [NoZeroDivisors A] in
/-- The value of the homomorphism from the Ore localisation on a fraction. -/
theorem oreLift_oreDiv (F : SkewFractionField R A) (r : A) (s : nonZeroDivisors A) :
    oreLift F (r /ₒ s) = (F.ι (s : A))⁻¹ * F.ι r := by
  refine (OreLocalization.universalHom_apply (F.ι : A →+* F.K) (unitsHom F)
    (coe_unitsHom F)).trans ?_
  rw [Units.val_inv_eq_inv_val]
  rfl

omit [NoZeroDivisors A] in
/-- The homomorphism from the Ore localisation restricts to the given map on the ring. -/
theorem oreLift_numeratorHom (F : SkewFractionField R A) (a : A) :
    oreLift F (OreLocalization.numeratorHom a) = F.ι a :=
  OreLocalization.universalHom_commutes (F.ι : A →+* F.K) (unitsHom F) _

/-- The homomorphism from the Ore localisation of an Ore domain to a skew field of fractions
of it is onto: its image is a skew field that contains the ring. -/
theorem oreLift_surjective (F : SkewFractionField R A) : Function.Surjective (oreLift F) := by
  intro x
  have hx : x ∈ Subfield.closure (Set.range F.ι) := F.closure_eq ▸ Subfield.mem_top x
  have hle : Subfield.closure (Set.range F.ι) ≤ (oreLift F).fieldRange := by
    rw [Subfield.closure_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨OreLocalization.numeratorHom a, oreLift_numeratorHom F a⟩
  exact hle hx

/-- A skew field of fractions of an Ore domain is its Ore localisation: there is an isomorphism
from the Ore localisation that carries the ring to the ring. With `ringHom_ext` it is the only
one, so the skew field of fractions of an Ore domain is unique. -/
theorem exists_ringEquiv_oreLocalization (F : SkewFractionField R A) :
    ∃ e : (SkewFractionField.oreLocalization R A).K ≃+* F.K,
      ∀ a, e ((SkewFractionField.oreLocalization R A).ι a) = F.ι a :=
  ⟨RingEquiv.ofBijective (oreLift F) ⟨(oreLift F).injective, oreLift_surjective F⟩,
    oreLift_numeratorHom F⟩

/-- Every element of a skew field of fractions of an Ore domain is a left fraction
`(ι s)⁻¹ * ι r` with `s` other than zero. -/
theorem exists_eq_inv_mul (F : SkewFractionField R A) (x : F.K) :
    ∃ r s : A, s ≠ 0 ∧ x = (F.ι s)⁻¹ * F.ι r := by
  obtain ⟨y, rfl⟩ := oreLift_surjective F x
  induction y using OreLocalization.ind with
  | _ r s => exact ⟨r, s, nonZeroDivisors.ne_zero s.2, oreLift_oreDiv F r s⟩

end Ore

/-- The Ore localisation of the integers is the field of rational numbers, an integer going to
itself. -/
theorem exists_ringEquiv_oreInt_rat : ∃ e : oreInt.K ≃+* ℚ, ∀ n : ℤ, e (oreInt.ι n) = n := by
  obtain ⟨e, he⟩ := exists_ringEquiv_oreLocalization rat
  exact ⟨e, fun n => (he n).trans (eq_intCast (algebraMap ℤ ℚ) n)⟩

/-! ### A ring that is not commutative: the integer quaternions -/

section Quaternions

open Quaternion

/-- The integer quaternion `a + b i + c j + d k` read as a rational quaternion. -/
def quaternionIntCast (a : ℍ[ℤ]) : ℍ[ℚ] :=
  ⟨a.re, a.imI, a.imJ, a.imK⟩

/-- Reading an integer quaternion as a rational one preserves sums. -/
theorem quaternionIntCast_add (a b : ℍ[ℤ]) :
    quaternionIntCast (a + b) = quaternionIntCast a + quaternionIntCast b := by
  ext <;> simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add] <;> simp [quaternionIntCast]

/-- Reading an integer quaternion as a rational one preserves products. -/
theorem quaternionIntCast_mul (a b : ℍ[ℤ]) :
    quaternionIntCast (a * b) = quaternionIntCast a * quaternionIntCast b := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> simp [quaternionIntCast]

/-- The homomorphism from the integer quaternions to the rational quaternions. -/
def quaternionIntHom : ℍ[ℤ] →+* ℍ[ℚ] where
  toFun := quaternionIntCast
  map_one' := by ext <;> simp [quaternionIntCast]
  map_zero' := by ext <;> simp [quaternionIntCast]
  map_mul' := quaternionIntCast_mul
  map_add' := quaternionIntCast_add

/-- Different integer quaternions are different rational quaternions. -/
theorem quaternionIntHom_injective : Function.Injective quaternionIntHom := fun a b h => by
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := congrArg QuaternionAlgebra.imI h
  have h3 := congrArg QuaternionAlgebra.imJ h
  have h4 := congrArg QuaternionAlgebra.imK h
  exact Quaternion.ext _ _ (Int.cast_injective h1) (Int.cast_injective h2)
    (Int.cast_injective h3) (Int.cast_injective h4)

/-- A rational quaternion is a combination, with rational coefficients, of the integer
quaternions `1`, `i`, `j`, `k`. -/
theorem eq_ratCast_add_mul_quaternionIntHom (x : ℍ[ℚ]) :
    x = (x.re : ℍ[ℚ]) + (x.imI : ℍ[ℚ]) * quaternionIntHom ⟨0, 1, 0, 0⟩ +
      (x.imJ : ℍ[ℚ]) * quaternionIntHom ⟨0, 0, 1, 0⟩ +
      (x.imK : ℍ[ℚ]) * quaternionIntHom ⟨0, 0, 0, 1⟩ := by
  ext <;> simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> simp [quaternionIntHom, quaternionIntCast]

/-- A skew field of fractions that is not a field: the rational quaternions are a skew field of
fractions of the integer quaternions. -/
def quaternionInt : SkewFractionField ℤ ℍ[ℤ] where
  K := ℍ[ℚ]
  ι := quaternionIntHom.toIntAlgHom
  injective := quaternionIntHom_injective
  closure_eq := eq_top_iff.2 fun x _ => by
    have hmem : ∀ a : ℍ[ℤ], quaternionIntHom a ∈
        Subfield.closure (Set.range (quaternionIntHom.toIntAlgHom : ℍ[ℤ] → ℍ[ℚ])) :=
      fun a => Subfield.subset_closure ⟨a, rfl⟩
    rw [eq_ratCast_add_mul_quaternionIntHom x]
    have hmul : ∀ (q : ℚ) (a : ℍ[ℤ]), (q : ℍ[ℚ]) * quaternionIntHom a ∈
        Subfield.closure (Set.range (quaternionIntHom.toIntAlgHom : ℍ[ℤ] → ℍ[ℚ])) :=
      fun q a => mul_mem (SubfieldClass.ratCast_mem _ q) (hmem a)
    exact add_mem (add_mem (add_mem (SubfieldClass.ratCast_mem _ _) (hmul _ _)) (hmul _ _))
      (hmul _ _)

/-- The integer quaternions `i` and `j` do not commute. -/
theorem quaternionInt_mul_ne :
    (⟨0, 1, 0, 0⟩ : ℍ[ℤ]) * ⟨0, 0, 1, 0⟩ ≠ ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ := fun h => by
  have h1 := congrArg QuaternionAlgebra.imK h
  simp at h1

/-- Two elements of the ring that do not commute do not commute in a skew field of fractions:
with `mul_comm_of_comm`, a skew field of fractions is commutative exactly when the ring is. -/
theorem ι_mul_ne_ι_mul {R A : Type} [CommRing R] [Ring A] [Algebra R A]
    (F : SkewFractionField R A) {a b : A} (h : a * b ≠ b * a) :
    F.ι a * F.ι b ≠ F.ι b * F.ι a := fun h' =>
  h (F.injective (by rw [map_mul, map_mul, h']))

/-- The skew field of fractions `ℍ[ℚ]` of the integer quaternions is not commutative. -/
theorem exists_mul_ne_mul_quaternionInt : ∃ x y : quaternionInt.K, x * y ≠ y * x :=
  ⟨_, _, ι_mul_ne_ι_mul quaternionInt quaternionInt_mul_ne⟩

/-- The integer quaternions satisfy the Ore condition: `(s̄ s) r = (r s̄) s`, since `s̄ s` is an
integer and so commutes with `r`. -/
@[instance_reducible]
def oreSetQuaternionInt : OreLocalization.OreSet (nonZeroDivisors ℍ[ℤ]) :=
  OreLocalization.oreSetOfNoZeroDivisors (fun r s => r * star (s : ℍ[ℤ]))
    (fun _ s => ⟨star (s : ℍ[ℤ]) * s, mul_mem (mem_nonZeroDivisors_of_ne_zero
      (star_ne_zero.2 (nonZeroDivisors.ne_zero s.2))) s.2⟩)
    fun r s => by
      change star (s : ℍ[ℤ]) * s * r = r * star (s : ℍ[ℤ]) * s
      rw [Quaternion.star_mul_self, Quaternion.coe_commutes, mul_assoc, Quaternion.star_mul_self]

attribute [local instance] oreSetQuaternionInt

/-- An example of the source's kind, an Ore domain that is not commutative: the Ore
localisation of the integer quaternions at the quaternions other than zero. -/
def oreQuaternionInt : SkewFractionField ℤ ℍ[ℤ] :=
  SkewFractionField.oreLocalization ℤ ℍ[ℤ]

/-- The Ore localisation of the integer quaternions is not commutative. -/
theorem exists_mul_ne_mul_oreQuaternionInt : ∃ x y : oreQuaternionInt.K, x * y ≠ y * x :=
  ⟨_, _, ι_mul_ne_ι_mul oreQuaternionInt quaternionInt_mul_ne⟩

/-- The Ore localisation of the integer quaternions is the skew field of rational quaternions,
an integer quaternion going to itself. -/
theorem exists_ringEquiv_oreQuaternionInt :
    ∃ e : oreQuaternionInt.K ≃+* ℍ[ℚ], ∀ a : ℍ[ℤ], e (oreQuaternionInt.ι a) =
      quaternionIntHom a :=
  exists_ringEquiv_oreLocalization quaternionInt

end Quaternions

/-! ### The quantum torus algebra of a feed -/

section QuantumTorus

open LaurentPolynomial Skein.QuantumTorus
open Cluster.Feed (laurentRoot torusForm)

variable {I : Type} [Finite I]

/-- The quantum torus algebra of a feed has a skew field of fractions: over `ℚ[T;T⁻¹]`, with
`T = q ^ (1 / N)`, it is a domain whose nonzero elements form an Ore set. -/
def feedTorusFractions (i : Cluster.Feed I) :
    SkewFractionField ℚ[T;T⁻¹] (Skein.QuantumTorus ℚ[T;T⁻¹] laurentRoot i.torusForm) :=
  SkewFractionField.oreLocalization _ _

/-- It is the skew field of the feed in the category `QTor*`, the embedding being the usual
one. -/
theorem feedTorusFractions_eq (i : Cluster.Feed I) :
    (feedTorusFractions i).K = i.SkewField ∧
      ∀ x, (feedTorusFractions i).ι x = toFractionField laurentRoot i.torusForm x :=
  ⟨rfl, fun _ => rfl⟩

/-- The feed of type `A₂`. -/
def feedATwo : Cluster.Feed (Fin 2) where
  ε := !![0, 1; -1, 0]
  d := ![1, 1]
  d_pos k := by fin_cases k <;> simp
  skew k l := by fin_cases k <;> fin_cases l <;> simp

/-- The two generators of the quantum torus of type `A₂` stay non-commuting in its skew field of
fractions. -/
theorem exists_mul_ne_mul_feedTorusFractions :
    ∃ x y : (feedTorusFractions feedATwo).K, x * y ≠ y * x := by
  have hd : ∀ k, feedATwo.d k = 1 := fun k => by fin_cases k <;> rfl
  have hω : ∀ k l, feedATwo.torusForm (Pi.single k 1) (Pi.single l 1) = feedATwo.ε k l :=
    fun k l => by
      rw [← Cluster.Feed.QuantumTorus.scaledSkew_eq_of_d_eq_one feedATwo hd k l]
      exact @Cluster.TorusModel.form_single _ (Fintype.ofFinite _) _
        (Matrix.of (Cluster.Feed.QuantumTorus.scaledSkew feedATwo)) k l
  refine ⟨_, _, ι_mul_ne_ι_mul (feedTorusFractions feedATwo)
    (a := e laurentRoot feedATwo.torusForm (Pi.single 0 1))
    (b := e laurentRoot feedATwo.torusForm (Pi.single 1 1)) fun h => ?_⟩
  rw [e_mul_e, e_mul_e, add_comm (Pi.single 1 1 : Fin 2 → ℤ), hω, hω] at h
  have h1 := congrArg (fun x => (basis laurentRoot feedATwo.torusForm).repr x
    (Pi.single 0 1 + Pi.single 1 1)) h
  simp only [← basis_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1
  simp [feedATwo, laurentRoot] at h1
  have h2 := congrArg (fun p : ℚ[T;T⁻¹] => p.coeff 1) h1
  simp only [T_apply] at h2
  norm_num at h2

end QuantumTorus

end SkewFractionFieldSanity

namespace ComplementaryLemmas.RegularFunctionsSanity

open ClusterAlgebra
open scoped LaurentPolynomial

/-! ### The definition, step by step -/

section General

variable {R : Type} [CommRing R] {I : Type} [Fintype I] [DecidableEq I] {A : Feed I → Type}
  [∀ j, Ring (A j)] [∀ j, Algebra R (A j)] (S : FeedFracSystem R I A)

/-- An element is regular if it comes from a Laurent element in the chart of every
transformation. -/
theorem mem_regularFunctions_iff (i : Feed I) (x : (S.frac i).K) :
    x ∈ S.regularFunctions i ↔ ∀ (j : Feed I) (c : i.ClusterTransformation j),
      ∃ a : A j, S.transformation c ((S.frac j).ι a) = x := by
  simp only [FeedFracSystem.regularFunctions, Algebra.mem_iInf, AlgHom.mem_range,
    AlgHom.comp_apply]

/-- The step `e` followed by the transformation `c`. -/
def prepend {i j : Feed I} (e : i.ClusterStep j) :
    {l : Feed I} → j.ClusterTransformation l → i.ClusterTransformation l
  | _, .nil => .cons .nil e
  | _, .cons c e' => .cons (prepend e c) e'

/-- The homomorphism of a step followed by a transformation. -/
theorem transformation_prepend {i j l : Feed I} (e : i.ClusterStep j)
    (c : j.ClusterTransformation l) :
    S.transformation (prepend e c) = (S.stepMap e).comp (S.transformation c) := by
  induction c with
  | nil => rfl
  | cons c e' ih => exact congrArg (AlgHom.comp · (S.stepMap e')) ih

/-- A transformation is empty or starts with a step. -/
theorem forall_of_nil_of_prepend {i j : Feed I} (c : i.ClusterTransformation j) :
    ∀ P : ∀ l, i.ClusterTransformation l → Prop, P i .nil →
      (∀ l m (e : i.ClusterStep l) (q : l.ClusterTransformation m), P m (prepend e q)) →
      P j c := by
  induction c with
  | nil => exact fun P h _ => h
  | cons c e' ih =>
    exact fun P _ h => ih (fun l q => ∀ m (e' : l.ClusterStep m), P m (.cons q e'))
      (fun m e' => h m m e' .nil) (fun l m e q n e' => h l n e (.cons q e')) _ e'

/-- Regularity goes from a feed to its neighbours: an element is regular at `i` if it is Laurent at
`i` and if for each mutation and each relabelling `i → j` it comes from a regular element at `j`.
The elements at the two ends correspond; nothing asks that they be the same expression. -/
theorem mem_regularFunctions_iff_step (i : Feed I) (x : (S.frac i).K) :
    x ∈ S.regularFunctions i ↔ (∃ a : A i, (S.frac i).ι a = x) ∧
      ∀ (j : Feed I) (e : i.ClusterStep j), ∃ y ∈ S.regularFunctions j, S.stepMap e y = x := by
  simp only [mem_regularFunctions_iff]
  refine ⟨fun h => ⟨h i .nil, fun j e => ?_⟩, fun ⟨h, h'⟩ j c => ?_⟩
  · obtain ⟨a, ha⟩ := h j (prepend e .nil)
    refine ⟨(S.frac j).ι a, fun l c => ?_, ha⟩
    obtain ⟨b, hb⟩ := h l (prepend e c)
    rw [transformation_prepend] at hb
    exact ⟨b, (S.stepMap e).toRingHom.injective (hb.trans ha.symm)⟩
  · refine forall_of_nil_of_prepend c
      (fun j c => ∃ a : A j, S.transformation c ((S.frac j).ι a) = x) h fun l m e q => ?_
    obtain ⟨y, hy, rfl⟩ := h' l e
    obtain ⟨a, rfl⟩ := hy m q
    exact ⟨a, by rw [transformation_prepend]; rfl⟩

/-- If each mutation and each relabelling carries the Laurent elements onto the Laurent elements,
all of these are regular. -/
theorem regularFunctions_eq_range (h : ∀ {j l : Feed I} (e : j.ClusterStep l),
    ((S.stepMap e).comp (S.frac l).ι).range = (S.frac j).ι.range) (i : Feed I) :
    S.regularFunctions i = (S.frac i).ι.range := by
  have hc : ∀ (j : Feed I) (c : i.ClusterTransformation j),
      ((S.transformation c).comp (S.frac j).ι).range = (S.frac i).ι.range := fun j c => by
    induction c with
    | nil => rfl
    | cons c e ih =>
      exact (AlgHom.range_comp ((S.stepMap (I := I) e).comp (S.frac _).ι) _).trans
        ((congrArg (Subalgebra.map (S.transformation c)) (h e)).trans
          ((AlgHom.range_comp _ _).symm.trans ih))
  exact le_antisymm ((iInf₂_le i .nil).trans_eq (hc i .nil)) (le_iInf₂ fun l c => (hc l c).ge)

end General

/-! ### Systems with one coordinate -/

section Line

/-- The field of rational functions in one variable. -/
abbrev LineField : Type := FractionRing ℤ[T;T⁻¹]

/-- The inversion of Laurent polynomials, with values in the field, is injective. -/
theorem injective_invert : Function.Injective
    ((IsScalarTower.toAlgHom ℤ ℤ[T;T⁻¹] LineField).comp
      (LaurentPolynomial.invert (R := ℤ)).toAlgHom) :=
  (IsFractionRing.injective ℤ[T;T⁻¹] LineField).comp (LaurentPolynomial.invert (R := ℤ)).injective

/-- The automorphism `X ↦ X⁻¹` of the field of rational functions in one variable. -/
def inversion : LineField →ₐ[ℤ] LineField :=
  IsFractionRing.liftAlgHom injective_invert

/-- The inversion on Laurent polynomials. -/
theorem inversion_algebraMap (p : ℤ[T;T⁻¹]) :
    inversion (algebraMap ℤ[T;T⁻¹] LineField p) =
      algebraMap ℤ[T;T⁻¹] LineField (LaurentPolynomial.invert p) :=
  IsFractionRing.lift_algebraMap injective_invert p

/-- The Laurent polynomials generate the field. -/
theorem closure_range_algebraMap :
    Subfield.closure (Set.range (IsScalarTower.toAlgHom ℤ ℤ[T;T⁻¹] LineField)) = ⊤ :=
  eq_top_iff.2 fun x _ => by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ[T;T⁻¹]) x
    exact div_mem (Subfield.subset_closure ⟨p, rfl⟩) (Subfield.subset_closure ⟨q, rfl⟩)

/-- The cluster `X`-variety of a feed on one vertex: one coordinate `X` on each torus, and the
mutation `X ↦ X⁻¹`. -/
def xLine : FeedFracSystem ℤ Unit fun _ => ℤ[T;T⁻¹] where
  frac _ :=
    { K := LineField
      ι := IsScalarTower.toAlgHom ℤ ℤ[T;T⁻¹] LineField
      injective := IsFractionRing.injective ℤ[T;T⁻¹] LineField
      closure_eq := closure_range_algebraMap }
  mutMap _ _ := inversion
  relMap _ _ := AlgHom.id ℤ _

/-- The mutation of the example is the mutation of cluster `X`-coordinates. -/
theorem xLine_mutMap_X (j : Feed Unit) :
    xLine.mutMap j () ((xLine.frac (j.mutate ())).ι (LaurentPolynomial.T 1)) =
      j.mutateXCluster (K := LineField) ()
        (fun _ => (xLine.frac j).ι (LaurentPolynomial.T 1)) () := by
  refine (inversion_algebraMap _).trans (Eq.trans ?_ (if_pos rfl).symm)
  rw [LaurentPolynomial.invert_T]
  refine eq_inv_of_mul_eq_one_left ?_
  change algebraMap ℤ[T;T⁻¹] LineField _ * algebraMap ℤ[T;T⁻¹] LineField _ = 1
  rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]

/-- Every Laurent polynomial is a regular function on this variety. The coordinate `X` is one,
though the mutation, which leads back to a feed with the same matrix, carries it to `X⁻¹`. -/
theorem regularFunctions_xLine (i : Feed Unit) :
    xLine.regularFunctions i = (xLine.frac i).ι.range := by
  refine regularFunctions_eq_range xLine (fun {j l} e => ?_) i
  cases e with
  | mutate k =>
    refine SetLike.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨p, rfl⟩
      exact ⟨LaurentPolynomial.invert p, (inversion_algebraMap p).symm⟩
    · rintro ⟨p, rfl⟩
      refine ⟨LaurentPolynomial.invert p, (inversion_algebraMap _).trans ?_⟩
      rw [LaurentPolynomial.involutive_invert]
      rfl
  | relabel σ => rfl

/-- Polynomials, with values in the field, are embedded. -/
theorem injective_toLaurent : Function.Injective
    ((IsScalarTower.toAlgHom ℤ ℤ[T;T⁻¹] LineField).comp Polynomial.toLaurentAlg) :=
  (IsFractionRing.injective ℤ[T;T⁻¹] LineField).comp Polynomial.toLaurent_injective

/-- The polynomials generate the field. -/
theorem closure_range_toLaurent :
    Subfield.closure (Set.range
      ((IsScalarTower.toAlgHom ℤ ℤ[T;T⁻¹] LineField).comp Polynomial.toLaurentAlg)) = ⊤ := by
  rw [eq_top_iff, ← closure_range_algebraMap, Subfield.closure_le]
  rintro _ ⟨p, rfl⟩
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow p
  have hT : algebraMap ℤ[T;T⁻¹] LineField (LaurentPolynomial.T n) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ[T;T⁻¹] LineField)).2
      (LaurentPolynomial.isUnit_T n).ne_zero
  have h : algebraMap ℤ[T;T⁻¹] LineField p =
      algebraMap ℤ[T;T⁻¹] LineField (Polynomial.toLaurent f) /
        algebraMap ℤ[T;T⁻¹] LineField (Polynomial.toLaurent (Polynomial.X ^ n)) := by
    rw [Polynomial.toLaurent_X_pow, eq_div_iff hT, ← map_mul, hf]
  exact h ▸ div_mem (Subfield.subset_closure ⟨f, rfl⟩) (Subfield.subset_closure ⟨_, rfl⟩)

/-- The projective line as such a system: on each affine line the polynomials in the coordinate `X`,
and `X ↦ X⁻¹` from one line to the other. -/
def projectiveLine : FeedFracSystem ℤ Unit fun _ => Polynomial ℤ where
  frac _ :=
    { K := LineField
      ι := (IsScalarTower.toAlgHom ℤ ℤ[T;T⁻¹] LineField).comp Polynomial.toLaurentAlg
      injective := injective_toLaurent
      closure_eq := closure_range_toLaurent }
  mutMap _ _ := inversion
  relMap _ _ := AlgHom.id ℤ _

/-- The regular functions on the projective line are the constants: a polynomial in `X` that is also
a polynomial in `X⁻¹` is constant. So one chart does not decide. -/
theorem regularFunctions_projectiveLine (i : Feed Unit) :
    projectiveLine.regularFunctions i = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  simp only [FeedFracSystem.regularFunctions, Algebra.mem_iInf] at hx
  obtain ⟨f, rfl⟩ := hx i .nil
  obtain ⟨g, hg⟩ := hx (i.mutate ()) (.cons .nil (.mutate i ()))
  have h : LaurentPolynomial.invert (Polynomial.toLaurent g) = Polynomial.toLaurent f :=
    IsFractionRing.injective ℤ[T;T⁻¹] LineField ((inversion_algebraMap _).symm.trans hg)
  have hf : f = Polynomial.C (f.coeff 0) := Polynomial.ext fun n => by
    rcases n with _ | n
    · rw [Polynomial.coeff_C_zero]
    · rw [Polynomial.coeff_C_succ]
      have hn : -((n + 1 : ℕ) : ℤ) ∉ (Polynomial.toLaurent g).coeff.support := fun h => by
        rw [LaurentPolynomial.support_coeff_toLaurent, Finset.mem_map] at h
        obtain ⟨m, -, hm⟩ := h
        have hm' : (m : ℤ) = -((n + 1 : ℕ) : ℤ) := hm
        omega
      have h1 := congrArg (fun q : ℤ[T;T⁻¹] => q.coeff ((n + 1 : ℕ) : ℤ)) h
      simp only [LaurentPolynomial.invert_apply, Finsupp.notMem_support_iff.1 hn] at h1
      rw [h1, LaurentPolynomial.coeff_toLaurent]
      exact (Finsupp.mapDomain_apply Nat.castEmbedding.injective _ _).symm
  rw [hf]
  exact Algebra.mem_bot.2 ⟨f.coeff 0, ((AlgHom.commutes _ _).symm)⟩

end Line

/-! ### The classical double -/

section Substitution

variable {σ : Type}

/-- The coordinate functions of a field of rational functions. -/
def coordinate (s : σ) : FractionRing (MvPolynomial σ ℤ) :=
  algebraMap (MvPolynomial σ ℤ) _ (MvPolynomial.X s)

/-- A polynomial in the coordinates is that polynomial. -/
theorem aeval_coordinate (p : MvPolynomial σ ℤ) :
    MvPolynomial.aeval coordinate p = algebraMap (MvPolynomial σ ℤ) (FractionRing _) p := by
  have h := MvPolynomial.algHom_ext (A := FractionRing (MvPolynomial σ ℤ))
    (f := MvPolynomial.aeval coordinate)
    (g := IsScalarTower.toAlgHom ℤ (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ)))
    fun s => MvPolynomial.aeval_X _ s
  exact DFunLike.congr_fun h p

/-- Elements that generate a field of rational functions, as many as there are coordinates, are
algebraically independent. -/
theorem algebraicIndependent_of_closure_eq_top [Finite σ] {u : σ → FractionRing (MvPolynomial σ ℤ)}
    (hu : Subfield.closure (Set.range u) = ⊤) : AlgebraicIndependent ℤ u := by
  have hi : Function.Injective (algebraMap ℤ (FractionRing (MvPolynomial σ ℤ))) :=
    (algebraMap ℤ (FractionRing (MvPolynomial σ ℤ))).injective_int
  have := (faithfulSMul_iff_algebraMap_injective ℤ (FractionRing (MvPolynomial σ ℤ))).2 hi
  have hc : AlgebraicIndependent ℤ (coordinate (σ := σ)) := fun p q h => by
    rw [aeval_coordinate, aeval_coordinate] at h
    exact IsFractionRing.injective (MvPolynomial σ ℤ) _ h
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℤ (Set.range u))
      (FractionRing (MvPolynomial σ ℤ)) := ⟨fun x => by
    have hx : x ∈ Subfield.closure (Set.range u) := hu ▸ Subfield.mem_top x
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
    have hle : Subring.closure (Set.range u) ≤ (Algebra.adjoin ℤ (Set.range u)).toSubring :=
      Subring.closure_le.2 Algebra.subset_adjoin
    rw [div_eq_mul_inv]
    exact (isAlgebraic_algebraMap (⟨y, hle hy⟩ : Algebra.adjoin ℤ (Set.range u))).mul
      (isAlgebraic_algebraMap (⟨z, hle hz⟩ : Algebra.adjoin ℤ (Set.range u))).inv⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℤ u
    hc.cardinalMk_le_trdeg).1

/-- The endomorphism of a field of rational functions that carries the coordinates to given
generators. -/
def substitution [Finite σ] {u : σ → FractionRing (MvPolynomial σ ℤ)}
    (hu : Subfield.closure (Set.range u) = ⊤) :
    FractionRing (MvPolynomial σ ℤ) →ₐ[ℤ] FractionRing (MvPolynomial σ ℤ) :=
  IsFractionRing.liftAlgHom (algebraicIndependent_of_closure_eq_top hu)

/-- A substitution carries the coordinates to the given elements. -/
theorem substitution_coordinate [Finite σ] {u : σ → FractionRing (MvPolynomial σ ℤ)}
    (hu : Subfield.closure (Set.range u) = ⊤) (s : σ) : substitution hu (coordinate s) = u s :=
  (IsFractionRing.lift_algebraMap (algebraicIndependent_of_closure_eq_top hu) _).trans
    (MvPolynomial.aeval_X u s)

end Substitution

section Double

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The pair of the families `(B_a)` and `(X_a)` of a family indexed by two copies of `I`. -/
def pair {K : Type} (u : I ⊕ I → K) : (I → K) × (I → K) :=
  (fun a => u (.inl a), fun a => u (.inr a))

/-- The coordinates of the torus reached by a mutation, as functions on the first torus. -/
def mutated (j : Feed I) (k : I) : I ⊕ I → DoubleFunctionField I :=
  Sum.elim (j.mutateD k (pair coordinate)).1 (j.mutateD k (pair coordinate)).2

omit [Fintype I] [DecidableEq I] in
/-- The coordinates generate the field of rational functions. -/
theorem closure_coordinate :
    Subfield.closure (Set.range (coordinate (σ := I))) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h : ∀ p : MvPolynomial I ℤ, algebraMap _ (FractionRing (MvPolynomial I ℤ)) p ∈
      Subfield.closure (Set.range (coordinate (σ := I))) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C n =>
      rw [show (MvPolynomial.C n : MvPolynomial I ℤ) = (n : MvPolynomial I ℤ) from
        map_intCast MvPolynomial.C n, map_intCast]
      exact intCast_mem _ n
    | add p q hp hq =>
      exact map_add (algebraMap _ (FractionRing (MvPolynomial I ℤ))) p q ▸ add_mem hp hq
    | mul_X p s hp =>
      exact map_mul (algebraMap _ (FractionRing (MvPolynomial I ℤ))) p _ ▸
        mul_mem hp (Subfield.subset_closure ⟨s, rfl⟩)
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial I ℤ) x
  exact div_mem (h p) (h q)

/-- The new coordinate `B_k` of a mutation. -/
theorem mutateD_fst_self {K : Type} [Field K] (j : Feed I) (k : I) (p : (I → K) × (I → K)) :
    (j.mutateD k p).1 k =
      (j.monomialMinus k p.1 + p.2 k * j.monomialPlus k p.1) / (p.1 k * (1 + p.2 k)) :=
  Function.update_self _ _ _

/-- A subfield that contains the coordinates contains the mutated coordinates. -/
theorem mutateD_mem {K : Type} [Field K] (S : Subfield K) (j : Feed I) (k : I)
    {p : (I → K) × (I → K)} (h : ∀ a, p.1 a ∈ S) (h' : ∀ a, p.2 a ∈ S) (a : I) :
    (j.mutateD k p).1 a ∈ S ∧ (j.mutateD k p).2 a ∈ S := by
  constructor
  · by_cases ha : a = k
    · rw [ha, mutateD_fst_self]
      exact div_mem (add_mem (prod_mem fun b _ => pow_mem (h b) _)
        (mul_mem (h' k) (prod_mem fun b _ => pow_mem (h b) _)))
        (mul_mem (h k) (add_mem (one_mem _) (h' k)))
    · rw [Feed.DoubleSanity.mutateD_fst_of_ne _ _ _ _ ha]
      exact h a
  · rw [Feed.DoubleSanity.mutateD_snd, Feed.mutateXCluster]
    split_ifs
    · exact inv_mem (h' k)
    · exact mul_mem (h' a) (zpow_mem (add_mem (one_mem _) (zpow_mem (h' k) _)) _)

/-- A homomorphism of fields commutes with the mutation formulas. -/
theorem map_mutateD {K L : Type} [Field K] [Field L] (f : K →+* L) (j : Feed I) (k : I)
    (p : (I → K) × (I → K)) :
    j.mutateD k (fun a => f (p.1 a), fun a => f (p.2 a)) =
      (fun a => f ((j.mutateD k p).1 a), fun a => f ((j.mutateD k p).2 a)) := by
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · by_cases ha : a = k
    · simp only [ha, mutateD_fst_self, map_div₀, map_add, map_mul, map_one, Feed.monomialMinus,
        Feed.monomialPlus, map_prod, map_pow]
    · simp only [Feed.DoubleSanity.mutateD_fst_of_ne _ _ _ _ ha]
  · simp only [Feed.DoubleSanity.mutateD_snd, Feed.mutateXCluster]
    split_ifs
    · exact (map_inv₀ f _).symm
    · simp only [map_mul, map_zpow₀, map_add, map_one]

/-- The coordinates are not zero. -/
theorem coordinate_ne_zero {σ : Type} (s : σ) : coordinate s ≠ 0 := (coordUnit s).ne_zero

/-- The mutation back expresses the coordinates of the first torus by those of the second. -/
theorem mutateD_mutateD_coordinate (j : Feed I) (k : I) :
    (j.mutate k).mutateD k (j.mutateD k (pair coordinate)) =
      (pair coordinate : (I → DoubleFunctionField I) × (I → DoubleFunctionField I)) := by
  have hval : ∀ (p : MvPolynomial (I ⊕ I) ℤ), MvPolynomial.eval (fun _ => 1) p ≠ 0 →
      algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I) p ≠ 0 := fun p hp h0 => by
    have h1 : p = 0 := IsFractionRing.injective (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
      (h0.trans (map_zero _).symm)
    exact hp (by rw [h1, map_zero])
  have h1 : (1 : DoubleFunctionField I) + coordinate (.inr k) ≠ 0 := by
    have := hval (1 + MvPolynomial.X (.inr k)) (by simp)
    rwa [map_add, map_one] at this
  have hN : j.monomialMinus k (pair coordinate).1 + (pair coordinate).2 k *
      j.monomialPlus k (pair coordinate).1 ≠ (0 : DoubleFunctionField I) := by
    have := hval (∏ b, MvPolynomial.X (.inl b) ^ (-j.ε k b).toNat +
      MvPolynomial.X (.inr k) * ∏ b, MvPolynomial.X (.inl b) ^ (j.ε k b).toNat) (by simp)
    simp only [map_add, map_mul, map_prod, map_pow] at this
    exact this
  exact Feed.DoubleSanity.mutateD_mutateD j k (pair coordinate)
    (coordinate_ne_zero (Sum.inl k)) (coordinate_ne_zero (Sum.inr k)) h1 hN

/-- The coordinates of a mutated torus generate the field of rational functions. -/
theorem closure_mutated (j : Feed I) (k : I) :
    Subfield.closure (Set.range (mutated j k)) = ⊤ := by
  have hmem := mutateD_mem (Subfield.closure (Set.range (mutated j k))) (j.mutate k) k
    (p := j.mutateD k (pair coordinate)) (fun a => Subfield.subset_closure ⟨.inl a, rfl⟩)
    fun a => Subfield.subset_closure ⟨.inr a, rfl⟩
  rw [mutateD_mutateD_coordinate] at hmem
  rw [eq_top_iff, ← closure_coordinate, Subfield.closure_le]
  rintro _ ⟨a | a, rfl⟩
  exacts [(hmem a).1, (hmem a).2]

omit [Fintype I] [DecidableEq I] in
/-- The coordinates in another order generate the field of rational functions. -/
theorem closure_relabelled (σ : Equiv.Perm I) : Subfield.closure (Set.range fun s : I ⊕ I =>
    coordinate (Sum.map σ.symm σ.symm s)) = ⊤ := by
  rw [← closure_coordinate]
  exact congrArg _ ((Equiv.sumCongr σ.symm σ.symm).surjective.range_comp coordinate)

/-- The Laurent polynomials in the coordinates `B_a`, `X_a` of the torus of a feed. -/
def laurent (p : (I → DoubleFunctionField I) × (I → DoubleFunctionField I)) :
    Subalgebra ℤ (DoubleFunctionField I) :=
  Algebra.adjoin ℤ (Set.range p.1 ∪ Set.range (fun a => (p.1 a)⁻¹) ∪ Set.range p.2 ∪
    Set.range fun a => (p.2 a)⁻¹)

omit [Fintype I] [DecidableEq I] in
/-- The Laurent polynomials generate the field of rational functions. -/
theorem closure_laurent :
    Subfield.closure (Set.range (laurent (I := I) (pair coordinate)).val) = ⊤ := by
  rw [eq_top_iff, ← closure_coordinate, Subfield.closure_le]
  rintro _ ⟨a | a, rfl⟩
  · exact Subfield.subset_closure
      ⟨⟨_, Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))⟩, rfl⟩
  · exact Subfield.subset_closure
      ⟨⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))⟩, rfl⟩

/-- The classical double: the field of rational functions of the torus with coordinates
`B_a`, `X_a` for every feed, the Laurent polynomials in it, and the mutations of the double. -/
def double (I : Type) [Fintype I] [DecidableEq I] :
    FeedFracSystem ℤ I fun _ => laurent (I := I) (pair coordinate) where
  frac _ :=
    { K := DoubleFunctionField I
      ι := (laurent (I := I) (pair coordinate)).val
      injective := Subtype.val_injective
      closure_eq := closure_laurent }
  mutMap j k := substitution (closure_mutated j k)
  relMap _ σ := substitution (closure_relabelled σ)

/-- The homomorphism of fields of rational functions of a transformation. -/
def pullback {i j : Feed I} (c : i.ClusterTransformation j) :
    DoubleFunctionField I →ₐ[ℤ] DoubleFunctionField I :=
  (double I).transformation c

/-- The coordinates of the torus at the end of a transformation, as functions on the first torus. -/
def chart {i j : Feed I} (c : i.ClusterTransformation j) :
    (I → DoubleFunctionField I) × (I → DoubleFunctionField I) :=
  pair fun s => pullback c (coordinate s)

/-- A mutation changes the coordinates by the formulas of the double. -/
theorem chart_mutate {i j : Feed I} (c : i.ClusterTransformation j) (k : I) :
    chart (.cons c (.mutate j k)) = j.mutateD k (chart c) := by
  have h : ∀ s, pullback (.cons c (.mutate j k)) (coordinate s) = pullback c (mutated j k s) :=
    fun s => congrArg (pullback c) (substitution_coordinate (closure_mutated j k) s)
  rw [chart, funext h]
  exact (map_mutateD (pullback c).toRingHom j k (pair coordinate)).symm

/-- A relabelling permutes the coordinates. -/
theorem chart_relabel {i j : Feed I} (c : i.ClusterTransformation j) (σ : Equiv.Perm I) :
    chart (.cons c (.relabel j σ)) = ((chart c).1 ∘ σ.symm, (chart c).2 ∘ σ.symm) := by
  have h : ∀ s, pullback (.cons c (.relabel j σ)) (coordinate s) =
      pullback c (coordinate (Sum.map σ.symm σ.symm s)) :=
    fun s => congrArg (pullback c) (substitution_coordinate (closure_relabelled σ) s)
  rw [chart, funext h]
  rfl

/-- The coordinate systems of the double are the coordinates at the ends of the transformations. -/
theorem mem_dCoordinateSystems_iff (i j : Feed I)
    (q : (I → DoubleFunctionField I) × (I → DoubleFunctionField I)) :
    (j, q) ∈ i.dCoordinateSystems ↔ ∃ c : i.ClusterTransformation j, chart c = q := by
  constructor
  · intro hp
    suffices h : ∀ p, p ∈ i.dCoordinateSystems →
        ∃ c : i.ClusterTransformation p.1, chart c = p.2 from h _ hp
    intro p hp
    induction hp with
    | refl => exact ⟨.nil, rfl⟩
    | tail _ hs ih =>
      obtain ⟨c, hc⟩ := ih
      rcases hs with ⟨k, rfl⟩ | ⟨σ, rfl⟩
      · exact ⟨.cons c (.mutate _ k), by rw [chart_mutate, hc]⟩
      · exact ⟨.cons c (.relabel _ σ), by rw [chart_relabel, hc]⟩
  · rintro ⟨c, rfl⟩
    induction c with
    | nil => exact Relation.ReflTransGen.refl
    | cons c e ih =>
      cases e with
      | mutate k =>
        exact Relation.ReflTransGen.tail ih (Or.inl ⟨k, congrArg (Prod.mk _) (chart_mutate c k)⟩)
      | relabel σ =>
        exact Relation.ReflTransGen.tail ih (Or.inr ⟨σ, congrArg (Prod.mk _) (chart_relabel c σ)⟩)

omit [Fintype I] [DecidableEq I] in
/-- A homomorphism carries Laurent polynomials to the Laurent polynomials in the new family. -/
theorem map_laurent (f : DoubleFunctionField I →ₐ[ℤ] DoubleFunctionField I)
    (p : (I → DoubleFunctionField I) × (I → DoubleFunctionField I)) :
    (laurent p).map f = laurent (fun a => f (p.1 a), fun a => f (p.2 a)) := by
  rw [laurent, AlgHom.map_adjoin, laurent]
  simp only [Set.image_union, ← Set.range_comp, Function.comp_def, map_inv₀]

/-- The Laurent elements in the chart of a transformation are the Laurent polynomials in the
coordinates at its end. -/
theorem range_transformation {i j : Feed I} (c : i.ClusterTransformation j) :
    (((double I).transformation c).comp ((double I).frac j).ι).range = laurent (chart c) := by
  rw [AlgHom.range_comp]
  refine (congrArg (Subalgebra.map _) (Subalgebra.range_val _)).trans ?_
  exact map_laurent _ _

/-- The regular functions on the classical double are the elements that are Laurent polynomials in
every coordinate system of the double. -/
theorem regularFunctions_double (i : Feed I) : (double I).regularFunctions i = i.doubleRing := by
  refine le_antisymm (le_iInf₂ fun p hp => ?_) (le_iInf₂ fun j c => ?_)
  · obtain ⟨c, hc⟩ := (mem_dCoordinateSystems_iff i p.1 p.2).1 hp
    exact (iInf₂_le p.1 c).trans_eq ((range_transformation c).trans (congrArg laurent hc))
  · exact (iInf₂_le (j, chart c) ((mem_dCoordinateSystems_iff i j _).2 ⟨c, rfl⟩)).trans_eq
      (range_transformation c).symm

omit [Fintype I] [DecidableEq I] in
/-- A Laurent polynomial has a value at each point whose coordinates are not zero: it is a fraction
whose denominator does not vanish there. -/
theorem exists_mul_eq_of_mem_laurent {v : I ⊕ I → ℚ} (hv : ∀ s, v s ≠ 0)
    {x : DoubleFunctionField I} (hx : x ∈ laurent (pair coordinate)) :
    ∃ p q : MvPolynomial (I ⊕ I) ℤ, MvPolynomial.aeval v q ≠ 0 ∧
      x * algebraMap _ (DoubleFunctionField I) q = algebraMap _ (DoubleFunctionField I) p := by
  have hc : ∀ s : I ⊕ I, ∃ p q : MvPolynomial (I ⊕ I) ℤ, MvPolynomial.aeval v q ≠ 0 ∧
      coordinate s * algebraMap _ (DoubleFunctionField I) q =
        algebraMap _ (DoubleFunctionField I) p := fun s =>
    ⟨MvPolynomial.X s, 1, by simp, by rw [map_one, mul_one, coordinate]⟩
  have hc' : ∀ s : I ⊕ I, ∃ p q : MvPolynomial (I ⊕ I) ℤ, MvPolynomial.aeval v q ≠ 0 ∧
      (coordinate s)⁻¹ * algebraMap _ (DoubleFunctionField I) q =
        algebraMap _ (DoubleFunctionField I) p := fun s =>
    ⟨1, MvPolynomial.X s, by simpa using hv s, by
      rw [map_one]; exact inv_mul_cancel₀ (coordinate_ne_zero s)⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
    exacts [hc _, hc' _, hc _, hc' _]
  | algebraMap r =>
    exact ⟨MvPolynomial.C r, 1, by simp, by
      rw [map_one, mul_one, ← MvPolynomial.algebraMap_eq]
      exact IsScalarTower.algebraMap_apply ℤ (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I) r⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, q, hq, hx⟩ := hx
    obtain ⟨p', q', hq', hy⟩ := hy
    refine ⟨p * q' + p' * q, q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← hx, ← hy]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, q, hq, hx⟩ := hx
    obtain ⟨p', q', hq', hy⟩ := hy
    refine ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]
    ring

/-- The coordinate `B_k` of the torus of `i` is Laurent there, but it is not a regular function on
the double if the row of `k` is not zero: it is not Laurent after the mutation in the direction
`k`. -/
theorem coordinate_not_mem_regularFunctions (i : Feed I) {k a : I} (h : i.ε k a ≠ 0) :
    coordinate (Sum.inl k) ∉ (double I).regularFunctions i := by
  intro hmem
  let c : i.ClusterTransformation (i.mutate k) := .cons .nil (.mutate i k)
  have hle : (double I).regularFunctions i ≤
      (((double I).transformation c).comp ((double I).frac (i.mutate k)).ι).range :=
    iInf₂_le (i.mutate k) c
  obtain ⟨y, hy⟩ := hle hmem
  let f := substitution (closure_mutated i k)
  have hf : f (((i.mutate k).mutateD k (pair coordinate)).1 k) = coordinate (Sum.inl k) := by
    have h1 := map_mutateD f.toRingHom (i.mutate k) k (pair coordinate)
    have h2 : (fun b => f.toRingHom ((pair coordinate).1 b), fun b =>
        f.toRingHom ((pair coordinate).2 b)) = i.mutateD k (pair coordinate) :=
      Prod.ext (funext fun b => substitution_coordinate (closure_mutated i k) (Sum.inl b))
        (funext fun b => substitution_coordinate (closure_mutated i k) (Sum.inr b))
    rw [h2, mutateD_mutateD_coordinate] at h1
    exact (congrFun (congrArg Prod.fst h1) k).symm
  have hy' : (y : DoubleFunctionField I) = ((i.mutate k).mutateD k (pair coordinate)).1 k :=
    f.toRingHom.injective (hy.trans hf.symm)
  let v : I ⊕ I → ℚ := Sum.elim (fun b => if b = a then 2 else 1) fun _ => -1
  have hv : ∀ s, v s ≠ 0 := by
    rintro (b | b)
    · change (if b = a then (2 : ℚ) else 1) ≠ 0
      split_ifs <;> norm_num
    · change (-1 : ℚ) ≠ 0
      norm_num
  obtain ⟨p, q, hq, hpq⟩ := exists_mul_eq_of_mem_laurent hv y.2
  let N : MvPolynomial (I ⊕ I) ℤ := ∏ b, MvPolynomial.X (.inl b) ^ (-(i.mutate k).ε k b).toNat +
    MvPolynomial.X (.inr k) * ∏ b, MvPolynomial.X (.inl b) ^ ((i.mutate k).ε k b).toNat
  let D : MvPolynomial (I ⊕ I) ℤ := MvPolynomial.X (.inl k) * (1 + MvPolynomial.X (.inr k))
  have hD : algebraMap _ (DoubleFunctionField I) D ≠ 0 := fun h0 => by
    have h1 : D = 0 := IsFractionRing.injective (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
      (h0.trans (map_zero _).symm)
    have h2 := congrArg (MvPolynomial.eval fun _ => 1) h1
    simp [D] at h2
  have hN : (y : DoubleFunctionField I) * algebraMap _ (DoubleFunctionField I) D =
      algebraMap _ (DoubleFunctionField I) N := by
    have hN' : algebraMap _ (DoubleFunctionField I) N = (i.mutate k).monomialMinus k
        (pair coordinate).1 + coordinate (Sum.inr k) * (i.mutate k).monomialPlus k
          (pair coordinate).1 := by
      simp only [N, map_add, map_mul, map_prod, map_pow]
      rfl
    have hD' : algebraMap _ (DoubleFunctionField I) D =
        coordinate (Sum.inl k) * (1 + coordinate (Sum.inr k)) := by
      simp only [D, map_add, map_mul, map_one]
      rfl
    rw [hN', hy', mutateD_fst_self, hD']
    rw [hD'] at hD
    exact div_mul_cancel₀ _ hD
  have e : N * q = p * D :=
    IsFractionRing.injective (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
      (by rw [map_mul, map_mul, ← hN, ← hpq]; ring)
  have e1 := congrArg (MvPolynomial.aeval v) e
  have hD0 : MvPolynomial.aeval v D = 0 := by simp [D, v]
  rw [map_mul, map_mul, hD0, mul_zero] at e1
  have hN0 := (mul_eq_zero.1 e1).resolve_right hq
  have hprod : ∀ n : I → ℕ, ∏ b, (if b = a then (2 : ℚ) else 1) ^ n b = 2 ^ n a := fun n => by
    rw [Finset.prod_eq_single a (fun b _ hb => by rw [if_neg hb, one_pow])
      (fun ha => absurd (Finset.mem_univ a) ha), if_pos rfl]
  have hrow : (i.mutate k).ε k a = -i.ε k a := by simp [Feed.mutate, Matrix.of_apply]
  simp only [N, v, map_add, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, Sum.elim_inl,
    Sum.elim_inr, hprod, hrow, neg_neg] at hN0
  have h2 : (i.ε k a).toNat = (-i.ε k a).toNat :=
    pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1)
      (by simp only; linarith)
  omega

end Double

end ComplementaryLemmas.RegularFunctionsSanity

namespace ComplementaryLemmas.QuantumDoubleSanity

open ClusterAlgebra LinearMap.BilinForm
open scoped LaurentPolynomial

section Form

variable {I : Type} [Fintype I] [DecidableEq I] (i : Feed I)

/-- The basis of the double lattice of a feed. -/
abbrev e (x : I ⊕ I) : i.toFeedLattice.DoubleLattice := i.toFeedLattice.doubleBasis x

/-- The form on two basis vectors is an entry of the matrix of the quantum double. -/
theorem form_basis (x y : I ⊕ I) : i.doubleQuantumForm (e i x) (e i y) =
    Matrix.fromBlocks (Matrix.of fun a b => i.ε a b * i.integralLanglandsDual.d b)
      (Matrix.diagonal i.integralLanglandsDual.d) (-Matrix.diagonal i.integralLanglandsDual.d) 0
      x y := by
  have h : ∀ z, (Finsupp.lcoeFun ∘ₗ i.toFeedLattice.doubleBasis.repr.toLinearMap :
      i.toFeedLattice.DoubleLattice →ₗ[ℤ] I ⊕ I → ℤ) (e i z) = Pi.single z 1 := fun z => by
    ext w
    simp [e, Finsupp.single_apply, Pi.single_apply, eq_comm]
  simp only [Feed.doubleQuantumForm, LinearMap.compl₁₂_apply, h, Matrix.toBilin'_single]

/-- The form on the exponents of `X_a` and `X_b`. -/
theorem form_X_X (a b : I) : i.doubleQuantumForm (e i (.inl a)) (e i (.inl b)) =
    i.ε a b * i.integralLanglandsDual.d b :=
  form_basis i _ _

/-- The form on the exponents of `X_a` and `B_b`. -/
theorem form_X_B (a b : I) : i.doubleQuantumForm (e i (.inl a)) (e i (.inr b)) =
    if a = b then i.integralLanglandsDual.d a else 0 :=
  form_basis i _ _

/-- The form on the exponents of `B_a` and `X_b`. -/
theorem form_B_X (a b : I) : i.doubleQuantumForm (e i (.inr a)) (e i (.inl b)) =
    -if a = b then i.integralLanglandsDual.d a else 0 :=
  form_basis i _ _

/-- The form on the exponents of `B_a` and `B_b`. -/
theorem form_B_B (a b : I) : i.doubleQuantumForm (e i (.inr a)) (e i (.inr b)) = 0 :=
  form_basis i _ _

/-- The form of the quantum double is skew. -/
theorem form_skew (u v : i.toFeedLattice.DoubleLattice) :
    i.doubleQuantumForm u v = -i.doubleQuantumForm v u := by
  have h : i.doubleQuantumForm = -i.doubleQuantumForm.flip := by
    refine i.toFeedLattice.doubleBasis.ext fun x => i.toFeedLattice.doubleBasis.ext fun y => ?_
    change i.doubleQuantumForm (e i x) (e i y) = -i.doubleQuantumForm (e i y) (e i x)
    rcases x with a | a <;> rcases y with b | b
    · rw [form_X_X, form_X_X]
      have := i.integralLanglandsDual.skew b a
      simp only [Feed.integralLanglandsDual, Matrix.neg_apply, Matrix.transpose_apply] at this ⊢
      linear_combination -this
    · rw [form_X_B, form_B_X, neg_neg]
      by_cases hab : a = b
      · rw [hab]
      · rw [if_neg hab, if_neg (Ne.symm hab)]
    · rw [form_X_B, form_B_X]
      by_cases hab : a = b
      · rw [hab]
      · rw [if_neg hab, if_neg (Ne.symm hab)]
    · rw [form_B_B, form_B_B, neg_zero]
  exact LinearMap.congr_fun₂ h u v

/-- The exponent of `X̃_k = X_k ∏ B_j ^ ε_kj`. -/
def tilde (k : I) : i.toFeedLattice.DoubleLattice := e i (.inl k) + ∑ j, i.ε k j • e i (.inr j)

/-- The pairing with `X_k`, divided by `d_k`: `X_a ↦ ε_ak`, `B_k ↦ -1`. -/
def sX (k : I) : i.toFeedLattice.DoubleLattice →+ ℤ :=
  (i.toFeedLattice.doubleBasis.constr ℤ (Sum.elim (fun a => i.ε a k)
    fun a => if a = k then -1 else 0)).toAddMonoidHom

/-- The pairing with `X̃_k`, divided by `d_k`: `X_a ↦ 0`, `B_k ↦ -1`. -/
def sTilde (k : I) : i.toFeedLattice.DoubleLattice →+ ℤ :=
  (i.toFeedLattice.doubleBasis.constr ℤ (Sum.elim (fun _ => (0 : ℤ))
    fun a => if a = k then -1 else 0)).toAddMonoidHom

/-- The pairing of `X_a` with `X_k`. -/
theorem sX_X (k a : I) : sX i k (e i (.inl a)) = i.ε a k :=
  i.toFeedLattice.doubleBasis.constr_basis ℤ _ _

/-- The pairing of `B_a` with `X_k`. -/
theorem sX_B (k a : I) : sX i k (e i (.inr a)) = if a = k then -1 else 0 :=
  i.toFeedLattice.doubleBasis.constr_basis ℤ _ _

/-- The pairing of `X_a` with `X̃_k`. -/
theorem sTilde_X (k a : I) : sTilde i k (e i (.inl a)) = 0 :=
  i.toFeedLattice.doubleBasis.constr_basis ℤ _ _

/-- The pairing of `B_a` with `X̃_k`. -/
theorem sTilde_B (k a : I) : sTilde i k (e i (.inr a)) = if a = k then -1 else 0 :=
  i.toFeedLattice.doubleBasis.constr_basis ℤ _ _

/-- The form with `X_k` is the multiple `d_k` of the pairing with it. -/
theorem form_eq_sX (k : I) (u : i.toFeedLattice.DoubleLattice) :
    i.doubleQuantumForm u (e i (.inl k)) = i.integralLanglandsDual.d k * sX i k u := by
  have h : i.doubleQuantumForm.flip (e i (.inl k)) =
      i.integralLanglandsDual.d k • (sX i k).toIntLinearMap := by
    refine i.toFeedLattice.doubleBasis.ext ?_
    rintro (a | a)
    · change i.doubleQuantumForm (e i (.inl a)) (e i (.inl k)) = _ * sX i k (e i (.inl a))
      rw [form_X_X, sX_X, mul_comm]
    · change i.doubleQuantumForm (e i (.inr a)) (e i (.inl k)) = _ * sX i k (e i (.inr a))
      rw [form_B_X, sX_B]
      split_ifs with h
      · rw [h]; ring
      · simp
  exact LinearMap.congr_fun h u

omit [DecidableEq I] in
/-- The diagonal of the matrix of a feed is zero. -/
theorem ε_self (k : I) : i.ε k k = 0 := by
  have h := i.skew k k
  have h0 : i.ε k k * i.d k = 0 := by linarith
  exact (mul_eq_zero.1 h0).resolve_right (i.d_pos k).ne'

/-- The form with `X̃_k` is the multiple `d_k` of the pairing with it. -/
theorem form_eq_sTilde (k : I) (u : i.toFeedLattice.DoubleLattice) :
    i.doubleQuantumForm u (tilde i k) = i.integralLanglandsDual.d k * sTilde i k u := by
  have h : i.doubleQuantumForm.flip (tilde i k) =
      i.integralLanglandsDual.d k • (sTilde i k).toIntLinearMap := by
    refine i.toFeedLattice.doubleBasis.ext ?_
    rintro (a | a)
    · change i.doubleQuantumForm (e i (.inl a)) (tilde i k) = _ * sTilde i k (e i (.inl a))
      rw [tilde, map_add, map_sum, form_X_X, sTilde_X]
      simp only [map_smul, form_X_B, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      have := i.integralLanglandsDual.skew k a
      simp only [Feed.integralLanglandsDual, Matrix.neg_apply, Matrix.transpose_apply] at this ⊢
      linear_combination -this
    · change i.doubleQuantumForm (e i (.inr a)) (tilde i k) = _ * sTilde i k (e i (.inr a))
      rw [tilde, map_add, map_sum, form_B_X, sTilde_B]
      simp only [map_smul, form_B_B, smul_zero, Finset.sum_const_zero, add_zero]
      split_ifs with h
      · rw [h]; ring
      · simp
  exact LinearMap.congr_fun h u

end Form

section Change

variable {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) (k : I)

/-- The feed of the lattice of a feed is this feed. -/
theorem toFeed_toFeedLattice : i.toFeedLattice.toFeed = i := by
  ext a b
  · have hb : (i.d b : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos b).ne'
    have : (i.d b : ℚ) * i.toFeedLattice.form (i.toFeedLattice.basis a) (i.toFeedLattice.basis b) =
        i.ε a b := by
      simp only [Feed.toFeedLattice, Pi.basisFun_apply, LinearMap.mk₂_apply, Pi.single_apply]
      simp
      field_simp
    change ⌊(i.d b : ℚ) * i.toFeedLattice.form (i.toFeedLattice.basis a)
      (i.toFeedLattice.basis b)⌋ = _
    rw [this, Int.floor_intCast]
  · rfl

/-- The monomial part of a mutation on the exponent of `X_a`. -/
theorem basisChangeD_X (a : I) : i.basisChangeD k (e (i.mutate k) (.inl a)) =
    if a = k then -e i (.inl k) else e i (.inl a) + max (i.ε a k) 0 • e i (.inl k) := by
  rw [e, Feed.basisChangeD, Module.Basis.equiv_apply]
  have h : i.toFeedLattice.mutatedBasis k a = if a = k then -i.toFeedLattice.basis k else
      i.toFeedLattice.basis a + max (i.ε a k) 0 • i.toFeedLattice.basis k := by
    have := (i.toFeedLattice.basis.constr_basis ℤ (fun a => if a = k then -i.toFeedLattice.basis k
      else i.toFeedLattice.basis a + max (i.toFeedLattice.toFeed.ε a k) 0 •
        i.toFeedLattice.basis k) a)
    exact this.trans (by rw [toFeed_toFeedLattice])
  simp only [Equiv.refl_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, h, e,
    FeedLattice.doubleBasis]
  split_ifs <;> simp

/-- The monomial part of a mutation on the exponent of `B_a`. -/
theorem basisChangeD_B (a : I) : i.basisChangeD k (e (i.mutate k) (.inr a)) =
    if a = k then -e i (.inr k) + ∑ b, max (-i.ε k b) 0 • e i (.inr b) else e i (.inr a) := by
  rw [e, Feed.basisChangeD, Module.Basis.equiv_apply]
  have h : i.toFeedLattice.dualMutationAut k (i.toFeedLattice.quasidualBasis a) =
      if a = k then -i.toFeedLattice.quasidualBasis k +
        ∑ b, max (-i.ε k b) 0 • i.toFeedLattice.quasidualBasis b else
      i.toFeedLattice.quasidualBasis a := by
    have := (i.toFeedLattice.quasidualBasis.constr_basis ℤ (fun a => if a = k then
      -i.toFeedLattice.quasidualBasis k + ∑ b, max (-i.toFeedLattice.toFeed.ε k b) 0 •
        i.toFeedLattice.quasidualBasis b else i.toFeedLattice.quasidualBasis a) a)
    exact this.trans (by rw [toFeed_toFeedLattice])
  simp only [Equiv.refl_apply, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
    Module.Basis.map_apply, h, e, FeedLattice.doubleBasis]
  split_ifs
  · simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  · simp

omit [DecidableEq I] in
/-- The matrix `ε_ab d_b` is skew. -/
theorem ε_mul_d (a b : I) :
    i.ε a b * i.integralLanglandsDual.d b = -(i.ε b a * i.integralLanglandsDual.d a) := by
  have := i.integralLanglandsDual.skew b a
  simp only [Feed.integralLanglandsDual, Matrix.neg_apply, Matrix.transpose_apply] at this ⊢
  linear_combination -this

omit [DecidableEq I] in
/-- The positive part of `ε_ab d_b` is the negative part of `ε_ba d_a`. -/
theorem max_ε_mul_d (a b : I) : max (i.ε a b) 0 * i.integralLanglandsDual.d b =
    max (-i.ε b a) 0 * i.integralLanglandsDual.d a := by
  rw [max_mul_of_nonneg _ _ (i.integralLanglandsDual.d_pos b).le,
    max_mul_of_nonneg _ _ (i.integralLanglandsDual.d_pos a).le, ε_mul_d, neg_mul, zero_mul,
    zero_mul]

/-- The monomial part of a mutation respects the forms of the quantum doubles. -/
theorem form_basisChangeD (u v : (i.mutate k).toFeedLattice.DoubleLattice) :
    i.doubleQuantumForm (i.basisChangeD k u) (i.basisChangeD k v) =
      (i.mutate k).doubleQuantumForm u v := by
  have hd : (i.mutate k).integralLanglandsDual.d = i.integralLanglandsDual.d := rfl
  have hXB : ∀ a b, i.doubleQuantumForm (i.basisChangeD k (e (i.mutate k) (.inl a)))
      (i.basisChangeD k (e (i.mutate k) (.inr b))) =
        (i.mutate k).doubleQuantumForm (e (i.mutate k) (.inl a)) (e (i.mutate k) (.inr b)) := by
    intro a b
    rw [form_X_B, hd, basisChangeD_X, basisChangeD_B]
    by_cases ha : a = k <;> by_cases hb : b = k
    · simp [ha, hb, form_X_B, ε_self]
    · simp [ha, hb, form_X_B, Ne.symm hb]
    · have h := max_ε_mul_d i a k
      simp [ha, hb, form_X_B, ε_self, h]
    · simp [ha, hb, form_X_B, Ne.symm hb]
  have h : i.doubleQuantumForm.compl₁₂ (i.basisChangeD k).toLinearMap
      (i.basisChangeD k).toLinearMap = (i.mutate k).doubleQuantumForm := by
    refine (i.mutate k).toFeedLattice.doubleBasis.ext fun x =>
      (i.mutate k).toFeedLattice.doubleBasis.ext fun y => ?_
    change i.doubleQuantumForm (i.basisChangeD k (e (i.mutate k) x))
      (i.basisChangeD k (e (i.mutate k) y)) =
        (i.mutate k).doubleQuantumForm (e (i.mutate k) x) (e (i.mutate k) y)
    rcases x with a | a <;> rcases y with b | b
    · rw [form_X_X, hd, basisChangeD_X, basisChangeD_X]
      have hε : (i.mutate k).ε a b = if a = k ∨ b = k then -i.ε a b else i.ε a b +
        max (i.ε a k) 0 * max (i.ε k b) 0 - max (-i.ε a k) 0 * max (-i.ε k b) 0 := rfl
      rw [hε]
      by_cases ha : a = k <;> by_cases hb : b = k
      · simp [ha, hb, form_X_X, ε_self]
      · simp [ha, hb, form_X_X, ε_self]
      · simp [ha, hb, form_X_X, ε_self]
      · have h1 := max_ε_mul_d i b k
        have h2 := max_zero_sub_max_neg_zero_eq_self (i.ε a k)
        have h3 := max_zero_sub_max_neg_zero_eq_self (i.ε k b)
        rw [if_neg ha, if_neg hb, if_neg (not_or.2 ⟨ha, hb⟩)]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, form_X_X, ε_self,
          smul_eq_mul]
        linear_combination i.ε a k * h1 -
          max (i.ε a k) 0 * i.integralLanglandsDual.d b * h3 -
          max (-i.ε k b) 0 * i.integralLanglandsDual.d b * h2
    · exact hXB a b
    · rw [form_skew, hXB, ← form_skew]
    · rw [form_B_B, basisChangeD_B, basisChangeD_B]
      split_ifs <;> simp [form_B_B, map_sum]
  exact LinearMap.congr_fun₂ h u v

end Change

/-- The ratio of quantum dilogarithms for the exponent `-2`: a product of two factors. -/
theorem quantumDilogRatio_neg_two {K : Type} [DivisionRing K] (q x : K) :
    quantumDilogRatio q x (-2) = (1 + q * x) * (1 + q ^ 3 * x) := by
  simp [quantumDilogRatio, List.range_succ]

/-- The ratio of quantum dilogarithms for the exponent `2`: the inverse of a product of two factors,
with the inverse parameter. -/
theorem quantumDilogRatio_two {K : Type} [DivisionRing K] (q x : K) :
    quantumDilogRatio q x 2 = ((1 + q⁻¹ * x) * (1 + q⁻¹ ^ 3 * x))⁻¹ := by
  simp [quantumDilogRatio, List.range_succ]

/-- The ratio of quantum dilogarithms is that of the lemmas on quantum tori, for the
exponent `-e`. -/
theorem quantumDilogRatio_eq_dilogRatio {R K : Type} [CommRing R] [DivisionRing K] [Algebra R K]
    (q : Rˣ) (x : K) (e : ℤ) :
    quantumDilogRatio (algebraMap R K q) x e = Skein.dilogRatio q x (-e) := by
  have h : ∀ (p : Rˣ) (n : ℕ), ((List.range n).map fun s =>
      1 + algebraMap R K p ^ (2 * s + 1) * x).prod = Skein.dilogPoly p x n := fun p n => by
    rw [Skein.dilogPoly_eq_prod_range]
    simp only [Algebra.smul_def, map_pow]
  by_cases he : e ≤ 0
  · rw [quantumDilogRatio, if_pos he, h, Skein.dilogRatio, if_pos (by omega)]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ e)
    rw [quantumDilogRatio, if_neg he, Skein.dilogRatio_neg_natCast, Skein.dilogPoly_smul_neg,
      ← h, Int.toNat_natCast, map_units_inv]

/-- The mutation as the conjugation by one quantum dilogarithm and by the inverse of another. -/
theorem sharp_of_twists {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) (k : I) {R K : Type}
    [CommRing R] [DivisionRing K] [Algebra R K] (m : i.toFeedLattice.DoubleLattice → K) (q : R)
    (f g : K ≃ₐ[R] K) (hf : ∀ u, f (m u) = m u *
      quantumDilogRatio (algebraMap R K q) (m (e i (.inl k))) (sX i k u))
    (hg : ∀ u, g (m u) = m u * quantumDilogRatio (algebraMap R K q) (m (tilde i k)) (sTilde i k u))
    (hT : 1 + algebraMap R K q * m (tilde i k) ≠ 0) :
    (∀ a, f (g.symm (m (e i (.inr a)))) = if a = k then m (e i (.inr k)) *
      (1 + algebraMap R K q * m (e i (.inl k))) * (1 + algebraMap R K q * m (tilde i k))⁻¹
      else m (e i (.inr a))) ∧
    ∀ a, f (g.symm (m (e i (.inl a)))) = m (e i (.inl a)) *
      quantumDilogRatio (algebraMap R K q) (m (e i (.inl k))) (i.ε a k) := by
  have hsT : sX i k (tilde i k) = 0 := by
    rw [tilde, map_add, map_sum, sX_X, ε_self]
    simp [sX_B, ε_self]
  have hsT' : sTilde i k (tilde i k) = 0 := by
    rw [tilde, map_add, map_sum, sTilde_X]
    simp [sTilde_B, ε_self]
  have h0 : ∀ q x : K, quantumDilogRatio q x 0 = 1 := fun q x => by simp [quantumDilogRatio]
  have h1 : ∀ q x : K, quantumDilogRatio q x (-1) = 1 + q * x := fun q x => by
    simp [quantumDilogRatio]
  have hgT : g (m (tilde i k)) = m (tilde i k) := by rw [hg, hsT', h0, mul_one]
  have hfT : f (m (tilde i k)) = m (tilde i k) := by rw [hf, hsT, h0, mul_one]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · split_ifs with ha
    · have h : g.symm (m (e i (.inr k))) =
          m (e i (.inr k)) * (1 + algebraMap R K q * m (tilde i k))⁻¹ := by
        rw [AlgEquiv.symm_apply_eq, map_mul, map_inv₀, map_add, map_one, map_mul, AlgEquiv.commutes,
          hgT, hg, sTilde_B, if_pos rfl, h1, mul_inv_cancel_right₀ hT]
      rw [ha, h, map_mul, map_inv₀, map_add, map_one, map_mul, AlgEquiv.commutes, hfT, hf, sX_B,
        if_pos rfl, h1]
    · rw [show g.symm (m (e i (.inr a))) = m (e i (.inr a)) by
        rw [AlgEquiv.symm_apply_eq, hg, sTilde_B, if_neg ha, h0, mul_one], hf, sX_B, if_neg ha, h0,
        mul_one]
  · rw [show g.symm (m (e i (.inl a))) = m (e i (.inl a)) by
      rw [AlgEquiv.symm_apply_eq, hg, sTilde_X, h0, mul_one], hf, sX_X]

section Existence

variable {I : Type} [Fintype I] [DecidableEq I] {R : Type} [CommRing R] [IsDomain R] {t : Rˣ}

open scoped nonZeroDivisors

/-- The quantum double of a feed has no zero divisors. -/
local instance (i : Feed I) : NoZeroDivisors (i.doubleQuantumTorus R t) :=
  QuantumTorus.noZeroDivisorsOfFree R i.toFeedLattice.DoubleLattice t i.doubleQuantumForm ‹_›
    (Module.Free.of_basis i.toFeedLattice.doubleBasis)
    (Module.Finite.of_basis i.toFeedLattice.doubleBasis)

/-- The quantum double of a feed is not the zero ring. -/
local instance (i : Feed I) : Nontrivial (i.doubleQuantumTorus R t) :=
  QuantumTorus.nontrivial_of_nontrivial

/-- The quantum double of a feed satisfies the Ore condition. -/
theorem nonempty_oreSet (i : Feed I) :
    Nonempty (OreLocalization.OreSet (i.doubleQuantumTorus R t)⁰) :=
  have := Module.Free.of_basis i.toFeedLattice.doubleBasis
  have := Module.Finite.of_basis i.toFeedLattice.doubleBasis
  QuantumTorus.nonempty_oreSet t i.doubleQuantumForm

variable (R t) in
/-- Ore fractions of elements of the quantum double of a feed. -/
@[instance_reducible]
def oreSet (i : Feed I) : OreLocalization.OreSet (i.doubleQuantumTorus R t)⁰ :=
  (nonempty_oreSet i).some

attribute [local instance] oreSet

variable (R t) in
/-- The skew field of fractions of the quantum double of a feed. -/
def frac (i : Feed I) : SkewFractionField R (i.doubleQuantumTorus R t) :=
  SkewFractionField.oreLocalization R _

/-- The image of a monomial in the skew field of fractions. -/
def mono (i : Feed I) (u : i.toFeedLattice.DoubleLattice) : (frac R t i).K :=
  (frac R t i).ι (QuantumTorus.monomial R t i.doubleQuantumForm u)

omit [IsDomain R] in
/-- The basis of the quantum double are the monomials. -/
theorem basis_apply (i : Feed I) (u : i.toFeedLattice.DoubleLattice) :
    QuantumTorus.basis t i.doubleQuantumForm u =
      QuantumTorus.monomial R t i.doubleQuantumForm u := by
  rw [QuantumTorus.basis, Module.Basis.coe_mk]

omit [IsDomain R] in
/-- The monomial of the exponent zero is one. -/
theorem basis_zero (i : Feed I) : QuantumTorus.basis (R := R) t i.doubleQuantumForm 0 = 1 := by
  rw [basis_apply]
  exact Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- The automorphism of the skew field that multiplies each monomial `u` from the left by the ratio
of quantum dilogarithms of the monomial `v`, when `v` pairs with `u` to `n * s u`. -/
theorem exists_left_twist (i : Feed I) (v : i.toFeedLattice.DoubleLattice) (n : ℤ)
    (s : i.toFeedLattice.DoubleLattice →+ ℤ) (hs : ∀ u, i.doubleQuantumForm u v = n * s u)
    (hv : s v = 0) (l : i.toFeedLattice.DoubleLattice →+ ℤ) (hl : 0 < l v) :
    ∃ f : (frac R t i).K ≃ₐ[R] (frac R t i).K, ∀ u, f (mono i u) =
      Skein.dilogRatio (t ^ n) (mono i v) (s u) * mono i u := by
  have hb : ∀ w, mono i w = OreLocalization.numeratorHom
      (QuantumTorus.basis (R := R) t i.doubleQuantumForm w) := fun w => by rw [basis_apply]; rfl
  have hc : ∀ u, QuantumTorus.basis (R := R) t i.doubleQuantumForm u *
      QuantumTorus.basis t i.doubleQuantumForm v = (((t ^ n) ^ (2 * s u) : Rˣ) : R) •
        (QuantumTorus.basis t i.doubleQuantumForm v * QuantumTorus.basis t i.doubleQuantumForm u) :=
    fun u => by
      rw [QuantumTorus.basis_mul_basis_eq, QuantumTorus.basis_mul_basis_eq, smul_smul,
        ← Units.val_mul, ← zpow_mul, ← zpow_add, add_comm v u, form_skew i v u, hs]
      congr 4
      ring
  refine ⟨TwistedBasis.mutationEquiv (QuantumTorus.basis t i.doubleQuantumForm)
    (fun u w => ((t ^ i.doubleQuantumForm u w : Rˣ) : R)) QuantumTorus.basis_mul_basis_eq
    (basis_zero i) (t ^ n) v s hc l hl hv, fun u => ?_⟩
  rw [hb u, hb v]
  exact TwistedBasis.mutationEquiv_basis _ _ _ _ _ _ _ _ l hl hv u

/-- The product of two monomials. -/
theorem mono_mul_mono (i : Feed I) (u v : i.toFeedLattice.DoubleLattice) :
    mono (R := R) (t := t) i u * mono i v =
      ((t ^ i.doubleQuantumForm u v : Rˣ) : R) • mono i (u + v) := by
  rw [mono, mono, mono, ← map_mul, QuantumTorus.monomial_mul_monomial_eq, ← Algebra.smul_def,
    map_smul]

/-- The monomials `u` and `v` commute up to a power of `t`. -/
theorem mono_mul_mono_comm (i : Feed I) (u v : i.toFeedLattice.DoubleLattice) :
    mono (R := R) (t := t) i u * mono i v =
      ((t ^ (2 * i.doubleQuantumForm u v) : Rˣ) : R) • (mono i v * mono i u) := by
  rw [mono_mul_mono, mono_mul_mono, smul_smul, ← Units.val_mul, ← zpow_add, add_comm v u,
    form_skew i v u]
  congr 4
  ring

/-- The factors of the quantum dilogarithm of a monomial do not vanish. -/
theorem dilogFactor_ne_zero (i : Feed I) {v : i.toFeedLattice.DoubleLattice} (hv : v ≠ 0)
    (q : Rˣ) (a : ℤ) : Skein.dilogFactor q (mono (R := R) (t := t) i v) a ≠ 0 := by
  have h := TwistedBasis.dilogFactor_numeratorAlgHom_ne_zero
    (QuantumTorus.basis (R := R) t i.doubleQuantumForm) (basis_zero i) q hv a
  rw [basis_apply] at h
  exact h

/-- Conjugation by the quantum dilogarithm of the monomial `v`: it fixes `v` and multiplies each
monomial `u` by a ratio of quantum dilogarithms, if `v` pairs with `u` to `n * s u`. -/
theorem exists_twist (i : Feed I) (v : i.toFeedLattice.DoubleLattice) (n : ℤ)
    (s : i.toFeedLattice.DoubleLattice →+ ℤ) (hs : ∀ u, i.doubleQuantumForm u v = n * s u)
    (hv : s v = 0) (l : i.toFeedLattice.DoubleLattice →+ ℤ) (hl : 0 < l v) :
    ∃ f : (frac R t i).K ≃ₐ[R] (frac R t i).K, ∀ u, f (mono i u) =
      mono i u * quantumDilogRatio (algebraMap R (frac R t i).K ↑(t ^ n)) (mono i v) (s u) := by
  obtain ⟨f, hf⟩ := exists_left_twist (R := R) (t := t) i v n s hs hv l hl
  have hv0 : v ≠ 0 := fun h => by rw [h, map_zero] at hl; exact lt_irrefl 0 hl
  have hfv : f (mono i v) = mono i v := by rw [hf, hv, Skein.dilogRatio_zero, one_mul]
  refine ⟨f.symm, fun u => ?_⟩
  rw [AlgEquiv.symm_apply_eq, quantumDilogRatio_eq_dilogRatio, map_mul, hf u]
  have h1 : f (Skein.dilogRatio (t ^ n) (mono i v) (-s u)) =
      Skein.dilogRatio (t ^ n) (mono i v) (-s u) := by
    have := Skein.DilogTwist.map_ratio f.toAlgHom (t ^ n) (mono i v) (-s u)
    exact this.trans (congrArg (fun x => Skein.dilogRatio (t ^ n) x (-s u)) hfv)
  have h2 : mono (R := R) (t := t) i u * mono i v =
      (((t ^ n) ^ (2 * s u) : Rˣ) : R) • mono i v * mono i u := by
    rw [mono_mul_mono_comm, hs, smul_mul_assoc, ← zpow_mul, mul_left_comm]
  rw [h1, mul_assoc, Skein.dilogRatio_mul_mul_dilogRatio (dilogFactor_ne_zero i hv0 _) h2,
    add_neg_cancel, Skein.dilogRatio_zero, one_mul]

/-- The automorphism of the skew field in a mutation of the quantum double. -/
theorem exists_sharp (i : Feed I) (k : I) : ∃ f : (frac R t i).K ≃ₐ[R] (frac R t i).K,
    (∀ a, f (mono i (e i (.inr a))) = if a = k then mono i (e i (.inr k)) *
      (1 + algebraMap R (frac R t i).K ↑(t ^ i.integralLanglandsDual.d k) *
        mono i (e i (.inl k))) *
      (1 + algebraMap R (frac R t i).K ↑(t ^ i.integralLanglandsDual.d k) *
        mono i (tilde i k))⁻¹
      else mono i (e i (.inr a))) ∧
    ∀ a, f (mono i (e i (.inl a))) = mono i (e i (.inl a)) * quantumDilogRatio
      (algebraMap R (frac R t i).K ↑(t ^ i.integralLanglandsDual.d k)) (mono i (e i (.inl k)))
      (i.ε a k) := by
  let l : i.toFeedLattice.DoubleLattice →+ ℤ :=
    (i.toFeedLattice.doubleBasis.coord (.inl k)).toAddMonoidHom
  have hlX : l (e i (.inl k)) = 1 := by simp [l, e]
  have hlT : l (tilde i k) = 1 := by
    rw [tilde, map_add, hlX, map_sum]
    simp [l, e]
  have hsT' : sTilde i k (tilde i k) = 0 := by
    rw [tilde, map_add, map_sum, sTilde_X]
    simp [sTilde_B, ε_self]
  obtain ⟨f, hf⟩ := exists_twist (R := R) (t := t) i (e i (.inl k)) (i.integralLanglandsDual.d k)
    (sX i k) (form_eq_sX i k) ((sX_X i k k).trans (ε_self i k)) l (hlX ▸ one_pos)
  obtain ⟨g, hg⟩ := exists_twist (R := R) (t := t) i (tilde i k) (i.integralLanglandsDual.d k)
    (sTilde i k) (form_eq_sTilde i k) hsT' l (hlT ▸ one_pos)
  have hT := dilogFactor_ne_zero (R := R) (t := t) i (v := tilde i k)
    (fun h => by rw [h, map_zero] at hlT; exact zero_ne_one hlT) (t ^ i.integralLanglandsDual.d k) 0
  rw [Skein.dilogFactor, mul_zero, zero_add, zpow_one, Algebra.smul_def] at hT
  exact ⟨g.symm.trans f, sharp_of_twists i k (mono i) _ f g hf hg hT⟩

/-- The homomorphism of the skew fields of an isometry of the lattices. -/
theorem exists_monomial_hom {i j : Feed I}
    (P : j.toFeedLattice.DoubleLattice ≃ₗ[ℤ] i.toFeedLattice.DoubleLattice)
    (hP : ∀ u v, i.doubleQuantumForm (P u) (P v) = j.doubleQuantumForm u v) :
    ∃ f : (frac R t j).K →ₐ[R] (frac R t i).K, ∀ u, f (mono j u) = mono i (P u) := by
  let f : j.doubleQuantumTorus R t →ₐ[R] i.doubleQuantumTorus R t :=
    QuantumTorus.map P.toLinearMap.toAddMonoidHom fun u v => congrArg (t ^ ·) (hP u v)
  let g : i.doubleQuantumTorus R t →ₐ[R] j.doubleQuantumTorus R t :=
    QuantumTorus.map P.symm.toLinearMap.toAddMonoidHom fun u v => congrArg (t ^ ·) <| by
      change j.doubleQuantumForm (P.symm u) (P.symm v) = _
      rw [← hP, P.apply_symm_apply, P.apply_symm_apply]
  have hf : ∀ u, f (QuantumTorus.monomial R t _ u) = QuantumTorus.monomial R t _ (P u) :=
    fun u => (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  have hg : ∀ u, g (QuantumTorus.monomial R t _ u) = QuantumTorus.monomial R t _ (P.symm u) :=
    fun u => (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  have hgf : g.comp f = AlgHom.id R _ :=
    RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun v => by
      have h := congrArg g (hf v)
      rw [hg, P.symm_apply_apply] at h
      exact h))
  have hinj : Function.Injective ((frac R t i).ι.comp f) :=
    (frac R t i).injective.comp (Function.LeftInverse.injective (AlgHom.congr_fun hgf))
  refine ⟨OreLocalization.liftInjective ((frac R t i).ι.comp f) hinj, fun u => ?_⟩
  refine (OreLocalization.liftInjective_numeratorHom _ hinj _).trans ?_
  exact congrArg (frac R t i).ι (hf u)

/-- Every mutation of a feed has a mutation of the quantum doubles. -/
theorem nonempty_quantumDoubleMutation (i : Feed I) (k : I) :
    Nonempty (Feed.QuantumDoubleMutation R t i k (frac R t i) (frac R t (i.mutate k))) := by
  obtain ⟨f, hB, hX⟩ := exists_sharp (R := R) (t := t) i k
  obtain ⟨g, hg⟩ := exists_monomial_hom (R := R) (t := t) (i.basisChangeD k) (form_basisChangeD i k)
  exact ⟨{ sharp := f, prime := g, prime_ι := hg, sharp_B := hB, sharp_X := hX }⟩

end Existence

/-- Every mutation of a feed has a quantum mutation of the doubles, over each domain and for each
parameter. -/
theorem exists_quantumDoubleMutation (I : Type) [Fintype I] [DecidableEq I] (R : Type) [CommRing R]
    [IsDomain R] (t : Rˣ) (i : Feed I) (k : I) :
    ∃ (F : SkewFractionField R (i.doubleQuantumTorus R t))
      (F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)),
        Nonempty (Feed.QuantumDoubleMutation R t i k F F') :=
  ⟨_, _, nonempty_quantumDoubleMutation i k⟩

section Generators

variable {I : Type} [Fintype I] [DecidableEq I] {R : Type} [CommRing R] {t : Rˣ}

/-- Two monomials of the quantum double commute up to a power of the parameter. -/
theorem monomial_mul_monomial_comm (i : Feed I) (u v : i.toFeedLattice.DoubleLattice) :
    QuantumTorus.monomial R t i.doubleQuantumForm u * QuantumTorus.monomial R t _ v =
      ((t ^ (2 * i.doubleQuantumForm u v) : Rˣ) : R) •
        (QuantumTorus.monomial R t _ v * QuantumTorus.monomial R t _ u) := by
  rw [QuantumTorus.monomial_mul_monomial_eq, QuantumTorus.monomial_mul_monomial_eq,
    ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, ← Units.val_mul, ← zpow_add, add_comm v u,
    form_skew i v u]
  congr 4
  ring

/-- The coordinates `X_a` and `X_b` commute up to `q` to the power `2 ε̂_ab`. -/
theorem doubleX_mul_doubleX (i : Feed I) (a b : I) : i.doubleX R t a * i.doubleX R t b =
    ((t ^ (2 * (i.ε a b * i.integralLanglandsDual.d b)) : Rˣ) : R) •
      (i.doubleX R t b * i.doubleX R t a) := by
  rw [← form_X_X]
  exact monomial_mul_monomial_comm i _ _

/-- The coordinates `X_a` and `B_b` commute for `a ≠ b`, and `X_a B_a = q_a² B_a X_a`. -/
theorem doubleX_mul_doubleB (i : Feed I) (a b : I) : i.doubleX R t a * i.doubleB R t b =
    ((t ^ (2 * if a = b then i.integralLanglandsDual.d a else 0) : Rˣ) : R) •
      (i.doubleB R t b * i.doubleX R t a) := by
  rw [← form_X_B]
  exact monomial_mul_monomial_comm i _ _

/-- The coordinates `B_a` commute. -/
theorem doubleB_mul_doubleB (i : Feed I) (a b : I) :
    i.doubleB R t a * i.doubleB R t b = i.doubleB R t b * i.doubleB R t a := by
  have h := monomial_mul_monomial_comm (R := R) (t := t) i (e i (.inr a)) (e i (.inr b))
  rwa [form_B_B, mul_zero, zpow_zero, Units.val_one, one_smul] at h

/-- The monomials of opposite exponents are inverse to each other. -/
theorem monomial_mul_monomial_neg (i : Feed I) (u : i.toFeedLattice.DoubleLattice) :
    QuantumTorus.monomial R t i.doubleQuantumForm u * QuantumTorus.monomial R t _ (-u) = 1 := by
  have hself : i.doubleQuantumForm u (-u) = 0 := by
    have := form_skew i u u
    rw [map_neg]
    omega
  rw [QuantumTorus.monomial_mul_monomial_eq, hself, zpow_zero, Units.val_one, map_one, one_mul,
    add_neg_cancel]
  exact Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- The exponents of the monomials on which two homomorphisms agree form a group. -/
theorem agree_closure {A : Type} [Ring A] [Algebra R A] {i : Feed I}
    (f g : i.doubleQuantumTorus R t →ₐ[R] A) {S : Set i.toFeedLattice.DoubleLattice}
    (h : ∀ v ∈ S, f (QuantumTorus.monomial R t _ v) = g (QuantumTorus.monomial R t _ v))
    {v : i.toFeedLattice.DoubleLattice} (hv : v ∈ AddSubgroup.closure S) :
    f (QuantumTorus.monomial R t _ v) = g (QuantumTorus.monomial R t _ v) := by
  let m := QuantumTorus.monomial R t i.doubleQuantumForm
  have hz : m 0 = 1 := Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)
  have hm : ∀ u v, m (u + v) = ((t ^ (-i.doubleQuantumForm u v) : Rˣ) : R) • (m u * m v) :=
    fun u v => by
      rw [show m u * m v = _ from QuantumTorus.monomial_mul_monomial_eq _ _ u v, ← Algebra.smul_def,
        smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have hinv : ∀ u, m u * m (-u) = 1 := monomial_mul_monomial_neg i
  change f (m v) = g (m v)
  induction hv using AddSubgroup.closure_induction with
  | mem x hx => exact h x hx
  | zero => rw [hz, map_one, map_one]
  | add u v _ _ hu hv => rw [hm, map_smul, map_smul, map_mul, map_mul, hu, hv]
  | neg u _ hu =>
    have h1 : f (m (-u)) * f (m u) = 1 := by
      have h := hinv (-u)
      rw [neg_neg] at h
      rw [← map_mul, h, map_one]
    have h2 : g (m u) * g (m (-u)) = 1 := by rw [← map_mul, hinv, map_one]
    rw [hu] at h1
    exact left_inv_eq_right_inv h1 h2

/-- Two homomorphisms from the quantum double of a feed are equal if they agree on the `X_a` and
the `B_a`. -/
theorem algHom_ext_generators {A : Type} [Ring A] [Algebra R A] {i : Feed I}
    {f g : i.doubleQuantumTorus R t →ₐ[R] A} (hX : ∀ a, f (i.doubleX R t a) = g (i.doubleX R t a))
    (hB : ∀ a, f (i.doubleB R t a) = g (i.doubleB R t a)) : f = g := by
  refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun v =>
    agree_closure f g (S := Set.range i.toFeedLattice.doubleBasis) ?_ ?_))
  · rintro _ ⟨a | a, rfl⟩
    exacts [hX a, hB a]
  · have h1 := Submodule.span_int_eq_addSubgroupClosure (Set.range i.toFeedLattice.doubleBasis)
    rw [i.toFeedLattice.doubleBasis.span_eq] at h1
    exact h1 ▸ AddSubgroup.mem_top v

end Generators

section Unique

variable {I : Type} [Fintype I] [DecidableEq I] {R : Type} [CommRing R] {t : Rˣ}

/-- Two homomorphisms of algebras from a skew field of fractions are equal if they agree on the
ring. -/
theorem algHom_ext_ι {A : Type} [Ring A] [Algebra R A] (F : SkewFractionField R A) {L : Type}
    [DivisionRing L] [Algebra R L] {f g : F.K →ₐ[R] L} (h : f.comp F.ι = g.comp F.ι) : f = g := by
  ext x
  have hx : x ∈ Subfield.closure (Set.range F.ι) := F.closure_eq ▸ Subfield.mem_top x
  induction hx using Subfield.closure_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact AlgHom.congr_fun h a
  | one => rw [map_one, map_one]
  | add _ _ _ _ h1 h2 => rw [map_add, map_add, h1, h2]
  | neg _ _ h1 => rw [map_neg, map_neg, h1]
  | inv _ _ h1 => rw [map_inv₀, map_inv₀, h1]
  | mul _ _ _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]

/-- The mutation of the quantum doubles in a direction is unique. -/
theorem quantumDoubleMutation_unique {i : Feed I} {k : I}
    {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m m' : Feed.QuantumDoubleMutation R t i k F F') : m = m' := by
  have h1 : m.sharp = m'.sharp := by
    have h : m.sharp.toAlgHom = m'.sharp.toAlgHom :=
      algHom_ext_ι F (algHom_ext_generators (fun a => (m.sharp_X a).trans (m'.sharp_X a).symm)
        fun a => (m.sharp_B a).trans (m'.sharp_B a).symm)
    exact AlgEquiv.ext fun x => AlgHom.congr_fun h x
  have h2 : m.prime = m'.prime := algHom_ext_ι F' (algHom_ext_generators
    (fun a => (m.prime_ι _).trans (m'.prime_ι _).symm)
    fun a => (m.prime_ι _).trans (m'.prime_ι _).symm)
  cases m
  cases m'
  cases h1
  cases h2
  rfl

/-- The new coordinate `X_k` is the inverse of the old one. -/
theorem toAlgHom_doubleX_self {i : Feed I} {k : I}
    {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : Feed.QuantumDoubleMutation R t i k F F') :
    m.toAlgHom R t (F'.ι ((i.mutate k).doubleX R t k)) = (F.ι (i.doubleX R t k))⁻¹ := by
  have h1 : m.prime (F'.ι ((i.mutate k).doubleX R t k)) = (F.ι (i.doubleX R t k))⁻¹ := by
    have h := m.prime_ι (e (i.mutate k) (.inl k))
    rw [basisChangeD_X, if_pos rfl] at h
    refine h.trans (eq_inv_of_mul_eq_one_right ?_)
    rw [← map_one F.ι, ← monomial_mul_monomial_neg i (e i (.inl k)), map_mul]
    rfl
  have h2 : m.sharp (F.ι (i.doubleX R t k)) = F.ι (i.doubleX R t k) := by
    rw [m.sharp_X, ε_self]
    simp [quantumDilogRatio]
  exact (congrArg m.sharp h1).trans ((map_inv₀ m.sharp _).trans (congrArg (·⁻¹) h2))

end Unique

section Relabel

variable {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) (σ : Equiv.Perm I)

/-- The isomorphism of the double lattices of a relabelling. -/
def relabelD : (i.relabel σ).toFeedLattice.DoubleLattice ≃ₗ[ℤ] i.toFeedLattice.DoubleLattice :=
  (i.relabel σ).toFeedLattice.doubleBasis.equiv i.toFeedLattice.doubleBasis
    (Equiv.sumCongr σ.symm σ.symm)

/-- The isomorphism of a relabelling on a basis vector. -/
theorem relabelD_e (x : I ⊕ I) :
    relabelD i σ (e (i.relabel σ) x) = e i (Sum.map σ.symm σ.symm x) :=
  Module.Basis.equiv_apply _ _ _ _

/-- The multipliers of the Langlands dual of a relabelled feed. -/
theorem dual_d_relabel (a : I) :
    (i.relabel σ).integralLanglandsDual.d a = i.integralLanglandsDual.d (σ.symm a) := by
  have h : Finset.univ.lcm (i.d ∘ σ.symm) = Finset.univ.lcm i.d := by
    rw [← Finset.lcm_image, Finset.image_univ_equiv]
  change Finset.univ.lcm (i.d ∘ σ.symm) / i.d (σ.symm a) = Finset.univ.lcm i.d / i.d (σ.symm a)
  rw [h]

/-- A relabelling respects the forms of the quantum doubles. -/
theorem form_relabelD (u v : (i.relabel σ).toFeedLattice.DoubleLattice) :
    i.doubleQuantumForm (relabelD i σ u) (relabelD i σ v) =
      (i.relabel σ).doubleQuantumForm u v := by
  have h : i.doubleQuantumForm.compl₁₂ (relabelD i σ).toLinearMap (relabelD i σ).toLinearMap =
      (i.relabel σ).doubleQuantumForm := by
    refine (i.relabel σ).toFeedLattice.doubleBasis.ext fun x =>
      (i.relabel σ).toFeedLattice.doubleBasis.ext fun y => ?_
    change i.doubleQuantumForm (relabelD i σ (e (i.relabel σ) x))
      (relabelD i σ (e (i.relabel σ) y)) =
        (i.relabel σ).doubleQuantumForm (e (i.relabel σ) x) (e (i.relabel σ) y)
    rw [relabelD_e, relabelD_e]
    rcases x with a | a <;> rcases y with b | b
    · rw [form_X_X, dual_d_relabel]
      exact form_X_X i _ _
    · rw [form_X_B, dual_d_relabel]
      refine (form_X_B i _ _).trans ?_
      simp only [EmbeddingLike.apply_eq_iff_eq]
    · rw [form_B_X, dual_d_relabel]
      refine (form_B_X i _ _).trans ?_
      simp only [EmbeddingLike.apply_eq_iff_eq]
    · rw [form_B_B]
      exact form_B_B i _ _
  exact LinearMap.congr_fun₂ h u v

end Relabel

section System

variable {I : Type} [Fintype I] [DecidableEq I] {R : Type} [CommRing R] {t : Rˣ}

/-- The automorphism of a mutation in the direction `k` fixes `X_k`. -/
theorem sharp_X_self {i : Feed I} {k : I} {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : Feed.QuantumDoubleMutation R t i k F F') :
    m.sharp (F.ι (i.doubleX R t k)) = F.ι (i.doubleX R t k) := by
  rw [m.sharp_X, ε_self]
  simp [quantumDilogRatio]

/-- The automorphism of a mutation fixes `X̃_k`. -/
theorem sharp_tilde {i : Feed I} {k : I} {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : Feed.QuantumDoubleMutation R t i k F F') :
    m.sharp (F.ι (QuantumTorus.monomial R t _ (tilde i k))) =
      F.ι (QuantumTorus.monomial R t _ (tilde i k)) := by
  refine agree_closure (m.sharp.toAlgHom.comp F.ι) F.ι
    (S := {e i (.inl k)} ∪ {v | ∃ j, j ≠ k ∧ v = e i (.inr j)}) ?_ ?_
  · rintro _ (rfl | ⟨j, hj, rfl⟩)
    · exact sharp_X_self m
    · exact (m.sharp_B j).trans (if_neg hj)
  · refine add_mem (AddSubgroup.subset_closure (Or.inl rfl)) (sum_mem fun j _ => ?_)
    by_cases hj : j = k
    · rw [hj, ε_self, zero_smul]
      exact zero_mem _
    · refine AddSubgroup.zsmul_mem _ ?_ _
      exact AddSubgroup.subset_closure (Or.inr ⟨j, hj, rfl⟩)

/-- The homomorphism of the quantum doubles of an isometry of the lattices. -/
def monomialHom {i j : Feed I}
    (P : j.toFeedLattice.DoubleLattice ≃ₗ[ℤ] i.toFeedLattice.DoubleLattice)
    (hP : ∀ u v, i.doubleQuantumForm (P u) (P v) = j.doubleQuantumForm u v) :
    j.doubleQuantumTorus R t →ₐ[R] i.doubleQuantumTorus R t :=
  QuantumTorus.map P.toLinearMap.toAddMonoidHom fun u v => congrArg (t ^ ·) (hP u v)

/-- The homomorphism of an isometry on a monomial. -/
theorem monomialHom_monomial {i j : Feed I}
    (P : j.toFeedLattice.DoubleLattice ≃ₗ[ℤ] i.toFeedLattice.DoubleLattice)
    (hP : ∀ u v, i.doubleQuantumForm (P u) (P v) = j.doubleQuantumForm u v)
    (u : j.toFeedLattice.DoubleLattice) :
    monomialHom (R := R) (t := t) P hP (QuantumTorus.monomial R t _ u) =
      QuantumTorus.monomial R t _ (P u) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- A mutation is a change of monomials followed by its automorphism. -/
theorem toAlgHom_comp_ι {i : Feed I} {k : I} {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : Feed.QuantumDoubleMutation R t i k F F') : (m.toAlgHom R t).comp F'.ι =
      (m.sharp.toAlgHom.comp F.ι).comp (monomialHom (i.basisChangeD k) (form_basisChangeD i k)) :=
  RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun v => by
    have h := monomialHom_monomial (R := R) (t := t) (i.basisChangeD k) (form_basisChangeD i k) v
    exact congrArg m.sharp ((m.prime_ι v).trans (congrArg F.ι h.symm))))

/-- The images of the monomials in a skew field of fractions are not zero. -/
theorem ι_monomial_ne_zero {i : Feed I} (F : SkewFractionField R (i.doubleQuantumTorus R t))
    (u : i.toFeedLattice.DoubleLattice) : F.ι (QuantumTorus.monomial R t _ u) ≠ 0 := fun h => by
  have h1 := congrArg F.ι (monomial_mul_monomial_neg (R := R) (t := t) i u)
  rw [map_mul, h, zero_mul, map_one] at h1
  exact zero_ne_one h1

/-- If all entries of the matrix of the feed are zero, the automorphism of a mutation is the
identity. -/
theorem sharp_comp_ι {i : Feed I} {k : I} {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : Feed.QuantumDoubleMutation R t i k F F') (h : i.ε = 0) :
    m.sharp.toAlgHom.comp F.ι = F.ι := by
  refine algHom_ext_generators (fun a => (m.sharp_X a).trans ?_) fun a => (m.sharp_B a).trans ?_
  · rw [h]
    simp [quantumDilogRatio]
  · split_ifs with ha
    · subst ha
      have hT : e i (.inl a) + ∑ j, i.ε a j • e i (.inr j) = e i (.inl a) := by simp [h]
      have h1 := m.sharp_B a
      rw [if_pos rfl, hT] at h1
      have h0 : 1 + algebraMap R F.K ↑(t ^ i.integralLanglandsDual.d a) *
          F.ι (i.doubleX R t a) ≠ 0 := fun h0 => by
        refine ι_monomial_ne_zero F (e i (.inr a)) ((map_eq_zero_iff _ m.sharp.injective).1 ?_)
        exact h1.trans (by rw [h0, mul_zero, zero_mul])
      rw [hT]
      exact mul_inv_cancel_right₀ h0 _
    · rfl

/-- The quantum double of a feed: the quantum tori of the feeds with their skew fields of fractions,
the quantum mutations and the relabellings. -/
def quantumDouble (I : Type) [Fintype I] [DecidableEq I] (R : Type) [CommRing R] [IsDomain R]
    (t : Rˣ) : FeedFracSystem R I fun j => j.doubleQuantumTorus R t where
  frac := frac R t
  mutMap j k := (nonempty_quantumDoubleMutation j k).some.toAlgHom R t
  relMap j σ := (exists_monomial_hom (relabelD j σ) (form_relabelD j σ)).choose

/-- The homomorphism of an isometry is surjective. -/
theorem surjective_monomialHom {i j : Feed I}
    (P : j.toFeedLattice.DoubleLattice ≃ₗ[ℤ] i.toFeedLattice.DoubleLattice)
    (hP : ∀ u v, i.doubleQuantumForm (P u) (P v) = j.doubleQuantumForm u v) :
    Function.Surjective (monomialHom (R := R) (t := t) P hP) := by
  have hP' : ∀ u v, j.doubleQuantumForm (P.symm u) (P.symm v) = i.doubleQuantumForm u v :=
    fun u v => by rw [← hP, P.apply_symm_apply, P.apply_symm_apply]
  have h : (monomialHom (R := R) (t := t) P hP).comp (monomialHom P.symm hP') = AlgHom.id R _ :=
    RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun v =>
      ((congrArg (monomialHom (R := R) (t := t) P hP) (monomialHom_monomial P.symm hP' v)).trans
        (monomialHom_monomial P hP _)).trans (congrArg _ (P.apply_symm_apply v))))
  exact fun y => ⟨monomialHom P.symm hP' y, AlgHom.congr_fun h y⟩

/-- Composition with a surjection does not change the range. -/
theorem range_comp_of_surjective {A B C : Type} [Ring A] [Ring B] [Ring C] [Algebra R A]
    [Algebra R B] [Algebra R C] (g : B →ₐ[R] C) {f : A →ₐ[R] B} (hf : Function.Surjective f) :
    (g.comp f).range = g.range := by
  rw [AlgHom.range_comp, (AlgHom.range_eq_top f).2 hf, Algebra.map_top]

/-- If every step from a feed with a property leads to such a feed and carries the Laurent elements
to the Laurent elements, then all Laurent elements are regular functions. -/
theorem regularFunctions_eq_range {A : Feed I → Type} [∀ j, Ring (A j)] [∀ j, Algebra R (A j)]
    (S : FeedFracSystem R I A) (P : Feed I → Prop) (h : ∀ i j (s : i.ClusterStep j), P i →
      P j ∧ ((S.stepMap s).comp (S.frac j).ι).range = (S.frac i).ι.range) (i : Feed I) (hi : P i) :
    S.regularFunctions i = (S.frac i).ι.range := by
  have key : ∀ (j : Feed I) (c : i.ClusterTransformation j), P j ∧
      ((S.transformation c).comp (S.frac j).ι).range = (S.frac i).ι.range := by
    intro j c
    induction c with
    | nil => exact ⟨hi, rfl⟩
    | cons c s ih =>
      obtain ⟨h1, h2⟩ := h _ _ s ih.1
      refine ⟨h1, ?_⟩
      have h3 := congrArg (Subalgebra.map (S.transformation c)) h2
      rw [← AlgHom.range_comp, ← AlgHom.range_comp] at h3
      exact h3.trans ih.2
  exact le_antisymm (iInf₂_le_of_le i .nil (key i .nil).2.le) (le_iInf₂ fun j c => (key j c).2.ge)

section Domain

variable [IsDomain R]

/-- A relabelling is a change of monomials. -/
theorem relMap_comp_ι (j : Feed I) (σ : Equiv.Perm I) :
    ((quantumDouble I R t).relMap j σ).comp (frac R t (j.relabel σ)).ι =
      (frac R t j).ι.comp (monomialHom (relabelD j σ) (form_relabelD j σ)) :=
  RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun v => by
    have h := monomialHom_monomial (R := R) (t := t) (relabelD j σ) (form_relabelD j σ) v
    exact ((exists_monomial_hom (relabelD j σ) (form_relabelD j σ)).choose_spec v).trans
      (congrArg (frac R t j).ι h.symm)))

/-- If the matrix of a feed is zero, a mutation is a change of monomials. -/
theorem mutMap_comp_ι (j : Feed I) (k : I) (h : j.ε = 0) :
    ((quantumDouble I R t).mutMap j k).comp (frac R t (j.mutate k)).ι =
      (frac R t j).ι.comp (monomialHom (j.basisChangeD k) (form_basisChangeD j k)) :=
  (toAlgHom_comp_ι (nonempty_quantumDoubleMutation (R := R) (t := t) j k).some).trans
    (congrArg (AlgHom.comp · (monomialHom (j.basisChangeD k) (form_basisChangeD j k)))
      (sharp_comp_ι _ h))

/-- If the matrix of a feed is zero, the Laurent elements of a neighbour are those of the feed. -/
theorem range_step {i j : Feed I} (s : i.ClusterStep j) (h : i.ε = 0) : j.ε = 0 ∧
    (((quantumDouble I R t).stepMap s).comp (frac R t j).ι).range = (frac R t i).ι.range := by
  cases s with
  | mutate k =>
    refine ⟨by ext a b; simp [Feed.mutate, h], ?_⟩
    refine (congrArg AlgHom.range (mutMap_comp_ι i k h)).trans ?_
    exact range_comp_of_surjective _ (surjective_monomialHom _ _)
  | relabel σ =>
    refine ⟨by ext a b; simp [Feed.relabel, h], ?_⟩
    refine (congrArg AlgHom.range (relMap_comp_ι i σ)).trans ?_
    exact range_comp_of_surjective _ (surjective_monomialHom _ _)

/-- If the matrix of a feed is zero, every Laurent element is a regular function on its quantum
double: the mutations only invert coordinates. -/
theorem regularFunctions_quantumDouble_of_ε_eq_zero (i : Feed I) (h : i.ε = 0) :
    (quantumDouble I R t).regularFunctions i = (frac R t i).ι.range :=
  regularFunctions_eq_range (quantumDouble I R t) (fun j => j.ε = 0) (fun _ _ s => range_step s) i h

end Domain

/-- A point of the torus with coordinates in the rational numbers, at which the parameter is one,
gives a homomorphism from the quantum double. -/
theorem exists_character [IsDomain R] (i : Feed I) (φ : R →+* ℚ) (hφ : φ t = 1) (w : I ⊕ I → ℚ)
    (hw : ∀ x, w x ≠ 0) : ∃ χ : i.doubleQuantumTorus R t →+* ℚ,
      (∀ r, χ (algebraMap R _ r) = φ r) ∧ ∀ v, χ (QuantumTorus.monomial R t _ v) =
        ∏ x, w x ^ i.toFeedLattice.doubleBasis.repr v x := by
  let _ : Algebra R ℚ := φ.toAlgebra
  have ht : ∀ n : ℤ, algebraMap R ℚ ↑(t ^ n) = 1 := fun n => by
    have h1 : Units.map φ.toMonoidHom t = 1 := Units.ext hφ
    have h2 := Units.coe_map φ.toMonoidHom (t ^ n)
    rw [map_zpow, h1, one_zpow, Units.val_one] at h2
    exact h2.symm
  let p : i.toFeedLattice.DoubleLattice → ℚ := fun v =>
    ∏ x, w x ^ i.toFeedLattice.doubleBasis.repr v x
  have hp : ∀ u v, p (u + v) = p u * p v := fun u v => by
    simp only [p, map_add, Finsupp.add_apply, zpow_add₀ (hw _), Finset.prod_mul_distrib]
  let χ : i.doubleQuantumTorus R t →ₐ[R] ℚ := RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R p, by
    rintro x y (⟨u, v, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, ht, one_mul, hp]
    · simp only [FreeAlgebra.lift_ι_apply, map_one, p, map_zero, Finsupp.zero_apply, zpow_zero,
        Finset.prod_const_one]⟩
  exact ⟨χ.toRingHom, χ.commutes, fun v =>
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩

/-- The old coordinate `B_k` is not a Laurent element after the mutation in the direction `k`, if
the row of `k` is not zero. -/
theorem toAlgHom_ι_ne_doubleB [IsDomain R] {i : Feed I} {k a : I}
    {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : Feed.QuantumDoubleMutation R t i k F F') (φ : R →+* ℚ) (hφ : φ t = 1) (h : i.ε k a ≠ 0)
    (y : (i.mutate k).doubleQuantumTorus R t) :
    m.toAlgHom R t (F'.ι y) ≠ F.ι (i.doubleB R t k) := by
  intro hy
  let q : R := ↑(t ^ i.integralLanglandsDual.d k)
  let X := i.doubleX R t k
  let X' := QuantumTorus.monomial R t i.doubleQuantumForm (tilde i k)
  obtain ⟨z, hz⟩ : ∃ z, m.sharp (F.ι z) = F.ι (i.doubleB R t k) :=
    ⟨_, (AlgHom.congr_fun (toAlgHom_comp_ι m) y).symm.trans hy⟩
  have hB : m.sharp (F.ι (i.doubleB R t k)) * (1 + algebraMap R F.K q * F.ι X') =
      F.ι (i.doubleB R t k) * (1 + algebraMap R F.K q * F.ι X) := by
    have h1 : m.sharp (F.ι (i.doubleB R t k)) = F.ι (i.doubleB R t k) *
        (1 + algebraMap R F.K q * F.ι X) * (1 + algebraMap R F.K q * F.ι X')⁻¹ :=
      (m.sharp_B k).trans (if_pos rfl)
    have h0 : 1 + algebraMap R F.K q * F.ι X' ≠ 0 := fun h0 => by
      rw [h0, inv_zero, mul_zero] at h1
      exact ι_monomial_ne_zero F (e i (.inr k)) ((map_eq_zero_iff _ m.sharp.injective).1 h1)
    rw [h1, inv_mul_cancel_right₀ h0]
  have key : i.doubleB R t k * (1 + algebraMap R _ q * X') =
      z * (1 + algebraMap R _ q * X) := by
    refine F.injective (m.sharp.injective ?_)
    have h1 : m.sharp (F.ι X') = F.ι X' := sharp_tilde m
    have h2 : m.sharp (F.ι X) = F.ι X := sharp_X_self m
    simp only [map_mul, map_add, map_one, AlgHom.commutes, AlgEquiv.commutes, h1, h2, hB, hz]
  let w : I ⊕ I → ℚ := Sum.elim (fun b => if b = k then -1 else 1) fun b => if b = a then 2 else 1
  have hw : ∀ x, w x ≠ 0 := by
    rintro (b | b) <;> simp only [w, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> norm_num
  obtain ⟨χ, hχ, hχm⟩ := exists_character i φ hφ w hw
  have hq : φ q = 1 := by
    have h1 : Units.map φ.toMonoidHom t = 1 := Units.ext hφ
    have h2 := Units.coe_map φ.toMonoidHom (t ^ i.integralLanglandsDual.d k)
    rw [map_zpow, h1, one_zpow, Units.val_one] at h2
    exact h2.symm
  have hX : χ X = -1 := by
    refine (hχm _).trans ?_
    simp [w, Finsupp.single_apply]
  have hX' : χ X' = -2 ^ i.ε k a := by
    refine (hχm _).trans ?_
    simp [w, tilde, Finsupp.single_apply]
  have hB0 : χ (i.doubleB R t k) ≠ 0 :=
    (hχm _).trans_ne (Finset.prod_ne_zero_iff.2 fun x _ => zpow_ne_zero _ (hw x))
  have h1 := congrArg χ key
  rw [map_mul, map_mul, map_add, map_add, map_mul, map_mul, hχ, hq, hX, hX', map_one] at h1
  have h2 : (1 : ℚ) + 1 * -2 ^ i.ε k a = 0 :=
    (mul_eq_zero.1 (h1.trans (by ring))).resolve_left hB0
  have h3 : (2 : ℚ) ^ i.ε k a = 2 ^ (0 : ℤ) := by
    rw [zpow_zero]
    linarith
  exact h (zpow_right_injective₀ (by norm_num) (by norm_num) h3)

/-- The coordinate `B_k` is not a regular function on the quantum double of a feed, if the row of
`k` is not zero. -/
theorem doubleB_not_mem_regularFunctions [IsDomain R] {i : Feed I} {k a : I} (φ : R →+* ℚ)
    (hφ : φ t = 1) (h : i.ε k a ≠ 0) :
    (frac R t i).ι (i.doubleB R t k) ∉ (quantumDouble I R t).regularFunctions i := by
  intro hmem
  let c : i.ClusterTransformation (i.mutate k) := .cons .nil (.mutate i k)
  have hle : (quantumDouble I R t).regularFunctions i ≤
      (((quantumDouble I R t).transformation c).comp (frac R t (i.mutate k)).ι).range :=
    iInf₂_le (i.mutate k) c
  obtain ⟨y, hy⟩ := hle hmem
  exact toAlgHom_ι_ne_doubleB (nonempty_quantumDoubleMutation (R := R) (t := t) i k).some φ hφ h y
    hy

/-- Over the Laurent polynomials in `q` the coordinate `B_k` is not a regular function on the
quantum double of a feed, if the row of `k` is not zero. -/
theorem doubleB_not_mem_regularFunctions_formal {i : Feed I} {k a : I} (h : i.ε k a ≠ 0) :
    (frac ℤ[T;T⁻¹] QuantumTorus.formalQ i).ι (i.doubleB ℤ[T;T⁻¹] QuantumTorus.formalQ k) ∉
      (quantumDouble I ℤ[T;T⁻¹] QuantumTorus.formalQ).regularFunctions i :=
  doubleB_not_mem_regularFunctions (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1)
    (by simp [QuantumTorus.formalQ]) h

end System

end ComplementaryLemmas.QuantumDoubleSanity

end
