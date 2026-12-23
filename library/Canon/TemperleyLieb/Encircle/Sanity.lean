import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.LastStrandClosure
import Canon.Lemmas.TemperleyLieb.PartialTrace
import Canon.TemperleyLieb.Encircle
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests for the encircling operator of the Temperley–Lieb algebra

Examples: the unit encircled, `Φ 1`, is the closure of the last strand of `aroundStrands`; on no
strand it is the loop value `-A² - A⁻²`, on one strand `(-A⁴ - A⁻⁴) • 1`, on two strands
`(-A⁶ - A⁻⁶) • 1 + (2 - A⁴ - A⁻⁴) • e`; on four strands, the case drawn in the source, it is
`(-A¹⁰ - A⁻¹⁰) • 1` modulo the ideal of the generators; over the source's ring of Laurent
polynomials in `t` with complex coefficients, at `A = t`, one strand encircled is
`(-t⁴ - t⁻⁴) • 1`; the closure of one strand encircled, the Hopf link, has the bracket
`(-A⁴ - A⁻⁴) (-A² - A⁻²)`.
Non-example: over the rational numbers with `A = 2` the operator on one strand is not the
multiplication by the loop value: the curve is linked with the strand.
Properties: the crossing of the bracket satisfies the three Reidemeister relations (a kink is
`-A⁻³`, the mirror crossing is its inverse, the braid relation); the closure of the last strand
is the partial trace, a map of bimodules with value `δ` on an added strand and `1` on the last
generator, and it does not change the Markov trace; the strand carried around the others
commutes with everything on the other strands; hence the operator is the multiplication by the
central element `Φ 1`, on either side; `Φ 1` satisfies a recursion in the number of strands,
its coefficient at the identity diagram is `λ_n = -A^(2n+2) - A^(-2n-2)`, so that
`Φ 1 = λ_n • 1` modulo the ideal spanned by the generators (Lê, Proposition 3.3); every element
annihilated by the generators, such as a Jones–Wenzl idempotent, is an eigenvector with
eigenvalue `λ_n`; when `A² = 1` the operator is the multiplication by the loop value.
-/

namespace TemperleyLiebB.EncircleSanity

open TL

universe u

variable {k : Type u} [CommRing k]

section close

variable {δ : k} {n : ℕ}

/-- The arc with its ends on the top edge is the cup diagram. -/
theorem arcUp_eq : Diagram.arcUp = Diagram.cup :=
  rfl

/-- The arc with its ends on the bottom edge is the cap diagram. -/
theorem arcDown_eq : Diagram.arcDown = Diagram.cap :=
  Subtype.ext (by decide)

/-- The closure of the last strand is the partial trace. -/
theorem closeLast_eq_ptrace (z : TL k δ (n + 1)) : closeLast δ n z = ptrace δ n z := by
  have h := compose_id_tensor_cup_cap δ z
  rw [← arcUp_eq, ← arcDown_eq] at h
  exact h

/-- The closure of the strand added to an element is the loop value times the element. -/
theorem closeLast_addStrand (z : TL k δ n) : closeLast δ n (addStrand k δ n z) = δ • z := by
  rw [closeLast_eq_ptrace, ptrace_addStrand]

/-- The closure of the last of `n + 1` vertical strands is a loop next to `n` vertical
strands. -/
theorem closeLast_one : closeLast δ n 1 = δ • (1 : TL k δ n) := by
  rw [← addStrand_one, closeLast_addStrand]

/-- The closure of the last strand is a map of bimodules over the algebra on the other
strands. -/
theorem closeLast_mul (a b : TL k δ n) (y : TL k δ (n + 1)) :
    closeLast δ n (addStrand k δ n a * y * addStrand k δ n b) = a * closeLast δ n y * b := by
  rw [closeLast_eq_ptrace, closeLast_eq_ptrace]
  exact ptrace_compose δ b a y

/-- The closure of the last strand is left linear over the algebra on the other strands. -/
theorem closeLast_addStrand_mul (a : TL k δ n) (y : TL k δ (n + 1)) :
    closeLast δ n (addStrand k δ n a * y) = a * closeLast δ n y := by
  have h := closeLast_mul a 1 y
  rwa [addStrand_one, mul_one, mul_one] at h

/-- The closure of the last strand is right linear over the algebra on the other strands. -/
theorem closeLast_mul_addStrand (b : TL k δ n) (y : TL k δ (n + 1)) :
    closeLast δ n (y * addStrand k δ n b) = closeLast δ n y * b := by
  have h := closeLast_mul 1 b y
  rwa [addStrand_one, one_mul, one_mul] at h

/-- The closure of the last strand of the last generator is the unit. -/
theorem closeLast_gen (δ : k) (n : ℕ) :
    closeLast δ (n + 1) (gen k δ n (Nat.lt_succ_self (n + 1))) = 1 := by
  rw [closeLast_eq_ptrace, ptrace_gen]

/-- The closure of the last strand of the last generator, an element with a strand added, and
the last generator again is the closure of the last strand of the element, with a strand
added. -/
theorem closeLast_gen_mul_addStrand_mul_gen (z : TL k δ (n + 1)) :
    closeLast δ (n + 1) (gen k δ n (Nat.lt_succ_self (n + 1)) * addStrand k δ (n + 1) z *
        gen k δ n (Nat.lt_succ_self (n + 1))) = addStrand k δ n (closeLast δ n z) := by
  rw [TL.gen_mul_addStrand_mul_gen z (closeLast δ n z) (closeLast_eq_ptrace z).symm,
    closeLast_addStrand_mul, closeLast_gen, mul_one]

/-- Closing the last strand and then the others is closing all the strands: the closure of the
last strand does not change the Markov trace. -/
theorem markovTrace_closeLast (z : TL k δ (n + 1)) :
    markovTrace k δ n (closeLast δ n z) = markovTrace k δ (n + 1) z := by
  rw [closeLast_eq_ptrace]
  exact markovTrace_ptrace δ z

end close

section bracket

variable (A : kˣ) {n : ℕ}

/-- At `A = 1` a loop has the value `-2`. -/
theorem bracketLoop_one : bracketLoop (1 : kˣ) = -2 := by
  simp only [bracketLoop, inv_one, Units.val_one, one_pow]
  norm_num

/-- `A⁻¹` times the loop value of the Kauffman bracket is `-A - A⁻³`. -/
theorem inv_mul_bracketLoop :
    ((A⁻¹ : kˣ) : k) * bracketLoop A = -(A : k) - ((A⁻¹ : kˣ) : k) ^ 3 := by
  have h : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  unfold bracketLoop
  linear_combination (-(A : k)) * h

/-- Adding a strand sends a bracket crossing to the bracket crossing at the same place. -/
theorem addStrand_bracketCrossing (i : ℕ) (h : i + 1 < n) :
    addStrand k (bracketLoop A) n (bracketCrossing A i h) =
      bracketCrossing A i (Nat.lt_succ_of_lt h) := by
  rw [bracketCrossing, bracketCrossing, map_add, map_smul, map_smul, addStrand_one,
    addStrand_gen]

/-- The first Reidemeister relation: a crossing next to an arc joining its two strands is the
arc times `-A⁻³`. -/
theorem bracketCrossing_mul_gen (i : ℕ) (h : i + 1 < n) :
    bracketCrossing A i h * gen k (bracketLoop A) i h =
      (-((A⁻¹ : kˣ) : k) ^ 3) • gen k (bracketLoop A) i h := by
  rw [bracketCrossing, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, gen_mul_self, smul_smul,
    inv_mul_bracketLoop]
  module

/-- The second Reidemeister relation: the crossing with `A` and `A⁻¹` exchanged is the inverse
of the bracket crossing. -/
theorem bracketCrossing_mul_mirror (i : ℕ) (h : i + 1 < n) :
    bracketCrossing A i h *
      (((A⁻¹ : kˣ) : k) • (1 : TL k (bracketLoop A) n) + (A : k) • gen k (bracketLoop A) i h) =
        1 := by
  have h1 : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  have h2 : (A : k) ^ 2 + ((A⁻¹ : kˣ) : k) ^ 2 + bracketLoop A = 0 := by
    unfold bracketLoop
    ring
  have expand : bracketCrossing A i h *
      (((A⁻¹ : kˣ) : k) • (1 : TL k (bracketLoop A) n) + (A : k) • gen k (bracketLoop A) i h) =
      ((A : k) * ((A⁻¹ : kˣ) : k)) • (1 : TL k (bracketLoop A) n) +
        ((A : k) ^ 2 + ((A⁻¹ : kˣ) : k) ^ 2 + (A : k) * ((A⁻¹ : kˣ) : k) * bracketLoop A) •
          gen k (bracketLoop A) i h := by
    rw [bracketCrossing]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, gen_mul_self]
    module
  rw [expand, h1, one_mul, h2, zero_smul, add_zero, one_smul]

/-- The third Reidemeister relation: the bracket crossings of neighbouring pairs of strands
satisfy the braid relation. -/
theorem bracketCrossing_braid (i : ℕ) (h : i + 2 < n) :
    bracketCrossing A i (Nat.lt_of_succ_lt h) * bracketCrossing A (i + 1) h *
        bracketCrossing A i (Nat.lt_of_succ_lt h) =
      bracketCrossing A (i + 1) h * bracketCrossing A i (Nat.lt_of_succ_lt h) *
        bracketCrossing A (i + 1) h := by
  have h1 : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  have e1 := crossing_mul_crossing_mul_crossing (A : k) ((A⁻¹ : kˣ) : k) (bracketLoop A)
    (gen k (bracketLoop A) i (Nat.lt_of_succ_lt h)) (gen k (bracketLoop A) (i + 1) h) h1
    (inv_mul_bracketLoop A) (gen_mul_self _ _)
    (gen_mul_gen_mul_gen i (i + 1) _ _ (Or.inl rfl))
  have e2 := crossing_mul_crossing_mul_crossing (A : k) ((A⁻¹ : kˣ) : k) (bracketLoop A)
    (gen k (bracketLoop A) (i + 1) h) (gen k (bracketLoop A) i (Nat.lt_of_succ_lt h)) h1
    (inv_mul_bracketLoop A) (gen_mul_self _ _)
    (gen_mul_gen_mul_gen (i + 1) i _ _ (Or.inr rfl))
  unfold bracketCrossing
  rw [e1, e2]
  module

/-- The last bracket crossing commutes with everything supported on the strands before its
two. -/
theorem bracketCrossing_commute_addStrand_addStrand (x : TL k (bracketLoop A) n) :
    Commute (bracketCrossing A n (Nat.lt_succ_self (n + 1)))
      (addStrand k (bracketLoop A) (n + 1) (addStrand k (bracketLoop A) n x)) := by
  have hg : Commute (gen k (bracketLoop A) n (Nat.lt_succ_self (n + 1)))
      (addStrand k (bracketLoop A) (n + 1) (addStrand k (bracketLoop A) n x)) :=
    gen_mul_addStrand_addStrand x
  unfold bracketCrossing
  exact ((Commute.one_left _).smul_left _).add_left (hg.smul_left _)

/-- A generator in terms of the bracket crossing of its two strands. -/
theorem gen_eq_bracketCrossing (i : ℕ) (h : i + 1 < n) :
    gen k (bracketLoop A) i h =
      (A : k) • bracketCrossing A i h - (A : k) ^ 2 • (1 : TL k (bracketLoop A) n) := by
  rw [bracketCrossing, smul_add, smul_smul, smul_smul, A.mul_inv, one_smul, ← sq,
    add_sub_cancel_left]

/-- With no other strand, the strand carried around the others is the vertical strand. -/
theorem aroundStrands_zero : aroundStrands A 0 = 1 :=
  rfl

/-- The strand carried around `n + 1` strands, as a conjugate of the one carried around `n`
strands. -/
theorem aroundStrands_succ (n : ℕ) :
    aroundStrands A (n + 1) =
      bracketCrossing A n (Nat.lt_succ_self (n + 1)) *
        addStrand k (bracketLoop A) (n + 1) (aroundStrands A n) *
        bracketCrossing A n (Nat.lt_succ_self (n + 1)) :=
  rfl

/-- A strand carried around one other strand is the full twist of two strands:
`A² • 1 + (1 - A⁻⁴) • e`. -/
theorem aroundStrands_one :
    aroundStrands A 1 = (A : k) ^ 2 • (1 : TL k (bracketLoop A) 2) +
      (1 - ((A⁻¹ : kˣ) : k) ^ 4) • gen k (bracketLoop A) 0 (Nat.lt_succ_self 1) := by
  have h1 : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  have h3 : (A : k) * (-((A⁻¹ : kˣ) : k) ^ 3) = -((A⁻¹ : kˣ) : k) ^ 2 := by
    linear_combination (-((A⁻¹ : kˣ) : k) ^ 2) * h1
  have h4 : ((A⁻¹ : kˣ) : k) * (-((A⁻¹ : kˣ) : k) ^ 3) = -((A⁻¹ : kˣ) : k) ^ 4 := by ring
  rw [aroundStrands_succ, aroundStrands_zero, addStrand_one, mul_one]
  nth_rewrite 2 [bracketCrossing]
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, bracketCrossing_mul_gen, bracketCrossing,
    smul_add, smul_smul, smul_smul, smul_smul, h1, h4, one_smul, ← sq]
  module

/-- The strand carried around the other strands commutes with the crossings of the other
strands. -/
theorem aroundStrands_commute_bracketCrossing : ∀ (n i : ℕ) (h : i + 1 < n),
    Commute (aroundStrands A n) (bracketCrossing A i (Nat.lt_succ_of_lt h))
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    rcases Nat.lt_or_ge (i + 1) n with h' | h'
    · have ih := aroundStrands_commute_bracketCrossing n i h'
      have e1 : bracketCrossing A i (Nat.lt_succ_of_lt h) =
          addStrand k (bracketLoop A) (n + 1) (bracketCrossing A i (Nat.lt_succ_of_lt h')) :=
        (addStrand_bracketCrossing A i _).symm
      have e2 : bracketCrossing A i (Nat.lt_succ_of_lt h) =
          addStrand k (bracketLoop A) (n + 1)
            (addStrand k (bracketLoop A) n (bracketCrossing A i h')) := by
        rw [addStrand_bracketCrossing, addStrand_bracketCrossing]
      have far : Commute (bracketCrossing A n (Nat.lt_succ_self (n + 1)))
          (bracketCrossing A i (Nat.lt_succ_of_lt h)) := by
        rw [e2]
        exact bracketCrossing_commute_addStrand_addStrand A _
      have mid : Commute (addStrand k (bracketLoop A) (n + 1) (aroundStrands A n))
          (bracketCrossing A i (Nat.lt_succ_of_lt h)) := by
        rw [e1]
        show _ * _ = _ * _
        rw [← addStrand_mul, ← addStrand_mul, ih.eq]
      rw [aroundStrands_succ]
      exact (far.mul_left mid).mul_left far
    · obtain rfl : n = i + 1 := by omega
      have hb := bracketCrossing_braid A i (n := i + 1 + 1 + 1) (Nat.lt_succ_self _)
      have hZ := bracketCrossing_commute_addStrand_addStrand A (aroundStrands A i)
      have eJ : aroundStrands A (i + 1 + 1) =
          bracketCrossing A (i + 1) (Nat.lt_succ_self (i + 1 + 1)) *
            (bracketCrossing A i (Nat.lt_succ_of_lt h) *
              addStrand k (bracketLoop A) (i + 1 + 1)
                (addStrand k (bracketLoop A) (i + 1) (aroundStrands A i)) *
              bracketCrossing A i (Nat.lt_succ_of_lt h)) *
            bracketCrossing A (i + 1) (Nat.lt_succ_self (i + 1 + 1)) := by
        rw [aroundStrands_succ, aroundStrands_succ, addStrand_mul, addStrand_mul,
          addStrand_bracketCrossing]
      rw [eJ]
      exact conj_mul_eq_mul_conj_of_braid _ _ _ hb hZ.eq

/-- The strand carried around the other strands commutes with everything on the other
strands: a tangle on the other strands slides through the curve. -/
theorem aroundStrands_commute_addStrand (n : ℕ) (x : TL k (bracketLoop A) n) :
    Commute (aroundStrands A n) (addStrand k (bracketLoop A) n x) := by
  have hx : x ∈ Algebra.adjoin k
      {y : TL k (bracketLoop A) n | ∃ (i : ℕ) (hi : i + 1 < n), y = gen k (bracketLoop A) i hi} := by
    rw [adjoin_gen_eq_top]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    rw [addStrand_gen, gen_eq_bracketCrossing]
    exact ((aroundStrands_commute_bracketCrossing A n i hi).smul_right _).sub_right
      ((Commute.one_right _).smul_right _)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, addStrand_one]
    exact (Commute.one_right _).smul_right r
  | add y z _ _ hy hz =>
    rw [map_add]
    exact hy.add_right hz
  | mul y z _ _ hy hz =>
    rw [addStrand_mul]
    exact hy.mul_right hz

/-- The coefficient of a bracket crossing at the identity diagram is `A`. -/
theorem eps_bracketCrossing (i : ℕ) (h : i + 1 < n) :
    eps k (bracketLoop A) n (bracketCrossing A i h) = A := by
  rw [bracketCrossing, map_add, map_smul, map_smul, eps_one, eps_gen, smul_eq_mul, smul_eq_mul,
    mul_one, mul_zero, add_zero]

/-- The coefficient at the identity diagram of the strand carried around `n` strands is
`A ^ (2 n)`: one factor `A` for each of the `2 n` crossings. -/
theorem eps_aroundStrands : ∀ n : ℕ,
    eps k (bracketLoop A) (n + 1) (aroundStrands A n) = (A : k) ^ (2 * n)
  | 0 => by rw [aroundStrands_zero, eps_one, mul_zero, pow_zero]
  | n + 1 => by
    rw [aroundStrands_succ, eps_mul, eps_mul, eps_bracketCrossing, eps_addStrand,
      eps_aroundStrands n]
    ring

end bracket

section encircle

variable (A : kˣ) (n : ℕ)

/-- The encircling operator: add a strand, carry it around the others, close it. -/
theorem encircle_apply (x : TL k (bracketLoop A) n) :
    encircle A n x =
      closeLast (bracketLoop A) n (aroundStrands A n * addStrand k (bracketLoop A) n x) :=
  rfl

/-- The unit encircled is the closure of the strand carried around the others. -/
theorem encircle_one : encircle A n 1 = closeLast (bracketLoop A) n (aroundStrands A n) := by
  rw [encircle_apply, addStrand_one, mul_one]

/-- The encircling operator is the multiplication by the unit encircled, on the left: the
curve slides to the top of the tangle. -/
theorem encircle_eq_mul_left (x : TL k (bracketLoop A) n) :
    encircle A n x = encircle A n 1 * x := by
  rw [encircle_one, encircle_apply, closeLast_mul_addStrand]

/-- The encircling operator is the multiplication by the unit encircled, on the right: the
curve slides to the bottom of the tangle. -/
theorem encircle_eq_mul_right (x : TL k (bracketLoop A) n) :
    encircle A n x = x * encircle A n 1 := by
  rw [encircle_one, encircle_apply, (aroundStrands_commute_addStrand A n x).eq,
    closeLast_addStrand_mul]

/-- The unit encircled is central. -/
theorem encircle_one_commute (x : TL k (bracketLoop A) n) : Commute (encircle A n 1) x := by
  show _ * _ = _ * _
  rw [← encircle_eq_mul_left, ← encircle_eq_mul_right]

/-- The encircling operator is a map of bimodules: encircling a product is encircling either
factor. -/
theorem encircle_mul (x y : TL k (bracketLoop A) n) :
    encircle A n (x * y) = x * encircle A n y ∧ encircle A n (x * y) = encircle A n x * y := by
  constructor
  · rw [encircle_eq_mul_right, encircle_eq_mul_right A n y, mul_assoc]
  · rw [encircle_eq_mul_left, encircle_eq_mul_left A n x, mul_assoc]

/-- The recursion for the unit encircled, from resolving the two crossings of the curve with
the last strand. -/
theorem encircle_one_succ :
    encircle A (n + 1) 1 = (1 - (A : k) ^ 4) • aroundStrands A n +
      ((A⁻¹ : kˣ) : k) ^ 2 • addStrand k (bracketLoop A) n (encircle A n 1) := by
  have h1 : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  have hδ : (A : k) ^ 2 * bracketLoop A = -(A : k) ^ 4 - 1 := by
    unfold bracketLoop
    linear_combination (-((A : k) * ((A⁻¹ : kˣ) : k)) - 1) * h1
  have expand : aroundStrands A (n + 1) =
      (A : k) ^ 2 • addStrand k (bracketLoop A) (n + 1) (aroundStrands A n) +
        ((A : k) * ((A⁻¹ : kˣ) : k)) •
          (gen k (bracketLoop A) n (Nat.lt_succ_self (n + 1)) *
              addStrand k (bracketLoop A) (n + 1) (aroundStrands A n) +
            addStrand k (bracketLoop A) (n + 1) (aroundStrands A n) *
              gen k (bracketLoop A) n (Nat.lt_succ_self (n + 1))) +
        ((A⁻¹ : kˣ) : k) ^ 2 •
          (gen k (bracketLoop A) n (Nat.lt_succ_self (n + 1)) *
            addStrand k (bracketLoop A) (n + 1) (aroundStrands A n) *
            gen k (bracketLoop A) n (Nat.lt_succ_self (n + 1))) := by
    rw [aroundStrands_succ, bracketCrossing]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul]
    module
  rw [encircle_one, expand, h1, one_smul, map_add, map_add, map_add, map_smul, map_smul,
    closeLast_addStrand, closeLast_mul_addStrand, closeLast_addStrand_mul, closeLast_gen,
    closeLast_gen_mul_addStrand_mul_gen, one_mul, mul_one, ← encircle_one, smul_smul, hδ]
  module

/-- On no strand the encircling operator is the multiplication by the value of a loop. -/
theorem encircle_zero (x : TL k (bracketLoop A) 0) : encircle A 0 x = bracketLoop A • x := by
  rw [encircle_apply, aroundStrands_zero, one_mul, closeLast_addStrand]

/-- One strand encircled: `(-A⁴ - A⁻⁴) • 1`. -/
theorem encircle_one_one :
    encircle A 1 1 = (-(A : k) ^ 4 - ((A⁻¹ : kˣ) : k) ^ 4) • (1 : TL k (bracketLoop A) 1) := by
  have h1 : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  have h2 : 1 - (A : k) ^ 4 + ((A⁻¹ : kˣ) : k) ^ 2 * bracketLoop A =
      -(A : k) ^ 4 - ((A⁻¹ : kˣ) : k) ^ 4 := by
    unfold bracketLoop
    linear_combination (-((A : k) * ((A⁻¹ : kˣ) : k)) - 1) * h1
  rw [encircle_one_succ, encircle_zero, aroundStrands_zero, map_smul, addStrand_one, smul_smul,
    ← add_smul, h2]

/-- Two strands encircled: `(-A⁶ - A⁻⁶) • 1 + (2 - A⁴ - A⁻⁴) • e`. -/
theorem encircle_two_one :
    encircle A 2 1 = (-(A : k) ^ 6 - ((A⁻¹ : kˣ) : k) ^ 6) • (1 : TL k (bracketLoop A) 2) +
      (2 - (A : k) ^ 4 - ((A⁻¹ : kˣ) : k) ^ 4) •
        gen k (bracketLoop A) 0 (Nat.lt_succ_self 1) := by
  have h1 : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  have c1 : (1 - (A : k) ^ 4) * (A : k) ^ 2 +
      ((A⁻¹ : kˣ) : k) ^ 2 * (-(A : k) ^ 4 - ((A⁻¹ : kˣ) : k) ^ 4) =
      -(A : k) ^ 6 - ((A⁻¹ : kˣ) : k) ^ 6 := by
    linear_combination (-(A : k) ^ 2 * ((A : k) * ((A⁻¹ : kˣ) : k) + 1)) * h1
  have c2 : (1 - (A : k) ^ 4) * (1 - ((A⁻¹ : kˣ) : k) ^ 4) =
      2 - (A : k) ^ 4 - ((A⁻¹ : kˣ) : k) ^ 4 := by
    linear_combination (((A : k) * ((A⁻¹ : kˣ) : k)) ^ 3 + ((A : k) * ((A⁻¹ : kˣ) : k)) ^ 2 +
      (A : k) * ((A⁻¹ : kˣ) : k) + 1) * h1
  rw [encircle_one_succ, encircle_one_one, aroundStrands_one, map_smul, addStrand_one, smul_add,
    smul_smul, smul_smul, smul_smul, c2, add_right_comm, ← add_smul, c1]

/-- The coefficient of the unit encircled at the identity diagram is
`λ_n = -A^(2n+2) - A^(-2n-2)`. -/
theorem eps_encircle_one : ∀ n : ℕ,
    eps k (bracketLoop A) n (encircle A n 1) =
      -(A : k) ^ (2 * n + 2) - ((A⁻¹ : kˣ) : k) ^ (2 * n + 2)
  | 0 => by
    rw [encircle_zero, map_smul, eps_one, smul_eq_mul, mul_one]
    rfl
  | n + 1 => by
    have h1 : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
    rw [encircle_one_succ, map_add, map_smul, map_smul, eps_aroundStrands, eps_addStrand,
      eps_encircle_one n, smul_eq_mul, smul_eq_mul]
    linear_combination (-((A : k) ^ (2 * n)) * ((A : k) * ((A⁻¹ : kˣ) : k) + 1)) * h1

/-- The encircling operator multiplies the coefficient at the identity diagram by `λ_n`. -/
theorem eps_encircle (x : TL k (bracketLoop A) n) :
    eps k (bracketLoop A) n (encircle A n x) =
      (-(A : k) ^ (2 * n + 2) - ((A⁻¹ : kˣ) : k) ^ (2 * n + 2)) * eps k (bracketLoop A) n x := by
  rw [encircle_eq_mul_left, eps_mul, eps_encircle_one]

/-- Lê's Proposition 3.3: the unit encircled is `λ_n` times the unit, modulo the diagrams that
meet the middle line in fewer than `n` points, which span the ideal of the generators. -/
theorem encircle_one_sub_mem_span :
    encircle A n 1 - (-(A : k) ^ (2 * n + 2) - ((A⁻¹ : kˣ) : k) ^ (2 * n + 2)) •
        (1 : TL k (bracketLoop A) n) ∈
      TwoSidedIdeal.span
        {y : TL k (bracketLoop A) n | ∃ i hi, y = gen k (bracketLoop A) i hi} := by
  have h := sub_eps_smul_one_mem_span (encircle A n 1)
  rwa [eps_encircle_one] at h

/-- The source's example: four strands encircled have the coefficient `-A¹⁰ - A⁻¹⁰` at the
identity diagram. -/
theorem eps_encircle_four_one :
    eps k (bracketLoop A) 4 (encircle A 4 1) = -(A : k) ^ 10 - ((A⁻¹ : kˣ) : k) ^ 10 :=
  eps_encircle_one A 4

/-- The source's example: four strands encircled are `(-A¹⁰ - A⁻¹⁰) • 1` modulo the ideal of
the generators. -/
theorem encircle_four_one_sub_mem_span :
    encircle A 4 1 - (-(A : k) ^ 10 - ((A⁻¹ : kˣ) : k) ^ 10) • (1 : TL k (bracketLoop A) 4) ∈
      TwoSidedIdeal.span
        {y : TL k (bracketLoop A) 4 | ∃ i hi, y = gen k (bracketLoop A) i hi} :=
  encircle_one_sub_mem_span A 4

/-- The closure of one strand encircled is the Hopf link, whose bracket is
`(-A⁴ - A⁻⁴) (-A² - A⁻²)`. -/
theorem markovTrace_encircle_one_one :
    markovTrace k (bracketLoop A) 1 (encircle A 1 1) =
      (-(A : k) ^ 4 - ((A⁻¹ : kˣ) : k) ^ 4) * (-(A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) := by
  rw [encircle_one_one, map_smul, markovTrace_one, pow_one, smul_eq_mul]
  rfl

variable {n}

/-- An element annihilated by the generators is an eigenvector of the encircling operator,
with eigenvalue `λ_n`. -/
theorem encircle_of_mul_gen {f : TL k (bracketLoop A) n}
    (h : ∀ i hi, f * gen k (bracketLoop A) i hi = 0) :
    encircle A n f = (-(A : k) ^ (2 * n + 2) - ((A⁻¹ : kˣ) : k) ^ (2 * n + 2)) • f := by
  rw [encircle_eq_mul_right, clasp_mul (fun _ hD => mul_basis_eq_zero_of_mul_gen h hD),
    eps_encircle_one]

/-- A Jones–Wenzl idempotent is an eigenvector of the encircling operator, with eigenvalue
`λ_n`. -/
theorem encircle_of_isJonesWenzlIdempotent {f : TL k (bracketLoop A) n}
    (hf : IsJonesWenzlIdempotent f) :
    encircle A n f = (-(A : k) ^ (2 * n + 2) - ((A⁻¹ : kˣ) : k) ^ (2 * n + 2)) • f :=
  encircle_of_mul_gen A fun i hi => (hf.2.2 i hi).2

/-- The Jones–Wenzl element of Wenzl's recursion is an eigenvector of the encircling operator,
with eigenvalue `λ_n`, when the denominators of the recursion are invertible. -/
theorem encircle_jonesWenzl
    (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval (bracketLoop A))) :
    encircle A n (jonesWenzl k (bracketLoop A) n) =
      (-(A : k) ^ (2 * n + 2) - ((A⁻¹ : kˣ) : k) ^ (2 * n + 2)) • jonesWenzl k (bracketLoop A) n :=
  encircle_of_mul_gen A (jonesWenzl_mul_gen hΔ)

variable (n)

/-- When `A² = 1` the crossings are not seen, and the encircling operator is the
multiplication by the value of a loop. -/
theorem encircle_of_sq_eq_one (hA : (A : k) ^ 2 = 1) (x : TL k (bracketLoop A) n) :
    encircle A n x = bracketLoop A • x := by
  have h1 : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  have h2 : ((A⁻¹ : kˣ) : k) ^ 2 = 1 := by
    linear_combination (-(((A⁻¹ : kˣ) : k) ^ 2)) * hA + ((A : k) * ((A⁻¹ : kˣ) : k) + 1) * h1
  have h4 : 1 - (A : k) ^ 4 = 0 := by linear_combination (-(A : k) ^ 2 - 1) * hA
  have key : ∀ m : ℕ, encircle A m 1 = bracketLoop A • (1 : TL k (bracketLoop A) m) := by
    intro m
    induction m with
    | zero => exact encircle_zero A 1
    | succ m ih =>
      rw [encircle_one_succ, ih, h4, h2, zero_smul, zero_add, one_smul, map_smul, addStrand_one]
  rw [encircle_eq_mul_left, key, smul_mul_assoc, one_mul]

/-- The variable `t` of the Laurent polynomials with complex coefficients, the ring of scalars
of the source, as a unit. -/
noncomputable def laurentT : (LaurentPolynomial ℂ)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), by rw [← LaurentPolynomial.T_add]; simp,
    by rw [← LaurentPolynomial.T_add]; simp⟩

/-- Over the Laurent polynomials, at `A = t`, a loop has the value `-t² - t⁻²`. -/
theorem bracketLoop_laurentT :
    bracketLoop laurentT = -LaurentPolynomial.T 2 - LaurentPolynomial.T (-2) := by
  show -(LaurentPolynomial.T 1 : LaurentPolynomial ℂ) ^ 2 - LaurentPolynomial.T (-1) ^ 2 = _
  rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
  norm_num

/-- Over the Laurent polynomials, at `A = t`, one strand encircled is `(-t⁴ - t⁻⁴) • 1`. -/
theorem encircle_laurentT_one_one :
    encircle laurentT 1 1 =
      (-LaurentPolynomial.T 4 - LaurentPolynomial.T (-4) : LaurentPolynomial ℂ) •
        (1 : TL (LaurentPolynomial ℂ) (bracketLoop laurentT) 1) := by
  have h : (-(LaurentPolynomial.T 1 : LaurentPolynomial ℂ) ^ 4 - LaurentPolynomial.T (-1) ^ 4) =
      -LaurentPolynomial.T 4 - LaurentPolynomial.T (-4) := by
    rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
    norm_num
  rw [encircle_one_one, ← h]
  rfl

/-- Over the rational numbers with `A = 2` the encircling operator on one strand is not the
multiplication by the value of a loop: the curve is linked with the strand. -/
theorem encircle_ne_bracketLoop_smul :
    encircle (Units.mk0 (2 : ℚ) two_ne_zero) 1 ≠
      bracketLoop (Units.mk0 (2 : ℚ) two_ne_zero) • LinearMap.id := by
  intro h
  have h' := congrArg (fun f => eps ℚ _ 1 (f 1)) h
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, map_smul, eps_one, smul_eq_mul,
    mul_one] at h'
  rw [eps_encircle_one] at h'
  simp only [bracketLoop, Units.val_inv_eq_inv_val, Units.val_mk0] at h'
  norm_num at h'

end encircle

end TemperleyLiebB.EncircleSanity
