/-
The saddle polynomials of the small knots have simple roots modulo every prime.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Twist.Saddle
import Canon.VolumeConjecture.Modularity.Proofs.Twist.SaddleIrreducible
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Simple roots of the saddle polynomials modulo every prime

An identity `u f + v f' = d`, checked on coefficient lists, makes the reduction of `f` separable at
every prime not dividing `d`.  At each of the others a monic factor of the reduction prime to the
derivative is checked in the same way.  With the irreducibility over `ℤ` these are the conditions
on the polynomial in `IsAlgebraicSaddle`.

## Main definitions

* `VolumeConjecture.ModularityAux.isBezout`: the check of an identity `u f + v f' = d`.
* `VolumeConjecture.ModularityAux.isSimpleFactor`: the check of a factor prime to the derivative.
* `VolumeConjecture.ModularityAux.isSimpleFactorMod`: that check modulo a prime.

## Main results

* `VolumeConjecture.ModularityAux.irreducible_relPolynomial_int`: irreducibility over `ℤ`.
* `VolumeConjecture.ModularityAux.exists_simpleRoot_relPolynomial`: the criterion.
* `VolumeConjecture.ModularityAux.exists_simpleRoot_saddle_sixTwo` and the like for the other
  knots.
-/

noncomputable section

open Polynomial
open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

variable {R : Type*} [CommRing R]

/-- The irreducibility over `ℚ` gives that over `ℤ`. -/
theorem irreducible_relPolynomial_int {rel : List ℤ}
    (h : Irreducible ((relPolynomial rel).map (Int.castRingHom ℚ))) :
    Irreducible (relPolynomial rel) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (monic_relPolynomial rel).isPrimitive).2 h

/-- The coefficients of a sum. -/
def listAdd : List R → List R → List R
  | [], g => g
  | f, [] => f
  | a :: f, b :: g => (a + b) :: listAdd f g

/-- The coefficients of a product. -/
def listMul : List R → List R → List R
  | [], _ => []
  | a :: f, g => listAdd (g.map (a * ·)) (0 :: listMul f g)

/-- The coefficients of the derivative. -/
def listDerivative : List R → List R
  | [] => []
  | _ :: f => listAdd f (0 :: listDerivative f)

/-- The check of `u f + v f' = c` on the lists of coefficients. -/
def isBezout [DecidableEq R] (f u v : List R) (c : R) : Bool :=
  (listAdd (listAdd (listMul u f) (listMul v (listDerivative f))) [-c]).all fun s => s == 0

/-- The check that `X ^ g.length + g` times `h` is `f` and is prime to `f'`, by the combination
with `a` and `b`. -/
def isSimpleFactor [DecidableEq R] (f g h a b : List R) : Bool :=
  (listAdd (listMul (g ++ [1]) h) (f.map fun s => -s)).all (fun s => s == 0) &&
    (listAdd (listAdd (listMul a (g ++ [1])) (listMul b (listDerivative f))) [-1]).all
      fun s => s == 0

theorem listPolynomial_listAdd : ∀ f g : List R,
    listPolynomial (listAdd f g) = listPolynomial f + listPolynomial g
  | [], g => by simp [listAdd]
  | a :: f, [] => by simp [listAdd]
  | a :: f, b :: g => by simp [listAdd, listPolynomial_listAdd f g]; ring

theorem listPolynomial_map_mul (a : R) :
    ∀ g : List R, listPolynomial (g.map (a * ·)) = C a * listPolynomial g
  | [] => by simp
  | b :: g => by simp [listPolynomial_map_mul a g]; ring

theorem listPolynomial_map_neg :
    ∀ g : List R, listPolynomial (g.map fun s => -s) = -listPolynomial g
  | [] => by simp
  | b :: g => by simp [listPolynomial_map_neg g]; ring

theorem listPolynomial_listMul : ∀ f g : List R,
    listPolynomial (listMul f g) = listPolynomial f * listPolynomial g
  | [], _ => by simp [listMul]
  | a :: f, g => by
    simp [listMul, listPolynomial_listAdd, listPolynomial_map_mul, listPolynomial_listMul f g]
    ring

theorem listPolynomial_listDerivative : ∀ f : List R,
    listPolynomial (listDerivative f) = derivative (listPolynomial f)
  | [] => by simp [listDerivative]
  | a :: f => by simp [listDerivative, listPolynomial_listAdd, listPolynomial_listDerivative f]

theorem listPolynomial_eq_zero [DecidableEq R] :
    ∀ {f : List R}, (f.all fun s => s == 0) = true → listPolynomial f = 0
  | [], _ => rfl
  | a :: f, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, listPolynomial_eq_zero h.2]

/-- A checked identity is an identity of polynomials. -/
theorem eq_C_of_isBezout [DecidableEq R] {f u v : List R} {c : R} (h : isBezout f u v c = true) :
    listPolynomial u * listPolynomial f + listPolynomial v * derivative (listPolynomial f) =
      C c := by
  have e := listPolynomial_eq_zero h
  simp [listPolynomial_listAdd, listPolynomial_listMul, listPolynomial_listDerivative] at e
  linear_combination e

/-- The check of `isSimpleFactor` modulo `p` of the polynomial of a relation and a factor of
positive degree. -/
def isSimpleFactorMod (p : ℕ) (rel g h a b : List ℤ) : Bool :=
  !g.isEmpty && isSimpleFactor ((rel.map fun c : ℤ => -(c : ZMod p)) ++ [1])
    (g.map fun c : ℤ => (c : ZMod p)) (h.map fun c : ℤ => (c : ZMod p))
    (a.map fun c : ℤ => (c : ZMod p)) (b.map fun c : ℤ => (c : ZMod p))

/-- A checked factor modulo a prime gives a simple root. -/
theorem exists_simpleRoot_of_certificate {p : ℕ} [Fact p.Prime] {rel g h a b : List ℤ}
    (hc : isSimpleFactorMod p rel g h a b = true) :
    ∃ r : AlgebraicClosure (ZMod p), aeval r (relPolynomial rel) = 0 ∧
      aeval r (derivative (relPolynomial rel)) ≠ 0 := by
  rw [isSimpleFactorMod, Bool.and_eq_true, isSimpleFactor, Bool.and_eq_true] at hc
  obtain ⟨hg, h1, h2⟩ := hc
  have e1 := listPolynomial_eq_zero h1
  have e2 := listPolynomial_eq_zero h2
  simp only [listPolynomial_listAdd, listPolynomial_listMul, listPolynomial_listDerivative,
    listPolynomial_map_neg, listPolynomial_cons, listPolynomial_nil, C_neg, C_1] at e1 e2
  refine exists_simpleRoot_of_gcd _
    (g := listPolynomial ((g.map fun c : ℤ => (c : ZMod p)) ++ [1]))
    (h := listPolynomial (h.map fun c : ℤ => (c : ZMod p)))
    (a := listPolynomial (a.map fun c : ℤ => (c : ZMod p)))
    (b := listPolynomial (b.map fun c : ℤ => (c : ZMod p))) ?_ ?_ ?_
  · rw [map_relPolynomial]
    linear_combination -e1
  · rw [listPolynomial_append, degree_add_eq_right_of_degree_lt]
    · simpa [List.isEmpty_iff, List.length_pos_iff] using hg
    · simpa using degree_listPolynomial_lt (g.map fun c : ℤ => (c : ZMod p))
  · rw [← derivative_map, map_relPolynomial]
    linear_combination e2

/-- An identity `u f + v f' = d` and factors at the primes dividing `d` give simple roots modulo
every prime. -/
theorem exists_simpleRoot_relPolynomial {rel u v : List ℤ} (hne : rel ≠ []) {d : List ℕ}
    (huv : isBezout ((rel.map fun c : ℤ => -c) ++ [1]) u v (d.prod : ℤ) = true)
    (hd : ∀ q ∈ d, q.Prime)
    (hbad : ∀ q, ∀ _ : Fact q.Prime, q ∈ d → ∃ r : AlgebraicClosure (ZMod q),
      aeval r (relPolynomial rel) = 0 ∧ aeval r (derivative (relPolynomial rel)) ≠ 0)
    {p : ℕ} [hp : Fact p.Prime] :
    ∃ r : AlgebraicClosure (ZMod p), aeval r (relPolynomial rel) = 0 ∧
      aeval r (derivative (relPolynomial rel)) ≠ 0 := by
  by_cases hpd : p ∣ d.prod
  · obtain ⟨q, hq, hpq⟩ := (hp.out.prime.dvd_prod_iff).1 hpd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp.out (hd q hq)).1 hpq
    exact hbad p hp hq
  refine exists_simpleRoot_of_bezout (u := listPolynomial u) (v := listPolynomial v)
    (d := (d.prod : ℤ)) (monic_relPolynomial rel) ?_ ?_
    (fun h => hpd (Int.natCast_dvd_natCast.1 h))
  · exact natDegree_pos_iff_degree_pos.1 (by
      rw [natDegree_relPolynomial]; exact List.length_pos_iff.2 hne)
  · have e : relPolynomial rel = listPolynomial ((rel.map fun c : ℤ => -c) ++ [1]) := by
      simpa using map_relPolynomial (RingHom.id ℤ) rel
    rw [e]
    exact eq_C_of_isBezout huv

/-- The saddle polynomial of `5₂` has a simple root modulo every prime. -/
theorem exists_simpleRoot_saddle_fiveTwo (p : ℕ) (_ : Fact p.Prime) :
    ∃ r : AlgebraicClosure (ZMod p), aeval r (relPolynomial FiveTwo.saddleRoot.rel) = 0 ∧
      aeval r (derivative (relPolynomial FiveTwo.saddleRoot.rel)) ≠ 0 :=
  exists_simpleRoot_relPolynomial (rel := FiveTwo.saddleRoot.rel) (by decide +kernel) (d := [23])
    (u := [27, 18])
    (v := [4, -9, -6])
    (by decide +kernel) (by norm_num) (fun p _ hp => by
      fin_cases hp
      exact exists_simpleRoot_of_certificate (g := [3]) (h := [8, 20, 1])
        (a := [3, 22]) (b := [8]) (by decide +kernel))

/-- The saddle polynomial of `6₁` has a simple root modulo every prime. -/
theorem exists_simpleRoot_saddle_sixOne (p : ℕ) (_ : Fact p.Prime) :
    ∃ r : AlgebraicClosure (ZMod p), aeval r (relPolynomial SixOne.saddleRoot.rel) = 0 ∧
      aeval r (derivative (relPolynomial SixOne.saddleRoot.rel)) ≠ 0 :=
  exists_simpleRoot_relPolynomial (rel := SixOne.saddleRoot.rel) (by decide +kernel) (d := [257])
    (u := [721, -762, 408])
    (v := [237, -457, 267, -102])
    (by decide +kernel) (by norm_num) (fun p _ hp => by
      fin_cases hp
      exact exists_simpleRoot_of_certificate (g := [184, 28]) (h := [176, 226, 1])
        (a := [187, 87, 88]) (b := [148, 235]) (by decide +kernel))

/-- The saddle polynomial of `6₂` has a simple root modulo every prime. -/
theorem exists_simpleRoot_saddle_sixTwo (p : ℕ) (_ : Fact p.Prime) :
    ∃ r : AlgebraicClosure (ZMod p), aeval r (relPolynomial SixTwo.saddleData.root.rel) = 0 ∧
      aeval r (derivative (relPolynomial SixTwo.saddleData.root.rel)) ≠ 0 :=
  exists_simpleRoot_relPolynomial (rel := SixTwo.saddleData.root.rel) (by decide +kernel) (d := [1777])
    (u := [673, 3526, -2275, -3030])
    (v := [1225, -135, -1190, 455, 606])
    (by decide +kernel) (by norm_num) (fun p _ hp => by
      fin_cases hp
      exact exists_simpleRoot_of_certificate (g := [1636]) (h := [857, 611, 332, 141, 1])
        (a := [1601, 894, 5, 731]) (b := [920]) (by decide +kernel))

/-- The saddle polynomial of `6₃` has a simple root modulo every prime. -/
theorem exists_simpleRoot_saddle_sixThree (p : ℕ) (_ : Fact p.Prime) :
    ∃ r : AlgebraicClosure (ZMod p), aeval r (relPolynomial SixThree.saddleData.root.rel) = 0 ∧
      aeval r (derivative (relPolynomial SixThree.saddleData.root.rel)) ≠ 0 :=
  exists_simpleRoot_relPolynomial (rel := SixThree.saddleData.root.rel) (by decide +kernel) (d := [11, 31])
    (u := [641, -552, 209, 300, -300])
    (v := [150, -167, 74, 11, -75, 50])
    (by decide +kernel) (by norm_num) (fun p _ hp => by
      fin_cases hp
      · exact exists_simpleRoot_of_certificate (g := [9, 5, 0, 0]) (h := [5, 8, 1])
          (a := [2, 0, 6, 7, 8]) (b := [3, 9, 1, 6]) (by decide +kernel)
      · exact exists_simpleRoot_of_certificate (g := [24]) (h := [22, 30, 8, 2, 4, 1])
          (a := [15, 15, 10, 5, 8]) (b := [9]) (by decide +kernel))

/-- The saddle polynomial of `7₃` has a simple root modulo every prime. -/
theorem exists_simpleRoot_saddle_sevenThree (p : ℕ) (_ : Fact p.Prime) :
    ∃ r : AlgebraicClosure (ZMod p), aeval r (relPolynomial SevenThree.saddleData.root.rel) = 0 ∧
      aeval r (derivative (relPolynomial SevenThree.saddleData.root.rel)) ≠ 0 :=
  exists_simpleRoot_relPolynomial (rel := SevenThree.saddleData.root.rel) (by decide +kernel) (d := [78301])
    (u := [94509, 90724, 72545, 170908, 80724])
    (v := [8104, -41043, -23928, -10485, -30727, -13454])
    (by decide +kernel) (by norm_num) (fun p _ hp => by
      fin_cases hp
      exact exists_simpleRoot_of_certificate (g := [40010, 23632, 32676, 61648]) (h := [42544, 16654, 1])
        (a := [73928, 56097, 60331, 74729, 60607]) (b := [19502, 37347, 74519, 2949]) (by decide +kernel))

/-- The saddle polynomial of `7₄` has a simple root modulo every prime. -/
theorem exists_simpleRoot_saddle_sevenFour (p : ℕ) (_ : Fact p.Prime) :
    ∃ r : AlgebraicClosure (ZMod p), aeval r (relPolynomial SevenFour.saddleData.root.rel) = 0 ∧
      aeval r (derivative (relPolynomial SevenFour.saddleData.root.rel)) ≠ 0 :=
  exists_simpleRoot_relPolynomial (rel := SevenFour.saddleData.root.rel) (by decide +kernel) (d := [59])
    (u := [-35, 24])
    (v := [11, 9, -8])
    (by decide +kernel) (by norm_num) (fun p _ hp => by
      fin_cases hp
      exact exists_simpleRoot_of_certificate (g := [41]) (h := [46, 19, 1])
        (a := [45, 14]) (b := [15]) (by decide +kernel))

/-- The saddle polynomial of `7₅` has a simple root modulo every prime. -/
theorem exists_simpleRoot_saddle_sevenFive (p : ℕ) (_ : Fact p.Prime) :
    ∃ r : AlgebraicClosure (ZMod p), aeval r (relPolynomial SevenFive.saddleData.root.rel) = 0 ∧
      aeval r (derivative (relPolynomial SevenFive.saddleData.root.rel)) ≠ 0 :=
  exists_simpleRoot_relPolynomial (rel := SevenFive.saddleData.root.rel) (by decide +kernel) (d := [443, 10589])
    (u := [84561008, -437980486, 915845562, -1396272788, 975169431, -82868730, -98383728])
    (v := [17850387, -72194938, 185872963, -277748260, 289676089, -158840343, 11895837, 12297966])
    (by decide +kernel) (by norm_num) (fun p _ hp => by
      fin_cases hp
      · exact exists_simpleRoot_of_certificate (g := [369]) (h := [6, 6, 120, 127, 62, 222, 75, 1])
          (a := [192, 309, 394, 23, 215, 388, 213]) (b := [361]) (by decide +kernel)
      · exact exists_simpleRoot_of_certificate (g := [150]) (h := [4165, 2796, 2805, 4923, 6038, 1160, 10440, 1])
          (a := [5311, 4009, 3115, 2521, 10208, 9041, 8194]) (b := [1623]) (by decide +kernel))

/-- The saddle polynomial of `7₆` has a simple root modulo every prime. -/
theorem exists_simpleRoot_saddle_sevenSix (p : ℕ) (_ : Fact p.Prime) :
    ∃ r : AlgebraicClosure (ZMod p), aeval r (relPolynomial SevenSix.saddleData.root.rel) = 0 ∧
      aeval r (derivative (relPolynomial SevenSix.saddleData.root.rel)) ≠ 0 :=
  exists_simpleRoot_relPolynomial (rel := SevenSix.saddleData.root.rel) (by decide +kernel) (d := [139, 649787])
    (u := [-3276699029, 7752845216, -19808215813, 25345087210, -31152610648, 22117291760, -18882707683, 5017292370])
    (v := [-796594659, 2028531697, -3377372514, 5469666587, -5651665611, 5438341636, -3361543715, 2407788037, -557476930])
    (by decide +kernel) (by norm_num) (fun p _ hp => by
      fin_cases hp
      · exact exists_simpleRoot_of_certificate (g := [114]) (h := [89, 59, 125, 99, 38, 62, 92, 20, 1])
          (a := [10, 77, 69, 10, 40, 91, 102, 26]) (b := [28]) (by decide +kernel)
      · exact exists_simpleRoot_of_certificate (g := [479228]) (h := [34623, 406409, 238306, 73000, 396161, 639503, 505066, 170554, 1])
          (a := [88349, 517917, 217642, 347751, 293557, 522280, 615252, 622416]) (b := [364034]) (by decide +kernel))

/-- The saddle polynomial of `7₇` has a simple root modulo every prime. -/
theorem exists_simpleRoot_saddle_sevenSeven (p : ℕ) (_ : Fact p.Prime) :
    ∃ r : AlgebraicClosure (ZMod p), aeval r (relPolynomial SevenSeven.saddleData.root.rel) = 0 ∧
      aeval r (derivative (relPolynomial SevenSeven.saddleData.root.rel)) ≠ 0 :=
  exists_simpleRoot_relPolynomial (rel := SevenSeven.saddleData.root.rel) (by decide +kernel) (d := [257])
    (u := [100, 192, 48])
    (v := [-19, -10, -42, -12])
    (by decide +kernel) (by norm_num) (fun p _ hp => by
      fin_cases hp
      exact exists_simpleRoot_of_certificate (g := [136, 9]) (h := [223, 246, 1])
        (a := [254, 209, 236]) (b := [35, 198]) (by decide +kernel))

end VolumeConjecture.ModularityAux

end
