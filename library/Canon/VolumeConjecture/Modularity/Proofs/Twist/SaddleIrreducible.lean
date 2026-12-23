/-
The fields of the saddles of the small knots have the degree of their relations.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Saddle
import Canon.VolumeConjecture.Modularity.Proofs.Knots.FiveTwo
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SixOne
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Irreducibility of the saddle polynomials

The relation of a root of the certificates is a monic polynomial with integral coefficients.  When
it has no monic divisor of at most half its degree modulo a prime, which is checked by dividing by
each of the finitely many candidates, it is irreducible over `ℚ`, so it is the minimal polynomial
of the root.

## Main definitions

* `VolumeConjecture.ModularityAux.relPolynomial`: the polynomial of a relation.
* `VolumeConjecture.ModularityAux.hasNoSmallDivisor`: the test modulo a prime.

## Main results

* `VolumeConjecture.ModularityAux.irreducible_relPolynomial`: the criterion.
* `VolumeConjecture.ModularityAux.minpoly_eq_relPolynomial`: the minimal polynomial of the root.
* `VolumeConjecture.ModularityAux.irreducible_saddle_sixTwo` and the like for the other knots.
-/

noncomputable section

open Polynomial
open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

variable {R : Type*} [CommRing R]

/-- The polynomial with a given list of coefficients, from degree zero up. -/
def listPolynomial (l : List R) : R[X] :=
  l.foldr (fun a q => C a + X * q) 0

/-- The monic polynomial of a relation `u ^ d = ∑ i, c i u ^ i`. -/
def relPolynomial (rel : List ℤ) : ℤ[X] :=
  X ^ rel.length - listPolynomial rel

/-- One step of the division by the monic polynomial with lower coefficients `g`. -/
def remStep (g : List R) (a : R) (r : List R) : List R :=
  List.zipWith (fun s b => s - r.getLastD 0 * b) (a :: r.dropLast) g

/-- The remainder of the division of `f` by the monic polynomial with lower coefficients `g`. -/
def remList (g f : List R) : List R :=
  f.foldr (remStep g) (List.replicate g.length 0)

/-- The lists of residues of a given length. -/
def residueLists (p : ℕ) : ℕ → List (List (ZMod p))
  | 0 => [[]]
  | d + 1 => (residueLists p d).flatMap fun l => (List.range p).map fun t : ℕ => (t : ZMod p) :: l

/-- No monic polynomial of positive degree at most half of that of the relation divides its
polynomial modulo `p`. -/
def hasNoSmallDivisor (p : ℕ) (rel : List ℤ) : Bool :=
  (List.range (rel.length / 2)).all fun d =>
    (residueLists p (d + 1)).all fun g =>
      (remList g ((rel.map fun c : ℤ => -(c : ZMod p)) ++ [1])).any fun s => s != 0

@[simp] theorem listPolynomial_nil : listPolynomial ([] : List R) = 0 := rfl

@[simp] theorem listPolynomial_cons (a : R) (l : List R) :
    listPolynomial (a :: l) = C a + X * listPolynomial l := rfl

theorem listPolynomial_append (l m : List R) :
    listPolynomial (l ++ m) = listPolynomial l + X ^ l.length * listPolynomial m := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, pow_succ]; ring

theorem degree_listPolynomial_lt (l : List R) : (listPolynomial l).degree < (l.length : ℕ) := by
  refine (Polynomial.degree_lt_iff_coeff_zero _ _).2 ?_
  induction l with
  | nil => simp
  | cons a l ih =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at hm; omega⟩
    simp only [listPolynomial_cons, coeff_add, coeff_X_mul, coeff_C_succ, zero_add]
    exact ih k (by simp at hm; omega)

theorem map_listPolynomial {S : Type*} [CommRing S] (φ : R →+* S) (l : List R) :
    (listPolynomial l).map φ = listPolynomial (l.map φ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem coeff_listPolynomial (l : List R) (i : ℕ) :
    (listPolynomial l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => rcases i with - | i <;> simp [ih]

/-- A list of residues is among those that are searched. -/
theorem mem_residueLists (p : ℕ) [NeZero p] (l : List (ZMod p)) :
    l ∈ residueLists p l.length := by
  induction l with
  | nil => simp [residueLists]
  | cons a l ih =>
    simp only [List.length_cons, residueLists, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨l, ih, a.val, a.val_lt, by simp⟩

theorem length_remList (g f : List R) : (remList g f).length = g.length := by
  induction f with
  | nil => simp [remList]
  | cons a f ih =>
    have ih' : (f.foldr (remStep g) (List.replicate g.length 0)).length = g.length := ih
    simp [remList, remStep, ih']
    omega

/-- The value of a combination of two lists of one length. -/
theorem listPolynomial_zipWith (c : R) : ∀ u g : List R, u.length = g.length →
    listPolynomial (List.zipWith (fun s b => s - c * b) u g) =
      listPolynomial u - C c * listPolynomial g
  | [], [], _ => by simp
  | a :: u, b :: g, h => by
    simp [listPolynomial_zipWith c u g (by simpa using h)]
    ring

/-- A step of the division is `a + X r` modulo the divisor. -/
theorem listPolynomial_remStep {g r : List R} (a : R) (hr : r.length = g.length) (hg : g ≠ []) :
    listPolynomial (remStep g a r) =
      C a + X * listPolynomial r - C (r.getLastD 0) * (X ^ g.length + listPolynomial g) := by
  rcases List.eq_nil_or_concat r with rfl | ⟨q, t, rfl⟩
  · simp at hr; exact absurd (List.length_eq_zero_iff.1 hr.symm) hg
  have hq : q.length + 1 = g.length := by simpa using hr
  rw [List.concat_eq_append] at *
  rw [remStep, List.dropLast_concat, listPolynomial_zipWith _ _ _ (by simpa using hq)]
  simp [listPolynomial_append, ← hq, pow_succ]
  ring

/-- The remainder is congruent to the polynomial. -/
theorem dvd_listPolynomial_remList_sub {g : List R} (hg : g ≠ []) (f : List R) :
    X ^ g.length + listPolynomial g ∣ listPolynomial (remList g f) - listPolynomial f := by
  induction f with
  | nil =>
    have h0 : ∀ n, listPolynomial (List.replicate n (0 : R)) = 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    simp [remList, h0]
  | cons a f ih =>
    obtain ⟨q, hq⟩ := ih
    show _ ∣ listPolynomial (remStep g a (remList g f)) - _
    rw [listPolynomial_remStep a (length_remList g f) hg, listPolynomial_cons]
    exact ⟨X * q - C ((remList g f).getLastD 0), by linear_combination (X : R[X]) * hq⟩

theorem map_relPolynomial {S : Type*} [CommRing S] (φ : ℤ →+* S) (rel : List ℤ) :
    (relPolynomial rel).map φ = listPolynomial ((rel.map fun c : ℤ => -(c : S)) ++ [1]) := by
  have hneg : ∀ l : List ℤ, listPolynomial (l.map fun c : ℤ => -(c : S)) =
      -listPolynomial (l.map φ) := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, eq_intCast φ a]; ring
  rw [relPolynomial, Polynomial.map_sub, Polynomial.map_pow, map_X, map_listPolynomial,
    listPolynomial_append, hneg, List.length_map]
  simp; ring

theorem monic_relPolynomial (rel : List ℤ) : (relPolynomial rel).Monic :=
  monic_X_pow_sub (degree_listPolynomial_lt rel)

theorem natDegree_relPolynomial (rel : List ℤ) : (relPolynomial rel).natDegree = rel.length := by
  rcases eq_or_ne rel [] with rfl | h
  · simp [relPolynomial]
  rw [relPolynomial, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  rcases eq_or_ne (listPolynomial rel) 0 with h0 | h0
  · simp [h0, List.length_pos_iff.2 h]
  · exact (natDegree_lt_iff_degree_lt h0).2 (degree_listPolynomial_lt rel)

/-- The test modulo a prime gives irreducibility over `ℚ`. -/
theorem irreducible_relPolynomial (p : ℕ) [Fact p.Prime] {rel : List ℤ} (hne : rel ≠ [])
    (h : hasNoSmallDivisor p rel = true) :
    Irreducible ((relPolynomial rel).map (Int.castRingHom ℚ)) := by
  have hm := monic_relPolynomial rel
  refine (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).1 ?_
  refine Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _ hm ?_
  have hm' := hm.map (Int.castRingHom (ZMod p))
  have hd : ((relPolynomial rel).map (Int.castRingHom (ZMod p))).natDegree = rel.length := by
    rw [hm.natDegree_map, natDegree_relPolynomial]
  have h1 : (relPolynomial rel).map (Int.castRingHom (ZMod p)) ≠ 1 := fun e => by
    rw [e, natDegree_one] at hd
    exact hne (List.length_eq_zero_iff.1 hd.symm)
  rw [hm'.irreducible_iff_lt_natDegree_lt h1, hd]
  intro q hq hdeg hdvd
  rw [Finset.mem_Ioc] at hdeg
  set g : List (ZMod p) := (List.range q.natDegree).map q.coeff with hgdef
  have hlen : g.length = q.natDegree := by simp [hgdef]
  have hg : g ≠ [] := fun e => by rw [e] at hlen; simp at hlen; omega
  have hq' : X ^ g.length + listPolynomial g = q := by
    ext i
    rw [coeff_add, coeff_X_pow, coeff_listPolynomial, hlen]
    rcases lt_trichotomy i q.natDegree with hi | rfl | hi
    · simp [hgdef, hi, hi.ne]
    · simp [hgdef, hq.coeff_natDegree]
    · simp [hgdef, hi.ne', hi.le, coeff_eq_zero_of_natDegree_lt hi]
  have hrem := dvd_listPolynomial_remList_sub hg ((rel.map fun c : ℤ => -(c : ZMod p)) ++ [1])
  rw [hq', ← map_relPolynomial (Int.castRingHom (ZMod p)), dvd_sub_left hdvd] at hrem
  have hzero : listPolynomial (remList g ((rel.map fun c : ℤ => -(c : ZMod p)) ++ [1])) = 0 := by
    refine eq_zero_of_dvd_of_degree_lt hrem ((degree_listPolynomial_lt _).trans_eq ?_)
    rw [length_remList, hlen, degree_eq_natDegree hq.ne_zero]
  rw [hasNoSmallDivisor, List.all_eq_true] at h
  have hh := h (q.natDegree - 1) (List.mem_range.2 (by omega))
  rw [List.all_eq_true, show q.natDegree - 1 + 1 = g.length by omega] at hh
  obtain ⟨s, hs, hs0⟩ := List.any_eq_true.1 (hh g (mem_residueLists p g))
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
  refine (bne_iff_ne.1 hs0) ?_
  have hc := congrArg (fun P => coeff P i) hzero
  simpa [coeff_listPolynomial, hi] using hc

/-- The value of the polynomial of a list is that of the list. -/
theorem aeval_listPolynomial {u : ℂ} :
    ∀ p : List ℤ, aeval u (listPolynomial p) = coeffValue u p
  | [] => by simp
  | a :: p => by simp [aeval_listPolynomial p]

/-- The root satisfies the polynomial of its relation. -/
theorem aeval_relPolynomial {D : RootData} {u : ℂ} (h : D.IsRoot u) :
    aeval u ((relPolynomial D.rel).map (Int.castRingHom ℚ)) = 0 := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap, relPolynomial, map_sub, map_pow, aeval_X,
    aeval_listPolynomial, h.rel_eq, sub_self]

/-- The minimal polynomial of the root. -/
theorem minpoly_eq_relPolynomial {D : RootData} {u : ℂ} (h : D.IsRoot u)
    (hirr : Irreducible ((relPolynomial D.rel).map (Int.castRingHom ℚ))) :
    minpoly ℚ u = (relPolynomial D.rel).map (Int.castRingHom ℚ) :=
  (minpoly.eq_of_irreducible_of_monic hirr (aeval_relPolynomial h)
    ((monic_relPolynomial D.rel).map _)).symm

/-- The saddle polynomial of `5₂` is irreducible. -/
theorem irreducible_saddle_fiveTwo :
    Irreducible ((relPolynomial FiveTwo.saddleRoot.rel).map (Int.castRingHom ℚ)) :=
  irreducible_relPolynomial 2 (by decide +kernel) (by decide +kernel)

/-- The saddle polynomial of `6₁` is irreducible. -/
theorem irreducible_saddle_sixOne :
    Irreducible ((relPolynomial SixOne.saddleRoot.rel).map (Int.castRingHom ℚ)) :=
  irreducible_relPolynomial 3 (by decide +kernel) (by decide +kernel)

/-- The saddle polynomial of `6₂` is irreducible. -/
theorem irreducible_saddle_sixTwo :
    Irreducible ((relPolynomial SixTwo.saddleData.root.rel).map (Int.castRingHom ℚ)) :=
  irreducible_relPolynomial 2 (by decide +kernel) (by decide +kernel)

/-- The saddle polynomial of `6₃` is irreducible. -/
theorem irreducible_saddle_sixThree :
    Irreducible ((relPolynomial SixThree.saddleData.root.rel).map (Int.castRingHom ℚ)) :=
  irreducible_relPolynomial 2 (by decide +kernel) (by decide +kernel)

/-- The saddle polynomial of `7₃` is irreducible. -/
theorem irreducible_saddle_sevenThree :
    Irreducible ((relPolynomial SevenThree.saddleData.root.rel).map (Int.castRingHom ℚ)) :=
  irreducible_relPolynomial 2 (by decide +kernel) (by decide +kernel)

/-- The saddle polynomial of `7₄` is irreducible. -/
theorem irreducible_saddle_sevenFour :
    Irreducible ((relPolynomial SevenFour.saddleData.root.rel).map (Int.castRingHom ℚ)) :=
  irreducible_relPolynomial 3 (by decide +kernel) (by decide +kernel)

/-- The saddle polynomial of `7₅` is irreducible. -/
theorem irreducible_saddle_sevenFive :
    Irreducible ((relPolynomial SevenFive.saddleData.root.rel).map (Int.castRingHom ℚ)) :=
  irreducible_relPolynomial 3 (by decide +kernel) (by decide +kernel)

/-- The saddle polynomial of `7₆` is irreducible. -/
theorem irreducible_saddle_sevenSix :
    Irreducible ((relPolynomial SevenSix.saddleData.root.rel).map (Int.castRingHom ℚ)) :=
  irreducible_relPolynomial 2 (by decide +kernel) (by decide +kernel)

/-- The saddle polynomial of `7₇` is irreducible. -/
theorem irreducible_saddle_sevenSeven :
    Irreducible ((relPolynomial SevenSeven.saddleData.root.rel).map (Int.castRingHom ℚ)) :=
  irreducible_relPolynomial 3 (by decide +kernel) (by decide +kernel)

end VolumeConjecture.ModularityAux
