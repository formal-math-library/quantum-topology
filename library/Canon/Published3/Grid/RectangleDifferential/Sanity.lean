import Canon.Lemmas.Grid.Complex
import Canon.Lemmas.Grid.DifferentialSq
import Canon.Published3.Grid.HatDifferential
import Canon.Published3.Grid.InfinityComplex
import Canon.Published3.Grid.RectangleDifferential
import Mathlib.Tactic

/-!
# Tests for the grid complex with values in the place of the variables

* With the variables themselves it is the grid complex; in general it arises from the grid complex
  by a change of rings, and its differential has square zero.
* The hat complex and the complex `CFK^∞` are the cases of one variable put to zero and of
  invertible variables.
* With one in the place of all variables it does not depend on the grid diagram.
* The differential is computed for a diagram of the unknot with grid number two, and on two states
  for grid number three.
-/

namespace Published3.RectangleDifferentialSanity

open Equiv Published3.Grid

variable {n : ℕ} {R R' : Type*} [CommRing R] [Algebra (ZMod 2) R] [CommRing R']
  [Algebra (ZMod 2) R']

/-- Property. The empty rectangles are counted with the values at the `O`s in them. -/
theorem rectangleDifferential_single (G : Grid.Diagram n) (u : Fin n → R) (x : Grid.State n) :
    rectangleDifferential G u (Finsupp.single x 1) =
      ∑ r : Grid.EmptyRectB n with r.src = x,
        Finsupp.single r.tgt (∏ i with r.rect.chain (i, G.O i) = 1, u i) := by
  rw [rectangleDifferential, Finsupp.linearCombination_single, one_smul,
    G.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide), Grid.Diagram.differential,
    Finsupp.linearCombination_single, one_smul, Finsupp.mapRange_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finsupp.mapRange_single]
  congr 1
  simp only [Units.val_one, Int.cast_one, one_mul, map_prod, map_pow, MvPolynomial.aeval_X,
    Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Grid.RectB.chain]
  split_ifs <;> simp_all

/-- Property. For the variables themselves it is the differential of the grid complex. -/
theorem rectangleDifferential_X (G : Grid.Diagram n) :
    rectangleDifferential G (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2)) =
      G.gridDifferential (ZMod 2) fun _ => 1 := by
  refine Finsupp.lhom_ext fun x p => ?_
  rw [← Finsupp.smul_single_one x p, map_smul, map_smul, rectangleDifferential,
    Finsupp.linearCombination_single, one_smul]
  congr 1
  ext1 y
  rw [Finsupp.mapRange_apply, MvPolynomial.aeval_X_left, AlgHom.id_apply]

/-- Property. A homomorphism of rings changes the values. -/
theorem rectangleDifferential_map (G : Grid.Diagram n) (u : Fin n → R) (f : R →ₐ[ZMod 2] R')
    (v : Grid.State n →₀ R) :
    rectangleDifferential G (f ∘ u) (v.mapRange f (map_zero f)) =
      (rectangleDifferential G u v).mapRange f (map_zero f) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapRange_add (map_add f), map_add, ha, hb, map_add,
      Finsupp.mapRange_add (map_add f)]
  | single x a =>
    rw [Finsupp.mapRange_single, ← Finsupp.smul_single_one x (f a), ← Finsupp.smul_single_one x a,
      map_smul, map_smul, rectangleDifferential_single, rectangleDifferential_single,
      Finset.smul_sum, Finset.smul_sum, Finsupp.mapRange_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Finsupp.smul_single]

/-- Property. The differential has square zero. -/
theorem sq_zero (G : Grid.Diagram n) (u : Fin n → R) :
    rectangleDifferential G u ∘ₗ rectangleDifferential G u = 0 := by
  refine Finsupp.lhom_ext fun x a => ?_
  have h := rectangleDifferential_map G MvPolynomial.X
    (MvPolynomial.aeval u : MvPolynomial (Fin n) (ZMod 2) →ₐ[ZMod 2] R)
  rw [show (MvPolynomial.aeval u : MvPolynomial (Fin n) (ZMod 2) →ₐ[ZMod 2] R) ∘ MvPolynomial.X = u
    from funext fun i => MvPolynomial.aeval_X u i] at h
  have h1 := h (Finsupp.single x 1)
  have h2 := LinearMap.congr_fun (G.differential_comp_differential_of_two_eq_zero (ZMod 2)
    (by decide) fun _ => 1) (Finsupp.single x 1)
  rw [← G.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide), ← rectangleDifferential_X,
    LinearMap.comp_apply] at h2
  rw [Finsupp.mapRange_single, map_one] at h1
  rw [← Finsupp.smul_single_one x a, map_smul, LinearMap.comp_apply, h1, h, h2]
  simp

/-- A chain of the grid complex is a multiple of a variable if its coefficients are. -/
theorem mem_varMultiples_iff (i : Fin n) (c : Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)) :
    c ∈ Grid.Diagram.IsHatTau.varMultiples n i ↔
      c.mapRange (Ideal.Quotient.mk (Ideal.span {MvPolynomial.X i})) (map_zero _) = 0 := by
  simp only [Finsupp.ext_iff, Finsupp.mapRange_apply, Finsupp.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, rfl⟩ x
    exact dvd_mul_right _ _
  · intro h
    choose b hb using h
    refine ⟨∑ x ∈ c.support, Finsupp.single x (b x), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hb x]
    exact Finsupp.smul_single _ _ _

/-- Property. The hat grid complex is the case of the variables with one of them put to zero. -/
theorem hatDifferential_mk_eq_iff (G : Grid.Diagram n) (i : Fin n)
    (v w : Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)) :
    hatDifferential G i (Submodule.Quotient.mk v) = Submodule.Quotient.mk w ↔
      rectangleDifferential G
        (fun j => Ideal.Quotient.mk (Ideal.span {MvPolynomial.X i}) (MvPolynomial.X j))
        (v.mapRange (Ideal.Quotient.mk _) (map_zero _)) =
          w.mapRange (Ideal.Quotient.mk _) (map_zero _) := by
  have h := rectangleDifferential_map G MvPolynomial.X (Ideal.Quotient.mkₐ (ZMod 2)
    (Ideal.span {(MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))})) v
  rw [rectangleDifferential_X, G.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide)] at h
  refine Iff.trans ?_ (Eq.congr_left h.symm)
  change Submodule.Quotient.mk (G.differential (ZMod 2) (fun _ => 1) v) = _ ↔ _
  rw [Submodule.Quotient.eq, mem_varMultiples_iff, Finsupp.mapRange_sub (map_sub _), sub_eq_zero]
  rfl

/-- Property. The complex `CFK^∞` is the case of the invertible variables of Laurent polynomials. -/
theorem exists_infinityDifferential (G : Grid.Diagram n) :
    ∃ φ : (Grid.State n × (Fin n → ℤ) →₀ ZMod 2) ≃+
        (Grid.State n →₀ AddMonoidAlgebra (ZMod 2) (Fin n → ℤ)),
      (∀ x m, φ (Finsupp.single (x, m) 1) = Finsupp.single x (.single m 1)) ∧
      ∀ v, φ (infinityDifferential G v) =
        rectangleDifferential G (fun i => .single (Pi.single i 1) 1) (φ v) := by
  let φ : (Grid.State n × (Fin n → ℤ) →₀ ZMod 2) ≃+
      (Grid.State n →₀ AddMonoidAlgebra (ZMod 2) (Fin n → ℤ)) :=
    Finsupp.curryAddEquiv.trans (Finsupp.mapRange.addEquiv AddMonoidAlgebra.coeffAddEquiv.symm)
  have h : ∀ x m a, φ (Finsupp.single (x, m) a) = Finsupp.single x (.single m a) := by
    intro x m a
    simp [φ]
  refine ⟨φ, fun x m => h x m 1, fun v => ?_⟩
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single g a =>
    obtain ⟨x, m⟩ := g
    rw [h, ← Finsupp.smul_single_one x, map_smul, rectangleDifferential_single,
      infinityDifferential, Finsupp.linearCombination_single, Finset.smul_sum, Finset.smul_sum,
      map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, h, Finsupp.smul_single, smul_eq_mul]
    rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single, Finset.prod_const_one,
      mul_one]
    congr 3
    ext j
    rw [Finset.sum_apply, Finset.sum_pi_single, Grid.RectB.chain]
    split_ifs <;> simp_all [Grid.RectB.chain]

/-- Property. With one in the place of all variables the decorations play no role: all empty
rectangles are counted. -/
theorem rectangleDifferential_one (G : Grid.Diagram n) (x : Grid.State n) :
    rectangleDifferential G (1 : Fin n → R) (Finsupp.single x 1) =
      ∑ r : Grid.EmptyRectB n with r.src = x, Finsupp.single r.tgt 1 := by
  simp [rectangleDifferential_single]

/-- Value. For the diagram of the unknot with grid number two whose `O`s lie on the diagonal, both
rectangles that start at the diagonal state contain an `O`, and the other two contain none. -/
theorem unknot (u : Fin 2 → R) :
    rectangleDifferential ⟨1, swap 0 1, by decide⟩ u (Finsupp.single 1 1) =
        Finsupp.single (swap 0 1) (u 0 + u 1) ∧
      rectangleDifferential ⟨1, swap 0 1, by decide⟩ u (Finsupp.single (swap 0 1) 1) = 0 := by
  constructor
  · have h : ∀ r : Grid.EmptyRectB 2, r.src = 1 → r.tgt = swap 0 1 ∧
        (Finset.univ.filter fun i => r.rect.chain (i, i) = 1) = {r.rect.left} := by decide +kernel
    have h1 : ∀ i, (Finset.univ.filter fun r : Grid.EmptyRectB 2 => r.src = 1 ∧
        r.rect.left = i).card = 1 := by decide +kernel
    rw [rectangleDifferential_single, Finset.sum_congr rfl fun r hr => by
      rw [(h r (Finset.mem_filter.1 hr).2).1,
        show (Finset.univ.filter fun i => r.rect.chain (i, (1 : Perm (Fin 2)) i) = 1) = _ from
          (h r (Finset.mem_filter.1 hr).2).2, Finset.prod_singleton],
      ← Finset.sum_fiberwise _ fun r : Grid.EmptyRectB 2 => r.rect.left, Fin.sum_univ_two,
      Finsupp.single_add]
    congr 1 <;>
    · rw [Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2], Finset.sum_const,
        Finset.filter_filter, h1, one_smul]
  · have h : ∀ r : Grid.EmptyRectB 2, r.src = swap 0 1 → r.tgt = 1 ∧
        (Finset.univ.filter fun i => r.rect.chain (i, i) = 1) = ∅ := by decide +kernel
    have h1 : (Finset.univ.filter fun r : Grid.EmptyRectB 2 => r.src = swap 0 1).card = 2 := by
      decide +kernel
    have h2 : (2 : R) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) R) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 by decide,
        map_zero]
    rw [rectangleDifferential_single, Finset.sum_congr rfl fun r hr => by
      rw [(h r (Finset.mem_filter.1 hr).2).1,
        show (Finset.univ.filter fun i => r.rect.chain (i, (1 : Perm (Fin 2)) i) = 1) = _ from
          (h r (Finset.mem_filter.1 hr).2).2, Finset.prod_empty],
      Finset.sum_const, h1, Finsupp.smul_single, nsmul_one, Nat.cast_ofNat, h2, Finsupp.single_zero]

/-- Value. For grid number three and one in the place of all variables the diagonal state is sent to
the sum of the three transpositions, and the antidiagonal state to zero. -/
theorem three (G : Grid.Diagram 3) :
    rectangleDifferential G (1 : Fin 3 → ZMod 2) (Finsupp.single 1 1) =
        Finsupp.single (swap 0 1) 1 + Finsupp.single (swap 1 2) 1 + Finsupp.single (swap 0 2) 1 ∧
      rectangleDifferential G (1 : Fin 3 → ZMod 2) (Finsupp.single (swap 0 2) 1) = 0 := by
  have h (x y : Grid.State 3) :
      rectangleDifferential G (1 : Fin 3 → ZMod 2) (Finsupp.single x 1) y =
        ((Finset.univ.filter fun r : Grid.EmptyRectB 3 => r.src = x ∧ r.tgt = y).card :
          ZMod 2) := by
    rw [rectangleDifferential_one, Finsupp.finsetSum_apply, ← Finset.filter_filter,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  constructor
  · ext y
    rw [h]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    revert y
    decide +kernel
  · ext y
    rw [h, Finsupp.zero_apply]
    revert y
    decide +kernel

end Published3.RectangleDifferentialSanity
