import Canon.Skein.CharacterVariety.RepresentationIdeal
import Canon.Skein.CharacterVariety.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Tests for the relations of the coordinate ring of the representation variety

The ideal `Skein.slRepIdeal R n G` is the set of polynomial identities between the matrix entries
of all representations `G → SL_n(S)`; the ring `Skein.SLRepRing R n G` with the classes of the
entries is the universal pair of the source, which is unique up to a compatible isomorphism. For the
trivial group, in rank one and in rank zero the ring is `R`; for the group of order two in rank two
it is bigger.
-/

namespace Skein.RepresentationIdealSanity

open MvPolynomial Matrix
open scoped MatrixGroups

universe u v w

section General

variable {R : Type u} [CommRing R] {n : ℕ} {G : Type v} [Group G]

/-- The classes of the entries multiply as matrices do: the class of `x (gh, i, j)` is the
`(i, j)` entry of the product of the matrices of `g` and `h`. -/
theorem mk_X_mul (g h : G) (i j : Fin n) :
    Ideal.Quotient.mk (slRepIdeal R n G) (X (g * h, i, j)) =
      ∑ k, Ideal.Quotient.mk (slRepIdeal R n G) (X (g, i, k)) *
        Ideal.Quotient.mk (slRepIdeal R n G) (X (h, k, j)) :=
  congrFun (congrFun (congrArg Subtype.val (map_mul (universalRep R n G) g h)) i) j

/-- The matrix of the classes of the entries of `g` has determinant one. -/
theorem det_mk_X (g : G) :
    (Matrix.of fun i j => Ideal.Quotient.mk (slRepIdeal R n G) (X (g, i, j))).det = 1 :=
  (universalRep R n G g).2

/-- The matrix of the unit of the group is the identity matrix. -/
theorem mk_X_one (i j : Fin n) :
    Ideal.Quotient.mk (slRepIdeal R n G) (X ((1 : G), i, j)) = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (congrArg Subtype.val (map_one (universalRep R n G))) i) j
  rw [SpecialLinearGroup.coe_one, Matrix.one_apply] at h
  exact h

/-- A polynomial of the ideal vanishes on the entries of every representation. -/
theorem aeval_eq_zero_of_mem {S : Type w} [CommRing S] [Algebra R S] (ρ : G →* SL(n, S))
    {p : MvPolynomial (G × Fin n × Fin n) R} (hp : p ∈ slRepIdeal R n G) :
    aeval (fun x : G × Fin n × Fin n => (ρ x.1 : Matrix (Fin n) (Fin n) S) x.2.1 x.2.2) p = 0 := by
  have h : SLRepRing.lift ρ (Ideal.Quotient.mk (slRepIdeal R n G) p) =
      aeval (fun x : G × Fin n × Fin n => (ρ x.1 : Matrix (Fin n) (Fin n) S) x.2.1 x.2.2) p := rfl
  rw [← h, Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]

/-- The ideal is exactly the set of polynomial identities that hold between the entries of all
representations of `G` by matrices of determinant one over commutative `R`-algebras. -/
theorem mem_slRepIdeal_iff (p : MvPolynomial (G × Fin n × Fin n) R) :
    p ∈ slRepIdeal R n G ↔
      ∀ (S : Type (max u v)) [CommRing S] [Algebra R S] (ρ : G →* SL(n, S)),
        aeval (fun x : G × Fin n × Fin n => (ρ x.1 : Matrix (Fin n) (Fin n) S) x.2.1 x.2.2) p =
          0 := by
  refine ⟨fun hp S _ _ ρ => aeval_eq_zero_of_mem ρ hp, fun h => ?_⟩
  have h1 := h (SLRepRing R n G) (universalRep R n G)
  have h2 : aeval (fun x : G × Fin n × Fin n =>
      (universalRep R n G x.1 : Matrix (Fin n) (Fin n) (SLRepRing R n G)) x.2.1 x.2.2) =
        Ideal.Quotient.mkₐ R (slRepIdeal R n G) :=
    MvPolynomial.algHom_ext fun x => by
      rw [aeval_X]
      rfl
  rw [h2] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.1 h1

/-- The universal property of the source: for a representation `ρ` of `G` over a commutative
`R`-algebra `S` exactly one algebra map from the ring to `S` carries the classes of the entries to
the entries of `ρ`. -/
theorem existsUnique_algHom {S : Type w} [CommRing S] [Algebra R S] (ρ : G →* SL(n, S)) :
    ∃! f : SLRepRing R n G →ₐ[R] S, ∀ g i j,
      f (Ideal.Quotient.mk (slRepIdeal R n G) (X (g, i, j))) =
        (ρ g : Matrix (Fin n) (Fin n) S) i j := by
  refine ⟨SLRepRing.lift ρ, fun g i j => ?_, fun f hf => ?_⟩
  · exact aeval_X (R := R)
      (fun y : G × Fin n × Fin n => (ρ y.1 : Matrix (Fin n) (Fin n) S) y.2.1 y.2.2) (g, i, j)
  · refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun x => ?_)
    exact (hf x.1 x.2.1 x.2.2).trans (aeval_X (R := R)
      (fun y : G × Fin n × Fin n => (ρ y.1 : Matrix (Fin n) (Fin n) S) y.2.1 y.2.2) x).symm

/-- The pair is determined up to isomorphism: an algebra `A` with a representation `j` that has
the universal property is isomorphic to the ring by an isomorphism carrying the classes of the
entries to the entries of `j`. -/
theorem exists_algEquiv_of_universal {A : Type (max u v)} [CommRing A] [Algebra R A]
    (j : G →* SL(n, A))
    (hj : ∀ (S : Type (max u v)) [CommRing S] [Algebra R S] (ρ : G →* SL(n, S)),
      ∃! f : A →ₐ[R] S, ∀ g a b,
        f ((j g : Matrix (Fin n) (Fin n) A) a b) = (ρ g : Matrix (Fin n) (Fin n) S) a b) :
    ∃ e : SLRepRing R n G ≃ₐ[R] A, ∀ g a b,
      e (Ideal.Quotient.mk (slRepIdeal R n G) (X (g, a, b))) =
        (j g : Matrix (Fin n) (Fin n) A) a b := by
  obtain ⟨f, hf, -⟩ := existsUnique_algHom (R := R) j
  obtain ⟨f', hf', -⟩ := hj (SLRepRing R n G) (universalRep R n G)
  have h1 : f'.comp f = AlgHom.id R (SLRepRing R n G) := by
    obtain ⟨t, -, ht⟩ := existsUnique_algHom (R := R) (universalRep R n G)
    rw [ht (f'.comp f) fun g a b => by rw [AlgHom.comp_apply, hf, hf'],
      ht (AlgHom.id R _) fun g a b => rfl]
  have h2 : f.comp f' = AlgHom.id R A := by
    obtain ⟨t, -, ht⟩ := hj A j
    rw [ht (f.comp f') fun g a b => by
        rw [AlgHom.comp_apply, hf']
        exact hf g a b,
      ht (AlgHom.id R A) fun g a b => rfl]
  exact ⟨AlgEquiv.ofAlgHom f f' h2 h1, hf⟩

/-- Where every matrix of classes is the identity matrix, the ring is `R`. -/
theorem algebraMap_bijective_of_forall_mk_X
    (h : ∀ (g : G) (i j : Fin n),
      Ideal.Quotient.mk (slRepIdeal R n G) (X (g, i, j)) = if i = j then 1 else 0) :
    Function.Bijective (algebraMap R (SLRepRing R n G)) := by
  have hid : (Algebra.ofId R (SLRepRing R n G)).comp (SLRepRing.lift 1) = AlgHom.id R _ := by
    obtain ⟨t, -, ht⟩ := existsUnique_algHom (R := R) (universalRep R n G)
    rw [ht ((Algebra.ofId R (SLRepRing R n G)).comp (SLRepRing.lift 1)) fun g i j => by
        rw [AlgHom.comp_apply]
        have h1 : SLRepRing.lift (1 : G →* SL(n, R))
            (Ideal.Quotient.mk (slRepIdeal R n G) (X (g, i, j))) = if i = j then 1 else 0 := by
          have h2 := aeval_X (R := R) (fun y : G × Fin n × Fin n =>
            ((1 : G →* SL(n, R)) y.1 : Matrix (Fin n) (Fin n) R) y.2.1 y.2.2) (g, i, j)
          rw [MonoidHom.one_apply, SpecialLinearGroup.coe_one, Matrix.one_apply] at h2
          exact h2
        rw [h1]
        change _ = Ideal.Quotient.mk (slRepIdeal R n G) (X (g, i, j))
        rw [h g i j]
        split_ifs <;> simp,
      ht (AlgHom.id R _) fun g i j => rfl]
  refine ⟨fun a b hab => ?_, fun x => ⟨SLRepRing.lift 1 x, DFunLike.congr_fun hid x⟩⟩
  simpa using congrArg (SLRepRing.lift (R := R) (n := n) (1 : G →* SL(n, R))) hab

/-- For the trivial group the ring is `R`: its only representation is the trivial one. -/
theorem algebraMap_bijective_punit : Function.Bijective (algebraMap R (SLRepRing R n PUnit)) :=
  algebraMap_bijective_of_forall_mk_X fun _ i j => mk_X_one i j

/-- In rank one the ring is `R` for every group: a one by one matrix of determinant one is the
identity. -/
theorem algebraMap_bijective_rank_one : Function.Bijective (algebraMap R (SLRepRing R 1 G)) :=
  algebraMap_bijective_of_forall_mk_X fun g i j => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h := det_mk_X (R := R) (n := 1) g
    rw [Matrix.det_unique] at h
    simpa using h

/-- In rank zero, outside the positive ranks of the source, the ring is `R`: there are no
entries. -/
theorem algebraMap_bijective_rank_zero : Function.Bijective (algebraMap R (SLRepRing R 0 G)) :=
  algebraMap_bijective_of_forall_mk_X fun _ i _ => i.elim0

end General

section Examples

/-- In rank one the entry of the trivial group is `1` in the ring. -/
theorem mk_X_punit_one :
    Ideal.Quotient.mk (slRepIdeal ℤ 1 PUnit) (X (PUnit.unit, 0, 0)) = 1 :=
  (mk_X_one (R := ℤ) (n := 1) (G := PUnit) 0 0).trans (if_pos rfl)

/-- Over `ℤ/4` the ring of the trivial group in rank one has four elements: it is `ℤ/4`, which is
not reduced. -/
theorem natCard_slRepRing_zmod_four : Nat.card (SLRepRing (ZMod 4) 1 PUnit) = 4 := by
  rw [← Nat.card_eq_of_bijective _
    (algebraMap_bijective_punit (R := ZMod 4) (n := 1)), Nat.card_eq_fintype_card, ZMod.card]

/-- The upper unipotent matrix of `SL₂(ℤ)`. -/
def upper : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The lower unipotent matrix of `SL₂(ℤ)`. -/
def lower : SL(2, ℤ) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- The polynomials of the ideal of `SL₂(ℤ)` vanish on the entries of the matrices themselves. -/
theorem aeval_eq_zero_of_mem_sl2 :
    ∀ p ∈ slRepIdeal ℤ 2 SL(2, ℤ),
      aeval (fun x : SL(2, ℤ) × Fin 2 × Fin 2 => (x.1 : Matrix (Fin 2) (Fin 2) ℤ) x.2.1 x.2.2) p =
        0 :=
  fun _ hp => aeval_eq_zero_of_mem (MonoidHom.id SL(2, ℤ)) hp

/-- The class of the corner entry of the product of the two unipotent matrices is computed from
the classes of their entries by the rule for the product of matrices, in this order. -/
theorem mk_X_upper_mul_lower :
    Ideal.Quotient.mk (slRepIdeal ℤ 2 SL(2, ℤ)) (X (upper * lower, 0, 0)) =
      ∑ k, Ideal.Quotient.mk (slRepIdeal ℤ 2 SL(2, ℤ)) (X (upper, 0, k)) *
        Ideal.Quotient.mk (slRepIdeal ℤ 2 SL(2, ℤ)) (X (lower, k, 0)) :=
  mk_X_mul upper lower 0 0

/-- The representation of the group of order two `{1, -1}` by the matrices `1` and `-1`. -/
def signRep : ℤˣ →* SL(2, ℤ) :=
  MonoidHom.mk' (fun u => ⟨Matrix.diagonal fun _ => (u : ℤ), by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp⟩)
    fun u u' => Subtype.ext (by
      change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
      rw [Matrix.diagonal_mul_diagonal]
      simp)

/-- For the group of order two in rank two the ring is bigger than `ℤ`: the trivial representation
and the representation by `-1` give two different points of it. -/
theorem not_surjective_algebraMap_units :
    ¬ Function.Surjective (algebraMap ℤ (SLRepRing ℤ 2 ℤˣ)) := by
  intro hs
  obtain ⟨c, hc⟩ := hs (Ideal.Quotient.mk (slRepIdeal ℤ 2 ℤˣ) (X (-1, 0, 0)))
  obtain ⟨f, hf, -⟩ := existsUnique_algHom (R := ℤ) (1 : ℤˣ →* SL(2, ℤ))
  obtain ⟨f', hf', -⟩ := existsUnique_algHom (R := ℤ) signRep
  have h1 := hf (-1) 0 0
  have h2 := hf' (-1) 0 0
  rw [← hc, AlgHom.commutes] at h1 h2
  rw [h1] at h2
  have h3 : (signRep (-1) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -1 := by
    change Matrix.diagonal (fun _ => (((-1 : ℤˣ) : ℤ))) 0 0 = -1
    simp
  rw [h3] at h2
  simp at h2

end Examples

end Skein.RepresentationIdealSanity
