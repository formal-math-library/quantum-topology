/-
Tests for the Lie algebra of a purely even Lie superalgebra.
-/
import Canon.Published3.Lie.PurelyEven
import Canon.Lemmas.Links3.Lie.OfLie
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for purely even Lie superalgebras

* A Lie algebra, seen as a Lie superalgebra with odd part zero, gives the same Lie algebra back
  (`lieRing_ofLie`), for instance `gl(2)` with `[E₀₁, E₁₀] = E₀₀ - E₁₁`.
* The graded ideals are the ideals of the Lie algebra, and a purely even Lie superalgebra is simple
  exactly when its Lie algebra is simple.
* Both hypotheses are needed: the bracket of a Lie superalgebra with an odd element `q` and
  `[q, q] ≠ 0`, and that of a purely even one over a field with two elements, can belong to no Lie
  ring.
-/

namespace Published3.PurelyEvenSanity

open PurelyEven

/-! ### Lie algebras -/

section Lie

variable {R L : Type*} [CommRing R] [Invertible (2 : R)]

/-- The Lie ring of a Lie algebra, seen as a purely even Lie superalgebra, is the given one. -/
theorem lieRing_ofLie [inst : LieRing L] [LieAlgebra R L] :
    lieRing (ofLie R L) (ofLie_part_one R L) = inst :=
  rfl

/-- The structure of a Lie algebra, seen as a purely even Lie superalgebra, is the given one. -/
theorem lieAlgebra_ofLie [LieRing L] [inst : LieAlgebra R L] :
    lieAlgebra (ofLie R L) (ofLie_part_one R L) = inst :=
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Value: in `gl(2)`, seen as a purely even Lie superalgebra, `[E₀₁, E₁₀] = E₀₀ - E₁₁`. -/
theorem lie_gl_two :
    (lieRing (ofLie R (Matrix (Fin 2) (Fin 2) R)) (ofLie_part_one _ _)).bracket
      !![0, 1; 0, 0] !![0, 0; 1, 0] = !![1, 0; 0, -1] := by
  change !![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0] = !![1, 0; 0, (-1 : R)]
  simp

end Lie

/-! ### Ideals -/

section Ideal

variable {R L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L} (hg : g.part 1 = ⊥)

/-- The graded ideals of a purely even Lie superalgebra are the ideals of its Lie algebra. -/
theorem isIdeal_iff (I : Submodule R L) :
    letI := lieRing g hg
    letI := lieAlgebra g hg
    g.IsIdeal I ↔ ∃ J : LieIdeal R L, J.toSubmodule = I := by
  let := lieRing g hg
  let := lieAlgebra g hg
  constructor
  · intro h
    exact ⟨{ I with lie_mem := fun {x y} hy => h.2 x y hy }, rfl⟩
  · rintro ⟨J, rfl⟩
    refine ⟨fun x hx => Submodule.mem_sup_left ⟨hx, mem_part_zero hg x⟩, fun x y hy => ?_⟩
    exact J.lie_mem hy

/-- A purely even Lie superalgebra is simple exactly when its Lie algebra is. -/
theorem isSimple_iff :
    letI := lieRing g hg
    letI := lieAlgebra g hg
    g.IsSimple ↔ LieAlgebra.IsSimple R L := by
  let := lieRing g hg
  let := lieAlgebra g hg
  constructor
  · rintro ⟨⟨x, y, hxy⟩, h⟩
    refine ⟨fun J => ?_, fun hJ => hxy (hJ.trivial x y)⟩
    exact (h _ ((isIdeal_iff hg _).2 ⟨J, rfl⟩)).imp (LieSubmodule.toSubmodule_eq_bot J).1
      (LieSubmodule.toSubmodule_eq_top J).1
  · intro h
    refine ⟨?_, fun I hI => ?_⟩
    · by_contra hc
      push Not at hc
      exact h.non_abelian ⟨hc⟩
    · obtain ⟨J, rfl⟩ := (isIdeal_iff hg I).1 hI
      exact (h.eq_bot_or_eq_top J).imp (LieSubmodule.toSubmodule_eq_bot J).2
        (LieSubmodule.toSubmodule_eq_top J).2

end Ideal

/-! ### The hypotheses -/

/-- The Lie superalgebra with an even element `p` and an odd element `q`, and with `[q, q] = p` the
only nonzero bracket. -/
def oneOne : LieSuperalgebraB ℚ (ℚ × ℚ) where
  part i := if i = 0 then Submodule.prod ⊤ ⊥ else Submodule.prod ⊥ ⊤
  isCompl := by
    refine ⟨Submodule.disjoint_def.2 fun x h0 h1 => ?_,
      codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
    · exact Prod.ext (by simpa using h1) (by simpa using h0)
    · exact Submodule.mem_sup.2 ⟨(x.1, 0), by simp, (0, x.2), by simp, by simp⟩
  bracket := LinearMap.mk₂ ℚ (fun x y => (x.2 * y.2, 0)) (by simp [add_mul]) (by simp [mul_assoc])
    (by simp [mul_add]) (by simp [mul_left_comm])
  bracket_mem i j x y hx hy := by
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;> simp_all [CharTwo.add_self_eq_zero]
  bracket_skew i j x y hx hy := by
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;> simp_all [ZMod.val_one, mul_comm]
  jacobi i j k x y z _ _ _ := by
    simp

/-- With odd elements the bracket need not be alternating, so it is that of no Lie ring. -/
theorem oneOne_bracket_self : oneOne.bracket (0, 1) (0, 1) ≠ 0 := by
  simp [oneOne]

/-- A purely even Lie superalgebra over the field with two elements, in which `[x, x]` is not always
zero. -/
def charTwo : LieSuperalgebraB (ZMod 2) (ZMod 2 × ZMod 2) where
  part i := if i = 0 then ⊤ else ⊥
  isCompl := by simpa using isCompl_top_bot
  bracket := LinearMap.mk₂ (ZMod 2) (fun x y => (x.2 * y.2, 0)) (by simp [add_mul])
    (by simp [mul_assoc]) (by simp [mul_add]) (by simp [mul_left_comm])
  bracket_mem i j x y hx hy := by
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;> simp_all
  bracket_skew i j x y _ _ := by
    simp [show (-1 : ZMod 2) = 1 from rfl, ZModModule.neg_eq_self, mul_comm]
  jacobi i j k x y z _ _ _ := by
    simp

/-- Where `2` is not invertible, the bracket of a purely even Lie superalgebra need not be
alternating. -/
theorem charTwo_bracket_self : charTwo.part 1 = ⊥ ∧ charTwo.bracket (0, 1) (0, 1) ≠ 0 := by
  simp [charTwo]

end Published3.PurelyEvenSanity
