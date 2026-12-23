import Canon.Skein.CharacterVariety.SLn
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped MatrixGroups

namespace Skein.SLnWidening

/-- The matrix `g = [[1, 1], [1, 0]]` of determinant `1` over `𝔽₂`, an element of `SL_2(𝔽₂)`
(of order `3`). -/
def gOrderThree : SL(2, ZMod 2) :=
  ⟨!![1, 1; 1, 0], by rw [Matrix.det_fin_two_of]; decide⟩

/-- The point `χ_ρ ∈ X_2(SL_2(𝔽₂))` of the identity representation `ρ = id : SL_2(𝔽₂) → SL_2(𝔽₂)`
takes the value `tr [[1, 1], [1, 0]] = 1` on the trace function of `g = [[1, 1], [1, 0]]`.
Catalogue: qt-def-character-variety-of-a-group-as-an-affine-algebraic-set. -/
theorem mk_id_characterTrace :
    SLnCharacterPoints.mk (MonoidHom.id (SL(2, ZMod 2)))
      (characterTrace (ZMod 2) 2 (SL(2, ZMod 2)) gOrderThree) = 1 := by
  have key : SLnCharacterPoints.mk (MonoidHom.id (SL(2, ZMod 2)))
      (characterTrace (ZMod 2) 2 (SL(2, ZMod 2)) gOrderThree) =
      (gOrderThree : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace := by
    change SLRepRing.lift (MonoidHom.id (SL(2, ZMod 2)))
      (universalRep (ZMod 2) 2 (SL(2, ZMod 2)) gOrderThree :
        Matrix (Fin 2) (Fin 2) (SLRepRing (ZMod 2) 2 (SL(2, ZMod 2)))).trace = _
    rw [AddMonoidHom.map_trace]
    congr 1
    ext i j
    exact MvPolynomial.aeval_X (R := ZMod 2)
      (fun y : SL(2, ZMod 2) × Fin 2 × Fin 2 =>
        (MonoidHom.id (SL(2, ZMod 2)) y.1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) y.2.1 y.2.2)
      (gOrderThree, i, j)
  rw [key]
  change (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace = 1
  rw [Matrix.trace_fin_two_of]
  decide

/-- The point of the trivial representation `1 : SL_2(𝔽₂) → SL_2(𝔽₂)` takes the value
`tr 1 = 2 = 0` on the trace function of `g = [[1, 1], [1, 0]]`.
Catalogue: qt-def-character-variety-of-a-group-as-an-affine-algebraic-set. -/
theorem mk_one_characterTrace :
    SLnCharacterPoints.mk (1 : SL(2, ZMod 2) →* SL(2, ZMod 2))
      (characterTrace (ZMod 2) 2 (SL(2, ZMod 2)) gOrderThree) = 0 := by
  have key : SLnCharacterPoints.mk (1 : SL(2, ZMod 2) →* SL(2, ZMod 2))
      (characterTrace (ZMod 2) 2 (SL(2, ZMod 2)) gOrderThree) =
      ((1 : SL(2, ZMod 2) →* SL(2, ZMod 2)) gOrderThree :
        Matrix (Fin 2) (Fin 2) (ZMod 2)).trace := by
    change SLRepRing.lift (1 : SL(2, ZMod 2) →* SL(2, ZMod 2))
      (universalRep (ZMod 2) 2 (SL(2, ZMod 2)) gOrderThree :
        Matrix (Fin 2) (Fin 2) (SLRepRing (ZMod 2) 2 (SL(2, ZMod 2)))).trace = _
    rw [AddMonoidHom.map_trace]
    congr 1
    ext i j
    exact MvPolynomial.aeval_X (R := ZMod 2)
      (fun y : SL(2, ZMod 2) × Fin 2 × Fin 2 =>
        ((1 : SL(2, ZMod 2) →* SL(2, ZMod 2)) y.1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) y.2.1 y.2.2)
      (gOrderThree, i, j)
  rw [key, MonoidHom.one_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one,
    Fintype.card_fin]
  decide

/-- Over `𝔽₂` the set `X_2(SL_2(𝔽₂))` has two distinct points: that of the identity
representation and that of the trivial one (they part on the trace function of
`[[1, 1], [1, 0]]`). So `X_n(G)` at this ring is not a degenerate one-point set.
Catalogue: qt-def-character-variety-of-a-group-as-an-affine-algebraic-set. -/
theorem mk_id_ne_mk_one :
    SLnCharacterPoints.mk (MonoidHom.id (SL(2, ZMod 2))) ≠
      SLnCharacterPoints.mk (1 : SL(2, ZMod 2) →* SL(2, ZMod 2)) := by
  intro h
  have h1 := congrArg (fun χ : SLnCharacterPoints (ZMod 2) 2 (SL(2, ZMod 2)) =>
    χ (characterTrace (ZMod 2) 2 (SL(2, ZMod 2)) gOrderThree)) h
  simp only [mk_id_characterTrace, mk_one_characterTrace] at h1
  exact one_ne_zero h1

/-- The source's hypothesis on the ring fails at `R = 𝔽₂`, first half: `𝔽₂` is not
algebraically closed (an algebraically closed field is infinite; `𝔽₂` is finite).
Catalogue: qt-def-character-variety-of-a-group-as-an-affine-algebraic-set. -/
theorem not_isAlgClosed_zmod_two : ¬ IsAlgClosed (ZMod 2) := by
  intro h
  exact not_finite (ZMod 2)

/-- The source's hypothesis on the ring fails at `R = 𝔽₂`, second half: `𝔽₂` is not of
characteristic `0` (the natural numbers `2` and `0` have the same image in it).
Catalogue: qt-def-character-variety-of-a-group-as-an-affine-algebraic-set. -/
theorem not_charZero_zmod_two : ¬ CharZero (ZMod 2) := by
  intro h
  have h2 : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := by decide
  exact absurd (CharZero.cast_injective h2) (by decide)

end Skein.SLnWidening
