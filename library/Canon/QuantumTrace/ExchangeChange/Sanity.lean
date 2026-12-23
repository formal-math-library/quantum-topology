import Canon.QuantumTrace.ExchangeChange
import Canon.QuantumTrace.HiattChange.Sanity

/-!
# Tests for the Chekhov–Fock coordinate change of a diagonal exchange

`Skein.IsDiagonalExchangeCoordinateChange` is tested as follows.  A diagonal exchange in the
square of two different faces has exactly one coordinate change, and this isomorphism is a
coordinate change of Hiatt between the two triangulations.  When the four sides of the square
are distinct edges it takes the values of Bonahon and Wong on their normal form of the balanced
monomials.  On the unit square without its corners, cut by one diagonal and by the other, three
values are computed.  Nothing is a coordinate change from a triangulation to itself, nor at an
edge whose two sides lie in one face, nor, on two disjoint squares, toward a triangulation that
has the side labels of the exchange but sits in the wrong square.
-/

namespace Skein.DiagonalExchangeCoordinateChangeSanity

open QuantumTorus

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq F]
  [DecidableEq E]

/-! ### Existence, uniqueness and the link with the coordinate changes of Hiatt -/

/-- A diagonal exchange in the square of two different faces has exactly one coordinate
change, when there are finitely many edges. -/
theorem existsUnique_isDiagonalExchangeCoordinateChange [Finite E] (ω : ℂˣ)
    (T T' : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hne : f₁ ≠ f₂) :
    ∃! θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side,
      IsDiagonalExchangeCoordinateChange ω T T' f₁ k₁ f₂ k₂ θ := by
  obtain ⟨θ, hθ, -⟩ :=
    HiattChangeSanity.exists_isHiattChange_of_isDiagonalExchange ω T T' f₁ k₁ f₂ k₂ h hne
  exact ⟨θ, ⟨h, hθ⟩, fun θ' hθ' =>
    HiattFlipSanity.eq_of_isHiattFlip ω T.side T'.side f₁ k₁ f₂ k₂ θ' θ hθ'.2 hθ⟩

/-- The coordinate change of a diagonal exchange is a coordinate change of Hiatt from the new
triangulation to the old one: the one of a chain with a single step. -/
theorem isHiattChange_of_isDiagonalExchangeCoordinateChange (ω : ℂˣ)
    (T T' : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side)
    (h : IsDiagonalExchangeCoordinateChange ω T T' f₁ k₁ f₂ k₂ θ) : IsHiattChange ω T T' θ :=
  IsHiattChange.exchange T T' f₁ k₁ f₂ k₂ θ h.1 h.2

/-- The data of a coordinate change of a diagonal exchange: the two faces are different, they
share the exchanged edge, and the sides of the faces of `T'` are those of
`Surface.flipSide`. -/
theorem side_eq_of_isDiagonalExchangeCoordinateChange (ω : ℂˣ)
    (T T' : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side)
    (h : IsDiagonalExchangeCoordinateChange ω T T' f₁ k₁ f₂ k₂ θ) :
    f₁ ≠ f₂ ∧ T.side f₁ k₁ = T.side f₂ k₂ ∧
      T'.side = Surface.flipSide T.side f₁ k₁ f₂ k₂ :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ### The values of Bonahon and Wong -/

/-- **The values on the normal form.** Let the faces of `T` in the square be `(e₁, e₂, e₅)` and
`(e₁, e₄, e₃)`, read counterclockwise from the old diagonal `e₁`, so that the sides of the
square are `e₂, e₃, e₄, e₅` in clockwise order, and let these four sides be distinct edges.
Write `Z' e` and `Z e` for the generators of the edge `e` after and before the exchange.  The
coordinate change sends
`(Z' e₁ Z' e₂ Z' e₄) ^ n₁ (Z' e₂ Z' e₃) ^ n₂ (Z' e₄ Z' e₅) ^ n₃ (Z' e₂ ^ 2) ^ n₄ (Z' e₄ ^ 2) ^ n₅`
times a monomial `B'` in the edges away from the square to
`(ω ^ 4 Z e₁ Z e₂ Z e₄ + (Z e₁)⁻¹ Z e₂ Z e₄) ^ n₁ (ω Z e₁ Z e₂ Z e₃) ^ n₂ (ω Z e₁ Z e₄ Z e₅) ^ n₃
(Z e₂ ^ 2 + ω ^ 4 Z e₁ ^ 2 Z e₂ ^ 2) ^ n₄ (Z e₄ ^ 2 + ω ^ 4 Z e₁ ^ 2 Z e₄ ^ 2) ^ n₅` times the
monomial `B` with the exponent of `B'`. -/
theorem isDiagonalExchangeCoordinateChange_bonahonWong (ω : ℂˣ)
    (T T' : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side)
    (h : IsDiagonalExchangeCoordinateChange ω T T' f₁ k₁ f₂ k₂ θ)
    (e₁ e₂ e₃ e₄ e₅ : E) (h₁ : (fun i => T.side f₁ (k₁ + i)) = ![e₁, e₂, e₅])
    (h₂ : (fun i => T.side f₂ (k₂ + i)) = ![e₁, e₄, e₃]) (hne : [e₂, e₃, e₄, e₅].Nodup)
    (Z' : E → QuantumTorus.FractionField ℂ ω (Surface.edgeForm T'.side))
    (hZ' : Z' = HiattFlipSanity.genFrac ω T'.side)
    (Z : E → QuantumTorus.FractionField ℂ ω (Surface.edgeForm T.side))
    (hZ : Z = HiattFlipSanity.genFrac ω T.side)
    (n₁ n₂ n₃ n₄ n₅ : ℤ) (B : E → ℤ) (hB : ∀ e ∈ [e₁, e₂, e₃, e₄, e₅], B e = 0)
    (x : ChekhovFock.balancedFraction ω T'.side)
    (hx : (x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm T'.side)) =
      (Z' e₁ * Z' e₂ * Z' e₄) ^ n₁ * (Z' e₂ * Z' e₃) ^ n₂ * (Z' e₄ * Z' e₅) ^ n₃ *
        (Z' e₂ ^ 2) ^ n₄ * (Z' e₄ ^ 2) ^ n₅ * HiattFlipSanity.mono ω T'.side B) :
    (θ x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm T.side)) =
      (((ω ^ 4 : ℂˣ) : ℂ) • (Z e₁ * Z e₂ * Z e₄) + (Z e₁)⁻¹ * Z e₂ * Z e₄) ^ n₁ *
        ((ω : ℂ) • (Z e₁ * Z e₂ * Z e₃)) ^ n₂ * ((ω : ℂ) • (Z e₁ * Z e₄ * Z e₅)) ^ n₃ *
        (Z e₂ ^ 2 + ((ω ^ 4 : ℂˣ) : ℂ) • (Z e₁ ^ 2 * Z e₂ ^ 2)) ^ n₄ *
        (Z e₄ ^ 2 + ((ω ^ 4 : ℂˣ) : ℂ) • (Z e₁ ^ 2 * Z e₄ ^ 2)) ^ n₅ *
        HiattFlipSanity.mono ω T.side B := by
  have hi : ∀ f k, T.side f k = T.side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂) := by
    intro f k hfk
    rcases T.side_le_two (f, k) (f₁, k₁) (f₂, k₂) hfk h.1.2.1 with h1 | h1 | h1
    · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    · exact absurd (congrArg Prod.fst h1) h.2.1
    · exact Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  exact HiattFlipSanity.isHiattFlip_bonahonWong ω T.side T'.side f₁ k₁ f₂ k₂ θ h.2 hi e₁ e₂ e₃
    e₄ e₅ h₁ h₂ hne Z' hZ' Z hZ n₁ n₂ n₃ n₄ n₅ B hB x hx

/-! ### What is not a coordinate change of a diagonal exchange -/

/-- A triangulation is not its own diagonal exchange in a square: nothing is a coordinate change
of a diagonal exchange from a triangulation to itself. -/
theorem not_isDiagonalExchangeCoordinateChange_self (ω : ℂˣ)
    (T : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (θ : ChekhovFock.balancedFraction ω T.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side) :
    ¬ IsDiagonalExchangeCoordinateChange ω T T f₁ k₁ f₂ k₂ θ := fun h =>
  Surface.IdealTriangulationMovesSanity.not_isDiagonalExchange_self_of_ne T h.2.1 h.1

/-- There is no coordinate change at an edge whose two sides lie in the same face: there the
diagonal exchange does nothing, and no square is formed. -/
theorem not_isDiagonalExchangeCoordinateChange_same_face (ω : ℂˣ)
    (T T' : Surface.IdealTriangulation S F E) (f : F) (k₁ k₂ : Fin 3)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side) :
    ¬ IsDiagonalExchangeCoordinateChange ω T T' f k₁ f k₂ θ := fun h => h.2.1 rfl

end

section Components

open Surface.IdealTriangulation

/-- The side labels of a diagonal exchange are not enough.  On two disjoint squares, let `T'`
have the side labels of the diagonal exchange in the first square, with its faces placed in
the other square.  No isomorphism is the coordinate change of a diagonal exchange from the two
squares to `T'`: the edge `1` of `T'` is not the edge `1` of the two squares. -/
theorem not_isDiagonalExchangeCoordinateChange_twoSquares_swap (ω : ℂˣ)
    (θ : ChekhovFock.balancedFraction ω twoSquaresSwap.side ≃ₐ[ℂ]
      ChekhovFock.balancedFraction ω twoSquares.side) :
    ¬ IsDiagonalExchangeCoordinateChange ω twoSquares twoSquaresSwap 0 2 1 0 θ := by
  intro h
  have hedge : twoSquaresSwap.edgeSet 1 = twoSquares.edgeSet 1 := h.1.2.2.2.1 1 (by decide)
  have hp : twoSquaresSwap.faceMap 1 ⟨Surface.sideAt 2 (1 / 2),
      Surface.sideAt_mem 2 (by norm_num) (by norm_num)⟩ ∈
      twoSquaresSwap.edgeSet (twoSquaresSwap.side 1 2) :=
    twoSquaresSwap.faceMap_mem_edgeSet (Surface.sideAt_add_two 2 (1 / 2))
  have hs : twoSquaresSwap.side 1 2 = 1 := by decide
  rw [hs, hedge] at hp
  obtain ⟨f, k, x, hfk, -, hx⟩ := hp
  have h0 : ∀ (f : Fin 4) (k : Fin 3), twoSquares.side f k = 1 →
      (![0, 0, 1, 1] : Fin 4 → Fin 2) f = 0 := by
    decide
  have h1 := congrArg twoSquaresIndex hx
  rw [twoSquaresSwap_faceMap, twoSquaresIndex_faceMap, twoSquaresIndex_faceMap, h0 f k hfk] at h1
  revert h1
  decide

end Components

/-! ### A real coordinate change -/

section Square

open Surface.IdealTriangulation HiattChangeSanity

/-- A real coordinate change of a diagonal exchange.  The unit square without its corners is cut
by the diagonal labelled `0` into two faces with sides `1, 2, 0` and `0, 3, 4`, and the diagonal
exchange replaces this diagonal by the other one.  The coordinate change exists.  With `X 0`
the square of the generator of the old diagonal and `q = ω ^ 4`, it sends the square of the
generator of the new diagonal to the inverse of `X 0`, the square of the generator of the side
`1` to `(1 + q X 0)` times itself, and the Weyl ordered monomial of the three edges `0, 1, 2`
to the Weyl ordered monomial of the edges `1, 2`. -/
theorem exists_isDiagonalExchangeCoordinateChange_square (ω : ℂˣ) :
    ∃ θ : ChekhovFock.balancedFraction ω squareFlip.side ≃ₐ[ℂ]
        ChekhovFock.balancedFraction ω square.side,
      IsDiagonalExchangeCoordinateChange ω square squareFlip 0 2 1 0 θ ∧
      MapsMono θ (2 • Pi.single 0 1) (mono ω square (2 • Pi.single 0 1))⁻¹ ∧
      MapsMono θ (2 • Pi.single 1 1)
        ((1 + ((ω ^ 4 : ℂˣ) : ℂ) • mono ω square (2 • Pi.single 0 1)) *
          mono ω square (2 • Pi.single 1 1)) ∧
      MapsMono θ (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1)
        (mono ω square (Pi.single 1 1 + Pi.single 2 1)) := by
  have hex : square.IsDiagonalExchange squareFlip 0 2 1 0 :=
    Surface.IdealTriangulationMovesSanity.isDiagonalExchange_square.1
  obtain ⟨θ, ⟨-, hflip⟩, -⟩ :=
    existsUnique_isDiagonalExchangeCoordinateChange ω square squareFlip 0 2 1 0 hex (by decide)
  have hmem : ∀ k : Fin 5 → ℤ, Even (k 2 + k 3 + k 0) ∧ Even (k 0 + k 4 + k 1) →
      mono (R := ℂ) ω squareFlip k ∈ ChekhovFock.balancedFraction ω squareFlip.side := by
    intro k hk
    refine ChekhovFock.toFractionField_mem_balancedFraction ω squareFlip.side
      (ChekhovFock.monomial_mem_balanced ω squareFlip.side ?_)
    intro f
    rw [squareFlip_side]
    fin_cases f
    · exact hk.1
    · exact hk.2
  refine ⟨θ, ⟨hex, hflip⟩, ⟨⟨_, hmem _ (by decide)⟩, rfl, ?_⟩, ⟨⟨_, hmem _ (by decide)⟩, rfl, ?_⟩,
    ⟨⟨_, hmem _ (by decide)⟩, rfl, ?_⟩⟩
  · rw [square_value ω θ hflip _ (by decide) _ rfl 0 (-(2 • Pi.single 0 1)) (by decide)
      (by decide), HiattFlipSanity.flipFactor_zero, one_mul]
    exact (ChekhovFock.inv_toFractionField_monomial ω square.side _).symm
  · rw [square_value ω θ hflip _ (by decide) _ rfl 1 (2 • Pi.single 1 1) (by decide)
      (by decide), HiattFlipSanity.flipFactor_one]
    rfl
  · rw [square_value ω θ hflip _ (by decide) _ rfl 0 (Pi.single 1 1 + Pi.single 2 1) (by decide)
      (by decide), HiattFlipSanity.flipFactor_zero, one_mul]
    rfl

end Square

end Skein.DiagonalExchangeCoordinateChangeSanity
