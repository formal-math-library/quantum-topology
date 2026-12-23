import Canon.QuantumTrace.CoordinateChange
import Canon.QuantumTrace.HiattChange.Sanity

/-!
# Tests for the Chekhov–Fock coordinate changes

`Skein.IsChekhovFockCoordinateChange` is tested on the three requirements which single out the
family of coordinate changes: coordinate changes compose, a re-indexing has a coordinate change
with the expected values on the Weyl ordered monomials, and so has a diagonal exchange, with
the values of `Skein.ChekhovFock.IsHiattFlip`.  The identity is the coordinate change from a
triangulation to itself.  A real example is computed on the unit square without its corners,
cut by one diagonal and by the other.  Coordinate changes never mix the edges of two components
of the surface; for a triangulation with one face they are re-indexings, so the automorphism
which inverts all the generators is not one; and on two disjoint squares neither an exchange
placed in the wrong square nor the exchange of the labels of the two squares is one.
-/

namespace Skein.ChekhovFockCoordinateChangeSanity

open QuantumTorus

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq F]
  [DecidableEq E]

/-! ### The three requirements -/

/-- The coordinate changes are the coordinate changes of Hiatt over the complex numbers. -/
theorem isChekhovFockCoordinateChange_iff (ω : ℂˣ) (T T' : Surface.IdealTriangulation S F E)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side) :
    IsChekhovFockCoordinateChange ω T T' θ ↔ IsHiattChange ω T T' θ :=
  Iff.rfl

/-- The identity is the coordinate change from an ideal triangulation to itself. -/
theorem isChekhovFockCoordinateChange_refl (ω : ℂˣ) (T : Surface.IdealTriangulation S F E) :
    IsChekhovFockCoordinateChange ω T T AlgEquiv.refl :=
  HiattChangeSanity.isHiattChange_refl ω T

/-- **Composition.** A coordinate change from `T'` to `T` after a coordinate change from `T''`
to `T'` is a coordinate change from `T''` to `T`. -/
theorem isChekhovFockCoordinateChange_trans (ω : ℂˣ)
    (T T' T'' : Surface.IdealTriangulation S F E)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side)
    (θ' : ChekhovFock.balancedFraction ω T''.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T'.side)
    (h : IsChekhovFockCoordinateChange ω T T' θ)
    (h' : IsChekhovFockCoordinateChange ω T' T'' θ') :
    IsChekhovFockCoordinateChange ω T T'' (θ'.trans θ) :=
  HiattChangeSanity.isHiattChange_trans ω T T' T'' θ θ' h h'

/-- **Re-indexing.** If, up to isotopy, the edge `e` of `T` is the edge `σ e` of `T'`, the faces
corresponding through `τ` with their sides counted from the side `r f`, there is a coordinate
change which sends the Weyl ordered monomial of `T'` with a balanced exponent `k` to the Weyl
ordered monomial of `T` with exponent `k ∘ σ`: the generator of the edge `σ e` goes to the
generator of the same edge of the surface. -/
theorem exists_isChekhovFockCoordinateChange_of_isIsotopic [Finite E] (ω : ℂˣ)
    (T T' : Surface.IdealTriangulation S F E) (σ : E ≃ E) (τ : F ≃ F) (r : F → Fin 3)
    (h : T.IsIsotopic T' σ) (hside : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k)) :
    ∃ θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side,
      IsChekhovFockCoordinateChange ω T T' θ ∧
        ∀ k ∈ Surface.balancedExponents T'.side,
          ∀ x : ChekhovFock.balancedFraction ω T'.side,
            (x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm T'.side)) =
                toFractionField ω (Surface.edgeForm T'.side)
                  (ChekhovFock.monomial ω T'.side k) →
              (θ x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm T.side)) =
                toFractionField ω (Surface.edgeForm T.side)
                  (ChekhovFock.monomial ω T.side (k ∘ σ)) :=
  HiattChangeSanity.exists_isHiattChange_of_isIsotopic ω T T' σ τ r h hside

/-- **Diagonal exchange.** If `T'` is the diagonal exchange of `T` in the square of two different
faces, the isomorphism with the values of Hiatt on the balanced monomials exists and is a
coordinate change. -/
theorem exists_isChekhovFockCoordinateChange_of_isDiagonalExchange [Finite E] (ω : ℂˣ)
    (T T' : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hne : f₁ ≠ f₂) :
    ∃ θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side,
      ChekhovFock.IsHiattFlip ω T.side T'.side f₁ k₁ f₂ k₂ θ ∧
        IsChekhovFockCoordinateChange ω T T' θ :=
  HiattChangeSanity.exists_isHiattChange_of_isDiagonalExchange ω T T' f₁ k₁ f₂ k₂ h hne

/-- The values of the coordinate change of a diagonal exchange.  Let `i` be the exchanged
diagonal, the side `k₁` of the face `f₁` and the side `k₂` of the face `f₂`, and let `j, k` and
`l, m` be the sides of these faces which follow it counterclockwise.  For an exponent `n`
balanced for `T'`, with `p = (n j + n l - n k - n m) / 2`, the Weyl ordered monomial of `T'` with
exponent `n` goes to the factor `F p (X i)` times the Weyl ordered monomial of `T` whose
exponent is `n k + n m - n i` at `i` and `n` elsewhere, where `X i` is the square of the
generator of `i` and `F p (X) = (1 + q X) (1 + q ^ 3 X) ⋯ (1 + q ^ (2 p - 1) X)` for `p ≥ 0`,
with `q = ω ^ 4`. -/
theorem exists_isChekhovFockCoordinateChange_exchange_value [Finite E] (ω : ℂˣ)
    (T T' : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hne : f₁ ≠ f₂) :
    ∃ θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side,
      IsChekhovFockCoordinateChange ω T T' θ ∧
        ∀ n ∈ Surface.balancedExponents T'.side,
          ∀ x : ChekhovFock.balancedFraction ω T'.side,
            (x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm T'.side)) =
                toFractionField ω (Surface.edgeForm T'.side)
                  (ChekhovFock.monomial ω T'.side n) →
              ∀ p : ℤ, (n (T.side f₁ (k₁ + 1)) + n (T.side f₂ (k₂ + 1)) -
                  n (T.side f₁ (k₁ + 2)) - n (T.side f₂ (k₂ + 2))) / 2 = p → 0 ≤ p →
                (θ x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm T.side)) =
                  ((List.range p.toNat).map fun u : ℕ =>
                      1 + (((ω ^ 4) ^ (2 * (u : ℤ) + 1) : ℂˣ) : ℂ) •
                        toFractionField ω (Surface.edgeForm T.side)
                          (ChekhovFock.monomial ω T.side (2 • Pi.single (T.side f₁ k₁) 1))).prod *
                    toFractionField ω (Surface.edgeForm T.side)
                      (ChekhovFock.monomial ω T.side (Function.update n (T.side f₁ k₁)
                        (n (T.side f₁ (k₁ + 2)) + n (T.side f₂ (k₂ + 2)) -
                          n (T.side f₁ k₁)))) := by
  obtain ⟨θ, hflip, hθ⟩ :=
    exists_isChekhovFockCoordinateChange_of_isDiagonalExchange ω T T' f₁ k₁ f₂ k₂ h hne
  refine ⟨θ, hθ, fun n hn x hx p hp hp0 => ?_⟩
  have h1 := hflip.2.2.2 n hn x hx
  have h2 : (n (T.side f₁ (k₁ + 1)) - n (T.side f₁ (k₁ + 2)) + n (T.side f₂ (k₂ + 1)) -
      n (T.side f₂ (k₂ + 2))) / 2 = p := by
    rw [← hp]
    congr 1
    ring
  rw [h2] at h1
  rw [h1, ChekhovFock.flipFactor, if_pos hp0]

/-! ### Locality and non-examples -/

/-- Coordinate changes are local.  Let `U` be an open and closed part of the surface.  If an
element of the fraction algebra of `T'` commutes with the squares of the generators of the
edges of `T'` lying in `U`, its image under a coordinate change from `T'` to `T` commutes with
the squares of the generators of the edges of `T` lying in `U`. -/
theorem commute_of_isChekhovFockCoordinateChange_of_isClopen (ω : ℂˣ)
    (T T' : Surface.IdealTriangulation S F E)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side)
    (h : IsChekhovFockCoordinateChange ω T T' θ) (U : Set S) (hU : IsClopen U)
    (x : ChekhovFock.balancedFraction ω T'.side)
    (hx : ∀ e, T'.edgeSet e ⊆ U →
      Commute (x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm T'.side))
        (toFractionField ω (Surface.edgeForm T'.side)
          (ChekhovFock.monomial ω T'.side (2 • Pi.single e 1))))
    (e : E) (he : T.edgeSet e ⊆ U) :
    Commute (θ x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm T.side))
      (toFractionField ω (Surface.edgeForm T.side)
        (ChekhovFock.monomial ω T.side (2 • Pi.single e 1))) :=
  HiattChangeSanity.commute_of_isHiattChange_of_isClopen ω T T' θ h U hU x hx e he

/-- Between ideal triangulations with one face, where no diagonal exchange is possible, every
coordinate change is a re-indexing which keeps the cyclic order of the three sides. -/
theorem exists_equiv_of_isChekhovFockCoordinateChange [Subsingleton F] (ω : ℂˣ)
    (T T' : Surface.IdealTriangulation S F E)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side)
    (h : IsChekhovFockCoordinateChange ω T T' θ) :
    ∃ (σ : E ≃ E) (r : F → Fin 3), T.IsIsotopic T' σ ∧
      (∀ f k, T'.side f (k + r f) = σ (T.side f k)) ∧
      ∀ k ∈ Surface.balancedExponents T'.side,
        ∀ x : ChekhovFock.balancedFraction ω T'.side,
          (x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm T'.side)) =
              toFractionField ω (Surface.edgeForm T'.side)
                (ChekhovFock.monomial ω T'.side k) →
            (θ x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm T.side)) =
              toFractionField ω (Surface.edgeForm T.side)
                (ChekhovFock.monomial ω T.side (k ∘ σ)) :=
  HiattChangeSanity.exists_equiv_of_isHiattChange ω T T' θ h

/-- Not every isomorphism is a coordinate change.  For an ideal triangulation with one face and
finitely many edges, the automorphism of the fraction algebra which inverts every generator
exists, and it is not a coordinate change from the triangulation to itself. -/
theorem exists_algEquiv_not_isChekhovFockCoordinateChange [Subsingleton F] [Finite E] (ω : ℂˣ)
    (T : Surface.IdealTriangulation S F E) (e : E) :
    ∃ θ : ChekhovFock.balancedFraction ω T.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side,
      (∀ k ∈ Surface.balancedExponents T.side,
        ∀ x : ChekhovFock.balancedFraction ω T.side,
          (x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm T.side)) =
              toFractionField ω (Surface.edgeForm T.side) (ChekhovFock.monomial ω T.side k) →
            (θ x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm T.side)) =
              toFractionField ω (Surface.edgeForm T.side)
                (ChekhovFock.monomial ω T.side (-k))) ∧
        ¬ IsChekhovFockCoordinateChange ω T T θ :=
  HiattChangeSanity.exists_algEquiv_not_isHiattChange ω T e

end

/-! ### Two disjoint squares -/

section Components

open Surface.IdealTriangulation

/-- The side labels of a diagonal exchange are not enough: on two disjoint squares, an
isomorphism with the values of the exchange in the first square is not a coordinate change to
the triangulation which has these side labels but whose faces sit in the other square, when
`ω ^ 8 ≠ 1`. -/
theorem exists_isHiattFlip_not_isChekhovFockCoordinateChange_twoSquares (ω : ℂˣ)
    (hω : ω ^ 8 ≠ 1) :
    ∃ θ : ChekhovFock.balancedFraction ω twoSquaresSwap.side ≃ₐ[ℂ]
        ChekhovFock.balancedFraction ω twoSquares.side,
      ChekhovFock.IsHiattFlip ω twoSquares.side twoSquaresSwap.side 0 2 1 0 θ ∧
        ¬ IsChekhovFockCoordinateChange ω twoSquares twoSquaresSwap θ :=
  (HiattChangeSanity.exists_isHiattFlip_not_isHiattChange_twoSquares ω hω).2.2.2.2

/-- A re-indexing which no isotopy realises gives no coordinate change: on two disjoint squares
the isomorphism which exchanges the labels of the two squares is not a coordinate change from
the triangulation to itself, when `ω ^ 8 ≠ 1`. -/
theorem exists_algEquiv_not_isChekhovFockCoordinateChange_twoSquares (ω : ℂˣ)
    (hω : ω ^ 8 ≠ 1) :
    ∃ θ : ChekhovFock.balancedFraction ω twoSquares.side ≃ₐ[ℂ]
        ChekhovFock.balancedFraction ω twoSquares.side,
      (∀ k ∈ Surface.balancedExponents twoSquares.side,
        ∀ x : ChekhovFock.balancedFraction ω twoSquares.side,
          (x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm twoSquares.side)) =
              toFractionField ω (Surface.edgeForm twoSquares.side)
                (ChekhovFock.monomial ω twoSquares.side k) →
            (θ x : QuantumTorus.FractionField ℂ ω (Surface.edgeForm twoSquares.side)) =
              toFractionField ω (Surface.edgeForm twoSquares.side)
                (ChekhovFock.monomial ω twoSquares.side (k ∘ twoSquaresShift))) ∧
        ¬ IsChekhovFockCoordinateChange ω twoSquares twoSquares θ :=
  (HiattChangeSanity.exists_algEquiv_not_isHiattChange_twoSquares ω hω).2

end Components

/-! ### A real coordinate change -/

section Square

open Surface.IdealTriangulation HiattChangeSanity

/-- A real coordinate change.  The unit square without its corners is cut by the diagonal
labelled `0` into two faces with sides `1, 2, 0` and `0, 3, 4`, and the diagonal exchange
replaces this diagonal by the other one.  There is a coordinate change from the second
triangulation to the first.  With `X 0` the square of the generator of the old diagonal and
`q = ω ^ 4`, it sends the square of the generator of the new diagonal to the inverse of `X 0`,
the square of the generator of the side `1` to `(1 + q X 0)` times itself, and the Weyl ordered
monomial of the three edges `0, 1, 2` to the Weyl ordered monomial of the edges `1, 2`. -/
theorem exists_isChekhovFockCoordinateChange_square (ω : ℂˣ) :
    ∃ θ : ChekhovFock.balancedFraction ω squareFlip.side ≃ₐ[ℂ]
        ChekhovFock.balancedFraction ω square.side,
      IsChekhovFockCoordinateChange ω square squareFlip θ ∧
      MapsMono θ (2 • Pi.single 0 1) (mono ω square (2 • Pi.single 0 1))⁻¹ ∧
      MapsMono θ (2 • Pi.single 1 1)
        ((1 + ((ω ^ 4 : ℂˣ) : ℂ) • mono ω square (2 • Pi.single 0 1)) *
          mono ω square (2 • Pi.single 1 1)) ∧
      MapsMono θ (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1)
        (mono ω square (Pi.single 1 1 + Pi.single 2 1)) :=
  exists_isHiattChange_square ω

/-- The value at a negative exponent of the factor.  In the same square the side `2` follows the
diagonal at the second place, so the square of its generator has `p = -1`: it goes to the inverse
of `1 + q⁻¹ X 0` times the Weyl ordered monomial with exponent two at the edges `0` and `2`, with
`q = ω ^ 4`. -/
theorem exists_isChekhovFockCoordinateChange_square_neg (ω : ℂˣ) :
    ∃ θ : ChekhovFock.balancedFraction ω squareFlip.side ≃ₐ[ℂ]
        ChekhovFock.balancedFraction ω square.side,
      IsChekhovFockCoordinateChange ω square squareFlip θ ∧
      MapsMono θ (2 • Pi.single 2 1)
        ((1 + (((ω ^ 4)⁻¹ : ℂˣ) : ℂ) • mono ω square (2 • Pi.single 0 1))⁻¹ *
          mono ω square (2 • Pi.single 0 1 + 2 • Pi.single 2 1)) := by
  obtain ⟨θ, hflip, hch⟩ := exists_isHiattChange_of_isDiagonalExchange ω square squareFlip
    0 2 1 0 Surface.IdealTriangulationMovesSanity.isDiagonalExchange_square.1 (by decide)
  have hbal : (2 • Pi.single 2 1 : Fin 5 → ℤ) ∈ Surface.balancedExponents squareFlip.side := by
    intro f
    rw [squareFlip_side]
    fin_cases f <;> decide
  refine ⟨θ, hch, ⟨_, ChekhovFock.toFractionField_mem_balancedFraction ω squareFlip.side
    (ChekhovFock.monomial_mem_balanced ω squareFlip.side hbal)⟩, rfl, ?_⟩
  rw [square_value ω θ hflip _ (by decide) _ rfl (-1)
    (2 • Pi.single 0 1 + 2 • Pi.single 2 1) (by decide) (by decide)]
  simp [ChekhovFock.flipFactor, mono]

end Square

end Skein.ChekhovFockCoordinateChangeSanity
