import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix
import Canon.Topology.Knot.Braid.Permutation


noncomputable section

namespace SlTwoBraidRep

open scoped TensorProduct

open QuantumSlTwo


def BraidingLeftInverseStatement : Prop :=
  ∀ n₁ n₂ : ℕ, braiding false n₂ n₁ ∘ₗ braiding true n₁ n₂ = LinearMap.id

def BraidingRightInverseStatement : Prop :=
  ∀ n₁ n₂ : ℕ, braiding true n₂ n₁ ∘ₗ braiding false n₁ n₂ = LinearMap.id

def YangBaxterStatement : Prop :=
  ∀ c : Fin 3 → ℕ,
    matrixCoord (RatFunc ℚ) (braidWordRep c [((0 : Fin 2), true), (1, true), (0, true)]) =
      matrixCoord (RatFunc ℚ) (braidWordRep c [((1 : Fin 2), true), (0, true), (1, true)])


def GeneratorCancelStatement : Prop :=
  ∀ (m : ℕ) (c : Fin m → ℕ) (i : Fin (m - 1)) (ε : Bool),
    matrixCoord (RatFunc ℚ) (braidWordRep c [(i, ε), (i, !ε)]) =
      matrixCoord (RatFunc ℚ) (braidWordRep c [])

def GeneratorFarCommStatement : Prop :=
  ∀ (m : ℕ) (c : Fin m → ℕ) (i j : Fin (m - 1)), (i : ℕ) + 2 ≤ j →
    matrixCoord (RatFunc ℚ) (braidWordRep c [(i, true), (j, true)]) =
      matrixCoord (RatFunc ℚ) (braidWordRep c [(j, true), (i, true)])

def GeneratorBraidRelStatement : Prop :=
  ∀ (m : ℕ) (c : Fin m → ℕ) (i j : Fin (m - 1)), (j : ℕ) = i + 1 →
    matrixCoord (RatFunc ℚ) (braidWordRep c [(i, true), (j, true), (i, true)]) =
      matrixCoord (RatFunc ℚ) (braidWordRep c [(j, true), (i, true), (j, true)])


def CongrStatement : Prop :=
  ∀ (m : ℕ) (w₁ w₂ : List (Fin (m - 1) × Bool)),
    (∀ c : Fin m → ℕ, matrixCoord (RatFunc ℚ) (braidWordRep c w₁) =
      matrixCoord (RatFunc ℚ) (braidWordRep c w₂)) →
    ∀ (c : Fin m → ℕ) (u v : List (Fin (m - 1) × Bool)),
      matrixCoord (RatFunc ℚ) (braidWordRep c (u ++ w₁ ++ v)) =
        matrixCoord (RatFunc ℚ) (braidWordRep c (u ++ w₂ ++ v))

def ColoringOfCoordStatement : Prop :=
  ∀ (m : ℕ) (w₁ w₂ : List (Fin (m - 1) × Bool)) (c : Fin m → ℕ), (∀ j, 0 < c j) →
    matrixCoord (RatFunc ℚ) (braidWordRep c w₁) = matrixCoord (RatFunc ℚ) (braidWordRep c w₂) →
      braidWordColoring c w₁ = braidWordColoring c w₂


def wordBraid {m : ℕ} (w : List (Fin (m - 1) × Bool)) : BraidGroup m :=
  (w.map fun l => if l.2 then BraidGroup.sigma l.1 else (BraidGroup.sigma l.1)⁻¹).prod

def ColoringStatement : Prop :=
  ∀ (m : ℕ) (c : Fin m → ℕ) (w : List (Fin (m - 1) × Bool)),
    braidWordColoring c w = c ∘ ⇑(BraidGroup.toPerm m (wordBraid w))⁻¹

abbrev ColoredTensor (m : ℕ) : Type :=
  DirectSum (Fin m → ℕ) fun c => TensorRep (RatFunc ℚ) c

structure ColoredBraidRep (m : ℕ) where
  toHom : BraidGroup m →* (ColoredTensor m ≃ₗ[RatFunc ℚ] ColoredTensor m)
  map_wordBraid : ∀ (c : Fin m → ℕ) (w : List (Fin (m - 1) × Bool))
    (x : TensorRep (RatFunc ℚ) c),
    toHom (wordBraid w) (DirectSum.of _ c x) =
      DirectSum.of _ (braidWordColoring c w) (braidWordRep c w x)

def BraidGroupRepStatement : Prop :=
  ∀ m : ℕ, Nonempty (ColoredBraidRep m)

def BraidGroupRepUniqueStatement : Prop :=
  ∀ (m : ℕ) (R R' : ColoredBraidRep m), R.toHom = R'.toHom

end SlTwoBraidRep


noncomputable section

namespace SlTwoBraidRep

open scoped TensorProduct

open QuantumSlTwo


def BraidingLeftInverseStatement' : Prop :=
  ∀ n₁ n₂ : ℕ, braiding false n₂ n₁ ∘ₗ braiding true n₁ n₂ = LinearMap.id

theorem braidingLeftInverseStatement'_iff :
    BraidingLeftInverseStatement' ↔ BraidingLeftInverseStatement := Iff.rfl

def BraidingRightInverseStatement' : Prop :=
  ∀ n₁ n₂ : ℕ, braiding true n₂ n₁ ∘ₗ braiding false n₁ n₂ = LinearMap.id

theorem braidingRightInverseStatement'_iff :
    BraidingRightInverseStatement' ↔ BraidingRightInverseStatement := Iff.rfl

def ColoringStatement' : Prop :=
  ∀ (m : ℕ) (c : Fin m → ℕ) (w : List (Fin (m - 1) × Bool)),
    braidWordColoring c w = c ∘ ⇑(BraidGroup.toPerm m (wordBraid w))⁻¹

theorem coloringStatement'_iff : ColoringStatement' ↔ ColoringStatement := Iff.rfl


def WellDefinedStatement : Prop :=
  ∀ (m : ℕ) (c : Fin m → ℕ) (w₁ w₂ : List (Fin (m - 1) × Bool)),
    wordBraid w₁ = wordBraid w₂ →
      matrixCoord (RatFunc ℚ) (braidWordRep c w₁) = matrixCoord (RatFunc ℚ) (braidWordRep c w₂)

def WordBraidSurjectiveStatement : Prop :=
  ∀ m : ℕ, Function.Surjective (wordBraid (m := m))

structure BraidColoringRep (m : ℕ) where
  op : ∀ (β : BraidGroup m) (c : Fin m → ℕ),
    TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) (c ∘ ⇑(BraidGroup.toPerm m β)⁻¹)
  matrixCoord_wordBraid : ∀ (c : Fin m → ℕ) (w : List (Fin (m - 1) × Bool)),
    matrixCoord (RatFunc ℚ) (op (wordBraid w) c) = matrixCoord (RatFunc ℚ) (braidWordRep c w)

def BraidColoringRepStatement : Prop :=
  ∀ m : ℕ, Nonempty (BraidColoringRep m)

end SlTwoBraidRep
