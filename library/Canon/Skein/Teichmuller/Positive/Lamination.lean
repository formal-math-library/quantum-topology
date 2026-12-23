import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas


noncomputable section

open Set

namespace AlgebraicGeometry.PositiveAtlas

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] {n : ℕ} (A : PositiveAtlas X n)

def IsPositiveDivisor (D : X → ℤ) : Prop :=
  ∃ f ∈ A.positiveSemifield, D = fun z => Scheme.ord f z

def IsPositiveOpen (U : X.Opens) : Prop :=
  ∃ D : X → ℤ, A.IsPositiveDivisor D ∧
    ((U : Set X)ᶜ ⊆ ⋃ z ∈ Function.support D, closure {z})

end AlgebraicGeometry.PositiveAtlas

namespace AlgebraicGeometry.PositiveScheme

abbrev IsPositiveOpen (X : PositiveScheme) [IsIntegral X.toScheme]
    [IsLocallyNoetherian X.toScheme] (U : X.toScheme.Opens) : Prop :=
  X.atlas.IsPositiveOpen U

end AlgebraicGeometry.PositiveScheme
