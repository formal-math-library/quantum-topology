import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Computad

/-!
# The computad of the modular presentation

The generators of the ribbon, modular and anomaly-free modular presentations: one object, four
generating 1-morphisms and eighteen generating 2-morphisms, without relations.
-/

namespace Canon

open CategoryTheory SymmetricMonoidalComputad

namespace ModularPresentation

/-- The word consisting of the generating object alone. -/
abbrev circle : Word PUnit.{1} := .of PUnit.unit

/-- The generating 1-morphisms: pants, copants, cup and cap.

-/
inductive Gen₁ : Word PUnit.{1} → Word PUnit.{1} → Type
  /-- The pair of pants. -/
  | pants : Gen₁ (.tensor circle circle) circle
  /-- The copants. -/
  | copants : Gen₁ circle (.tensor circle circle)
  /-- The cup. -/
  | cup : Gen₁ .unit circle
  /-- The cap. -/
  | cap : Gen₁ circle .unit

/-- The sentence consisting of the pants. -/
abbrev pants : Sentence Gen₁ (.tensor circle circle) circle := .of .pants

/-- The sentence consisting of the copants. -/
abbrev copants : Sentence Gen₁ circle (.tensor circle circle) := .of .copants

/-- The sentence consisting of the cup. -/
abbrev cup : Sentence Gen₁ .unit circle := .of .cup

/-- The sentence consisting of the cap. -/
abbrev cap : Sentence Gen₁ circle .unit := .of .cap

/-- The pants after pants on the left leg. -/
abbrev leftBracket : Sentence Gen₁ (.tensor (.tensor circle circle) circle) circle :=
  .comp (.tensor pants (.id circle)) pants

/-- The pants after pants on the right leg, on the same source. -/
abbrev rightBracket : Sentence Gen₁ (.tensor (.tensor circle circle) circle) circle :=
  .comp (.assoc circle circle circle) (.comp (.tensor (.id circle) pants) pants)

/-- The pants with a cup on the right leg. -/
abbrev cupRight : Sentence Gen₁ circle circle :=
  .comp (.rightUnitor circle) (.comp (.tensor (.id circle) cup) pants)

/-- The pants with a cup on the left leg. -/
abbrev cupLeft : Sentence Gen₁ circle circle :=
  .comp (.leftUnitorInv circle) (.comp (.tensor cup (.id circle)) pants)

/-- The eighteen generating 2-morphisms. `α` moves brackets from the left to the right, `λ` removes
a cup from the left leg of the pants and `ρ` one from the right leg, as the unitors `I ⊗ B ⟶ B` and
`B ⊗ I ⟶ B` do in a representation, and `β` exchanges the legs. Each of these and the twist `θ`
has a generator named as its inverse, and `η`, `ε`, `ν`, `μ` each one named as its dagger, which
run backwards.

-/
inductive Gen₂ : ∀ {a b : Word PUnit.{1}}, Sentence Gen₁ a b → Sentence Gen₁ a b → Type
  /-- `α`. -/
  | alpha : Gen₂ leftBracket rightBracket
  /-- `α⁻¹`, running back along `α`. -/
  | alphaInv : Gen₂ rightBracket leftBracket
  /-- `ρ`. -/
  | rho : Gen₂ cupRight (.id circle)
  /-- `ρ⁻¹`, running back along `ρ`. -/
  | rhoInv : Gen₂ (.id circle) cupRight
  /-- `λ`. -/
  | lambda : Gen₂ cupLeft (.id circle)
  /-- `λ⁻¹`, running back along `λ`. -/
  | lambdaInv : Gen₂ (.id circle) cupLeft
  /-- `β`. -/
  | beta : Gen₂ pants (.comp (.braiding circle circle) pants)
  /-- `β⁻¹`, running back along `β`. -/
  | betaInv : Gen₂ (.comp (.braiding circle circle) pants) pants
  /-- `θ`. -/
  | theta : Gen₂ (.id circle) (.id circle)
  /-- `θ⁻¹`, running back along `θ`. -/
  | thetaInv : Gen₂ (.id circle) (.id circle)
  /-- `η`. -/
  | eta : Gen₂ (.id (.tensor circle circle)) (.comp pants copants)
  /-- `η†`. -/
  | etaDag : Gen₂ (.comp pants copants) (.id (.tensor circle circle))
  /-- `ε`. -/
  | eps : Gen₂ (.comp copants pants) (.id circle)
  /-- `ε†`. -/
  | epsDag : Gen₂ (.id circle) (.comp copants pants)
  /-- `ν`. -/
  | nu : Gen₂ (.id .unit) (.comp cup cap)
  /-- `ν†`. -/
  | nuDag : Gen₂ (.comp cup cap) (.id .unit)
  /-- `μ`. -/
  | mu : Gen₂ (.comp cap cup) (.id circle)
  /-- `μ†`. -/
  | muDag : Gen₂ (.id circle) (.comp cap cup)

/-- The computad of the modular presentation: its generators, without relations.


-/
def computad : SymmetricMonoidalComputad.{0} where
  Obj := PUnit
  Hom := Gen₁
  Hom₂ := Gen₂

end ModularPresentation

end Canon
