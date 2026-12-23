import Canon.RepresentationTheory.Categorification.QuantumSLTwo.Basic
import Mathlib.CategoryTheory.Widesubcategory

universe w v u

open CategoryTheory Bicategory GradedPreadditive

namespace KhovanovLauda

namespace Generators

variable {B : Type u} [Bicategory.{w, v} B] (G : Generators B) [∀ a b : B, Preadditive (a ⟶ b)]

/-- The fake bubble `Q` in region `n = m + 2` with `-n - 1 + j` dots (fake for `n ≥ 0`,
`0 ≤ j ≤ n`): `1` for `j = 0`, and `-∑_{ℓ=1}^{j} M_{n-1+ℓ} Q_{-n-1+j-ℓ}` for `j ≥ 1`.
See more: Lauda, A categorification of quantum sl(2), §5.2, eq. (5.14).
Catalogue: qt-def-fake-bubble-2. -/
def fakeCcwBubble (m : ℤ) : ℕ → (𝟙 (G.obj (m + 2)) ⟶ 𝟙 (G.obj (m + 2)))
  | 0 => 𝟙 _
  | j + 1 => -∑ k : Fin (j + 1),
      fakeCcwBubble m k ≫ G.cwBubble m (m + 1 + (j + 1 - k : ℕ)).toNat
termination_by j => j
decreasing_by all_goals exact k.isLt

/-- The fake bubble `M` in region `n = m + 2` with `n - 1 + j` dots (fake for `n ≤ 0`,
`0 ≤ j ≤ -n`): `1` for `j = 0`, and `-∑_{ℓ=0}^{j-1} M_{n-1+ℓ} Q_{-n-1+j-ℓ}` for `j ≥ 1`.
See more: Lauda, A categorification of quantum sl(2), §5.2, eq. (5.14).
Catalogue: qt-def-fake-bubble-2. -/
def fakeCwBubble (m : ℤ) : ℕ → (𝟙 (G.obj (m + 2)) ⟶ 𝟙 (G.obj (m + 2)))
  | 0 => 𝟙 _
  | j + 1 => -∑ k : Fin (j + 1),
      fakeCwBubble m k ≫ G.ccwBubble (m + 2) (-(m + 2) - 1 + (j + 1 - k : ℕ)).toNat
termination_by j => j
decreasing_by all_goals exact k.isLt

/-- Lauda's symbol `M` in region `n = m + 2` with `d : ℤ` dots: the honest bubble if `d ≥ 0`, the
fake bubble with `j = d - n + 1` if `d < 0 ≤ j`, and `0` if its degree `2j` is negative.
See more: Lauda, A categorification of quantum sl(2), §5.2, eq. (5.14).
Catalogue: qt-def-fake-bubble-2. -/
def cwBubbleExt (m d : ℤ) : 𝟙 (G.obj (m + 2)) ⟶ 𝟙 (G.obj (m + 2)) :=
  if 0 ≤ d then G.cwBubble m d.toNat
  else if 0 ≤ d - (m + 1) then G.fakeCwBubble m (d - (m + 1)).toNat else 0

/-- Lauda's symbol `Q` in region `n = m + 2` with `d : ℤ` dots: the honest bubble if `d ≥ 0`, the
fake bubble with `j = d + n + 1` if `d < 0 ≤ j`, and `0` if its degree `2j` is negative.
See more: Lauda, A categorification of quantum sl(2), §5.2, eq. (5.14).
Catalogue: qt-def-fake-bubble-2. -/
def ccwBubbleExt (m d : ℤ) : 𝟙 (G.obj (m + 2)) ⟶ 𝟙 (G.obj (m + 2)) :=
  if 0 ≤ d then G.ccwBubble (m + 2) d.toNat
  else if 0 ≤ d + (m + 3) then G.fakeCcwBubble m (d + (m + 3)).toNat else 0

/-- The curl to the right of `E (m + 2)`, in the region `n = m + 2`: cup `1 ⇒ EF`, crossing of the
two `E` strands, cap `EF ⇒ 1` (left side of eq. 5.16).
See more: Lauda, A categorification of quantum sl(2), §5.2, eq. (5.16)-(5.17).
Catalogue: qt-def-reduction-to-bubbles-axiom. -/
def curlRight (m : ℤ) : G.E (m + 2) ⟶ G.E (m + 2) :=
  (λ_ _).inv ≫ G.cupFE m ▷ G.E (m + 2) ≫ (α_ _ _ _).hom ≫ G.F m ◁ G.cross m ≫
    (α_ _ _ _).inv ≫ G.capFE m ▷ G.E (m + 2) ≫ (λ_ _).hom

/-- The curl to the left of `E m`, in the region `n = m + 2`: cup `1 ⇒ FE`, crossing of the two
`E` strands, cap `FE ⇒ 1` (left side of eq. 5.17).
See more: Lauda, A categorification of quantum sl(2), §5.2, eq. (5.16)-(5.17).
Catalogue: qt-def-reduction-to-bubbles-axiom. -/
def curlLeft (m : ℤ) : G.E m ⟶ G.E m :=
  (ρ_ _).inv ≫ G.E m ◁ G.cupEF (m + 2) ≫ (α_ _ _ _).inv ≫ G.cross m ▷ G.F (m + 2) ≫
    (α_ _ _ _).hom ≫ G.E m ◁ G.capEF (m + 2) ≫ (ρ_ _).hom

/-- Reduction to bubbles (5.16)-(5.17), for all `n = m + 2`: the right curl is
`-∑_{ℓ=0}^{-n}` (`-n-ℓ` dots) · (`M` with `n-1+ℓ` dots on the right), and the left curl is
`∑_{j=0}^{n}` (`Q` with `-n-1+j` dots on the left) · (`n-j` dots). In a locally additive
2-category `B` (whiskering is bilinear): the fake bubbles whiskered onto `E` are sums.
See more: Lauda, A categorification of quantum sl(2), §5.2, eq. (5.16)-(5.17).
Catalogue: qt-def-reduction-to-bubbles-axiom. -/
def ReductionToBubbles [IsLocallyAdditive B] : Prop :=
  ∀ m : ℤ,
    G.curlRight m = -∑ ℓ ∈ Finset.Icc 0 (-(m + 2)), G.dots (m + 2) (-(m + 2) - ℓ).toNat ≫
      (λ_ _).inv ≫ G.cwBubbleExt m (m + 2 - 1 + ℓ) ▷ G.E (m + 2) ≫ (λ_ _).hom ∧
    G.curlLeft m = ∑ j ∈ Finset.Icc 0 (m + 2), (ρ_ _).inv ≫
      G.E m ◁ G.ccwBubbleExt m (-(m + 2) - 1 + j) ≫ (ρ_ _).hom ≫ G.dots m (m + 2 - j).toNat

/-- The sideways crossing `EF1_n ⇒ FE1_n` (`n = m + 2`): the rotation of `U_m` by the cup
`1 ⇒ FE` on the left and the cap `EF ⇒ 1` on the right.
See more: Lauda, A categorification of quantum sl(2), §5.2, eq. (5.18)-(5.19).
Catalogue: qt-def-identity-decomposition-axiom. -/
def crossEF (m : ℤ) : G.F m ≫ G.E m ⟶ G.E (m + 2) ≫ G.F (m + 2) :=
  (ρ_ _).inv ≫ (G.F m ≫ G.E m) ◁ G.cupEF (m + 2) ≫ (α_ _ _ _).hom ≫ G.F m ◁ (α_ _ _ _).inv ≫
    G.F m ◁ (G.cross m ▷ G.F (m + 2)) ≫ G.F m ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
      G.capFE m ▷ (G.E (m + 2) ≫ G.F (m + 2)) ≫ (λ_ _).hom

/-- The sideways crossing `FE1_n ⇒ EF1_n` (`n = m + 2`): the rotation of `U_m` by the cup
`1 ⇒ EF` on the right and the cap `FE ⇒ 1` on the left.
See more: Lauda, A categorification of quantum sl(2), §5.2, eq. (5.18)-(5.19).
Catalogue: qt-def-identity-decomposition-axiom. -/
def crossFE (m : ℤ) : G.E (m + 2) ≫ G.F (m + 2) ⟶ G.F m ≫ G.E m :=
  (λ_ _).inv ≫ G.cupFE m ▷ (G.E (m + 2) ≫ G.F (m + 2)) ≫ (α_ _ _ _).hom ≫
    G.F m ◁ (α_ _ _ _).inv ≫ G.F m ◁ (G.cross m ▷ G.F (m + 2)) ≫ G.F m ◁ (α_ _ _ _).hom ≫
      (α_ _ _ _).inv ≫ (G.F m ≫ G.E m) ◁ G.capEF (m + 2) ≫ (ρ_ _).hom

/-- Identity decomposition (5.18)-(5.19), for all `n = m + 2`: `1_{EF1_n}` is minus the double
sideways crossing plus `∑_{ℓ=0}^{n-1} ∑_{j=0}^{ℓ}` (`ℓ-j` dots, cap, `Q` with `-n-1+j` dots, cup,
`n-1-ℓ` dots); `1_{FE1_n}` likewise with `∑_{ℓ=0}^{-n-1} ∑_{j=0}^{ℓ}` and `M` with `n-1+j` dots.
See more: Lauda, A categorification of quantum sl(2), §5.2, eq. (5.18)-(5.19).
Catalogue: qt-def-identity-decomposition-axiom. -/
def IdentityDecomposition : Prop :=
  ∀ m : ℤ,
    𝟙 (G.F m ≫ G.E m) = -(G.crossEF m ≫ G.crossFE m) + ∑ ℓ ∈ Finset.Icc 0 (m + 2 - 1),
      ∑ j ∈ Finset.Icc 0 ℓ, G.F m ◁ G.dots m (ℓ - j).toNat ≫ G.capFE m ≫
        G.ccwBubbleExt m (-(m + 2) - 1 + j) ≫ G.cupFE m ≫
          G.F m ◁ G.dots m (m + 2 - 1 - ℓ).toNat ∧
    𝟙 (G.E (m + 2) ≫ G.F (m + 2)) = -(G.crossFE m ≫ G.crossEF m) +
      ∑ ℓ ∈ Finset.Icc 0 (-(m + 2) - 1), ∑ j ∈ Finset.Icc 0 ℓ,
        G.dots (m + 2) (ℓ - j).toNat ▷ G.F (m + 2) ≫ G.capEF (m + 2) ≫
          G.cwBubbleExt m (m + 2 - 1 + j) ≫ G.cupEF (m + 2) ≫
            G.dots (m + 2) (-(m + 2) - 1 - ℓ).toNat ▷ G.F (m + 2)

end Generators

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, GradedAdditive (a ⟶ b)] [IsGradedAdditive B]

/-- `U*` realised in a graded additive 2-category `B` (a 2-representation of `U*`): generators of
Lauda's degrees, biadjoint and cyclic, with positivity of bubbles, the degree-`0` bubbles equal to
the identity (`M` with `n-1` dots for `n ≥ 1`, `Q` with `-n-1` dots for `n ≤ -1`), the nilHecke
action, reduction to bubbles and identity decomposition.
No ground ring is fixed (the hom-sets of `B` are graded abelian groups), as in the source: neither
the description of the 2-morphisms on p. 27 nor the setting adopted from §9.2 on (p. 73) imposes
a condition on the characteristic. So `B` may be linear over a field of characteristic `2`: the
signs of the relations are invisible there.
See more: Lauda, A categorification of quantum sl(2), §5.3, Summary; §5.5, p. 40 (degree-0 bubbles).
Catalogue: qt-con-the-2-category-u-full-definition-2. -/
structure UStarRepresentation where
  gen : Generators B
  hasDegrees : gen.HasDegrees
  dotCyclic : gen.IsDotCyclic
  crossCyclic : gen.IsCrossCyclic
  positivity : gen.Positivity
  degreeZeroBubble : (∀ m : ℤ, -1 ≤ m → gen.cwBubble m (m + 1).toNat = 𝟙 _) ∧
    ∀ n : ℤ, n ≤ -1 → gen.ccwBubble n (-n - 1).toNat = 𝟙 _
  nilHecke : gen.NilHecke
  reductionToBubbles : gen.ReductionToBubbles
  identityDecomposition : gen.IdentityDecomposition

end KhovanovLauda

namespace CategoryTheory.GradedPreadditive

variable (C : Type u) [Category.{v} C] [Preadditive C] [GradedPreadditive C]

/-- The degree-preserving morphisms of a graded preadditive category: the 2-morphisms of `U`
between two 1-morphisms are the degree-`0` 2-morphisms of `U*`, `U(x, y) = U*⁰(x, y)`.
See more: Lauda, A categorification of quantum sl(2), §5.5, unnumbered.
Catalogue: qt-con-the-2-category-u-full-definition. -/
def degreeZero : MorphismProperty C := fun X Y f => f ∈ homDeg X Y 0

/-- Degree-`0` morphisms contain the identities and are closed under composition.
See more: Lauda, A categorification of quantum sl(2), §5.5, unnumbered.
Catalogue: qt-con-the-2-category-u-full-definition. -/
instance : (degreeZero C).IsMultiplicative where
  id_mem X := id_mem X
  comp_mem _ _ hf hg := by
    have h := GradedPreadditive.comp_mem hf hg
    rwa [zero_add] at h

/-- The hom category of `U` between two objects of `U*`: the same 1-morphisms, with the
degree-`0` 2-morphisms (applied to `C = (a ⟶ b)`).
See more: Lauda, A categorification of quantum sl(2), §5.5, unnumbered.
Catalogue: qt-con-the-2-category-u-full-definition. -/
abbrev DegreeZero : Type u := WideSubcategory (degreeZero C)

end CategoryTheory.GradedPreadditive
