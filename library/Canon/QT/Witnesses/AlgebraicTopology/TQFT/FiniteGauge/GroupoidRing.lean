import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing
import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing.Sanity

noncomputable section

open CategoryTheory MonoidalCategory Multiplicative GroupoidRing GroupoidRing.Sanity

namespace QT.Witnesses.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing

/-- Postnikov data of the connected 2-type with `π₁ = π₂ = ℤ/2`, trivial action and nontrivial
k-invariant `x³ ∈ H³(Bℤ/2; ℤ/2)`, represented by the cube cocycle `k(g, h, l) = g h l`. -/
def cubeData : PostnikovData Z2 Z2 where
  act := 1
  k g h l := ofAdd (toAdd g * toAdd h * toAdd l)
  cocycle := by simp only [MonoidHom.one_apply, MulAut.one_apply]; decide

/-- The cube cocycle is not the trivial cochain: `k(e, e, e) ≠ 1` for the generator `e`. -/
theorem cubeData_k_ne_one : cubeData.k (ofAdd 1) (ofAdd 1) (ofAdd 1) ≠ 1 := by
  decide

/-- The object `e = (1, 0)` (the toric code `e`-particle) of the braided categorical group
`π₂ ⋉_{Ωk} π₃` of the abelian 3-cocycle `Ωk = 1`, `c(x, y) = x₁ y₂` on `(ℤ/2)²`. -/
def toricE : BraidedPostnikovData.Obj bicharacterData :=
  ⟨ofAdd (1, 0)⟩

/-- The braiding morphism `e m → m e` of `π₂ ⋉_{Ωk} π₃` for `c(x, y) = x₁ y₂` on `(ℤ/2)²`, with
`e = (1, 0)`, `m = (0, 1)`: the element `c(e, m) ∈ π₃ = ℤ/2`, the nontrivial one. -/
def toricBraidingHom : BraidedPostnikovData.Hom (d := bicharacterData)
    ⟨ofAdd (1, 0) * ofAdd (0, 1)⟩ ⟨ofAdd (0, 1) * ofAdd (1, 0)⟩ :=
  ⟨mul_comm _ _, bicharacterData.braid (ofAdd (1, 0)) (ofAdd (0, 1))⟩

/-- `toricBraidingHom` is the braiding `β_ e m` of the braided category, and it is not trivial. -/
theorem toricBraidingHom_eq_braiding :
    toricBraidingHom = (β_ toricE (⟨ofAdd (0, 1)⟩ : bicharacterData.Obj)).hom ∧
      toricBraidingHom.val ≠ 1 :=
  ⟨rfl, by decide⟩

end QT.Witnesses.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing

