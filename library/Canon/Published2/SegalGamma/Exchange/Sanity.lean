import Canon.Published2.SegalGamma.Exchange

/-!
# Tests for the exchange of the two points of `⟨2⟩`
-/

namespace Published2.SegalGamma.ExchangeTest

open CategoryTheory HigherCat

/-- Two morphisms `⟨m⟩ ⟶ ⟨k⟩` of Segal's category are equal when they agree on all points. -/
theorem hom_ext {m k : ℕ} {a b : @Quiver.Hom SegalGamma _ m k}
    (h : ∀ j : Fin (m + 1), a.hom.toFun j = b.hom.toFun j) : a = b :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext h))

/-- Exchanging twice is the identity. -/
theorem exchange_comp_exchange : exchange ≫ exchange = 𝟙 _ :=
  hom_ext (m := 2) (k := 2) fun j => by fin_cases j <;> rfl

/-- The exchange carries the first Segal morphism to the second. -/
theorem exchange_comp_segalMorphism_zero :
    exchange ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 2 1 :=
  hom_ext (m := 2) (k := 1) fun j => by fin_cases j <;> rfl

/-- The exchange carries the second Segal morphism to the first. -/
theorem exchange_comp_segalMorphism_one :
    exchange ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 2 0 :=
  hom_ext (m := 2) (k := 1) fun j => by fin_cases j <;> rfl

/-- The exchange is not the identity. -/
theorem exchange_ne_id : exchange ≠ 𝟙 _ := fun h =>
  absurd (congrArg (fun a : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) =>
    (a.hom.toFun (1 : Fin 3) : Fin 3)) h) (by decide)

end Published2.SegalGamma.ExchangeTest
