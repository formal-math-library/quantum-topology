import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas
import Canon.Skein.Cluster.FockGoncharov.PositiveSpace


noncomputable section

namespace AlgebraicGeometry.PositiveAtlas

variable {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (A : PositiveAtlas X n)

def coordinate (α : A.Index) (j : Fin n) : A.positiveSemifield :=
  ⟨(A.chart α).coordinates (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)),
    fun β => A.isPositiveFraction_coordinates β α j⟩

def tropicalCoordinates {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (α : A.Index) (l : A.laminationSpace R) : Fin n → R :=
  fun j => OrderDual.ofDual (Tropical.untrop (l.toFun (A.coordinate α j)))

def IsConvex {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {M : Type*}
    [Add M] [LE M] (F : A.laminationSpace R → M) : Prop :=
  ∀ (α : A.Index) (l₁ l₂ l₃ : A.laminationSpace R),
    A.tropicalCoordinates α l₃ = A.tropicalCoordinates α l₁ + A.tropicalCoordinates α l₂ →
      F l₃ ≤ F l₁ + F l₂

theorem IsConvex.isSubadditive_comp {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {M : Type*}
    [Add M] [LE M] {F : A.laminationSpace R → M} (hF : A.IsConvex F) (α : A.Index)
    (s : (Fin n → R) → A.laminationSpace R) (hs : ∀ x, A.tropicalCoordinates α (s x) = x) :
    Function.IsSubadditive (F ∘ s) :=
  fun v w => hF α (s v) (s w) (s (v + w)) (by rw [hs, hs, hs])

theorem isConvex_iff_of_bijective {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {M : Type*}
    [Add M] [LE M] (F : A.laminationSpace R → M)
    (hb : ∀ α, Function.Bijective (A.tropicalCoordinates (R := R) α)) :
    A.IsConvex F ↔
      ∀ α, Function.IsSubadditive (F ∘ (Equiv.ofBijective _ (hb α)).symm) := by
  constructor
  · intro hF α
    exact hF.isSubadditive_comp A α _ fun x => (Equiv.ofBijective _ (hb α)).apply_symm_apply x
  · intro h α l₁ l₂ l₃ e
    have key := h α (A.tropicalCoordinates α l₁) (A.tropicalCoordinates α l₂)
    simp only [Function.comp_apply] at key
    rw [← e] at key
    have hl : ∀ l, (Equiv.ofBijective _ (hb α)).symm (A.tropicalCoordinates α l) = l :=
      fun l => (Equiv.ofBijective _ (hb α)).symm_apply_apply l
    rwa [hl, hl, hl] at key

end AlgebraicGeometry.PositiveAtlas
