import Canon.Other.Proofs.Skein.Stated.Algebra

/-!
# The relations as equations in the stated skein algebras
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.StatedSkeinAlgebra

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {R : Type*} [CommRing R] {u : Rˣ}
  {α α' αA αB β : StatedTangle F}

lemma eq_zero_of_mem_relators {x : TangleModule F R}
    (hx : x ∈ kauffmanRelators o (u ^ 2) ∪ boundaryRelators o u) :
    Ideal.Quotient.mkₐ R (relatorIdeal (isStackClosed_statedRelators o u)) x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Submodule.subset_span hx)

/-- The Kauffman relation at `A = u²`. -/
theorem mk_kauffman (h : IsStatedKauffmanTriple o α αA αB) :
    mk o u α = ((u ^ 2 : Rˣ) : R) • mk o u αA + (↑(u ^ 2)⁻¹ : R) • mk o u αB := by
  have := eq_zero_of_mem_relators (o := o) (u := u) (.inl (.inl ⟨α, αA, αB, h, rfl⟩))
  rw [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero] at this
  exact this

/-- A trivial loop is the scalar `-(A² + A⁻²)`, `A = u²`. -/
theorem mk_trivialLoop (h : IsStatedTrivialLoop o β α) :
    mk o u α = -(((u ^ 2 : Rˣ) : R) ^ 2 + (↑(u ^ 2)⁻¹ : R) ^ 2) • mk o u β := by
  have := eq_zero_of_mem_relators (o := o) (u := u) (.inl (.inr ⟨β, α, h, rfl⟩))
  rw [map_add, map_smul, add_eq_zero_iff_eq_neg, ← neg_smul] at this
  exact this

/-- A small arc with the higher end positive and the lower negative is `u⁻¹`. -/
theorem mk_capExtension (h : IsCapExtension o 1 (-1) β α) :
    mk o u α = (↑u⁻¹ : R) • mk o u β := by
  have := eq_zero_of_mem_relators (o := o) (u := u) (.inr (.inl (.inl ⟨β, α, h, rfl⟩)))
  rw [map_sub, map_smul, sub_eq_zero] at this
  exact this

/-- A small arc with equal signs vanishes. -/
theorem mk_capExtension_self {ε : ℤˣ} (h : IsCapExtension o ε ε β α) : mk o u α = 0 :=
  eq_zero_of_mem_relators (o := o) (u := u) (.inr (.inl (.inr ⟨ε, β, α, h, rfl⟩)))

/-- The exchange of the signs of two neighbouring strands at the boundary. -/
theorem mk_boundaryTriple (h : IsBoundaryTriple o α α' β) :
    mk o u α = (u : R) ^ 4 • mk o u α' + (↑u⁻¹ : R) • mk o u β := by
  have := eq_zero_of_mem_relators (o := o) (u := u) (.inr (.inr ⟨α, α', β, h, rfl⟩))
  rw [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero] at this
  exact this

end Canon.Skein.StatedSkeinAlgebra

namespace Canon.Skein.BWStatedSkein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {R : Type*} [CommRing R] {A : Rˣ}
  {α αA αB β : StatedTangle F}

/-- Isotopic stated tangles have one class. -/
lemma mk_congr (h : α.IsIsotopic β) : mk o A α = mk o A β := by
  unfold mk freeClass
  rw [show TangleClass.mk α = TangleClass.mk β from Quotient.sound h]

/-- The Kauffman relation. -/
theorem mk_kauffman (h : IsStatedKauffmanTriple o α αA αB) :
    mk o A α = (A : R) • mk o A αA + (↑A⁻¹ : R) • mk o A αB := by
  have := Ideal.Quotient.eq_zero_iff_mem.2 (show _ ∈ relatorIdeal
    (isStackClosed_kauffmanRelators (R := R) o A) from
      Submodule.subset_span (.inl ⟨α, αA, αB, h, rfl⟩))
  rw [← Ideal.Quotient.mkₐ_eq_mk R, map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero]
    at this
  exact congrArg MulOpposite.op this

end Canon.Skein.BWStatedSkein

end
