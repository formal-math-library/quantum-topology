import Canon.Other.Proofs.Skein.Stated.Relations
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Stated skein algebras

Two algebras are made from stated tangles on an oriented surface with boundary. The stated skein
algebra of Bonahon and Wong imposes only the two Kauffman bracket relations, of a crossing and of a
trivial loop, and multiplies with the first factor below. The stated skein algebra of Lê imposes
the boundary relations as well and multiplies with the first factor above.

Both are quotients of the free module on isotopy classes of stated tangles by the span of the
relations; that span is shown to be stable under products on either side, so that the product
descends.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

variable (F) in
/-- The free module on isotopy classes of stated tangles, with stacking as product. -/
abbrev TangleModule (R : Type*) [CommRing R] : Type _ := MonoidAlgebra R (TangleClass F)

/-- The basis vector of a stated tangle. -/
def freeClass (R : Type*) [CommRing R] (α : StatedTangle F) : TangleModule F R :=
  MonoidAlgebra.single (TangleClass.mk α) 1

lemma freeClass_mul {R : Type*} [CommRing R] (α β : StatedTangle F) :
    freeClass R α * freeClass R β = freeClass R (α.stack β) := by
  simp [freeClass, MonoidAlgebra.single_mul_single, TangleClass.mk_mul_mk]

variable (o : ManifoldOrientation (𝓡∂ 2) F) {R : Type*} [CommRing R]

/-- The generators of the Kauffman relations among stated tangles at the parameter `A`. -/
def kauffmanRelators (A : Rˣ) : Set (TangleModule F R) :=
  {x | ∃ α αA αB, IsStatedKauffmanTriple o α αA αB ∧
    x = freeClass R α - (A : R) • freeClass R αA - (↑A⁻¹ : R) • freeClass R αB} ∪
  {x | ∃ β α, IsStatedTrivialLoop o β α ∧
    x = freeClass R α + ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • freeClass R β}

/-- The generators of the boundary relations at the square root `u` of `q`: a small arc with
higher sign `+` and lower sign `-` gives `u⁻¹`, one with equal signs gives `0`, and exchanging
the signs of two strands gives `[α] = u⁴ [α'] + u⁻¹ [β]`. -/
def boundaryRelators (u : Rˣ) : Set (TangleModule F R) :=
  {x | ∃ β α, IsCapExtension o 1 (-1) β α ∧ x = freeClass R α - (↑u⁻¹ : R) • freeClass R β} ∪
  {x | ∃ ε β α, IsCapExtension o ε ε β α ∧ x = freeClass R α} ∪
  {x | ∃ α α' β, IsBoundaryTriple o α α' β ∧
    x = freeClass R α - ((u : R) ^ 4) • freeClass R α' - (↑u⁻¹ : R) • freeClass R β}

lemma kauffmanRelators_mul_mem {A : Rˣ} {x : TangleModule F R} (hx : x ∈ kauffmanRelators o A)
    (γ : StatedTangle F) :
    freeClass R γ * x ∈ kauffmanRelators o A ∧ x * freeClass R γ ∈ kauffmanRelators o A := by
  rcases hx with ⟨α, αA, αB, h, rfl⟩ | ⟨β, α, h, rfl⟩
  · constructor
    · exact .inl ⟨_, _, _, h.stack_left γ, by simp [mul_sub, freeClass_mul]⟩
    · exact .inl ⟨_, _, _, h.stack_right γ, by simp [sub_mul, freeClass_mul]⟩
  · constructor
    · exact .inr ⟨_, _, h.stack_left γ, by simp [mul_add, freeClass_mul]⟩
    · exact .inr ⟨_, _, h.stack_right γ, by simp [add_mul, freeClass_mul]⟩

lemma boundaryRelators_mul_mem {u : Rˣ} {x : TangleModule F R} (hx : x ∈ boundaryRelators o u)
    (γ : StatedTangle F) :
    freeClass R γ * x ∈ boundaryRelators o u ∧ x * freeClass R γ ∈ boundaryRelators o u := by
  rcases hx with (⟨β, α, h, rfl⟩ | ⟨ε, β, α, h, rfl⟩) | ⟨α, α', β, h, rfl⟩
  · constructor
    · exact .inl (.inl ⟨_, _, h.stack_left γ, by simp [mul_sub, freeClass_mul]⟩)
    · exact .inl (.inl ⟨_, _, h.stack_right γ, by simp [sub_mul, freeClass_mul]⟩)
  · constructor
    · exact .inl (.inr ⟨ε, _, _, h.stack_left γ, freeClass_mul _ _⟩)
    · exact .inl (.inr ⟨ε, _, _, h.stack_right γ, freeClass_mul _ _⟩)
  · constructor
    · exact .inr ⟨_, _, _, h.stack_left γ, by simp [mul_sub, freeClass_mul]⟩
    · exact .inr ⟨_, _, _, h.stack_right γ, by simp [sub_mul, freeClass_mul]⟩

/-- A set of relators closed under products with tangles on either side. -/
def IsStackClosed (s : Set (TangleModule F R)) : Prop :=
  ∀ x ∈ s, ∀ γ : StatedTangle F, freeClass R γ * x ∈ s ∧ x * freeClass R γ ∈ s

lemma IsStackClosed.mul_mem_span {s : Set (TangleModule F R)} (h : IsStackClosed s)
    (a : TangleModule F R) {x : TangleModule F R} (hx : x ∈ Submodule.span R s) :
    a * x ∈ Submodule.span R s ∧ x * a ∈ Submodule.span R s := by
  have base : ∀ γ : TangleClass F, ∀ r : R, ∀ y ∈ Submodule.span R s,
      MonoidAlgebra.single γ r * y ∈ Submodule.span R s ∧
        y * MonoidAlgebra.single γ r ∈ Submodule.span R s := by
    intro γ r y hy
    induction γ using Quotient.inductionOn with
    | h γ =>
      have e : MonoidAlgebra.single (TangleClass.mk γ) r = r • freeClass R γ := by simp [freeClass]
      change MonoidAlgebra.single (TangleClass.mk γ) r * y ∈ _ ∧
        y * MonoidAlgebra.single (TangleClass.mk γ) r ∈ _
      rw [e]
      induction hy using Submodule.span_induction with
      | mem y hy =>
        simp only [smul_mul_assoc, mul_smul_comm]
        exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span (h y hy γ).1),
          Submodule.smul_mem _ _ (Submodule.subset_span (h y hy γ).2)⟩
      | zero => simp
      | add y z _ _ hy hz =>
        rw [mul_add, add_mul]
        exact ⟨Submodule.add_mem _ hy.1 hz.1, Submodule.add_mem _ hy.2 hz.2⟩
      | smul c y _ hy =>
        rw [mul_smul_comm, smul_mul_assoc c]
        exact ⟨Submodule.smul_mem _ _ hy.1, Submodule.smul_mem _ _ hy.2⟩
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [add_mul, mul_add]
    exact ⟨Submodule.add_mem _ hf.1 hg.1, Submodule.add_mem _ hf.2 hg.2⟩
  | single γ r => exact base γ r x hx

/-- The span of a closed set of relators, as an ideal. -/
def relatorIdeal {s : Set (TangleModule F R)} (h : IsStackClosed s) : Ideal (TangleModule F R) where
  carrier := Submodule.span R s
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' a _ hx := (h.mul_mem_span a hx).1

instance isTwoSided_relatorIdeal {s : Set (TangleModule F R)} (h : IsStackClosed s) :
    (relatorIdeal h).IsTwoSided :=
  ⟨fun b hx => (h.mul_mem_span b hx).2⟩

lemma isStackClosed_kauffmanRelators (A : Rˣ) : IsStackClosed (kauffmanRelators o A) :=
  fun _ hx γ => kauffmanRelators_mul_mem o hx γ

lemma isStackClosed_statedRelators (u : Rˣ) :
    IsStackClosed (kauffmanRelators o (u ^ 2) ∪ boundaryRelators o u) := by
  rintro x (hx | hx) γ
  · exact ⟨.inl (kauffmanRelators_mul_mem o hx γ).1, .inl (kauffmanRelators_mul_mem o hx γ).2⟩
  · exact ⟨.inr (boundaryRelators_mul_mem o hx γ).1, .inr (boundaryRelators_mul_mem o hx γ).2⟩

/-- The stated skein algebra in the sense of Bonahon and Wong: combinations of isotopy classes of
stated tangles modulo `[K₁] = A [K∞] + A⁻¹ [K₀]` and `[K ∪ O] = -(A² + A⁻²) [K]`, with no
relation at the boundary. The product of two tangles puts the first below the second.

-/
def BWStatedSkein (A : Rˣ) : Type _ :=
  (TangleModule F R ⧸ relatorIdeal (isStackClosed_kauffmanRelators o A))ᵐᵒᵖ

/-- The stated skein algebra of an oriented surface with boundary over `R`, at a square root `u`
of the parameter `q`: the free module on isotopy classes of stated tangles modulo the Kauffman
relations at `q = u²` and the two boundary relations. The product of two tangles puts the first
above the second.

-/
def StatedSkeinAlgebra (u : Rˣ) : Type _ :=
  TangleModule F R ⧸ relatorIdeal (isStackClosed_statedRelators o u)

/-- The ring structure of the algebra of Bonahon and Wong. -/
instance (A : Rˣ) : Ring (BWStatedSkein o A) := inferInstanceAs (Ring (_ ⧸ relatorIdeal _)ᵐᵒᵖ)

instance (A : Rˣ) : Algebra R (BWStatedSkein o A) :=
  inferInstanceAs (Algebra R (_ ⧸ relatorIdeal _)ᵐᵒᵖ)

/-- The ring structure of the stated skein algebra. -/
instance (u : Rˣ) : Ring (StatedSkeinAlgebra o u) := inferInstanceAs (Ring (_ ⧸ relatorIdeal _))

instance (u : Rˣ) : Algebra R (StatedSkeinAlgebra o u) :=
  inferInstanceAs (Algebra R (_ ⧸ relatorIdeal _))

namespace BWStatedSkein

/-- The class `[K, s]` of a stated tangle.
-/
def mk (A : Rˣ) (α : StatedTangle F) : BWStatedSkein o A :=
  MulOpposite.op (Ideal.Quotient.mk _ (freeClass R α))

lemma mk_mul_mk (A : Rˣ) (α β : StatedTangle F) : mk o A α * mk o A β = mk o A (β.stack α) :=
  congrArg MulOpposite.op
    ((map_mul (Ideal.Quotient.mk _) _ _).symm.trans (congrArg _ (freeClass_mul β α)))

end BWStatedSkein

namespace StatedSkeinAlgebra

/-- The class of a stated tangle in the stated skein algebra.
-/
def mk (u : Rˣ) (α : StatedTangle F) : StatedSkeinAlgebra o u :=
  Ideal.Quotient.mk _ (freeClass R α)

lemma mk_mul_mk (u : Rˣ) (α β : StatedTangle F) :
    mk o u α * mk o u β = mk o u (α.stack β) :=
  (map_mul (Ideal.Quotient.mk _) _ _).symm.trans (congrArg _ (freeClass_mul α β))

/-- The quotient map from the algebra of Bonahon and Wong at `A = u²`. It reverses products, as
the two conventions for stacking are opposite.
-/
def ofBWStatedSkein (u : Rˣ) :
    BWStatedSkein o (u ^ 2) →ₐ[R] (StatedSkeinAlgebra o u)ᵐᵒᵖ :=
  AlgHom.op (Ideal.Quotient.factorₐ R (I := relatorIdeal (isStackClosed_kauffmanRelators o (u ^ 2)))
    (J := relatorIdeal (isStackClosed_statedRelators o u))
    fun _ hx => Submodule.span_mono Set.subset_union_left hx)

end StatedSkeinAlgebra

end Canon.Skein
