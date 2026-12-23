import Canon.RepresentationTheory.Soergel.GradedRing
import Canon.RepresentationTheory.Soergel.PolynomialRing
import Mathlib.Algebra.Azumaya.Defs

universe u v

open CategoryTheory Limits TensorProduct

namespace GradedBimodule

section Regular

variable {k : Type*} {R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (𝒜 : ℤ → Submodule k R) [GradedAlgebra 𝒜]

/-- A commutative graded `k`-algebra `(R, 𝒜)` as a graded `R`-bimodule over itself, through
Mathlib's `R ⊗[k] Rᵐᵒᵖ`-module structure `(a ⊗ op b) • x = a x b`, with `Rᵢ = 𝒜ᵢ`. Its shift
`(regular 𝒜)⟦1⟧` is the source's `R(1)`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules*, p. 21, prose.
Catalogue: rt-not-degree-shift-graded-module. -/
noncomputable def regular : GradedBimodule.{u, u} 𝒜 :=
  letI := instModuleTensorProductMop k R
  { bimod := ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) R
    grading := fun i => (𝒜 i).toAddSubgroup
    isGrading :=
      { isInternal := DirectSum.Decomposition.isInternal 𝒜
        left_mem := fun {i j r m} hr hm => by
          have hm' : @id R m ∈ 𝒜 j := hm
          change r * (@id R m * 1) ∈ 𝒜 (i + j)
          rw [mul_one]
          exact SetLike.mul_mem_graded hr hm'
        right_mem := fun {i j r m} hr hm => by
          have hm' : @id R m ∈ 𝒜 j := hm
          change 1 * (@id R m * r) ∈ 𝒜 (j + i)
          rw [one_mul]
          exact SetLike.mul_mem_graded hm' hr } }

end Regular

end GradedBimodule

namespace CategoryTheory

section Summand

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- `X ⊕⊂ Y`: `X` is a direct summand of `Y`, i.e. `X ⊞ Z ≅ Y` for some object `Z`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-not-embedding-direct-summand-notation. -/
def IsDirectSummand (X Y : C) : Prop :=
  ∃ Z : C, Nonempty (X ⊞ Z ≅ Y)

/-- `i : X ⟶ Y` is an embedding as a direct summand: up to an isomorphism `X ⊞ Z ≅ Y` it is the
inclusion `biprod.inl` of the summand `X`. This is what ⸢embedding⸣ means for Soergel bimodules
(`B_x ⊂ BS(x)`), not merely an injective map.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.1, footnote remark.
Catalogue: rt-not-embedding-direct-summand-notation,
rt-not-convention-embedding-means-embedding-direct-summand. -/
def IsSummandEmbedding {X Y : C} (i : X ⟶ Y) : Prop :=
  ∃ (Z : C) (e : X ⊞ Z ≅ Y), biprod.inl ≫ e.hom = i

end Summand

end CategoryTheory
