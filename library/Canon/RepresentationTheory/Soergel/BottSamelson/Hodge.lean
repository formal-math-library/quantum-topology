import Canon.RepresentationTheory.Soergel.Diagrammatic.Basic
import Canon.RepresentationTheory.Soergel.Hodge
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor

universe u₁ u₂ u v w

open Module TensorProduct CategoryTheory MonoidalCategory Limits ModuleCat.Algebra

namespace GradedBimodule

variable {k : Type*} {R : Type u} [CommRing k] [Ring R] [Algebra k R]

variable (𝒜 : ℤ → Submodule k R) [GradedAlgebra 𝒜] in
/-- The category `R-gbim` of finitely generated graded `R`-bimodules: graded bimodules finitely
generated as `R ⊗ Rᵐᵒᵖ`-modules; morphisms are the bimodule maps of degree `0`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-def-category-graded-r-bimodules. -/
abbrev FG : Type _ :=
  ObjectProperty.FullSubcategory (C := GradedBimodule.{u, v} 𝒜)
    fun M => Module.Finite (R ⊗[k] Rᵐᵒᵖ) M.bimod

variable {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (B : GradedBimodule.{u, v} 𝒜)

/-- An `R`-valued graded form on a graded bimodule: `deg⟨b, b'⟩ = deg b + deg b'`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-def-graded-invariant-forms-bimodule. -/
def IsGradedForm (φ : B.bimod →+ B.bimod →+ R) : Prop :=
  ∀ {i j : ℤ} {b b' : B.bimod}, b ∈ B.grading i → b' ∈ B.grading j → φ b b' ∈ 𝒜 (i + j)

/-- An invariant form: graded, `⟨rb, b'⟩ = ⟨b, rb'⟩` and `⟨br, b'⟩ = ⟨b, b'r⟩ = ⟨b, b'⟩r`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-def-graded-invariant-forms-bimodule. -/
structure IsInvariantForm (φ : B.bimod →+ B.bimod →+ R) : Prop where
  /-- The form is graded. -/
  isGradedForm : B.IsGradedForm φ
  /-- `⟨rb, b'⟩ = ⟨b, rb'⟩`. -/
  left (r : R) (b b' : B.bimod) :
    φ ((r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • b) b' = φ b ((r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • b')
  /-- `⟨br, b'⟩ = ⟨b, b'r⟩`. -/
  right (r : R) (b b' : B.bimod) :
    φ (((1 : R) ⊗ₜ[k] MulOpposite.op r) • b) b' = φ b (((1 : R) ⊗ₜ[k] MulOpposite.op r) • b')
  /-- `⟨b, b'r⟩ = ⟨b, b'⟩r`. -/
  right_scalar (r : R) (b b' : B.bimod) :
    φ b (((1 : R) ⊗ₜ[k] MulOpposite.op r) • b') = φ b b' * r

end GradedBimodule

namespace CategoryTheory.MonoidalCategory

/-- A biadjoint `Ω(X)` of `X`: `X ⊗ -` and `Ω(X) ⊗ -` are adjoint both ways, and so are
`- ⊗ X` and `- ⊗ Ω(X)`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.3, unnumbered.
Catalogue: rt-def-biadjoint-functor-self-dual-bimodule. -/
structure BiadjointDual {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) where
  /-- The biadjoint object `Ω(X)`. -/
  dual : C
  /-- `X ⊗ - ⊣ Ω(X) ⊗ -`. -/
  leftAdj : tensorLeft X ⊣ tensorLeft dual
  /-- `Ω(X) ⊗ - ⊣ X ⊗ -`. -/
  leftAdj' : tensorLeft dual ⊣ tensorLeft X
  /-- `- ⊗ X ⊣ - ⊗ Ω(X)`. -/
  rightAdj : tensorRight X ⊣ tensorRight dual
  /-- `- ⊗ Ω(X) ⊣ - ⊗ X`. -/
  rightAdj' : tensorRight dual ⊣ tensorRight X

end CategoryTheory.MonoidalCategory

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k : Type u₁} {h : Type u₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- The maps `m_s : B_s → R`, `p ⊗ q ↦ pq`, and `m_s^a : R → B_s`, `1 ↦ α_s ⊗ 1 + 1 ⊗ α_s`
(degree `1`), with the trivalent vertices `j_s : B_sB_s → B_s`, `p ⊗ q ⊗ r ↦ p∂_s(q) ⊗ r`, and
`j_s^a : B_s → B_sB_s`, `p ⊗ q ↦ p ⊗ 1 ⊗ q` (degree `-1`).
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, pp. 23–24, prose.
Catalogue: rt-def-merge-split-morphisms-between-bott-samelson-bimodules. -/
structure MergeSplit (s : B) extends P.TrivalentVertices cs s where
  /-- `m_s : B_s → R`. -/
  mult : P.BottSamelson cs [s] →ₗ[𝓡 ⊗[k] 𝓡] P.BottSamelson cs []
  /-- `m_s(p ⊗ q) = pq`, on pure tensors with one non-trivial factor. -/
  mult_single (i : Fin ([s].length + 1)) (f : 𝓡) :
    mult (P.bottSamelsonSingle cs [s] i f) = P.bottSamelsonSingle cs [] 0 f
  /-- `m_s^a : R → B_s`. -/
  multAdj : P.BottSamelson cs [] →ₗ[𝓡 ⊗[k] 𝓡] P.BottSamelson cs [s]
  /-- `m_s^a(1) = α_s ⊗ 1 + 1 ⊗ α_s`. -/
  multAdj_one : multAdj 1 = P.bottSamelsonSingle cs [s] 0 (SymmetricAlgebra.ι k _ (P.root s)) +
    P.bottSamelsonSingle cs [s] 1 (SymmetricAlgebra.ι k _ (P.root s))

/-- The Demazure operator `∂_s f`: a `g` with `α_s g = f - s(f)` (one exists; it is unique when
`α_s` is a non-zero-divisor, e.g. under Demazure surjectivity over a domain).
See more: Elias–Williamson, *Soergel calculus*, Remark 3.13.
Catalogue: rt-def-twisted-pairing-canonical-element-1-1. -/
noncomputable def demazure (s : B) (f : 𝓡) : 𝓡 :=
  Classical.epsilon fun g => SymmetricAlgebra.ι k _ (P.root s) * g =
    f - P.polyAction cs (cs.simple s) f

/-- The `R^s`-bilinear pairing `(f, g) ↦ ∂_s(fg)` on `R`.
See more: Elias–Williamson, *Soergel calculus*, Remark 3.13.
Catalogue: rt-def-twisted-pairing-canonical-element-1-1. -/
noncomputable def demazurePairing (s : B) (f g : 𝓡) : 𝓡 := P.demazure cs s (f * g)

/-- The twisted pairing `(f, g) ↦ ∂_s(f s(g))` on `R`.
See more: Elias–Williamson, *Soergel calculus*, Remark 3.13.
Catalogue: rt-def-twisted-pairing-canonical-element-1-1. -/
noncomputable def twistedDemazurePairing (s : B) (f g : 𝓡) : 𝓡 :=
  P.demazure cs s (f * P.polyAction cs (cs.simple s) g)

/-- The element `δ ⊗ 1 - 1 ⊗ δ ∈ B_s = R ⊗_{R^s} R` (for `∂_s(δ) = 1`).
See more: Elias–Williamson, *Soergel calculus*, Remark 3.13.
Catalogue: rt-def-twisted-pairing-canonical-element-1-1. -/
noncomputable def canonicalElement (s : B) (δ : 𝓡) : P.BottSamelson cs [s] :=
  P.bottSamelsonSingle cs [s] 0 δ - P.bottSamelsonSingle cs [s] 1 δ

/-- The `k`-linear functor `F : D → BSBim`, `B_x ↦ B_x` (isomorphisms `iso x`): boxes act by
multiplication, the start dot is `1 ↦ Δ_s = δ ⊗ 1 - 1 ⊗ s(δ)` (`∂_s δ = 1`), the end dot is
`f ⊗ g ↦ fg`, the trivalent vertices are those of `TrivalentVertices`. The image of the
`2m`-valent vertex and monoidality are not carried.
See more: Elias–Williamson, *Soergel calculus*, Definition 5.12.
Catalogue: rt-con-functor-f-d-bsbim. -/
structure DiagrammaticHeckeModel.ToBimodules (D : P.DiagrammaticHeckeModel.{_, w} cs) where
  /-- The functor. -/
  Φ : D.C ⥤ ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡)
  [additive : Φ.Additive]
  [linear : Φ.Linear k]
  /-- `F(B_x) ≅ B_x`. -/
  iso (x : List B) : Φ.obj ((x.map D.gens.obj).foldr (· ⊗ ·) (𝟙_ D.C)) ≅
    ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.BottSamelson cs x)
  /-- A box `f` acts on `R` by multiplication by `f`. -/
  box (f : 𝓡) (m : P.BottSamelson cs []) : ((iso []).inv ≫ Φ.map (D.gens.box f : 𝟙_ D.C ⟶ _) ≫
    (iso []).hom).hom m = P.bottSamelsonSingle cs [] 0 f * m
  /-- The start dot sends `1` to `δ ⊗ 1 - 1 ⊗ s(δ)`. -/
  startDot_one (s : B) (δ : 𝓡) :
    δ - P.polyAction cs (cs.simple s) δ = SymmetricAlgebra.ι k _ (P.root s) →
    ((iso []).inv ≫ Φ.map (D.gens.startDot s ≫ (ρ_ _).inv) ≫ (iso [s]).hom).hom
      (1 : P.BottSamelson cs []) = P.bottSamelsonSingle cs [s] 0 δ -
        P.bottSamelsonSingle cs [s] 1 (P.polyAction cs (cs.simple s) δ)
  /-- The end dot is multiplication. -/
  endDot_single (s : B) (i : Fin ([s].length + 1)) (f : 𝓡) :
    ((iso [s]).inv ≫ Φ.map ((ρ_ _).hom ≫ D.gens.endDot s) ≫ (iso []).hom).hom
      (P.bottSamelsonSingle cs [s] i f) = P.bottSamelsonSingle cs [] 0 f
  /-- The merging vertex sends `1 ⊗ f ⊗ 1` to `∂_s(f) ⊗ 1`. -/
  merge_single (s : B) (f g : 𝓡) :
    SymmetricAlgebra.ι k _ (P.root s) * g = f - P.polyAction cs (cs.simple s) f →
    ((iso [s, s]).inv ≫ Φ.map (D.gens.obj s ◁ (ρ_ _).hom ≫ D.gens.merge s ≫ (ρ_ _).inv) ≫
      (iso [s]).hom).hom (P.bottSamelsonSingle cs [s, s] 1 f) = P.bottSamelsonSingle cs [s] 0 g
  /-- The splitting vertex sends `1 ⊗ 1` to `1 ⊗ 1 ⊗ 1`. -/
  split_one (s : B) : ((iso [s]).inv ≫ Φ.map ((ρ_ _).hom ≫ D.gens.split s ≫
    D.gens.obj s ◁ (ρ_ _).inv) ≫ (iso [s, s]).hom).hom (1 : P.BottSamelson cs [s]) =
      (1 : P.BottSamelson cs [s, s])

end CoxeterMatrix.Realization
