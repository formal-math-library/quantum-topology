import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.TwoRealizations
import Canon.AlgebraicGeometry.Group.Algebraic.LieAlgebra
import Canon.AlgebraicGeometry.Group.Linear.Torus
import Canon.AlgebraicGeometry.Group.Representation
import Canon.CategoryTheory.Presentable.DGCategory
import Canon.ClassicalLanglands.AdjointComodule
import Canon.ClassicalLanglands.Representation.Regular
import Canon.Comodule.Forgetful
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Solvable
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Nullstellensatz

universe u

noncomputable section
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped TensorProduct

set_option maxSynthPendingDepth 3

namespace Module
variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The Zariski closure of `S ⊆ V`: the points where every polynomial in the linear
functionals on `V` vanishing on `S` vanishes (`vanishingIdeal`, `zeroLocus` along `v ↦ (f ↦ f v)`).
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.2, unnumbered.
Catalogue: rt-con-schemes-c-c. -/
def zariskiClosure (S : Set V) : Set V :=
  (fun v (f : Module.Dual K V) => f v) ⁻¹' MvPolynomial.zeroLocus K
    (MvPolynomial.vanishingIdeal K ((fun v (f : Module.Dual K V) => f v) '' S))
end Module

namespace ComplementaryLemmas.BasicAffine

open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.LieBracket

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}

/-- The endomorphism of `V` by which the point `g ∈ G(K)` of an affine group `G` acts on a
representation `ρ` of `G` on `V`. -/
def act {V : Type u} [AddCommGroup V] [Module K V]
    (ρ : AlgebraicGeometry.AffineGroupScheme.Representation G V) (g : G.obj (.of K K)) :
    Module.End K V :=
  (TensorProduct.lid K V).conj ((ρ.app (.of K K)).hom g).1

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The value at the point `g ∈ G(K)` of a regular function `f` on the affine group `G`. -/
def eval (f : (G ⋙ forget GrpCat).coreprX) (g : G.obj (.of K K)) : K :=
  ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom f

/-- The Lie algebra of a closed subgroup `B` of the linear group `G`, inside the Lie algebra of
`G`. -/
def lieSubalgebra (hG : IsLinear G) (B : ClosedSubgroup G) : LieSubalgebra K (lieAlgCat G hG) where
  __ : Submodule K (lieAlgCat G hG) := LinearMap.range (differentialLinear B.ι)
  lie_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨toVec (bracket B.group (ofVec x) (ofVec y)), congrArg toVec
      (differential_bracket B.ι (isCommutatorBracket_bracket B.group)
        (isCommutatorBracket_bracket G) (ofVec x) (ofVec y))⟩

end ComplementaryLemmas.BasicAffine

namespace LieModule

open AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme
  AlgebraicGeometry.AffineGroupScheme.LieBracket ComplementaryLemmas.BasicAffine

/-- The input of `C_ĝ̃ ⊂ C̄_ĝ̃`: a realisation of `Ǧ/Ǔ` as the orbit of a highest weight vector.
`Ǧ` is a connected reductive group over an algebraically closed field `K` of characteristic zero,
`ǧ` its Lie algebra, and `V = ⊕ V_i` a faithful representation, the sum of finitely many irreducible
ones. The nonzero `v₀_i ∈ V_i` are highest weight vectors for one Borel subgroup `B̌₀`, whose Lie
algebra `𝔟₀` consists of the elements of `ǧ` that preserve the lines of all `v₀_i`. The abstract
Cartan `ť = 𝔟₀/[𝔟₀, 𝔟₀]` acts on `V_i` by its highest weight `λ_i`. The points of `Ǧ` that fix all
`v₀_i` are unipotent, so that the orbit of `v₀ = (v₀_i)` is `Ǧ/Ǔ`; and the regular functions on the
orbit are restrictions of polynomials on `V`, so that the closure of the orbit is the affine closure
of `Ǧ/Ǔ`. The source takes the `V_i` pairwise non-isomorphic, which is not needed here.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.2, unnumbered.
Catalogue: rt-con-schemes-c-c. -/
structure HighestWeightOrbitDatum {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable] (hG : IsLinear G)
    {ι : Type*} [Finite ι] (V : ι → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] where
  isReductive : AlgebraicGroup.IsReductive G
  isConnected : AffineGroupScheme.IsConnected G
  /-- The irreducible representations `V_i`. -/
  ρ (i : ι) : AffineGroupScheme.Representation G (V i)
  isIrreducible (i : ι) (W : Submodule K (V i)) :
    (∀ g, ∀ w ∈ W, act (ρ i) g w ∈ W) → W = ⊥ ∨ W = ⊤
  /-- `Ǧ` acts faithfully on `V`. -/
  isFaithful (R : CommAlgCat.{u} K) (g : G.obj R) : (∀ i, ((ρ i).app R).hom g = 1) → g = 1
  /-- The Borel subgroup `B̌₀`, the base point of the flag variety `B`. -/
  B₀ : ClosedSubgroup G
  isBorel : B₀.IsBorel
  /-- The highest weight vector of `V_i`. -/
  v₀ (i : ι) : V i
  v₀_ne_zero (i : ι) : v₀ i ≠ 0
  /-- The highest weight `λ_i` of `V_i`, a linear form on `ť = 𝔟₀/[𝔟₀, 𝔟₀]`. -/
  weight (i : ι) : Module.Dual K
    (lieSubalgebra hG B₀ ⧸ LieAlgebra.derivedSeries K (lieSubalgebra hG B₀) 1)
  /-- `x(v₀_i) = ⟨λ_i, x̄⟩ v₀_i` for `x ∈ 𝔟₀` with image `x̄ ∈ ť`. -/
  lie_v₀ (x : lieSubalgebra hG B₀) (i : ι) :
    (ρ i).lieAlgebraToEnd (ofVec x.1) (v₀ i) = weight i (Submodule.Quotient.mk x) • v₀ i
  /-- `𝔟₀` is the whole stabiliser of the lines of the `v₀_i`. -/
  mem_of_forall_exists (x : lieAlgCat G hG) :
    (∀ i, ∃ c : K, (ρ i).lieAlgebraToEnd (ofVec x) (v₀ i) = c • v₀ i) → x ∈ lieSubalgebra hG B₀
  /-- `Stab(v₀) = Ǔ`. -/
  isNilpotent_sub_one (g : G.obj (.of K K)) :
    (∀ i, act (ρ i) g (v₀ i) = v₀ i) → ∀ i, IsNilpotent (act (ρ i) g - 1)
  /-- The regular functions on `Ǧ/Ǔ` are polynomials on `V`. -/
  exists_eval_eq (f : (G ⋙ forget GrpCat).coreprX) :
    (∀ g u, (∀ i, act (ρ i) u (v₀ i) = v₀ i) → eval f (g * u) = eval f g) →
      ∃ p : MvPolynomial (Module.Dual K (∀ i, V i)) K, ∀ g,
        eval f g = p.aeval fun l ↦ l fun i ↦ act (ρ i) g (v₀ i)

namespace HighestWeightOrbitDatum

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable] {hG : IsLinear G} {ι : Type*} [Finite ι]
  {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
  (D : HighestWeightOrbitDatum hG V)

/-- The Lie algebra `𝔟₀` of the Borel subgroup `B̌₀`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.2, unnumbered.
Catalogue: rt-con-schemes-c-c. -/
abbrev b₀ : LieSubalgebra K (lieAlgCat G hG) := lieSubalgebra hG D.B₀

/-- The abstract Cartan `ť = 𝔟₀/[𝔟₀, 𝔟₀]`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.2, unnumbered.
Catalogue: rt-con-schemes-c-c. -/
abbrev Cartan : Type u := D.b₀ ⧸ LieAlgebra.derivedSeries K D.b₀ 1

/-- The Borel subalgebra `Ad(g) 𝔟₀ = {x | Ad(g⁻¹) x ∈ 𝔟₀}`: the image of `gǓ` under `Ǧ/Ǔ → B`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.2, unnumbered.
Catalogue: rt-con-schemes-c-c. -/
def borel (g : G.obj (.of K K)) : LieSubalgebra K (lieAlgCat G hG) :=
  D.b₀.comap (LieEquiv.toLieHom (L := lieAlgCat G hG) (L' := lieAlgCat G hG)
    (adjointLieEquiv G hG g⁻¹))

/-- `Ǧ/Ǔ`, realized as the orbit `Ǧ · v₀ ⊆ V` of the highest weight vector.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.2, unnumbered.
Catalogue: rt-con-schemes-c-c. -/
def basicAffineSpace : Set (∀ i, V i) := Set.range fun g i => act (D.ρ i) g (D.v₀ i)

/-- The affine closure `\overline{Ǧ/Ǔ}`: the Zariski closure of `Ǧ · v₀` in `V`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.2, unnumbered.
Catalogue: rt-con-schemes-c-c. -/
def basicAffineClosure : Set (∀ i, V i) := Module.zariskiClosure K D.basicAffineSpace

/-- `C_ĝ̃ ⊆ ǧ × Ǧ/Ǔ`: the preimage of `ĝ̃ ⊆ ǧ × B` under `ǧ × Ǧ/Ǔ → ǧ × B`, i.e. the pairs
`(x, g v₀)` with `x ∈ Ad(g) 𝔟₀`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.2, unnumbered.
Catalogue: rt-con-schemes-c-c. -/
def grothendieckBasicAffine : Set (lieAlgCat G hG × ∀ i, V i) :=
  {p | ∃ g, (fun i => act (D.ρ i) g (D.v₀ i)) = p.2 ∧
    (D.borel g, p.1) ∈ LieSubalgebra.partialGrothendieckSpringer (Set.range D.borel)}

/-- `C̄_ĝ̃ ⊆ ǧ × ť × \overline{Ǧ/Ǔ}`: the triples `(x, t, v)` with `x(v) = t(v)`, where `t` acts on
`V_i` by `⟨λ_i, t⟩`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.2, unnumbered.
Catalogue: rt-con-schemes-c-c. -/
def grothendieckBasicAffineClosure : Set (lieAlgCat G hG × D.Cartan × ∀ i, V i) :=
  {p | p.2.2 ∈ D.basicAffineClosure ∧
    ∀ i, (D.ρ i).lieAlgebraToEnd (ofVec p.1) (p.2.2 i) = D.weight i p.2.1 • p.2.2 i}

end HighestWeightOrbitDatum
end LieModule

namespace ComplementaryLemmas.SerreAction

variable (K B : Type u) [Field K] [CommRing B] [HopfAlgebra K B]

/-- The finite-dimensional algebraic representations of `H × G_m`, for the affine group `H` with the
ring of functions `B`. -/
abbrev ProductRep : Type (u + 1) := FDComod K (B ⊗[K] LaurentPolynomial K)

/-- A function `f` on `H` as the function `(h, c) ↦ c f(h)` on `H × G_m`. -/
def weightOne : B →ₗc[K] B ⊗[K] LaurentPolynomial K where
  __ := (TensorProduct.mk K B (LaurentPolynomial K)).flip (LaurentPolynomial.T 1)
  counit_comp := LinearMap.ext fun f => by simp
  map_comp_comul := LinearMap.ext fun f => by
    change _ = Coalgebra.comul (R := K) (f ⊗ₜ[K] (LaurentPolynomial.T 1 : LaurentPolynomial K))
    rw [TensorProduct.comul_tmul, LaurentPolynomial.comul_T, LinearMap.comp_apply]
    induction Coalgebra.comul (R := K) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
    | tmul x y => simp

end ComplementaryLemmas.SerreAction

namespace Projectivization

open ComplementaryLemmas.SerreAction

section Cone

variable (K : Type u) {W : Type u} [Field K] [AddCommGroup W] [Module K W]

/-- The punctured affine cone `{w ≠ 0 | [w] ∈ X}` over `X ⊆ ℙ(W)` (the preimage of `S`).
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.2.1, item (5).
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
def puncturedCone (X : Set (Projectivization K W)) : Set W := {w | ∃ hw : w ≠ 0, mk K w hw ∈ X}

/-- The affine cone `C ⊆ W` over `X̄`, where `X̄` is the closure of `X` in `ℙ(W)`: the Zariski closure
of the punctured cone over `X`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.2.1, item (5).
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
def affineCone (X : Set (Projectivization K W)) : Set W :=
  Module.zariskiClosure K (puncturedCone K X)

/-- The preimage in `C` of the boundary `∂S' = S' - S`: the vertex and the cone over `X̄ - X`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.2.1, item (5).
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
def coneBoundary (X : Set (Projectivization K W)) : Set W := affineCone K X \ puncturedCone K X

/-- The homogeneous coordinate ring `R = O(C)`: polynomials on `W` modulo those vanishing on `C`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.2.1, item (5).
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
abbrev homogeneousCoordinateRing (X : Set (Projectivization K W)) : Type u :=
  MvPolynomial (Module.Dual K W) K ⧸
    MvPolynomial.vanishingIdeal K ((fun w (f : Module.Dual K W) => f w) '' affineCone K X)

end Cone

/-- A linearization of the action of an affine algebraic group `H` on `X`: a linear action of `H` on
`W = A^{n+1}`, that is, an algebraic representation, and an `H`-stable locally closed `X ⊆ ℙ(W)`
(the image of the embedding `X → ℙ^n`); `S = X/H` and `S' = C/(H × G_m)`. The group is given by its
ring of functions `B`, a Hopf algebra of finite type over an algebraically closed field `K` of
characteristic zero, and `X` by its points over `K`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.2.1, item (5).
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
structure LinearizedEmbedding {K B : Type u} [Field K] [IsAlgClosed K] [CharZero K] [CommRing B]
    [HopfAlgebra K B] [Algebra.FiniteType K B] (W : FDComod K B) where
  /-- The image of the embedding `X → ℙ(W)`. -/
  X : Set (Projectivization K W)
  stable (h : B →ₐ[K] K) (w : W) :
    w ∈ puncturedCone K X → FDComod.act h.toLinearMap W w ∈ puncturedCone K X
  isLocallyClosed : ∃ T : Set W, Module.zariskiClosure K T = T ∧
    puncturedCone K X = affineCone K X \ T

variable {K B : Type u} [Field K] [CommRing B] [HopfAlgebra K B] (W : FDComod K B)

/-- `R₁ = W*` as a representation of `H × G_m`: `(h, c) f = c · (f ∘ h⁻¹)` (weight `1`).
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.2.1, item (5).
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
def degreeOneDual : ProductRep K B := W.dual.restrict (weightOne K B)

/-- `(W*)^{⊗d} = R₁^{⊗d}` as a representation of `H × G_m` (of `G_m`-weight `d`):
`(W*)^{⊗0}` is the unit and `(W*)^{⊗(d+1)} = W* ⊗ (W*)^{⊗d}`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.2.1, item (5).
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
def dualTensorPow : ℕ → ProductRep K B
  | 0 => 𝟙_ _
  | d + 1 => degreeOneDual W ⊗ dualTensorPow d

/-- The value `f₁(w) ⋯ f_d(w)` of `f₁ ⊗ ⋯ ⊗ f_d ∈ (W*)^{⊗d}` at `w ∈ W`. A tensor maps to
`0` in `R_d` (lies in the degree-`d` part `I_d` of the ideal of `C`) iff it vanishes on `C`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.2.1, item (5).
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
def evalTensorPow (w : W) : (d : ℕ) → dualTensorPow W d →ₗ[K] K
  | 0 => LinearMap.id
  | d + 1 => TensorProduct.lift
      ((LinearMap.mul K K ∘ₗ Module.Dual.eval K W w).compl₂ (evalTensorPow w d))

end Projectivization

namespace CategoryTheory

open ComplementaryLemmas.SerreAction Projectivization

variable {K B : Type u} [Field K] [CommRing B] [HopfAlgebra K B] {W : FDComod K B}

/-- The iterated action `(W*)^{⊗d} ⊙ X → X`, `(f₁ ⊗ ⋯ ⊗ f_d) ⊙ x ↦ f₁ · (⋯ (f_d · x))`,
of `mul : W* ⊙ - → 𝟭`; at `d = 0` it is the unitor `𝟙 ⊙ X ≅ X`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.2.1, item (5).
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
def dualTensorPowMul {A : Type*} [Category A] [MonoidalLeftAction (ProductRep K B) A]
    (mul : MonoidalLeftAction.actionLeft A (degreeOneDual W) ⟶ 𝟭 A) :
    (d : ℕ) → (X : A) → (dualTensorPow W d ⊙ₗ X ⟶ X)
  | 0, X => (λₗ X).hom
  | d + 1, X => (αₗ _ _ X).hom ≫ (degreeOneDual W ⊴ₗ dualTensorPowMul mul d X) ≫ mul.app X

/-- The data of the Serre-type construction of an `S`-linear structure on `D^b(A)`, for a
`K`-linear abelian category `A`: an action of `Rep(H × G_m)`, the finite-dimensional algebraic
representations, on `A` by exact functors, additive and `K`-linear in the representation (`A` is a
module category over `Rep(H × G_m)`), and the action `W* ⊙ X → X` of the generators `R₁ = W*` of
`R = O(C)` on `A_deeq`. It is a map of `Rep(H × G_m)`-module functors (`mul_{V ⊙ X}` is `V ⊙ mul_X`
after the braiding `W* ⊗ V ≅ V ⊗ W*`), so that the `R`-action commutes with the
`Rep(H × G_m)`-action and descends to `A_deeq`; since it is also natural, the generators commute
with each other. It is subject to the relations of `R`: the degree-`d` part `I_d ⊆ (W*)^{⊗d}` of
the ideal of `C` acts by zero through the iterated action, so that the action is one of
`R = Sym(W*)/I(C)`, not only of `Sym(W*)`. This is a linear structure over `S' = C/(H × G_m)`. It is
one over the open substack `S` because the perfect complexes on `S'` that vanish on `S` act by zero.
These are generated by the Koszul complexes `Λ^•V ⊗ O` of maps `V → R_d` whose image has no common
zero on the punctured cone over `X`, so the last law says that no object other than `0` is killed by
such an image.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.2.1, item (5).
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
structure SerreLinearStructure [IsAlgClosed K] [CharZero K] [Algebra.FiniteType K B]
    (E : LinearizedEmbedding W) (A : Type*) [Category A] [Abelian A] [Linear K A] where
  /-- The action of `Rep(H × G_m)` (finite-dimensional algebraic representations) on `A`. -/
  action : MonoidalLeftAction (ProductRep K B) A
  preservesFiniteLimits (V : ProductRep K B) :
    letI := action; PreservesFiniteLimits (MonoidalLeftAction.actionLeft A V)
  preservesFiniteColimits (V : ProductRep K B) :
    letI := action; PreservesFiniteColimits (MonoidalLeftAction.actionLeft A V)
  /-- `V ↦ V ⊙ X` is additive. -/
  actionHomLeft_add {V V' : ProductRep K B} (f g : V ⟶ V') (X : A) :
    letI := action; ((f + g) ⊵ₗ X) = (f ⊵ₗ X) + (g ⊵ₗ X)
  /-- `V ↦ V ⊙ X` is `K`-linear. -/
  actionHomLeft_smul (c : K) {V V' : ProductRep K B} (f : V ⟶ V') (X : A) :
    letI := action; ((c • f) ⊵ₗ X) = c • (f ⊵ₗ X)
  /-- The action of the generators `R₁ = W*` on `A_deeq`. -/
  mul : letI := action; MonoidalLeftAction.actionLeft A (degreeOneDual W) ⟶ 𝟭 A
  /-- `mul` is a map of `Rep(H × G_m)`-module functors: on `V ⊙ X` it is `V ⊙ mul_X` after the
  braiding `W* ⊗ V ≅ V ⊗ W*`. -/
  mul_compatible (V : ProductRep K B) (X : A) : letI := action
    mul.app (V ⊙ₗ X) = (αₗ (degreeOneDual W) V X).inv ≫ ((β_ (degreeOneDual W) V).hom ⊵ₗ X) ≫
      (αₗ V (degreeOneDual W) X).hom ≫ (V ⊴ₗ mul.app X)
  /-- The relations of `R`: a map `V → (W*)^{⊗d}` with image in `I_d` (vanishing on `C`) acts by
  zero through the iterated action `(W*)^{⊗d} ⊙ X → X`. -/
  mul_relations (d : ℕ) (V : ProductRep K B) (φ : V ⟶ dualTensorPow W d)
    (hφ : ∀ v : V, ∀ w ∈ affineCone K E.X,
      evalTensorPow W w d (FDComod.Hom.toLinearMap φ v) = 0) (X : A) :
    letI := action; (φ ⊵ₗ X) ≫ dualTensorPowMul mul d X = 0
  /-- The boundary `S' - S` acts by zero: an object `X` is `0` if functions without common zero on
  `S`, the image of a map `V → (W*)^{⊗d}`, act on it by zero. -/
  isZero_of_boundary (d : ℕ) (V : ProductRep K B) (φ : V ⟶ dualTensorPow W d)
    (hφ : ∀ w ∈ puncturedCone K E.X, ∃ v : V,
      evalTensorPow W w d (FDComod.Hom.toLinearMap φ v) ≠ 0) (X : A) :
    letI := action; (φ ⊵ₗ X) ≫ dualTensorPowMul mul d X = 0 → IsZero X

end CategoryTheory
