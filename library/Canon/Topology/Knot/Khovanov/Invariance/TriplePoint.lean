import Canon.Algebra.Homology.HomotopyCategory.Additive
import Canon.Topology.Knot.Khovanov.Complex
import Canon.Topology.Knot.Khovanov.Invariance
import Canon.Topology.Knot.Khovanov.Cube
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

noncomputable section
open CategoryTheory Limits MonoidalCategory

universe u v w
namespace Khovanov.PlaneDiagram.CubeOfResolutions

variable {D : PlaneDiagram} (Q : D.CubeOfResolutions)

/-- The integral complex `C(D)` (`c = 0`, the functor `F̄`): `C(D) ⊗_{ℤ[c]} ℤ` along `c ↦ 0`.
See more: Khovanov, A categorification of the Jones polynomial, §7.1, eq. (152).
Catalogue: qt-def-integral-chain-complex-c-d-and-its-normalization-c-d. -/
def integralComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  ((ModuleCat.extendScalars (MvPolynomial.constantCoeff : GroundRing →+* ℤ)).mapHomologicalComplex
    _).obj Q.signedCubeComplex

/-- The normalised integral complex `C(D)[x(D)]`, `x(D) = n₋`.
See more: Khovanov, A categorification of the Jones polynomial, §7.1, eq. (152).
Catalogue: qt-def-integral-chain-complex-c-d-and-its-normalization-c-d. -/
def integralNormalizedComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (CochainComplex.shiftFunctor (ModuleCat.{0} ℤ) D.numNeg).obj Q.integralComplex

/-- The grading of `C̄(D)` over `ℤ`, on `C̄^i = C^{i + n₋}`: the image of
`C^{i + n₋}_{j + 2n₋ − n₊}(D)` under `x ↦ 1 ⊗ x` (the shift `{2x(D) − y(D)}`, `y(D) = n₊`).
See more: Khovanov, A categorification of the Jones polynomial, §7.1, eq. (152).
Catalogue: qt-def-integral-chain-complex-c-d-and-its-normalization-c-d. -/
def integralNormalizedGrading (i j : ℤ) : Submodule ℤ (Q.integralComplex.X (i + D.numNeg)) :=
  (Q.chainGrading (i + D.numNeg) (j + 2 * D.numNeg - D.numPos)).map
    (TensorProduct.mk GroundRing ((ModuleCat.restrictScalars (MvPolynomial.constantCoeff :
      GroundRing →+* ℤ)).obj (ModuleCat.of ℤ ℤ)) _ (1 : ℤ)).toAddMonoidHom.toIntLinearMap

end Khovanov.PlaneDiagram.CubeOfResolutions

namespace InstantonCube

variable {N : ℕ} (b₀ : (Fin N → ℤ) → ℕ)

/-- `ι(v, u) = |v − u|₁ − b₀(K_v) + b₀(K_u)`, the degree of the map of `S_vu` (`b₀` the number of
components of each resolution).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §7.4, unnumbered.
Catalogue: qt-def-absolute-4-grading-on-the-cube-of-resolutions-complexes. -/
def iota (v u : Fin N → ℤ) : ℤ := ∑ k, |v k - u k| - b₀ v + b₀ u

/-- The shift `A⟨n⟩` of a `ℤ/4`-graded group, `A⟨n⟩_i = A_{i+n}`: a generator of `A` in degree `i`
is in degree `i − n` of `A⟨n⟩`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §7.4, unnumbered.
Catalogue: qt-def-absolute-4-grading-on-the-cube-of-resolutions-complexes. -/
def shift {M : Type u} [AddCommGroup M] (A : ZMod 4 → AddSubgroup M) (n : ℤ) :
    ZMod 4 → AddSubgroup M :=
  fun i => A (i + n)

/-- `j(v′) = −ι(v′, u) − |v′ − u|₁ − n + b₀(K_u) − b₀(K_w)`, `n = |v − u|₁`, `w = 2v − u`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §7.4, unnumbered.
Catalogue: qt-def-absolute-4-grading-on-the-cube-of-resolutions-complexes. -/
def cubeShift (v u v' : Fin N → ℤ) : ℤ :=
  -iota b₀ v' u - ∑ k, |v' k - u k| - ∑ k, |v k - u k| + b₀ u - b₀ (fun k => 2 * v k - u k)

/-- Absolute `ℤ/4` gradings on all the complexes `C_v`: each `gr v` is a `ℤ/4` grading of `C_v`
(`C_v = ⊕_i gr v i`), the differential `f_{vv}` has degree `−1` (so `(C_v, f_{vv})`, when a
complex, is `ℤ/4`-graded; `f_{vv}² = 0` is not asserted, `f` being arbitrary), and for
`v ≥ v′`, `|v − v′|₁ = 1`, the map `f_{vv′}` has degree
`1 − b₀(K_v) + b₀(K_{v′})`. Not claimed: that `gr w` refines the relative `ℤ/4` grading of the
complex `(C_w, f_{ww})` computing `I^ω(K_w)` (no instanton Floer complex in the library).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §7.4, unnumbered.
Catalogue: qt-def-absolute-4-grading-on-the-cube-of-resolutions-complexes. -/
def IsAbsoluteGrading {C : (Fin N → ℤ) → Type u} [∀ v, AddCommGroup (C v)]
    (gr : ∀ v, ZMod 4 → AddSubgroup (C v)) (f : ∀ v v', C v →+ C v') : Prop :=
  (∀ v, DirectSum.IsInternal (gr v)) ∧ (∀ v i, ∀ x ∈ gr v i, f v v x ∈ gr v (i - 1)) ∧
  ∀ v v', v' ≤ v → ∑ k, |v k - v' k| = 1 → ∀ i, ∀ x ∈ gr v i,
    f v v' x ∈ gr v' (i + ((1 - b₀ v + b₀ v' : ℤ) : ZMod 4))

/-- The grading of `C[vu] = ⊕_{v ≥ v′ ≥ u} C_{v′}⟨j(v′)⟩`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §7.4, unnumbered.
Catalogue: qt-def-absolute-4-grading-on-the-cube-of-resolutions-complexes. -/
def cubeGrading {C : (Fin N → ℤ) → Type u} [∀ v, AddCommGroup (C v)]
    (gr : ∀ v, ZMod 4 → AddSubgroup (C v)) (v u : Fin N → ℤ) (i : ZMod 4) :
    AddSubgroup (DirectSum {v' // u ≤ v' ∧ v' ≤ v} fun v' => C v'.1) :=
  ⨆ v' : {v' // u ≤ v' ∧ v' ≤ v}, (shift (gr v'.1) (cubeShift b₀ v u v'.1) i).map
    (DirectSum.of (fun v' : {v' // u ≤ v' ∧ v' ≤ v} => C v'.1) v')

end InstantonCube

namespace CategoryTheory.CommCube

variable {S : Type u} [Category.{w} S] [MonoidalCategory S]

/-- The internal tensor product `(V ⊗ W)(T) = V(T) ⊗ W(T)` of two `I`-cubes: Mathlib's pointwise
tensor product `V ⊗ W` of functors `Finset I ⥤ S` (`functorCategoryMonoidal`). The source's
`I` is a finite set; here `I` is any type (wider), and users needing finiteness add `[Fintype I]`.
The source's `V ⊗ E_I` (a skew cube, mixed coefficient categories) is not an instance. The equations
`(tensor V W).obj T = V.obj T ⊗ W.obj T` and `(tensor V W).map f = V.map f ⊗ₘ W.map f` are
stated as `tensor_obj` and `tensor_map`.
See more: Khovanov, A functor-valued invariant of tangles, §3.3, unnumbered.
Catalogue: qt-def-internal-and-external-tensor-products-of-cubes. -/
abbrev tensor {I : Type v} (V W : CommCube I S) : CommCube I S :=
  V ⊗ W

/-- The external tensor product `(V ⊠ W)(T₁ ⊔ T₂) = V(T₁) ⊗ W(T₂)`, an `(I₁ ⊔ I₂)`-cube: Mathlib's
external product `externalProduct V W : Finset I₁ × Finset I₂ ⥤ S` after `T ↦ (T ∩ I₁, T ∩ I₂)`.
The source's I₁, I₂ are finite sets; here any types (wider); users needing finiteness
add `[Fintype I₁] [Fintype I₂]`.
See more: Khovanov, A functor-valued invariant of tangles, §3.3, unnumbered.
Catalogue: qt-def-internal-and-external-tensor-products-of-cubes. -/
def boxTensor {I₁ I₂ : Type v} (V : CommCube I₁ S) (W : CommCube I₂ S) : CommCube (I₁ ⊕ I₂) S :=
  (Monotone.functor (f := Finset.toLeft) Finset.toLeft_monotone).prod'
    (Monotone.functor (f := Finset.toRight) Finset.toRight_monotone) ⋙ externalProduct V W

/-- The dual cube `V*(L) = V(I \ L)*` of a cube of graded `R`-modules, with structure maps the
duals of those of `V` (`GradedModule.dualFunctor`).
See more: Khovanov, A categorification of the Jones polynomial, §7.3, unnumbered.
Catalogue: qt-def-dual-commutative-i-cube. -/
def dual {I : Type v} [Fintype I] [DecidableEq I] (R : Type u) [CommRing R]
    (V : CommCube I (GradedObject ℤ (ModuleCat.{u} R))) :
    CommCube I (GradedObject ℤ (ModuleCat.{u} R)) :=
  { obj L := Opposite.op Lᶜ
    map h := (homOfLE (Finset.compl_subset_compl.2 (leOfHom h))).op } ⋙ V.op ⋙
      GradedModule.dualFunctor R

end CategoryTheory.CommCube

namespace CategoryTheory.SkewCube

open CochainComplex.HomComplex
variable {I : Type} [DecidableEq I] [Fintype I] {R : Type u} [CommRing R]
  (W : SkewCube I (ModuleCat.{v} R))

/-- The summand `⊕_{|L| = n, P(L)} W(L)` of `C^n(W)`: for `P = (p ∈ L ↔ u, q ∈ L ↔ v, r ∈ L ↔ w)`
it is `C(D(∗uvw))[−u−v−w]{−u−v−w}`, for `P = (r ∈ L)` it is `C(D(∗1))[−1]{−1}`.
See more: Khovanov, A categorification of the Jones polynomial, §5.4, unnumbered, eq. (122).
Catalogue: qt-con-submodules-x1-x2-x3-of-c-d1-for-the-triple-point-move. -/
def summandOver (P : Finset I → Prop) (n : ℤ) : Submodule R (W.complexX n) :=
  ⨆ (L : {L : Finset I // (L.card : ℤ) = n}) (_ : P L.1),
    LinearMap.range (biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom

variable {W} {p q r : I} {gr : ∀ n : ℤ, ℤ → Submodule ℤ (W.complexX n)}

variable (W p q r) in
/-- `X₂ = {x + d y | x, y ∈ C(D1(∗000))}`; `Y₂` with `p, q` swapped.
See more: Khovanov, A categorification of the Jones polynomial, §5.4, unnumbered, eq. (125).
See more: Khovanov, A categorification of the Jones polynomial, §5.4, unnumbered, eq. (128).
Catalogue: qt-con-submodules-x1-x2-x3-of-c-d1-for-the-triple-point-move,
qt-con-submodules-y1-y2-y3-of-c-d2-for-the-triple-point-move. -/
def triplePointX₂ (n : ℤ) : Submodule R (W.complexX n) :=
  W.summandOver (fun L => p ∉ L ∧ q ∉ L ∧ r ∉ L) n ⊔
    (W.summandOver (fun L => p ∉ L ∧ q ∉ L ∧ r ∉ L) (n - 1)).map (W.complex.d (n - 1) n).hom

end CategoryTheory.SkewCube
