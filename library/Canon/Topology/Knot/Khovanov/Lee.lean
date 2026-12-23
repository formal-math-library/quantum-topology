import Canon.Topology.Knot.Khovanov.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

open CategoryTheory
open scoped TensorProduct

noncomputable section

universe u v

namespace Khovanov

/-- The algebra `A′ = R[x]/(x² - 1)` of Lee, realised as the quadratic algebra of Mathlib in
which `ω² = 1 + 0 ω`. Only the part `(V, m′, ι)` of Rasmussen's TQFT `A′` is recorded, obtained
from equation (3) by setting `v₊ = 1` and `v₋ = ω`; the source does not print the quotient
presentation, which is a choice of this library. No TQFT is constructed. For the remaining
structure, the counit (`ε(v₊) = 0`, `ε(v₋) = 1`) is `Lee.frobeniusAlgebra.form`, while `Δ′` is
`Lee.comul` transported through `Lee.equiv`.
See more: Rasmussen, Khovanov homology and the slice genus, §2.3, unnumbered, prose, equation (3).
Catalogue: qt-def-lee-s-deformation-of-khovanov-s-frobenius-algebra. -/
abbrev LeeAlgebra (R : Type u) [CommRing R] :
    Type u :=
  QuadraticAlgebra R 1 0

namespace Lee

variable (R : Type u) [CommRing R]

/-- The map `m^Φ : A ⊗ A → A` of Lee. Among the basis tensors only `x ⊗ x` has a nonzero image,
namely `1`.
See more: Lee, An endomorphism of the Khovanov invariant, §4.1, unnumbered
('Definition (on chain level)').
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
def mulPhi :
    (DualNumber R ⊗[R] DualNumber R) →ₗ[R] DualNumber R :=
  Algebra.linearMap R (DualNumber R) ∘ₗ TensorProduct.lift
    ((LinearMap.mul R R).compl₁₂
      (TrivSqZeroExt.sndHom R R)
      (TrivSqZeroExt.sndHom R R))

/-- The map `Δ^Φ : A → A ⊗ A` of Lee, which kills `1` and sends `x` to `1 ⊗ 1`.
See more: Lee, An endomorphism of the Khovanov invariant, §4.1, unnumbered
('Definition (on chain level)').
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
def comulPhi :
    DualNumber R →ₗ[R] (DualNumber R ⊗[R] DualNumber R) :=
  (TrivSqZeroExt.sndHom R R).smulRight <|
    (1 : DualNumber R) ⊗ₜ (1 : DualNumber R)

/-- Lee's deformed product on `V`, `m′ = m^{Φ+d} = m + m^Φ`, written `m′` by Rasmussen.
We take the sum as the definition, although §4.3.1 prints a table in `a`, `b` instead. That table
is valid over any commutative `R` (`Khovanov.Lee.Agreement.mul_a_b`), but it pins the map down
only if `2` is a unit, which is exactly when `{a, b}` is a basis. The source has `R = ℚ`; here
`R` is an arbitrary commutative ring.
See more: Lee, An endomorphism of the Khovanov invariant, §4.3.1, unnumbered.
Catalogue: qt-def-change-of-variables-a-b-and-the-perturbed-co-multiplication. -/
def mul :
    (DualNumber R ⊗[R] DualNumber R) →ₗ[R] DualNumber R :=
  LinearMap.mul' R (DualNumber R) +
    mulPhi R

/-- Lee's deformed coproduct on `V`, `Δ′ = Δ^{Φ+d} = Δ + Δ^Φ`, written `Δ′` by Rasmussen.
We take the sum as the definition, although §4.3.1 prints a table in `a`, `b` instead. That table
is valid over any commutative `R` (`Khovanov.Lee.Agreement.comul_a_b`), but it pins the map down
only if `2` is a unit, which is exactly when `{a, b}` is a basis. The source has `R = ℚ`; here
`R` is an arbitrary commutative ring.
See more: Lee, An endomorphism of the Khovanov invariant, §4.3.1, unnumbered.
Catalogue: qt-def-change-of-variables-a-b-and-the-perturbed-co-multiplication. -/
def comul :
    DualNumber R →ₗ[R] (DualNumber R ⊗[R] DualNumber R) :=
  Khovanov.comul R + comulPhi R

/-- The element `a = v₋ + v₊` of `V`, that is `x + 1`, under the identification `v₊ = 1`,
`v₋ = x = ε`. It coincides with `b` when `2 = 0`.
See more: Rasmussen, Khovanov homology and the slice genus, §2.4, unnumbered, prose.
Catalogue: qt-def-lee-s-canonical-basis-a-v-v-b-v-v. -/
def a :
    DualNumber R :=
  DualNumber.eps + 1

/-- The element `b = v₋ - v₊` of `V`, that is `x - 1`, under the identification `v₊ = 1`,
`v₋ = x = ε`. It coincides with `a` when `2 = 0`.
See more: Rasmussen, Khovanov homology and the slice genus, §2.4, unnumbered, prose.
Catalogue: qt-def-lee-s-canonical-basis-a-v-v-b-v-v. -/
def b :
    DualNumber R :=
  DualNumber.eps - 1

/-- The linear identification of the module underlying `A` with that of `A′`, taking `(r, s)` to
`r + s ω`; thus `v₊ = 1` goes to `1` and `v₋ = x` goes to `ω`. Under it `Lee.mul` becomes
multiplication in `A′`: see `Khovanov.Lee.Agreement.equiv_mul`, and
`Khovanov.Lee.Sanity.equiv_mul` for the case of `ℚ`. The map is an auxiliary of this library and
is not printed in the source.
See more: Rasmussen, Khovanov homology and the slice genus, §2.3, unnumbered, prose, equation (3).
Catalogue: qt-def-lee-s-deformation-of-khovanov-s-frobenius-algebra. -/
def equiv :
    DualNumber R ≃ₗ[R] LeeAlgebra R where
  toFun p := ⟨p.fst, p.snd⟩
  invFun q := TrivSqZeroExt.inl q.re + TrivSqZeroExt.inr q.im
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  right_inv q := by
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

/-- When `2` is a unit, `{a, b}` is a basis of `V`; it is obtained by applying the matrix
`!![1, -1; 1, 1]` to `{v₊, v₋}`. The coordinates of `a` and `b` with respect to `(v₊, v₋)` are
read from the columns of that matrix and not from its rows, as checked in
`Khovanov.Lee.Agreement.basis_zero_one`.
See more: Rasmussen, Khovanov homology and the slice genus, §2.4, unnumbered, prose.
Catalogue: qt-def-lee-s-canonical-basis-a-v-v-b-v-v. -/
def basis (hTwo : IsUnit (2 : R)) :
    Module.Basis (Fin 2) R (DualNumber R) :=
  (Pi.basisFun R (Fin 2)).map
      (Matrix.toLinearEquiv'
        !![1, -1; 1, 1]
        (Matrix.invertibleOfIsUnitDet
          (A := !![(1 : R), -1; 1, 1])
          (by
            have hdet : Matrix.det !![(1 : R), -1; 1, 1] = 2 := by
              rw [Matrix.det_fin_two_of]
              ring
            rw [hdet]
            exact hTwo)))
    |>.map ((equiv R).trans <| QuadraticAlgebra.linearEquivTuple _ _).symm

/-- The Frobenius algebra `(A′, ε′)` of Lee over a field `F`: the algebra is `F[x]/(x² - 1)` and
the form takes `1` to `0` and `x` to `1`. The structure has no field for `Δ′`, and no TQFT is
declared.
See more: Rasmussen, Khovanov homology and the slice genus, §2.3, unnumbered, prose, equation (3).
Catalogue: qt-def-lee-s-deformation-of-khovanov-s-frobenius-algebra. -/
def frobeniusAlgebra (F : Type v) [Field F] :
    CommFrobeniusAlgebra.{v, v} F where
  carrier := LeeAlgebra F
  form := QuadraticAlgebra.imₗ _ _
  isFrobeniusForm :=
    { finite := inferInstance
      eq_bot_of_le_ker := fun I hI => by
        refine (Submodule.eq_bot_iff I).2 fun w hw => ?_
        -- The form reads off the imaginary part of `w`, and the real part of `w` from `ω w`.
        have him := hI w hw
        have hre := hI _ (I.mul_mem_left QuadraticAlgebra.omega hw)
        simp only [zero_mul, one_mul, add_zero, zero_add, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.imₗ_apply, QuadraticAlgebra.omega_im,
          QuadraticAlgebra.omega_re] at hre him
        exact QuadraticAlgebra.ext hre him }

/-- For `φ : M → N`, the adjoint `φ*` with respect to the inner products in which `β` and `γ`
are orthonormal (`Module.Basis.toDual`). In these bases it is given by transposing the matrix
of `φ`.
See more: Lee, An endomorphism of the Khovanov invariant, §4.4.2, unnumbered.
Catalogue: qt-def-inner-product-on-the-lee-chain-complex-and-the-adjoint-d. -/
def adjoint {m n M N : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (β : Module.Basis m R M) (γ : Module.Basis n R N) (φ : M →ₗ[R] N) :
    N →ₗ[R] M :=
  Matrix.toLin γ β (LinearMap.toMatrix β γ φ).transpose

/-- The map `ρ′₁ : V → V ⊗ V` used by Rasmussen for the Reidemeister I move, the new circle being
the second tensor factor. Its values are `ρ′₁(v₊) = v₊ ⊗ v₋ - v₋ ⊗ v₊` and
`ρ′₁(v₋) = v₋ ⊗ v₋ - v₊ ⊗ v₊`.
See more: Rasmussen, Khovanov homology and the slice genus, §6, unnumbered, Reidemeister I Move,
Figure 5.
Catalogue: qt-con-the-chain-map-1-realizing-invariance-of-the-lee-complex-unde. -/
def rho1 :
    DualNumber R →ₗ[R] (DualNumber R ⊗[R] DualNumber R) :=
  (TrivSqZeroExt.fstHom R R R).toLinearMap.smulRight ((1 : DualNumber R) ⊗ₜ DualNumber.eps -
      DualNumber.eps ⊗ₜ (1 : DualNumber R)) +
    (TrivSqZeroExt.sndHom R R).smulRight (DualNumber.eps ⊗ₜ[R] (DualNumber.eps : DualNumber R) -
      1 ⊗ₜ 1)

variable {R} {α β : Type*}

/-- The merge map of Lee attached to `p : α → β`: tensor factors lying over the same point of `β`
are multiplied by `m′`, the product of `A′`. To recover the `m′` of equation (3) one needs `p`
surjective and `Fintype.card α = Fintype.card β + 1`. For any other `p` the map still takes the
product in `A′` over each fibre, with value `1` on empty fibres.
See more: Rasmussen, Khovanov homology and the slice genus, §2.3, unnumbered, prose, equation (3).
Catalogue: qt-def-lee-s-deformation-of-khovanov-s-frobenius-algebra. -/
def mulAlong [Fintype α] [DecidableEq β] (p : α → β) :
    (⨂[R] _ : α, DualNumber R) →ₗ[R]
      ⨂[R] _ : β, DualNumber R :=
  LinearEquiv.arrowCongr
    (PiTensorProduct.congr fun _ ↦ equiv R).symm
    (PiTensorProduct.congr fun _ ↦ equiv R).symm
    (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra R α (⨂[R] _ : β, LeeAlgebra R)).compLinearMap fun j =>
        (PiTensorProduct.singleAlgHom (R := R)
          (A := fun _ : β => LeeAlgebra R) (p j)).toLinearMap))

/-- The split map of Lee attached to `p : β → α` and a section `s` of it, given by
`Δ′(u) = Δ′(1) (u ⊗ 1)` where `Δ′(1) = 1 ⊗ ω + ω ⊗ 1`. To recover the `Δ′` of equation (3) one
needs `Function.LeftInverse p s` and `Fintype.card β = Fintype.card α + 1`. Otherwise the value
carries no meaning: it is zero if `s ∘ p = id`, it involves a sum of `Δ′(1)` factors if more than
one `c` qualifies, and, among further degenerate cases, an `s` that is not injective also merges
circles by way of `mulAlong s`.
See more: Rasmussen, Khovanov homology and the slice genus, §2.3, unnumbered, prose, equation (3).
Catalogue: qt-def-lee-s-deformation-of-khovanov-s-frobenius-algebra. -/
def comulAlong [Fintype α] [Fintype β] [DecidableEq β]
    (p : β → α) (s : α → β) :
    (⨂[R] _ : α, DualNumber R) →ₗ[R]
      ⨂[R] _ : β, DualNumber R :=
  LinearEquiv.arrowCongr
      (PiTensorProduct.congr fun _ ↦ equiv R).symm
      (PiTensorProduct.congr fun _ ↦ equiv R).symm
      (PiTensorProduct.mul
        (∑ c ∈ Finset.univ.filter fun c => s (p c) ≠ c,
          TensorProduct.lift
            (PiTensorProduct.mul.compl₁₂
              (PiTensorProduct.singleAlgHom (R := R)
                (A := fun _ : β => LeeAlgebra R) (s (p c))).toLinearMap
              (PiTensorProduct.singleAlgHom (R := R)
                (A := fun _ : β => LeeAlgebra R) c).toLinearMap)
            (1 ⊗ₜ QuadraticAlgebra.omega +
              QuadraticAlgebra.omega ⊗ₜ 1))) ∘ₗ
    mulAlong s

variable {Y : Type u} [Fintype Y] [DecidableEq Y]
  {state : (Y → Bool) → Set (ℝ × ℝ)}
  [∀ w, Fintype (ConnectedComponents (state w))]
  {saddle : ∀ w y, w y = false →
    CubeModule R state w →ₗ[R] CubeModule R state (Function.update w y true)}

variable (state) in
open Classical in
/-- For `2` a unit, the basis of the chain group `⊕_{|w| - n = k} V^{⊗ components of state w}` made
of monomials in `a` and `b`. An index `⟨w, labelling⟩` stands for the pure tensor at the vertex
`w` whose factor at each component of `state w` is `a` if the label is `0` and `b` if it is `1`.
This basis is orthonormal for Lee's inner product.
See more: Lee, An endomorphism of the Khovanov invariant, §4.4.2, unnumbered.
Catalogue: qt-def-inner-product-on-the-lee-chain-complex-and-the-adjoint-d. -/
def chainBasis (hTwo : IsUnit (2 : R)) (n k : ℤ) :
    Module.Basis
      (Σ w : Vertex Y n k, ConnectedComponents (state w.1) → Fin 2)
      R (ChainGroup R state n k) :=
  DFinsupp.basis fun _ ↦
    Basis.piTensorProduct fun _ ↦ basis R hTwo

/-- A Lee cube over the Khovanov cube complex `K`. Its edge maps `S′_e` are `m′` where `S_e` is
`m`, and `Δ′` where `S_e` is `Δ`, taken along the same maps of components; with the edge signs
of `K` the resulting differential satisfies `d′² = 0`.
See more: Rasmussen, Khovanov homology and the slice genus, §2.3, unnumbered, prose, equation (3).
Catalogue: qt-def-lee-s-deformation-of-khovanov-s-frobenius-algebra. -/
structure LeeCube (K : CubeComplex R state saddle) where
  /-- The map `S′_e` that Lee's theory assigns to an edge. -/
  edge' : ∀ w y, w y = false →
    CubeModule R state w →ₗ[R] CubeModule R state (Function.update w y true)
  /-- Each pair `(S_e, S′_e)` is either `(m, m′)` along a common `p`, or `(Δ, Δ′)` along a common
  `p` and `s`. Nothing is required here of these witnesses: neither surjectivity, nor a
  left-inverse property, nor a count of components. -/
  isSaddlePair : ∀ w y hy,
    open scoped Classical in
    (∃ p, saddle w y hy = Khovanov.mulAlong R p ∧ edge' w y hy = mulAlong p) ∨
      ∃ p s, saddle w y hy = Khovanov.comulAlong R p s ∧
        edge' w y hy = comulAlong p s
  /-- The differential `d′` squares to zero. -/
  d_comp_d : ∀ n k,
    differential R edge' K.sign n (k + 1) ∘ₗ
      differential R edge' K.sign n k = 0

namespace LeeCube

variable {K : CubeComplex R state saddle} (T : LeeCube K)

/-- Auxiliary: the cochain complex with the chain groups of `C(D)` and differential `d′`, its
degrees shifted by the number of `y` for which `sgn y = -1`. The labelling
`sgn` is arbitrary; taking `D.crossingUnit` for a diagram `D` yields the chain groups of
the Lee complex of `D`. -/
def orientedComplex (sgn : Y → ℤˣ) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  let neg : ℤ := (Finset.univ.filter fun y => sgn y = -1).card
  CochainComplex.of
    (fun k => ModuleCat.of R (ChainGroup R state neg k))
    (fun k => ModuleCat.ofHom (differential R T.edge' K.sign neg k))
    (fun k => by
      have hsq := T.d_comp_d neg k
      rw [← ModuleCat.ofHom_comp, hsq, ModuleCat.ofHom_zero])

/-- Auxiliary: the degree `k` cohomology of `T.orientedComplex sgn`, the labelling
`sgn` being arbitrary. With `sgn = D.crossingUnit` for a diagram `D` this is the
Lee homology `Kh′^k(D)`, namely `PlaneDiagram.KhovanovCube.leeHomology`. -/
def homology (sgn : Y → ℤˣ) (k : ℤ) :
    ModuleCat.{u} R :=
  (T.orientedComplex sgn).homology k

open Classical in
/-- The operator `(Φ + d)* = (d′)*` of Lee, adjoint to `d′ : C^k → C^{k+1}` when the monomials in
`a` and `b` (`chainBasis`) are declared orthonormal.
See more: Lee, An endomorphism of the Khovanov invariant, §4.4.2, unnumbered.
Catalogue: qt-def-inner-product-on-the-lee-chain-complex-and-the-adjoint-d. -/
def adjoint (hTwo : IsUnit (2 : R)) (n k : ℤ) :
    ChainGroup R state n (k + 1) →ₗ[R]
      ChainGroup R state n k :=
  Lee.adjoint R
    (M := ChainGroup R state n k)
    (N := ChainGroup R state n (k + 1))
    (chainBasis state hTwo n k)
    (chainBasis state hTwo n (k + 1))
    (differential R T.edge' K.sign n k)

end LeeCube

end Lee

/-- The planar set `C` encloses the point `z` when `z` lies off `C` and the connected component
of the complement `ℝ² ∖ C` containing `z` is bounded.
See more: Rasmussen, Khovanov homology and the slice genus, §2.4, unnumbered, prose, Figure 2.
Catalogue: qt-con-lee-s-canonical-generators-of-kh-l. -/
def Encloses (C : Set (ℝ × ℝ))
    (z : ℝ × ℝ) : Prop :=
  z ∉ C ∧
    Bornology.IsBounded (connectedComponentIn Cᶜ z)

/-- Motion through `z` with velocity `w` is counterclockwise around `C`: the points just to the
left of `z`, namely `z + t (-w₂, w₁)` for all sufficiently small `t > 0`, are enclosed by `C`.
See more: Rasmussen, Khovanov homology and the slice genus, §2.4, unnumbered, prose, Figure 2.
Catalogue: qt-con-lee-s-canonical-generators-of-kh-l. -/
def IsCounterclockwiseAt (C : Set (ℝ × ℝ))
    (z w : ℝ × ℝ) : Prop :=
  ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), Encloses C (z + t • (-w.2, w.1))

namespace PlaneDiagram

/-- The cube vertex at which `E` is resolved compatibly with its orientation (Seifert's
algorithm): negative crossings get `1`, positive crossings get `0`. The source mentions the
Seifert surface only in a remark, and it is not constructed here.
See more: Lee, An endomorphism of the Khovanov invariant, §4.4.1, unnumbered.
Catalogue: qt-def-seifert-s-algorithm-oriented-resolution. -/
def orientedVertex (E : PlaneDiagram) :
    E.crossingFinset → Bool :=
  fun x => decide (E.crossingUnit x = -1)

namespace KhovanovCube

variable {E : PlaneDiagram} {A : Type} [CommRing A]
  (P : E.KhovanovCube A)

/-- The unshifted Lee homology `H̄^j(E)` of an oriented diagram `E`, that is, the cohomology of
`(C̄(E), Φ + d)`. The chain groups come from the cube of `E`, and the differential is Lee's
`d′ = d + Φ`, supplied by a Lee cube `T` over the Khovanov cube `P`. Degree `j` collects the
vertices with `|J| = j`: we take `T.homology` for the labelling in which every crossing counts as
positive, which makes the shift `o` equal to `0`.

The shifted theory `H(E)` is `PlaneDiagram.KhovanovCube.leeHomology`. From `C(E) = C̄(E)[x(E)]`
with `x(E) = n₋` one expects `H^j(E) ≅ H̄^{j + n₋}(E)`, but no such statement is made here.
Nor is it asserted that the result is independent, up to isomorphism, of `P`, `T` and the edge
signs. The coefficients `A` form an arbitrary commutative ring, where the source uses `ℚ`. The
quantum grading, which §4.3.1 forgets, is absent.
In Lee's Definition 4.1, `H̄(E)` is by definition the cohomology of `(C̄(E), Φ + d)`.
See more: Lee, An endomorphism of the Khovanov invariant, Definition 4.1.
See more: Lee, An endomorphism of the Khovanov invariant, §2.1.5, unnumbered.
Catalogue: qt-def-lee-homology. -/
def leeHomologyBar
    (T : Lee.LeeCube P.cubeComplex) (j : ℤ) :
    ModuleCat.{0} A :=
  T.homology (fun _ => 1) j

end KhovanovCube

namespace ResolutionCube

variable {E : PlaneDiagram}
  (P : E.ResolutionCube)

/-- The subset of the plane underlying a Seifert circle `z`, where Seifert circles are the
components of the oriented resolution of `E`.
See more: Rasmussen, Khovanov homology and the slice genus, §2.4, unnumbered, prose, Figure 2.
Catalogue: qt-con-lee-s-canonical-generators-of-kh-l. -/
def seifertCircle
    (z : ConnectedComponents (P.res E.orientedVertex)) :
    Set (ℝ × ℝ) :=
  Subtype.val ''
    (ConnectedComponents.mk ⁻¹' {z})

/-- How deeply `z` is nested: the count of Seifert circles that separate it from infinity.
See more: Rasmussen, Khovanov homology and the slice genus, §2.4, unnumbered, prose, Figure 2.
Catalogue: qt-con-lee-s-canonical-generators-of-kh-l. -/
def nesting
    (z : ConnectedComponents (P.res E.orientedVertex)) :
    ℕ :=
  Set.ncard
    {w | ∃ x ∈ P.seifertCircle z, Encloses (P.seifertCircle w) x}

/-- The Seifert circle `z` is traversed counterclockwise by the orientation of `E`. This is tested
at a point of `z` on the diagram lying outside all the crossing discs.
See more: Rasmussen, Khovanov homology and the slice genus, §2.4, unnumbered, prose, Figure 2.
Catalogue: qt-con-lee-s-canonical-generators-of-kh-l. -/
def IsCounterclockwise
    (z : ConnectedComponents (P.res E.orientedVertex)) :
    Prop :=
  ∃ i t,
    (E.toFun i t).1 ∈ P.seifertCircle z ∧
      (∀ x ∈ E.crossings, (E.toFun i t).1 ∉ P.disc x) ∧
        IsCounterclockwiseAt (P.seifertCircle z)
          (E.toFun i t).1 (E.velocity i t)

open Classical in
/-- The canonical generator `s_o` of Lee: a pure tensor over the Seifert circles, whose factor at
`z` is `b` when `nesting z + [z counterclockwise]` is odd and `a` when it is even.
See more: Rasmussen, Khovanov homology and the slice genus, §2.4, unnumbered, prose, Figure 2.
Catalogue: qt-con-lee-s-canonical-generators-of-kh-l. -/
def canonicalGenerator
    (A : Type) [CommRing A] :
    CubeModule A P.res E.orientedVertex :=
  ⨂ₜ[A] z,
    if (Odd (P.nesting z) ↔ ¬P.IsCounterclockwise z)
      then Lee.b A
      else Lee.a A

end ResolutionCube

end PlaneDiagram

end Khovanov
