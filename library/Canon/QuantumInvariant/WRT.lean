/-
The Witten-Reshetikhin-Turaev invariant of a simple Lie algebra at a root of unity.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.QuantumInvariant.ClosureSurgery
import Canon.QuantumInvariant.RMatrixBraiding
import Canon.RootSystem.ReducedWord
import Canon.Kirby.HandleSlide
import Canon.ReshetikhinTuraev.LinkingMatrix
import Canon.LinearAlgebra.Matrix.Inertia
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# The quantum invariant of 3-manifolds of a simple Lie algebra

Let `C` be the Cartan datum of a simple Lie algebra `𝔤`, with `D` the determinant of its Cartan
matrix, and let `ζ` be a complex root of unity, the value given to `v ^ (1 / D)`.  The quantum
link invariants of `C` are rational functions of a variable `s = v ^ (1 / D)`; here they live in
the field `RatFunc ℂ`, `s` is the variable `X`, and a complex number `ζ` is substituted for `s`
by `RatFunc.eval (RingHom.id ℂ) ζ`.

The Kirby colour `Ω(ζ) = ∑ dim_q (V_μ) V_μ` is the sum over the weights `μ` of the box
`0 ≤ μ i < 2 r D`, where `r` is the order of `ζ ^ (2 D)`.  It is a strong Kirby colour at `ζ`
when the link invariant with all components coloured by `Ω(ζ)`, evaluated at `ζ`, does not depend
on orientations, is unchanged by handle slides (also when the components other than the one slid
over carry modules whose highest weights are in the root lattice), and does not vanish on the
unknots with framing `±1`.  Then the surgery formula gives an invariant of closed oriented
3-manifolds, the invariant of Witten, Reshetikhin and Turaev of `𝔤` at `ζ`.

Links are presented as closures of braid words with the blackboard framing
(`Braid.IsFramedClosure`), and the invariants are computed in a sum of highest weight modules
over the field `RatFunc ℂ` (`QuantumInvariant.IsLinkValue.braidValue`), with the braiding given
by the R-matrix along a reduced word of the longest element of the Weyl group
(`QuantumGroup.braiding`).  A module is given by its matrices `ρ` on a space with basis `Fin N`
and the colours `col` of its basis vectors.

## Main definitions

* `WRT.Lie.IsStrongKirbyColor C ζ Ω`: the colour `Ω` is a strong Kirby colour of the simple Lie
  algebra with Cartan datum `C` at the level `ζ`.
* `WRT.Lie.IsStrongKirbyLevel C ζ`: `ζ` is in `Z'_𝔤`, the set of the roots of unity at which the
  colour `Ω(ζ)` is a strong Kirby colour.  Its ingredients are
  `WRT.Lie.IsStrongKirbyLevel.kirbyColor C ζ ρ col`, the colour `Ω(ζ)`, and
  `WRT.Lie.IsStrongKirbyLevel.kirbyValue C ζ ρ col c w`, the invariant at `ζ` of the closure of
  the braid word `w` with all components coloured by `Ω(ζ)`.
* `WRT.Lie.IsValue C ζ M o z`: `z` is the invariant of the closed oriented 3-manifold `(M, o)`
  at the level `ζ`, the value `WRT.Lie.IsValue.surgeryValue C ζ ρ col c w` of the surgery formula
  on a surgery presentation.
* `WRT.Lie.IsValueAt C ξ M o z`: `z` is the invariant of `(M, o)` at the root of unity
  `ξ = ζ ^ (2 * D)`, for some admissible `ζ`.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant

namespace WRT

namespace Lie

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The variable `X` of the field of rational functions over `ℂ`, as a unit: it plays the part
of `s = v ^ (1 / D)`. -/
noncomputable def ratParam : (RatFunc ℂ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

section QuantumDim

variable {K : Type*} [Field K] {N : ℕ} (C : CartanDatum I) (s : Kˣ)
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K)
  (col : Fin N → I → ℤ)

/-- The quantum dimension of the block of colour `μ` of a sum `ρ` of highest weight modules:
the trace of `K_{-2ρ}` on that block.  It is the invariant of the unknot with framing zero
coloured by `V_μ`, and it is zero when no basis vector has the colour `μ`. -/
noncomputable def IsStrongKirbyLevel.quantumDim (μ : I → ℤ) : K :=
  ∑ a, if μ = col a then ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a
    else 0

end QuantumDim

variable (C : CartanDatum I) (ζ : ℂ)

section Module

variable {N n m : ℕ}
  (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ))
  (col : Fin N → I → ℤ) (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ)) (w₀ : List I)

/-- The box `P_ζ` of weights: the weights `μ` with `0 ≤ μ i < 2 * r * D` for all `i`, where `r`
is the order of `ζ ^ (2 * D)` and `D` the determinant of the Cartan matrix.  When `r` and `D` are
positive it is a set of representatives of the weight lattice modulo `2 * r * D` times itself. -/
def IsStrongKirbyLevel.box : Set (I → ℤ) :=
  {μ | ∀ i, 0 ≤ μ i ∧ μ i < 2 * (orderOf (ζ ^ (2 * C.index)) : ℤ) * C.index}

open Classical in
/-- The Kirby colour `Ω(ζ)` of the Cartan datum `C` at the complex number `ζ`, as the function
that gives the coefficient of each module `V_μ`: for a weight `μ` in the box
`0 ≤ μ i < 2 * r * D`, where `r` is the order of `ζ ^ (2 * D)` and `D` the determinant of the
Cartan matrix, the coefficient is the quantum dimension of `V_μ`; for the other weights it is
zero.  The quantum dimension is taken in the sum `ρ` of highest weight modules with colours
`col`, which should contain a block for every weight of the box.  A colour, a linear combination
of the modules `V_μ`, is recorded by its coefficients; when `ζ ^ (2 * D)` is not a root of unity
its order is `0`, the box is empty, if there is a simple root, and the colour is zero. -/
noncomputable def IsStrongKirbyLevel.kirbyColor (μ : I → ℤ) : RatFunc ℂ :=
  if μ ∈ IsStrongKirbyLevel.box C ζ then IsStrongKirbyLevel.quantumDim C ratParam ρ col μ else 0

/-- The invariant of the closure of the braid word `w`, every component coloured by the colour
`Ω`, evaluated at `ζ`: the complex number `ev_ζ (J_L (Ω, …, Ω))`, where `ev_ζ` substitutes `ζ`
for the variable.  A colour is recorded by the coefficients of the modules `V_μ`, and the
invariant is computed in the sum `ρ` of highest weight modules with colours `col` and braiding
`c`. -/
noncomputable def IsStrongKirbyColor.value (Ω : (I → ℤ) → RatFunc ℂ)
    (w : List (Fin (n - 1) × Bool)) : ℂ :=
  RatFunc.eval (RingHom.id ℂ) ζ (IsLinkValue.braidValue C ratParam ρ col c w fun _ => Ω)

/-- The invariant of the closure of the braid word `w`, every component coloured by the Kirby
colour `Ω(ζ)`, evaluated at `ζ`, computed in the sum `ρ` of highest weight modules with colours
`col` and braiding `c`. -/
noncomputable def IsStrongKirbyLevel.kirbyValue (w : List (Fin (n - 1) × Bool)) : ℂ :=
  IsStrongKirbyColor.value C ζ ρ col c (IsStrongKirbyLevel.kirbyColor C ζ ρ col) w

/-- The matrices `ρ` with colours `col` are a sum of highest weight modules of the quantized
enveloping algebra of `C` over `RatFunc ℂ` that contains a module `V_μ` for every weight `μ` of
the box `P_ζ` of the Kirby colour at `ζ`, and `w₀` is a reduced word of the longest element of
the Weyl group, along which the braiding of `ρ` is computed. -/
def IsColourModule : Prop :=
  IsLinkValue.IsHighestWeightSum C ratParam ρ col ∧ C.IsLongestWord w₀ ∧
    IsStrongKirbyLevel.box C ζ ⊆ Set.range col

variable (w : List (Fin (n - 1) × Bool)) (e : Fin m → ReshetikhinTuraev.Component w)
  (κ : Fin m → (I → ℤ) → RatFunc ℂ)

/-- The invariant of the closure of the braid word `w`, evaluated at `ζ`, when the component
`e a` of the closure carries the colour `κ a`: a colour is a function that gives the coefficient
of each module `V_μ`.  The invariant is computed in the module `ρ` with the braiding along the
word `w₀`. -/
noncomputable def colouredValue : ℂ :=
  RatFunc.eval (RingHom.id ℂ) ζ
    (IsLinkValue.braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w fun k μ =>
      ∑ a, if e a = k then κ a μ else 0)

end Module

/-- The ring `B = ℂ[v, v⁻¹]` of the coefficients of colours, inside the rational functions of
`s = v ^ (1 / D)`: the subalgebra generated by `v = s ^ D` and its inverse. -/
noncomputable def IsStrongKirbyColor.coeffRing : Subalgebra ℂ (RatFunc ℂ) :=
  Algebra.adjoin ℂ {((ratParam ^ C.index : (RatFunc ℂ)ˣ) : RatFunc ℂ),
    (((ratParam ^ C.index)⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ)}

/-- The colour `Ω = ∑ Ω μ • V_μ` of the simple Lie algebra `𝔤` with Cartan datum `C` is a strong
Kirby colour at the level `v ^ (1 / D) = ζ`, where `ζ` is a root of unity: a Kirby colour that is
a strong handle-slide colour, in terms of the values of all framed links and for arbitrary root
colours on the other components (`Published3.WRT.Lie.isStrongKirbyColor_iff`).

A colour is a combination, with coefficients in `B = ℂ[v, v⁻¹]`, of finitely many modules `V_μ`
of dominant highest weights `μ`.  The invariants `J` are computed in any sum of highest weight
modules that contains those `V_μ` that occur in `Ω`, with its braiding, and are evaluated at `ζ`;
they have to satisfy the following.

* Non-degeneracy: `J_{U₊} (Ω)` and `J_{U₋} (Ω)` are not zero, for the unknots `U₊` and `U₋` with
  framing `1` and `-1`.
* Handle-slide colour: `J_L (Ω, …, Ω)` is an invariant of framed links without orientation, that
  is, it takes the same value on two closed braids that are isotopic as framed links, whatever
  the orderings and the orientations of the components, and it is unchanged by a handle slide.
* Strong form: if `L'` arises from `L` by sliding the component `i` over the component `j`, the
  new component being oriented as the component `i`, the component `j` carries `Ω`, and every
  other component `a` carries a module `V_λ` with `λ` in the root lattice, then `J_L` and
  `J_{L'}` agree.  As the invariant is linear in each colour, this is the condition for all root
  colours, the combinations of such modules.

See more: habiro-le-unified-simple-lie p.92
See more: habiro-le-unified-simple-lie p.91
Convention: links are closures of braid words with the blackboard framing; an invariant is evaluated at `ζ` as a rational function, which for these colours is a Laurent polynomial in `v ^ (1 / D)`. -/
def IsStrongKirbyColor (Ω : (I → ℤ) → RatFunc ℂ) : Prop :=
  C.IsSimple ∧ IsOfFinOrder ζ ∧
    ((Function.support Ω).Finite ∧ (∀ μ ∈ Function.support Ω, ∀ i, 0 ≤ μ i) ∧
      ∀ μ, Ω μ ∈ IsStrongKirbyColor.coeffRing C) ∧
    ∀ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ) (w₀ : List I),
      IsLinkValue.IsHighestWeightSum C ratParam ρ col → C.IsLongestWord w₀ →
      Function.support Ω ⊆ Set.range col →
        IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω
            ([(0, true)] : List (Fin (2 - 1) × Bool)) ≠ 0 ∧
        IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω
            ([(0, false)] : List (Fin (2 - 1) × Bool)) ≠ 0 ∧
        ∀ (n n' m m' : ℕ) (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
          (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
          (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m')
          (e : Fin m → ReshetikhinTuraev.Component w)
          (e' : Fin m' → ReshetikhinTuraev.Component w'),
          Braid.IsFramedClosure w L e → Braid.IsFramedClosure w' L' e' →
            (L.IsotopicB L' →
              IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w =
                IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w') ∧
            (Kirby.IsHandleSlide L L' →
              IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w =
                IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w') ∧
            ∀ (f : Fin m ≃ Fin m') (i j : Fin m) (β : Fin m → I → ℤ),
              Kirby.IsHandleSlideAt f i j L L' →
              Kirby.Codirected (L'.toLink.component (f i)) (L.toLink.component i) →
              (∀ a, a ≠ j → C.toWeight (β a) ∈ Set.range col) →
                colouredValue C ζ ρ col w₀ w e
                    (fun a => if a = j then Ω else Pi.single (C.toWeight (β a)) 1) =
                  colouredValue C ζ ρ col w₀ w' e'
                    (fun b => if f.symm b = j then Ω
                      else Pi.single (C.toWeight (β (f.symm b))) 1)

/-- The root of unity `ζ` is in the set `Z'_𝔤` of the simple Lie algebra `𝔤` with Cartan datum
`C`: the colour `Ω(ζ)` is a strong Kirby colour at the level `v ^ (1 / D) = ζ`
(`WRT.Lie.IsStrongKirbyColor`).

Here `Ω(ζ) = ∑ dim_q (V_μ) V_μ`, the sum over the weights `μ` of the box `0 ≤ μ i < 2 * r * D`,
where `D` is the determinant of the Cartan matrix, equal to `|X / Y|`, and `r` the order of
`ζ ^ (2 * D)`.  The quantum dimensions are taken in a sum of highest weight modules that contains
`V_μ` for all `μ` in the box; they do not depend on the sum.

See more: habiro-le-unified-simple-lie p.93
See more: habiro-le-unified-simple-lie p.91
Convention: a colour is given by its coefficients, computed in one sum of highest weight modules with a reduced word of the longest element, which exists for every simple Lie algebra. -/
def IsStrongKirbyLevel : Prop :=
  ∃ (N : ℕ)
    (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (col : Fin N → I → ℤ) (w₀ : List I),
    IsColourModule C ζ ρ col w₀ ∧
      IsStrongKirbyColor C ζ (IsStrongKirbyLevel.kirbyColor C ζ ρ col)

section Surgery

variable {N n : ℕ}
  (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ))
  (col : Fin N → I → ℤ) (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ))

/-- The value of the surgery formula on the closure `L` of the braid word `w`, with the
blackboard framing, at the level `v ^ (1 / D) = ζ`:

`ev_ζ (J_L (Ω, …, Ω)) / (ev_ζ (J_{U₊} (Ω)) ^ σ₊ * ev_ζ (J_{U₋} (Ω)) ^ σ₋)`,

where every component is coloured by the Kirby colour `Ω = Ω(ζ)`, `U₊` and `U₋` are the unknots
with framing `1` and `-1`, and `σ₊`, `σ₋` are the numbers of positive and of negative eigenvalues
of the linking matrix of `L`.  The unknots `U₊` and `U₋` are the closures of the one-letter words
`σ₀` and `σ₀⁻¹` on two strands.  The invariants are computed in the sum `ρ` of highest weight
modules with colours `col` and braiding `c`, and `ev_ζ` substitutes `ζ` for the variable.  The
quotient is evaluated factor by factor, which is the evaluation of the quotient when the
denominators do not vanish at `ζ`; division by zero gives zero, as in Mathlib. -/
noncomputable def IsValue.surgeryValue (w : List (Fin (n - 1) × Bool)) : ℂ :=
  IsStrongKirbyLevel.kirbyValue C ζ ρ col c w /
    (IsStrongKirbyLevel.kirbyValue C ζ ρ col c ([(0, true)] : List (Fin (2 - 1) × Bool)) ^
        ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia *
      IsStrongKirbyLevel.kirbyValue C ζ ρ col c ([(0, false)] : List (Fin (2 - 1) × Bool)) ^
        ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia)

end Surgery

/-- The complex number `z` is the invariant `τ_M (ξ; ζ)` of Witten, Reshetikhin and Turaev of
the oriented smooth 3-manifold `(M, o)` for the simple Lie algebra with Cartan datum `C` at the
level `v ^ (1 / D) = ζ`: `ζ` is in `Z'_𝔤` (`WRT.Lie.IsStrongKirbyLevel`), the manifold is
surgery on the 3-sphere along the closure `L` of a braid word with blackboard framing, and `z` is

`ev_ζ (J_L (Ω, …, Ω)) / (ev_ζ (J_{U₊} (Ω)) ^ σ₊ * ev_ζ (J_{U₋} (Ω)) ^ σ₋)`,

computed in a sum of highest weight modules containing `V_μ` for all `μ` in the box of `Ω(ζ)`.
`U₊`, `U₋` are the unknots with framing `1` and `-1`, and `σ₊`, `σ₋` the numbers of positive and
negative eigenvalues of the linking matrix.  At `ζ = 1`, for `sl₂`, this is
`30 ^ (m - σ₊ - σ₋)`, so `1` on integral homology spheres and `30` on
`S¹ × S²`.

See more: habiro-le-unified-simple-lie p.93
See more: habiro-le-unified-simple-lie p.92
Convention: a relation; `Z'_𝔤` and `Ω^𝔤(ζ)` are the source's (tests `isStrongKirbyLevel_iff_unknot`, `kirbyValue_eq_sum_colourings`); surgery on blackboard-framed braid closures; each invariant evaluated at `ζ` before dividing, a pole giving `0` (none: Laurent polynomials), divisors nonzero there. -/
def IsValue (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (z : ℂ) : Prop :=
  IsStrongKirbyLevel C ζ ∧
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ) (w₀ : List I) (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      IsColourModule C ζ ρ col w₀ ∧ Braid.IsClosureSurgery w M o ∧
        z = IsValue.surgeryValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w

/-- The root of unity `ξ = ζ ^ (2 * D)`, the value of `q = v ^ 2`, of the level `v ^ (1 / D) = ζ`,
with `D` the determinant of the Cartan matrix. -/
noncomputable def IsValueAt.levelRoot : ℂ :=
  ζ ^ (2 * C.index)

/-- The complex number `z` is a value `τ_M (ξ)` of the invariant of Witten, Reshetikhin and
Turaev of the oriented 3-manifold `(M, o)` for the simple Lie algebra with Cartan datum `C` at
the root of unity `ξ`: for some root of unity `ζ` with `ζ ^ (2 * D) = ξ` at which `Ω(ζ)` is a
strong Kirby colour, `z` is the invariant `τ_M (ξ; ζ)` at the level `ζ`.  The set of the `ξ` for
which such `ζ` exists is `Z_𝔤 = {ζ ^ (2 * D) | ζ ∈ Z'_𝔤}`.  At `ξ = 1`, read at the level
`ζ = 1`, the number `1` is a value whenever the linking matrix of a presentation is non-singular,
as on integral homology spheres, for which the sources set `τ_1 (M) = 1`, and for `sl₂` the
number `30` is a value on `S¹ × S²`.

See more: habiro-le-unified-simple-lie p.90
See more: habiro-le-unified-simple-lie p.5
Convention: a relation; for a general closed 3-manifold the number depends on the choice of the root `ζ` of `ξ`, and the relation then holds for each of the values. -/
def IsValueAt (ξ : ℂ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (z : ℂ) : Prop :=
  ∃ ζ : ℂ, IsValueAt.levelRoot C ζ = ξ ∧ IsValue C ζ M o z

end Lie

end WRT
