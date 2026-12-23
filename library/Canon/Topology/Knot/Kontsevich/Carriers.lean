import Canon.Topology.Knot.Tangle.Basic
import Canon.Algebra.Vertex.Super

noncomputable section

open Set
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace KontsevichCarriers

/-- The box `(0, w) × (-1, 1) × [0, h]`: open at the sides, closed at the two levels.
See more: bar-natan-vassiliev-invariants, §4.3.2, unnumbered.
Catalogue: qt-def-a-c-k-a-b-diagrams-on-a-slice-of-k. -/
def sliceBox (w h : ℝ) : Set ℝ³ :=
  {p | p 0 ∈ Ioo 0 w ∧ p 1 ∈ Ioo (-1) 1 ∧ p 2 ∈ Icc 0 h}

/-- A slice tangle on the skeleton `X`: the shape of a library tangle, except that an arc end
lies anywhere on its level (`t = h` for a top end, `t = 0` for a bottom end) and that every point
may lie on a level. The numbering of the ends carries no order.
See more: bar-natan-vassiliev-invariants, §4.3.2, unnumbered.
Catalogue: qt-def-a-c-k-a-b-diagrams-on-a-slice-of-k. -/
structure SliceTangle (X : TangleSkeleton) where
  /-- The width of the box. -/
  width : ℝ
  /-- The height of the box. -/
  height : ℝ
  width_pos : 0 < width
  height_pos : 0 < height
  /-- The closed components. -/
  circ : Fin X.circles → Circle → ℝ³
  /-- The arcs, on `[0, 1]`. -/
  arc : Fin X.arcs → ℝ → ℝ³
  circ_contDiff : ∀ i, ContDiff ℝ ∞ fun t => circ i (Circle.exp t)
  arc_contDiff : ∀ j, ContDiff ℝ ∞ (arc j)
  circ_deriv_ne_zero : ∀ i t, deriv (fun t => circ i (Circle.exp t)) t ≠ 0
  arc_deriv_ne_zero : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, deriv (arc j) s ≠ 0
  injective : Function.Injective (Sum.elim (fun p : Fin X.circles × Circle => circ p.1 p.2)
    fun p : Fin X.arcs × unitInterval => arc p.1 p.2)
  arc_end : ∀ j (b : Bool), (arc j (if b then 1 else 0)) 2 =
    Sum.elim (fun _ => height) (fun _ => 0) (X.ends (j, b))
  circ_mem : ∀ i z, circ i z ∈ sliceBox width height
  arc_mem : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, arc j s ∈ sliceBox width height

namespace SliceTangle

variable {X₀ X : TangleSkeleton}

/-- The oriented image of a slice tangle: its points with their unit tangent vectors.
See more: bar-natan-vassiliev-invariants, §4.3.2, unnumbered.
Catalogue: qt-def-a-c-k-a-b-diagrams-on-a-slice-of-k. -/
def orientedImage (S : SliceTangle X) : Set (ℝ³ × ℝ³) :=
  (⋃ i, range (Tangle.unitTangent fun t => S.circ i (Circle.exp t))) ∪
    ⋃ j, Tangle.unitTangent (S.arc j) '' Icc 0 1

/-- `S` is the part of `K` on which `a ≤ t ≤ b`: same width, height `b - a`, and the oriented
image of `S` is that of `K` in `a ≤ t ≤ b`, lowered by `a`.
See more: bar-natan-vassiliev-invariants, §4.3.2, unnumbered.
Catalogue: qt-def-a-c-k-a-b-diagrams-on-a-slice-of-k. -/
def IsSliceOf (K : Tangle X₀) (a b : ℝ) (S : SliceTangle X) : Prop :=
  S.width = K.width ∧ S.height = b - a ∧ S.orientedImage =
    (fun q => (q.1 - !₂[0, 0, a], q.2)) '' {q ∈ K.orientedImage | q.1 2 ∈ Icc a b}

end SliceTangle

section Super

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] (𝓛 : ZMod 2 → Submodule k L)
  [DirectSum.Decomposition 𝓛]

/-- The zero bracket on a super vector space, a Lie superalgebra.
See more: bar-natan-le-thurston-wheels, §4.6, p.22-23, prose (unnumbered).
Catalogue: qt-con-the-tensor-j-w-g-h-z-x. -/
def zeroBracket : LieSuperalgebra 𝓛 where
  bracket := 0
  bracket_mem _ _ _ _ _ _ := by simp
  skew _ _ _ _ _ _ := by simp
  jacobi _ _ _ _ _ _ _ _ _ := by simp

/-- The supersymmetric algebra `S(L) = Sym(L₀) ⊗ Λ(L₁)`: the tensor algebra of `L` modulo
`x ⊗ y - (-1)^{|x||y|} y ⊗ x`, i.e. the universal enveloping superalgebra of the zero bracket.
In characteristic `2` this is `Sym(L)`.
See more: bar-natan-le-thurston-wheels, §4.6, p.22-23, prose (unnumbered).
Catalogue: qt-con-the-tensor-j-w-g-h-z-x. -/
abbrev SuperSymmetricAlgebra : Type _ := (zeroBracket 𝓛).UniversalEnvelopingAlgebra

/-- The inclusion of the generators `L → S(L)`.
See more: bar-natan-le-thurston-wheels, §4.6, p.22-23, prose (unnumbered).
Catalogue: qt-con-the-tensor-j-w-g-h-z-x. -/
def superSymι : L →ₗ[k] SuperSymmetricAlgebra 𝓛 :=
  LieSuperalgebra.UniversalEnvelopingAlgebra.ι (zeroBracket 𝓛)

variable {𝓛}

/-- `D` is the superderivation of parity `p` of `S(𝔤)` extending `ad x`:
`D 1 = 0` and `D (y s) = [x, y] s + (-1)^{p q} y D(s)` for `y` of parity `q`.
See more: bar-natan-le-thurston-wheels, §4.6, p.22-23, prose (unnumbered).
Catalogue: qt-con-the-tensor-j-w-g-h-z-x. -/
def IsSuperAdjoint (g : LieSuperalgebra 𝓛) (p : ZMod 2) (x : L)
    (D : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛) : Prop :=
  D 1 = 0 ∧ ∀ (q : ZMod 2) (y : L), y ∈ 𝓛 q → ∀ s,
    D (superSymι 𝓛 y * s) = superSymι 𝓛 (g.bracket x y) * s +
      (-1 : k) ^ (p.val * q.val) • (superSymι 𝓛 y * D s)

/-- The span of the `x · s`, `x` homogeneous, `s ∈ S(𝔤)`: the images of the superadjoint action.
D is unique (isSuperAdjoint_unique, superAdjointStatement_holds).
See more: bar-natan-le-thurston-wheels, §4.6, p.22-23, prose (unnumbered).
Catalogue: qt-con-the-tensor-j-w-g-h-z-x. -/
def superCoinvariantRel (g : LieSuperalgebra 𝓛) : Submodule k (SuperSymmetricAlgebra 𝓛) :=
  Submodule.span k (⋃ (p : ZMod 2) (x : L) (_ : x ∈ 𝓛 p)
    (D : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛) (_ : IsSuperAdjoint g p x D),
      Set.range D)

/-- The coinvariants `S(𝔤)_𝔤`.
See more: bar-natan-le-thurston-wheels, §4.6, p.22-23, prose (unnumbered).
Catalogue: qt-con-the-tensor-j-w-g-h-z-x. -/
abbrev SuperCoinvariants (g : LieSuperalgebra 𝓛) : Type _ :=
  SuperSymmetricAlgebra 𝓛 ⧸ superCoinvariantRel g

/-- The invariants `S(𝔤)^𝔤`: the common kernel of the superadjoint action.
Pin: D is unique (isSuperAdjoint_unique, superAdjointStatement_holds).
See more: bar-natan-le-thurston-wheels, §4.6, p.23, prose (unnumbered).
Catalogue: qt-con-the-map-w-j. -/
def superInvariants (g : LieSuperalgebra 𝓛) : Submodule k (SuperSymmetricAlgebra 𝓛) :=
  ⨅ (p : ZMod 2) (x : L) (_ : x ∈ 𝓛 p)
    (D : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛) (_ : IsSuperAdjoint g p x D),
      LinearMap.ker D

/-- `D` is the contraction of parity `p` by `B(x, ·)`: the superderivation of `S(𝔤)` with
`D y = B(x, y)` on generators; the metric pairing is read off these.
See more: bar-natan-le-thurston-wheels, §4.6, p.23, prose (unnumbered).
Catalogue: qt-con-the-map-w-j. -/
def IsContraction (B : LinearMap.BilinForm k L) (p : ZMod 2) (x : L)
    (D : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛) : Prop :=
  D 1 = 0 ∧ ∀ (q : ZMod 2) (y : L), y ∈ 𝓛 q → ∀ s,
    D (superSymι 𝓛 y * s) = B x y • s + (-1 : k) ^ (p.val * q.val) • (superSymι 𝓛 y * D s)

end Super

end KontsevichCarriers
