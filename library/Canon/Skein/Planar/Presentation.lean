import Canon.Skein.Planar.Algebra
import Mathlib.Algebra.Module.LinearMap.Star
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic

open Set Metric TensorProduct

noncomputable section

universe u v w

namespace PlanarAlgebra

namespace PlanarTangle

/-- `S` is the mirror image `T*` of `T` (complex conjugation: discs, marks, stars, strings, black).
See more: jones-planar-algebras-i, §1 (Positivity), unnumbered, p. 25.
Catalogue: qt-con-the-structure-on-p-l-from-an-involution-on-labels. -/
def IsReflection (T S : PlanarTangle) : Prop :=
  T.diagram.n = S.diagram.n ∧ (∀ (i : Fin (T.diagram.n + 1)) (j : Fin (S.diagram.n + 1)),
    (i : ℕ) = j → starRingEnd ℂ '' T.diagram.disc i = S.diagram.disc j ∧
      T.diagram.colour i = S.diagram.colour j ∧
      starRingEnd ℂ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j) ∧
      starRingEnd ℂ '' T.star i = S.star j) ∧
    starRingEnd ℂ '' T.diagram.curves.support = S.diagram.curves.support ∧
    starRingEnd ℂ '' T.black = S.black

/-- `p_k x p_k`: `D₁` of the outer colour `n`, a `1`-disc `D_{a+2}` on the string of outer mark
`a`, no closed strings. Each `1`-disc may face either way along its string; the shading (its
starred interval in a white region) fixes which, so `p` is drawn upside down on every other string.
See more: jones-planar-algebras-i, §3.3, unnumbered
(the tangle that cuts out the corner `p_k P_k p_k` of a planar algebra).
Catalogue: qt-con-reduced-planar-algebra-corner-of-a-planar-algebra-by-a-proje. -/
def IsCorner (A : PlanarTangle) : Prop :=
  A.diagram.n = 2 * A.diagram.colour 0 + 1 ∧ 0 < A.diagram.colour 0 ∧ A.diagram.curves.l = 0 ∧
    A.diagram.colour 1 = A.diagram.colour 0 ∧
    ∀ (a : ℕ) (b : Fin (A.diagram.n + 1)), (b : ℕ) = a + 2 → A.diagram.colour b = 1 ∧
      (a < A.diagram.colour 0 →
        A.Joins 0 a b 0 ∧ A.Joins b 1 1 a ∨ A.Joins 0 a b 1 ∧ A.Joins b 0 1 a) ∧
      (A.diagram.colour 0 ≤ a → a < 2 * A.diagram.colour 0 →
        A.Joins 1 a b 0 ∧ A.Joins b 1 0 a ∨ A.Joins 1 a b 1 ∧ A.Joins b 0 0 a)

/-- `T₁`, `T₂` drawn disjointly in one disc, boundary marks read clockwise from the star as in
Fig. 3.5.1: `T₁` mark `0`, then pairs of `T₂` and of `T₁` alternately, `T₁` mark `2c - 1` last.
See more: jones-planar-algebras-i, §3.5, unnumbered
(pairs of tangles of the same colour drawn disjointly in one disc, used for the free product).
Catalogue: qt-con-free-product-of-planar-algebras. -/
def IsFreePair (T₁ T₂ : PlanarTangle) : Prop :=
  T₁.diagram.colour 0 = T₂.diagram.colour 0 ∧ ∃ φ₁ φ₂ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ₁ ∧
    IsOrientedDiffeo φ₂ ∧ φ₁ '' closedBall 0 1 = closedBall 0 1 ∧
    φ₂ '' closedBall 0 1 = closedBall 0 1 ∧
    Disjoint (φ₁ '' (T₁.diagram.curves.support ∪ ⋃ i : Fin T₁.diagram.n, T₁.diagram.disc i.succ))
      (φ₂ '' (T₂.diagram.curves.support ∪ ⋃ i : Fin T₂.diagram.n, T₂.diagram.disc i.succ)) ∧
    ∃ w, (T₁.diagram.colour 0 ≠ 0 → w ∈ φ₁ '' T₁.star 0) ∧ ∀ a b p q, T₁.IsMark 0 a p →
      T₂.IsMark 0 b q → (toIcoMod Real.two_pi_pos 0 (Complex.arg (w / φ₁ p)) <
        toIcoMod Real.two_pi_pos 0 (Complex.arg (w / φ₂ q)) ↔ (a + 1) / 2 ≤ b / 2)

/-- `S` is `T` with a `1`-disc on every string, closed strings included: the discs of `T` first,
unchanged; then one `1`-disc per string of `T` (arcs, then closed strings), meeting that string and
no other; the strings of `S` are those of `T` cut by the new discs (no closed strings remain), and
the shading is that of `T` off the new discs. Each `1`-disc may face either way along its string;
the shading (its starred interval in a white region) fixes which, as in `IsCorner`.
See more: jones-planar-algebras-i, §3.3, unnumbered
(a tangle with a `1`-disc placed on each of its strings).
Catalogue: qt-con-reduced-planar-algebra-corner-of-a-planar-algebra-by-a-proje. -/
def IsDecoration (T S : PlanarTangle) : Prop :=
  S.diagram.n = T.diagram.n + T.diagram.curves.m + T.diagram.curves.l ∧ S.diagram.curves.l = 0 ∧
    (∀ (i : Fin (T.diagram.n + 1)) (j : Fin (S.diagram.n + 1)), (i : ℕ) = j →
      S.diagram.disc j = T.diagram.disc i ∧ S.diagram.colour j = T.diagram.colour i ∧
      S.diagram.marks j = T.diagram.marks i ∧ S.star j = T.star i) ∧
    (∀ (s : Fin T.diagram.curves.m ⊕ Fin T.diagram.curves.l) (j : Fin (S.diagram.n + 1)),
      (j : ℕ) = Sum.elim (fun a : Fin _ => T.diagram.n + 1 + (a : ℕ))
        (fun c : Fin _ => T.diagram.n + 1 + T.diagram.curves.m + (c : ℕ)) s →
      S.diagram.colour j = 1 ∧ ∀ s', (T.diagram.curves.curve s' '' Icc 0 1 ∩
        S.diagram.disc j).Nonempty ↔ s' = s) ∧
    let D := ⋃ (j : Fin (S.diagram.n + 1)) (_ : T.diagram.n < j), S.diagram.disc j
    S.diagram.curves.support ∪ D = T.diagram.curves.support ∪ D ∧ S.black = T.black \ D

end PlanarTangle

variable {L : ℕ → Type u}

/-- `u = t*`: a reflection of a representative of `t`, box labels `R` replaced by `σ R`.
The source (p. 25) defines the adjoint of a tangle class by reflecting a representative tangle
and applying the involution on labels to its boxes.
This relation on classes is this library's adjoint and nothing more: that every class has an
adjoint class, and that it has only one, is not proved in this library, and the sesquilinear
extension of the print to `P_k(L)` is not defined in this module.
See more: jones-planar-algebras-i, §1 (Positivity), unnumbered, p. 25.
Catalogue: qt-con-the-structure-on-p-l-from-an-involution-on-labels. -/
def TangleClasses.IsAdjoint (σ : ∀ k, L k → L k) {k : ℕ} (t u : TangleClasses L k) : Prop :=
  ∃ T U : LabelledPlanarTangle L, t.Rep T ∧ u.Rep U ∧ T.IsReflection U.toPlanarTangle ∧
    ∀ (i : Fin T.diagram.n) (j : Fin U.diagram.n), (i : ℕ) = j →
      (Sigma.mk _ (U.label j) : LabelSet L) = Sigma.mk _ (σ _ (T.label i))

end PlanarAlgebra

open PlanarAlgebra

/-- A planar `*`-algebra: conjugate-linear involutions with `Z(T*)(x*) = Z(T)(x)*`.
See more: jones-planar-algebras-i, Definition 1.32.
Catalogue: qt-def-planar-algebra-4. -/
structure StarPlanarAlgebra (K : Type u) [RCLike K] (V : Colour → Type v)
    [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)] extends PlanarAlgebra K V where
  /-- The involution. -/
  star : ∀ c, V c →ₗ⋆[K] V c
  star_star : ∀ c (x : V c), star c (star c x) = x
  Z_star : ∀ T S : PlanarTangle, T.IsReflection S →
    ∀ (x : ∀ i : Fin T.diagram.n, V (T.discColour i.succ))
      (y : ∀ i : Fin S.diagram.n, V (S.discColour i.succ)),
    (∀ (i : Fin T.diagram.n) (j : Fin S.diagram.n), (i : ℕ) = j → y j ≍ star _ (x i)) →
    Z S y ≍ star _ (Z T x)

namespace PlanarAlgebra

variable {K : Type u} [Field K] {V : Colour → Type v} [∀ c, AddCommGroup (V c)]
  [∀ c, Module K (V c)] {W : Colour → Type w} [∀ c, AddCommGroup (W c)] [∀ c, Module K (W c)]

/-- `R` is `P ⊗ Q`: `Z_R(T)(xᵢ ⊗ yᵢ) = Z_P(T)(x) ⊗ Z_Q(T)(y)` for every tangle `T`.
See more: jones-planar-algebras-i, §3.4, unnumbered
(the tensor product of two planar algebras, acting on each tangle factorwise).
Catalogue: qt-con-tensor-product-of-planar-algebras. -/
def IsTensorProduct (P : PlanarAlgebra K V) (Q : PlanarAlgebra K W)
    (R : PlanarAlgebra K fun c => V c ⊗[K] W c) : Prop :=
  ∀ (T : PlanarTangle) x y, R.Z T (fun i => x i ⊗ₜ[K] y i) = P.Z T x ⊗ₜ[K] Q.Z T y

/-- `(P * Q)_c`: the span of `Z_P(T₁)(x) ⊗ Z_Q(T₂)(y)` over free pairs `(T₁, T₂)` of colour `c`.
See more: jones-planar-algebras-i, §3.5, unnumbered
(the spaces of the free product `P * Q` of two planar algebras).
Catalogue: qt-con-free-product-of-planar-algebras. -/
def freeProduct (P : PlanarAlgebra K V) (Q : PlanarAlgebra K W) (c : Colour) :
    Submodule K (V c ⊗[K] W c) :=
  Submodule.span K {v | ∃ (T₁ T₂ : PlanarTangle) (x : _) (y : _), T₁.IsFreePair T₂ ∧
    T₁.discColour 0 = c ∧ T₂.discColour 0 = c ∧ v ≍ P.Z T₁ x ⊗ₜ[K] Q.Z T₂ y}

/-- `(pPp)_c`: `p_k P_k p_k` on `pos k` (the span of corner values), all of `V c` on colour `0`.
See more: jones-planar-algebras-i, §3.3, unnumbered
(the spaces of the reduced planar algebra, cut out by corner tangles).
Catalogue: qt-con-reduced-planar-algebra-corner-of-a-planar-algebra-by-a-proje. -/
def reducedSpace (P : PlanarAlgebra K V) (p : V (.pos 0)) : ∀ c, Submodule K (V c)
  | .zero _ => ⊤
  | .pos k => Submodule.span K {v | ∃ (A : PlanarTangle) (w : ∀ i : Fin A.diagram.n,
      V (A.discColour i.succ)) (x : V (.pos k)), A.IsCorner ∧ A.diagram.colour 0 = k + 1 ∧
      (∀ i : Fin A.diagram.n, ((i : ℕ) = 0 → w i ≍ x) ∧ ((i : ℕ) ≠ 0 → w i ≍ p)) ∧ v ≍ P.Z A w}

/-- `R` is `pPp`, the planar structure `pΦp(T) = Φ(pTp)` on the spaces `reducedSpace P p`:
`Z_R(T)(x) = Z_P(S)(x, p, …, p)` for every decoration `S` of `T` (`p` on every string).
See more: jones-planar-algebras-i, §3.3, unnumbered
(the planar structure on the reduced planar algebra `pPp`).
Catalogue: qt-con-reduced-planar-algebra-corner-of-a-planar-algebra-by-a-proje. -/
def IsReduced (P : PlanarAlgebra K V) (p : V (.pos 0))
    (R : PlanarAlgebra K fun c => ↥(reducedSpace P p c)) : Prop :=
  ∀ T S : PlanarTangle, T.IsDecoration S →
    ∀ (x : ∀ i : Fin T.diagram.n, ↥(reducedSpace P p (T.discColour i.succ)))
      (y : ∀ i : Fin S.diagram.n, V (S.discColour i.succ)),
    (∀ (i : Fin T.diagram.n) (j : Fin S.diagram.n), (i : ℕ) = j →
      y j ≍ (x i : V (T.discColour i.succ))) →
    (∀ j : Fin S.diagram.n, T.diagram.n ≤ j → y j ≍ p) →
    ((R.Z T x : ↥(reducedSpace P p (T.discColour 0))) : V (T.discColour 0)) ≍ P.Z S y

end PlanarAlgebra
