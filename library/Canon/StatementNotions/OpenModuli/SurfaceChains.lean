/-
Gluing of chains on the moduli spaces of open surfaces.
-/
import Canon.Lemmas.ChainFactorization.EilenbergZilber.Combinatorics
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.GluedLines
import Canon.StatementNotions.OpenModuli.ModuliComplex

/-!
# Gluing of chains on the moduli spaces of open surfaces

Surfaces are glued by composition and by disjoint union.  The exact cohomology sequence of a glued
surface makes its determinant line the tensor product of the lines of the pieces, so sections over
families of surfaces have products, and chains too.

## Main definitions

* `StatementNotions.OpenModuli.OpenClosedFamily.IsComposite.lineEquiv`, `IsUnion.lineEquiv`: the
  isomorphisms of determinant lines.
* `StatementNotions.OpenModuli.TwistedSimplex.IsGlued`: products of sections over glued surfaces.
* `StatementNotions.OpenModuli.IsProductMap`: the products of chains that composition and disjoint
  union of surfaces give.
-/

open AlgebraicTopology ChainFactorization ChainFactorization.EilenbergZilber Function Module Set
open scoped TensorProduct

universe u v

noncomputable section

namespace StatementNotions.OpenModuli

/-- The isomorphism `φ` is the one that the exact sequence of the glued pair `(Z, C)` gives: at
adapted bases the coordinate of `φ (s' ⊗ₜ s)` is the product of those of `s'` and `s`, up to a sign.
The sign comes from the exchange of factors of `(det H¹(S, A))⁻¹` with later ones. -/
def surfaceLine.IsGluing {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace Z] {A : Set S} {B : Set T} {C : Set Z} {K : Type v} [CommRing K] {d : ℤ}
    (f : C(S, Z)) (g : C(T, Z))
    (φ : surfaceLine K d B ⊗[K] surfaceLine K d A ≃ₗ[K] surfaceLine K d C) : Prop :=
  ∀ p q r t e x₀ x₁ y₀ y₁ z₀ z₁,
    IsAdapted (A := A) (B := B) (C := C) f g p q r t e x₀ x₁ y₀ y₁ z₀ z₁ →
      ∀ s s' a a' a'', IsRelative s a → IsRelative s' a' → IsRelative (φ (s' ⊗ₜ s)) a'' →
        a''.1 _ _ z₀ z₁ = (d * (t * (q + e))).negOnePow • (a'.1 _ _ y₀ y₁ * a.1 _ _ x₀ x₁)

variable {L K : Type u} [CommRing K] {d : ℤ}

namespace OpenClosedFamily

section Composites

variable {α β γ : OpenBoundary L} {n : ℕ} {X : OpenClosedFamily α.1 β.1 n}
  {Y : OpenClosedFamily β.1 γ.1 n} {Z : OpenClosedFamily α.1 γ.1 n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}

variable (K d) in
theorem IsComposite.existsUnique_isGluing (h : IsComposite X Y Z i j) :
    ∃! φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart,
        surfaceLine.IsGluing (totalMap h.left.1.1) (totalMap h.right.1.1) φ :=
  (isComposite_toOpen_iff.2 h).isPairGluing.existsUnique_lineEquiv X.nonempty_res.some
    Y.nonempty_res.some Z.nonempty_res.some _ (X.exists_relativeEquiv K d)
    (Y.exists_relativeEquiv K d) (Z.exists_relativeEquiv K d)

variable (K d) in
/-- The determinant line of a composite surface is the tensor product of the lines of its pieces. -/
def IsComposite.lineEquiv (h : IsComposite X Y Z i j) :
    surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart :=
  (h.existsUnique_isGluing K d).choose

end Composites

section Unions

variable {α α' β β' : OpenBoundary L} {n : ℕ} {X : OpenClosedFamily α.1 α'.1 n}
  {Y : OpenClosedFamily β.1 β'.1 n} {Z : OpenClosedFamily (α.union β).1 (α'.union β').1 n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}

variable (K d) in
theorem IsUnion.existsUnique_isGluing (h : IsUnion X Y Z i j) :
    ∃! φ : surfaceLine K d X.outgoingPart ⊗[K] surfaceLine K d Y.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart,
        surfaceLine.IsGluing (totalMap h.right.1.1) (totalMap h.left.1.1) φ :=
  (isUnion_toOpen_iff.2 h).isPairGluing.existsUnique_lineEquiv Y.nonempty_res.some
    X.nonempty_res.some Z.nonempty_res.some _ (Y.exists_relativeEquiv K d)
    (X.exists_relativeEquiv K d) (Z.exists_relativeEquiv K d)

variable (K d) in
/-- The determinant line of a disjoint union is the tensor product of the lines of its parts. -/
def IsUnion.lineEquiv (h : IsUnion X Y Z i j) :
    surfaceLine K d X.outgoingPart ⊗[K] surfaceLine K d Y.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart :=
  (h.existsUnique_isGluing K d).choose

end Unions

end OpenClosedFamily

namespace TwistedSimplex

/-- The simplex `z` is glued from `x` and the later piece `y` by the maps `i` and `j`: its surfaces
are composites or disjoint unions of theirs, and the isomorphism of determinant lines takes the
tensor product of the two sections to the section of `z`.  It is the isomorphism that the
Mayer–Vietoris sequence of the source gives, up to one sign for each surface:
`RefinedNotions.DetGluing.isGlued_iff_of_isMayerVietoris` for composites and
`RefinedNotions.DetGluing.isGlued_iff_of_isDirectSum` for disjoint unions.

See more: costello-tcft-calabi-yau p.19
See more: costello-tcft-calabi-yau p.20
Convention: surfaces without closed boundary, the source's category `O`; earlier surface first, equivalent to the source's order by the rescaling `(-1)^(e(e-1)/2)` of lines of degree `e`; exact sequence of the triple of glued surface, later piece, outgoing boundaries: the source's up to a sign per surface. -/
inductive IsGlued {n : ℕ} : ∀ {α α' β β' γ γ' : OpenBoundary L} {e e' e'' : ℤ}
    (x : TwistedSimplex (det K d α α') n e) (y : TwistedSimplex (det K d β β') n e')
    (z : TwistedSimplex (det K d γ γ') n e''), (ExtendedSimplex n → x.1.carrier → z.1.carrier) →
      (ExtendedSimplex n → y.1.carrier → z.1.carrier) → Prop
  | composite {α β γ : OpenBoundary L} {e e' e'' : ℤ} {x : TwistedSimplex (det K d α β) n e}
      {y : TwistedSimplex (det K d β γ) n e'} {z : TwistedSimplex (det K d α γ) n e''} {i j}
      (h : OpenClosedFamily.IsComposite x.1 y.1 z.1 i j)
      (hz : h.lineEquiv K d ((y.2 : y.1.detSections K d e').1 ⊗ₜ (x.2 : x.1.detSections K d e).1) =
        (z.2 : z.1.detSections K d e'').1) : IsGlued x y z i j
  | union {α α' β β' : OpenBoundary L} {e e' e'' : ℤ} {x : TwistedSimplex (det K d α α') n e}
      {y : TwistedSimplex (det K d β β') n e'}
      {z : TwistedSimplex (det K d (β.union α) (β'.union α')) n e''} {i j}
      (h : OpenClosedFamily.IsUnion y.1 x.1 z.1 j i)
      (hz : h.lineEquiv K d ((y.2 : y.1.detSections K d e').1 ⊗ₜ (x.2 : x.1.detSections K d e).1) =
        (z.2 : z.1.detSections K d e'').1) : IsGlued x y z i j

variable {α α' β β' γ : OpenBoundary L} {n : ℕ} {e e' : ℤ}

/-- The simplex `z` is glued from `x` and the later `y`. -/
def IsComposite (y : TwistedSimplex (det K d β γ) n e) (x : TwistedSimplex (det K d α β) n e')
    (z : TwistedSimplex (det K d α γ) n (e + e')) : Prop :=
  ∃ i j, OpenClosedFamily.IsComposite x.1 y.1 z.1 i j ∧ IsGlued x y z i j

/-- The simplex `z` is the disjoint union of `x` and `y`; for its section `x` is the later piece. -/
def IsUnion (x : TwistedSimplex (det K d α α') n e) (y : TwistedSimplex (det K d β β') n e')
    (z : TwistedSimplex (det K d (α.union β) (α'.union β')) n (e + e')) : Prop :=
  ∃ i j, OpenClosedFamily.IsUnion x.1 y.1 z.1 i j ∧ IsGlued y x z j i

/-- The simplex `x` consists of the thinnest strips and has the section `1`. -/
def IsStrip (f : BoundaryIso α.1 β.1) (x : TwistedSimplex (det K d α β) n 0) : Prop :=
  OpenClosedFamily.IsStrip f x.1 ∧ surfaceLine.IsOne (x.2 : x.1.detSections K d 0).1

end TwistedSimplex

/-- The vertices of the simplex of dimension `p` that a path with the steps `S` in it visits. -/
def pathVertex (p : ℕ) (S : Finset ℕ) {n : ℕ} (k : Fin (n + 1)) : Fin (p + 1) :=
  ⟨min (S.filter (· < k.1)).card p, Nat.lt_succ_of_le (min_le_right _ _)⟩

variable {α α' β β' γ γ' : OpenBoundary L}

/-- The product of chains that a way `R` of joining two simplices of families to one gives.  The
product of the simplices under two families is cut into simplices, one for each of its shuffles: a
shuffle is the set `S` of the steps in the first simplex on a path through the vertices of the
product.  The first section and the second simplex change places. -/
def IsProductMap (R : ∀ {n : ℕ} {e e' : ℤ}, TwistedSimplex (det K d α α') n e →
      TwistedSimplex (det K d β β') n e' → TwistedSimplex (det K d γ γ') n (e + e') → Prop)
    (f : SurfaceChains (det K d α α') →ₗ[K] SurfaceChains (det K d β β') →ₗ[K]
      SurfaceChains (det K d γ γ')) : Prop :=
  ∀ {p q : ℕ} {e e' : ℤ} (x : TwistedSimplex (det K d α α') p e)
    (y : TwistedSimplex (det K d β β') q e')
    (z : Finset ℕ → TwistedSimplex (det K d γ γ') (p + q) (e + e')),
    (∀ S ∈ (Finset.range (p + q)).powersetCard p, R (x.comap (pathVertex p S))
      (y.comap (pathVertex q (Finset.range (p + q) \ S))) (z S)) →
      f (surfaceChain x) (surfaceChain y) =
        (((e * q).negOnePow : ℤ) : K) • ∑ S ∈ (Finset.range (p + q)).powersetCard p,
          (EZ.sgn p S : K) • surfaceChain (z S)

end StatementNotions.OpenModuli

end
