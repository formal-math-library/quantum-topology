import Canon.Skein.FibreClause
import Canon.Skein.FramedLinks
import Canon.Skein.HonestTriple
import Canon.Skein.OrientedBalls
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Kauffman bracket skein modules from tame framed links

Let `N` be an oriented 3-manifold. Framed links that are tame in its interior, taken up to ambient
isotopy, generate a free module. The skein module is the quotient of this free module by the
bracket relation, imposed at each crossing visible in an oriented ball, and by the rule that
evaluates a trivial circle lying apart from the rest of the link.

* The generators are the elements of `TameFramedLinkClass`; `FramedLink.tameClass` produces them.
* `Kauffman.IsResolutionIn` and `Kauffman.IsKauffmanSkeinRelated` say when three links form a
  crossing with its two smoothings inside a single ball.
* `Kauffman.skeinSubmodule` collects the relations and `Kauffman.skeinModule` is the quotient.
  Abbreviations cover the coefficients `ℤ[T;T⁻¹]`, a nonzero complex parameter, and the
  parameter `-1`.
-/

namespace Canon.Skein

open LaurentPolynomial Topology Set
open scoped ContDiff

/-- The dimension of the Euclidean space with three coordinates is three, as a `Fact`. -/
instance fact_finrank_euclideanSpace_fin_three : Fact
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) where
  out := by simp only [finrank_euclideanSpace_fin]

/-- The generators of the skein module: framed links tame in the interior, identified when they
are ambient isotopic. -/
def TameFramedLinkClass (N : Type*) [TopologicalSpace N] (rim : Set N) : Type _ :=
  Quot fun X Y : {Z : FramedLink N rim // Z.InteriorTame} => X.1.Isotopic Y.1

variable {N : Type*} [TopologicalSpace N]
  {rim : Set N}

/-- The generator represented by a framed link that is tame in the interior. -/
def FramedLink.tameClass (X : FramedLink N rim)
    (tame : X.InteriorTame) : TameFramedLinkClass N rim :=
  Quot.mk _ ⟨X, tame⟩

/-- The map from tame classes to classes of arbitrary framed links that drops the tameness
condition. -/
def TameFramedLinkClass.toFramedLinkClass
    (cls : TameFramedLinkClass N rim) : FramedLinkClass N rim :=
  Quot.map Subtype.val (fun _ _ moved => moved) cls

namespace Kauffman

/-- The map `φ` embeds the standard ball off the boundary. Pulled back along `φ`, the ribbon of
`X` is the standard crossing, that of `X₀` the `A`-smoothing and that of `X₁` the `B`-smoothing.
All three links have the same ribbon outside the image of `φ`. -/
abbrev IsResolutionIn (φ : C(StandardBall, N)) (X X₀ X₁ : FramedLink N rim) : Prop :=
  IsEmbedding φ ∧
    Disjoint (range φ) rim ∧
    X₀.ribbon \ range φ = X.ribbon \ range φ ∧
    X₁.ribbon \ range φ = X.ribbon \ range φ ∧
    φ ⁻¹' X.ribbon = crossingRibbon ∧
    φ ⁻¹' X₀.ribbon = aSmoothingRibbon ∧
    φ ⁻¹' X₁.ribbon = bSmoothingRibbon

variable {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type*} [TopologicalSpace W]
  {mdl : ModelWithCorners ℝ V W} [ChartedSpace W N]

/-- Three links are skein related in `φ` when `φ` is a positively oriented ball in which they form
a resolution, and their framings there agree with the model on each fibre. -/
def IsKauffmanSkeinRelated
    [IsManifold mdl ∞ N] [SecondCountableTopology N] [Fact (Module.finrank ℝ V = 3)]
    (ori : ManifoldOrientation mdl N)
    (φ : C(StandardBall, N)) (X X₀ X₁ : FramedLink N rim) : Prop :=
  (IsOrientedBallChart mdl ori φ ∧ IsResolutionIn φ X X₀ X₁) ∧ IsFibredTriple φ X X₀ X₁

section Relations

variable {S : Type*} [Ring S]

/-- The bracket relator `X - q X₀ - q⁻¹ X₁`, for links that form a resolution in some ball
belonging to `balls`. -/
noncomputable def tameSkeinRelation
    (q : Sˣ) (balls : Set C(StandardBall, N)) (X X₀ X₁ : FramedLink N rim)
    (tame : X.InteriorTame) (tame₀ : X₀.InteriorTame) (tame₁ : X₁.InteriorTame)
    (_resolved : ∃ ψ ∈ balls, IsResolutionIn ψ X X₀ X₁) :
    TameFramedLinkClass N rim →₀ S :=
  .single (X.tameClass tame) 1 - (q : S) • .single (X₀.tameClass tame₀) 1 -
    (↑q⁻¹ : S) • .single (X₁.tameClass tame₁) 1

/-- The circle relator `Y + (q² + q⁻²) X`, for `Y` obtained from `X` by adjoining a trivial
circle separated from it. -/
noncomputable def tameFramingRelation (q : Sˣ) (X Y : FramedLink N rim)
    (tameX : X.InteriorTame) (tameY : Y.InteriorTame) (_adjoined : X.IsUnionUnknot Y) :
    TameFramedLinkClass N rim →₀ S :=
  .single (Y.tameClass tameY) 1 +
    ((q : S) ^ 2 + (↑q⁻¹ : S) ^ 2) • .single (X.tameClass tameX) 1

end Relations

variable (N rim)
variable (S : Type*) [CommRing S]
  [IsManifold mdl ∞ N] [SecondCountableTopology N] [Fact (Module.finrank ℝ V = 3)]

/-- The submodule of relations, spanned by the bracket relators of all oriented balls together
with the circle relators. -/
noncomputable def skeinSubmodule (ori : ManifoldOrientation mdl N) (q : Sˣ) :
    Submodule S (TameFramedLinkClass N rim →₀ S) :=
  Submodule.span S
    ({w | ∃ φ X X₀ X₁, ∃ (tame : X.InteriorTame) (tame₀ : X₀.InteriorTame)
        (tame₁ : X₁.InteriorTame) (related : IsKauffmanSkeinRelated ori φ X X₀ X₁),
        w = tameSkeinRelation q {ψ : C(StandardBall, N) | IsOrientedBallChart mdl ori ψ}
          X X₀ X₁ tame tame₀ tame₁ ⟨φ, related.1⟩} ∪
      {w | ∃ X Y, ∃ (tameX : X.InteriorTame) (tameY : Y.InteriorTame)
        (adjoined : FramedLink.IsUnionUnknot X Y),
        w = tameFramingRelation q X Y tameX tameY adjoined})

/-- The skein module with parameter `q`: finitely supported combinations of tame classes, taken
modulo the relations in `skeinSubmodule`. -/
abbrev skeinModule (ori : ManifoldOrientation mdl N) (q : Sˣ) : Type _ :=
  (TameFramedLinkClass N rim →₀ S) ⧸
    skeinSubmodule N rim S ori q

/-- The generic skein module, whose coefficients are integral Laurent polynomials and whose
parameter is the variable `T`. -/
abbrev laurentSkeinModule (ori : ManifoldOrientation mdl N) : Type _ :=
  skeinModule N rim ℤ[T;T⁻¹] ori
    (isUnit_T 1).unit

/-- The skein module with complex coefficients whose parameter is the nonzero number `z`. -/
abbrev specializedSkeinModule (ori : ManifoldOrientation mdl N) (z : ℂˣ) : Type _ :=
  skeinModule N rim ℂ ori z

/-- The skein module with complex coefficients and parameter `-1`. -/
abbrev characterSkeinModule (ori : ManifoldOrientation mdl N) : Type _ :=
  specializedSkeinModule N rim ori (-1)

end Kauffman

end Canon.Skein
