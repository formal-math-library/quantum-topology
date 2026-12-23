/-
Sutured Floer homology.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Sutured.GeneratorSpinc

/-!
# Sutured Floer homology

An admissible balanced diagram, the data of nearly symmetric almost complex structures on the
symmetric product of the interior of its surface, a generic path of them and a coherent system of
orientations give a complex over `ℤ` spanned by the generators, with the signed count of rigid
holomorphic disks as differential.  Its homology is sutured Floer homology; over the field with
two elements no orientations are needed.

## Main definitions

* `Sutured.SurfaceFloerData a b`: data for nearly symmetric almost complex structures.
* `Sutured.SurfaceFloerData.homology T J o G`: the homology over `ℤ`.
* `Sutured.BalancedDiagram.homologyModTwo D T J`: the homology over `F₂`.
* `Sutured.SuturedManifold.IsSFH γ A`: the abelian group `A` is `SFH(M, γ)`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Sutured

/-- The data `(j, η, V)` for which nearly symmetric almost complex structures are taken on the
symmetric product of a surface without boundary, the interior of a compact one, with two families
of curves.  They are a Kähler metric, for the form `η`; a finite set of marked points off the
curves, with one in every region; and an open set `V` that contains the diagonal, every tuple with
a marked point and every tuple with a point outside some compact part of the surface, and whose
closure misses both tori.  So the structures are standard near the ends, the boundary of the
compact surface, and free near the tori.  On a closed surface the compact part may be everything,
and the data are then those of Ozsváth–Szabó with a marked point in every region, their standing
choice after Definition 3.1, and with the closure of `V` off the tori, without which their
Theorem 3.4, as we read it, would fail: a dense `V` leaves `Sym(j)` as the only structure.

See more: ozsvath-szabo-holomorphic-disks p.19 ; juhasz-holomorphic-discs-sutured p.17 ; juhasz-holomorphic-discs-sutured p.11
Convention: Def. 3.1 on Σ° plus three needed laws: all regions marked (p.19 standing choice); V̄, not just V, off the tori (bars seem lost, cf. s̄ p.18; with V, 3.4 as we read it fails: all J = Sym(j)); V holds tuples leaving a compact part, so J = Sym(j) near ∂Σ (else discs escape). Curves any sets; empty Σ: no data. -/
structure SurfaceFloerData {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S) where
  /-- The marked points. -/
  marked : Set S
  /-- The open set near which the structure is `Sym(j)`. -/
  nearDiagonal : Set (SymmetricProductSpace S d)
  /-- The Hermitian metric of the Kähler form. -/
  metric : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : S => TangentSpace 𝓘(ℝ, ℂ) p
  /-- The data have nearly symmetric almost complex structures. -/
  exists_isNearlySymmetric : ∃ J, HeegaardFloer.IsNearlySymmetric a b marked nearDiagonal metric J
  /-- Every region contains a marked point. -/
  meetsEveryRegion : HeegaardFloer.MeetsEveryRegion a b marked
  /-- The open set contains every tuple with a point outside a compact part of the surface. -/
  exists_compact : ∃ K : Set S, IsCompact K ∧
    ∀ p : Fin d → S, (∃ k, p k ∉ K) → SymmetricProductSpace.mk p ∈ nearDiagonal
  /-- The closure of the open set misses the two tori, so that the structures can be varied near
  them. -/
  disjoint_closure : Disjoint (closure nearDiagonal) (HeegaardFloer.torus a ∪ HeegaardFloer.torus b)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace BalancedDiagram

variable (D : BalancedDiagram γ) [Nonempty D.Surface]

/-- The classes of disks that the differential counts: Maslov index one and multiplicity zero in
the regions that reach the boundary of the surface. -/
def IsCounted (x y : D.Generator)
    (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
      (HeegaardFloer.torus (Set.range ∘ D.upper)) (x : D.SymProduct) y) : Prop :=
  (∀ μ : ℤ, HeegaardFloer.HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) φ μ ↔ μ = 1) ∧
    ∀ p ∈ D.outerRegions, ∀ n : ℤ, HeegaardFloer.HasClassMultiplicity SymmetricProductSpace.mk
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) p φ n ↔ n = 0

end BalancedDiagram

namespace SurfaceFloerData

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} (T : SurfaceFloerData a b)

/-- The almost complex structures that are nearly symmetric for the data. -/
def structures : Set (HeegaardFloer.EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :=
  {F | HeegaardFloer.IsNearlySymmetric a b T.marked T.nearDiagonal T.metric F}

/-- The paths of nearly symmetric almost complex structures of the data, each written as the
family on `ℝ` that continues its two end structures unchanged. -/
def paths : Set (HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :=
  {J | J ∈ HeegaardFloer.nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
      T.structures ∧
    ∀ s : ℝ, J s = J (Set.projIcc 0 1 zero_le_one s : ℝ)}

/-- A path `J_s`, `0 ≤ s ≤ 1`, of almost complex structures on the symmetric product, each of
them nearly symmetric for the data: one of the families whose holomorphic disks are counted.

See more: ozsvath-szabo-holomorphic-disks p.20 ; juhasz-holomorphic-discs-sutured p.17
Convention: J_s for 0 ≤ s ≤ 1 is stored as the family on ℝ with the constant values J_0 below 0 and J_1 above 1, so an element is the same as the smooth family on the closed unit interval. -/
abbrev Path : Type _ :=
  ↥T.paths

end

variable {D : BalancedDiagram γ} [Nonempty D.Surface]
  (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))

/-- The coherent systems of orientations of the diagram, for the tori `T_α`, `T_β` and the paths
of nearly symmetric structures of these data.

See more: ozsvath-szabo-holomorphic-disks p.29 ; juhasz-holomorphic-discs-sutured p.17
Convention: OS Def. 3.11 taken, as Juhász does, for the tori of a balanced diagram, for all Spin^c structures at once and all paths of structures of the data. -/
abbrev Orientations : Type :=
  HeegaardFloer.CoherentOrientation T.paths (HeegaardFloer.torus (Set.range ∘ D.lower))
    (HeegaardFloer.torus (Set.range ∘ D.upper))

/-- The property `P` holds for a generic path of nearly symmetric structures contained in some
neighbourhood of `Sym(j)`: on a dense countable intersection of open sets of such paths.

See more: ozsvath-szabo-holomorphic-disks p.20 ; juhasz-holomorphic-discs-sutured p.17
See more: ozsvath-szabo-holomorphic-disks p.33
Convention: the neighbourhood of Sym(j) may be as small as needed; generic means a dense countable intersection of open sets in the C^∞ topology. -/
def HoldsForGenericPath (P : T.Path → Prop) : Prop :=
  ∃ U : Set (HeegaardFloer.EndomorphismField 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct),
    IsOpen U ∧ HeegaardFloer.complexStructure D.SymProduct ∈ U ∧
      HeegaardFloer.HoldsForGenericPath.model SymmetricProductSpace.mk T.nearDiagonal T.metric
        (T.structures ∩ U) fun J =>
          ∃ p : T.Path, Set.EqOn p.1 J (Set.Icc 0 1) ∧ P p

/-- The homology over `ℤ` of the complex spanned by the generators in `G`, whose differential
counts, with the signs of the coherent system `or`, the rigid `J`-holomorphic disks of Maslov
index one with multiplicity zero in the outer regions, for a path `J` of nearly symmetric
structures of the data.

See more: juhasz-holomorphic-discs-sutured p.17 ; juhasz-holomorphic-discs-sutured p.18
Convention: classes of disks stand for domains; for G all generators, or those of one Spin^c class, it is the source's group; it is cycles modulo the boundaries that are cycles; infinite counts and undefined signs give zero; for admissible diagrams and generic J the source meets neither. -/
def homology (J : T.Path) (or : T.Orientations) (G : Set D.Generator) : ModuleCat ℤ :=
  or.signedHomology J.1 D.IsCounted G

/-- The summand `SFH(Σ, α, β, s)` of a `Spin^c` structure `s`: the homology of the complex spanned
by the generators `x` with `s(x) = s`.

See more: juhasz-holomorphic-discs-sutured p.18 -/
def spincHomology (J : T.Path) (or : T.Orientations) (s : γ.Spinc) : ModuleCat ℤ :=
  T.homology J or {x | D.IsGeneratorSpinc x s}

/-- Two coherent systems of orientations are *equivalent*: their difference vanishes on every
periodic class, that is, on every class of disks from a generator to itself they orient the
linearised operators alike.  The domain of such a class is periodic, as every class has
multiplicity zero in the outer regions.  The operators are those at the paths of nearly symmetric
structures of the data, on which the systems are defined.

See more: ozsvath-szabo-holomorphic-disks p.40 ; juhasz-holomorphic-discs-sutured p.17
Convention: stated for the systems of a sutured diagram, at every generator as base point of a periodic class and for every path of nearly symmetric structures of the data; the source states it for a closed manifold at one base point of a Spin^c structure. -/
def AreEquivalentOrientations (or or' : T.Orientations) : Prop :=
  ∀ (x : D.Generator)
    (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
      (HeegaardFloer.torus (Set.range ∘ D.upper)) (x : D.SymProduct) x)
    (J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct)
    (r : HeegaardFloer.StripRep D.size D.SymProduct)
    (b : HeegaardFloer.StripBorder D.size), J ∈ T.paths → r.IsOver φ →
    b.IsFraming (r.operator J) (HeegaardFloer.stripSections D.size)
      (HeegaardFloer.stripTargets D.size) (HeegaardFloer.stripForms D.size) →
      or.sign φ J r b = or'.sign φ J r b

end SurfaceFloerData

/-- The homology over the field with two elements of the complex of all generators, whose
differential counts modulo two, for the path `J` of nearly symmetric structures of the data `T`,
the rigid disks of Maslov index one with multiplicity zero in the outer regions.  It is the
group of a diagram behind the functor of Juhász, Thurston and Zemke from sutured manifolds to
vector spaces over `F₂`, for which no system of orientations is needed; it stands beside
`SurfaceFloerData.homology`, the integral group.

See more: jtz-naturality-mapping-class p.16 ; jtz-naturality-mapping-class p.8 ; juhasz-holomorphic-discs-sutured p.18
Convention: over F₂, as the functor SFH of JTZ p.8 and p.16, where Juhász p.17 takes ℤ: signs vanish, so no orientations; generators and disks counted are his; cycles are taken modulo boundaries that are cycles and infinite counts are zero, cases he excludes for admissible diagrams and generic J. -/
def BalancedDiagram.homologyModTwo (D : BalancedDiagram γ) [Nonempty D.Surface]
    (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path) :
    ModuleCat (ZMod 2) :=
  HeegaardFloer.differentialHomology (Finsupp.linearCombination (ZMod 2)
    fun x : D.Generator => ∑ᶠ y : D.Generator, Finsupp.single y
      (HeegaardFloer.diskCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) J.1 (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)))

variable (γ) in
/-- The abelian group `A` is a *sutured Floer homology* `SFH(M, γ)`: some admissible balanced
diagram, data for nearly symmetric structures and coherent system of orientations give a complex
whose homology is isomorphic to `A` for a generic path of almost complex structures.  The diagram
with empty surface, that of the empty manifold, has the empty tuple as its only generator and a
complex without disks, so its group is free on its generators.

See more: juhasz-holomorphic-discs-sutured p.18
Convention: a relation up to isomorphism, ungraded, over ℤ; any coherent system is allowed where the source fixes one, so A need not be unique, and invariance compares other choices for systems carried from a fixed one; an empty surface takes no data and has zero differential. -/
def SuturedManifold.IsSFH (A : Type*) [AddCommGroup A] : Prop :=
  ∃ D : BalancedDiagram γ, D.IsAdmissible ∧
    (IsEmpty D.Surface ∧ Nonempty ((D.Generator →₀ ℤ) ≃+ A) ∨
      ∃ (_ : Nonempty D.Surface)
        (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (or : T.Orientations),
        T.HoldsForGenericPath fun J => Nonempty (T.homology J or Set.univ ≃+ A))

end Sutured
