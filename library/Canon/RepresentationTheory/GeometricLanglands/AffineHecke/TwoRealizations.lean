import Canon.Lemmas.ComplementaryLemmas.HeartAbelian
import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.Standard
import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.Steinberg
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Localization.Construction

universe v u v₂ u₂ v₁ u₁
noncomputable section
open CategoryTheory Limits

namespace LieSubalgebra
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (β : LinearMap.BilinForm K L)
  (hβ : β.lieInvariant L) (hnd : β.Nondegenerate) (Q : Set (LieSubalgebra K L))

/-- The Steinberg variety `St = g̃ ×_𝔤 g̃ = {(b, b', x) | x ∈ b ∩ b'}`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.1, unnumbered.
Catalogue: rt-not-springer-projections-st-st. -/
def steinberg : Set ((LieSubalgebra K L × L) × (LieSubalgebra K L × L)) :=
  {p | p.1 ∈ partialGrothendieckSpringer Q ∧ p.2 ∈ partialGrothendieckSpringer Q ∧ p.1.2 = p.2.2}

/-- The mixed Steinberg variety `St' = g̃ ×_𝔤 Ñ = {(b, b', x) | x ∈ b, x ∈ rad b'}`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §1.2.2, unnumbered.
Catalogue: rt-def-mixed-steinberg-variety-st. -/
def mixedSteinberg : Set ((LieSubalgebra K L × L) × (LieSubalgebra K L × L)) :=
  {p | p.1 ∈ partialGrothendieckSpringer Q ∧ p.2 ∈ partialSpringer β hβ hnd Q ∧ p.1.2 = p.2.2}

/-- The Springer projection `p_Spr,1 : St → g̃`, `((b, x), (b', x)) ↦ (b, x)`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.1, unnumbered.
Catalogue: rt-not-springer-projections-st-st. -/
def steinbergFst (p : steinberg Q) : partialGrothendieckSpringer Q := ⟨p.1.1, p.2.1⟩

/-- The Springer projection `p_Spr,2 : St → g̃`, `((b, x), (b', x)) ↦ (b', x)`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.1, unnumbered.
Catalogue: rt-not-springer-projections-st-st. -/
def steinbergSnd (p : steinberg Q) : partialGrothendieckSpringer Q := ⟨p.1.2, p.2.2.1⟩

/-- The Springer projection `p'_Spr,1 : St' → g̃`, `((b, x), (b', x)) ↦ (b, x)`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.1, unnumbered.
Catalogue: rt-not-springer-projections-st-st. -/
def mixedSteinbergFst (p : mixedSteinberg β hβ hnd Q) : partialGrothendieckSpringer Q :=
  ⟨p.1.1, p.2.1⟩

/-- The Springer projection `p'_Spr,2 : St' → Ñ`, `((b, x), (b', x)) ↦ (b', x)`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.1, unnumbered.
Catalogue: rt-not-springer-projections-st-st. -/
def mixedSteinbergSnd (p : mixedSteinberg β hβ hnd Q) : partialSpringer β hβ hnd Q :=
  ⟨p.1.2, p.2.2.1⟩
end LieSubalgebra
namespace AlgebraicGeometry.DerivedGeometry
variable {C : Type u} [Category.{v} C] (G : DerivedGeometry.{v, u, v₂, u₂} C) (S : SpringerDatum C)

/-- The quasi-coherent affine Hecke category `H^aff_G = QC(G̃/G ×_{G/G} G̃/G)` (homotopy category).
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in DAG, §1.4.1.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.7, prose (p. 14).
Catalogue: rt-con-affine-hecke-category. -/
abbrev QuasiCoherentAffineHecke : Type u₂ := G.qcoh.D (G.hoObj (G.steinbergStack S))

/-- The convolution `F₁ ⋆ F₂ = pr₁₃_*(pr₁₂^* F₁ ⊗ pr₂₃^* F₂)` of `H^aff_G`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in DAG, §1.4.1.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.7, prose (p. 14).
Catalogue: rt-con-affine-hecke-category. -/
def QuasiCoherentAffineHecke.convolution :
    G.QuasiCoherentAffineHecke S ⥤ G.QuasiCoherentAffineHecke S ⥤ G.QuasiCoherentAffineHecke S :=
  G.selfIntersectionConvolution S.springer
end AlgebraicGeometry.DerivedGeometry
namespace CategoryTheory
variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {C : Type*} [Category C] [Preadditive C] [Linear k C]

/-- A natural endomorphism `a` of `𝟭_C` acting degreewise on a complex.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §9.3.1, p. 44.
Catalogue: rt-def-dg-category-p-eq-derived-category-d. -/
def _root_.CochainComplex.natEnd (a : 𝟭 C ⟶ 𝟭 C) (F : CochainComplex C ℤ) : F ⟶ F where
  f n := a.app (F.X n)
  comm' i j _ := (a.naturality (F.d i j)).symm

/-- A complex with a `K_V`-action extending `ρ` on `V ⊂ K⁰_V`: homotopies
`ι_x : ρ(x) ∼ 0` for `x ∈ V ⊂ K⁻¹_V`, linear in `x`, with `ι_x ι_x = 0`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §9.3.1, p. 44.
Catalogue: rt-def-dg-category-p-eq-derived-category-d. -/
structure KoszulModule (ρ : V →ₗ[k] (𝟭 C ⟶ 𝟭 C)) where
  /-- The underlying `ℤ`-graded cochain complex of `C`. -/
  complex : CochainComplex C ℤ
  /-- The action of `x ∈ V ⊂ K⁻¹_V`: a null-homotopy `dι_x + ι_x d = ρ(x)` of `ρ(x)`. -/
  ι (x : V) : Homotopy (CochainComplex.natEnd (ρ x) complex) 0
  /-- `ι` is additive in `x`. -/
  ι_add (x y : V) (i j : ℤ) : (ι (x + y)).hom i j = (ι x).hom i j + (ι y).hom i j
  /-- `ι` is `k`-homogeneous in `x`. -/
  ι_smul (c : k) (x : V) (i j : ℤ) : (ι (c • x)).hom i j = c • (ι x).hom i j
  /-- The exterior relation of `K⁻¹_V`: `ι_x ι_x = 0`. -/
  ι_comp_self (x : V) (i j l : ℤ) : (ι x).hom i j ≫ (ι x).hom j l = 0

namespace KoszulModule
variable {ρ : V →ₗ[k] (𝟭 C ⟶ 𝟭 C)}

/-- Closed degree-`0` morphisms: chain maps commuting with every `ι_x`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §9.3.1, p. 44.
Catalogue: rt-def-dg-category-p-eq-derived-category-d. -/
instance : Category (KoszulModule ρ) where
  Hom F G := {f : F.complex ⟶ G.complex //
    ∀ x i j, (F.ι x).hom i j ≫ f.f j = f.f i ≫ (G.ι x).hom i j}
  id F := ⟨𝟙 _, fun _ _ _ => by
    simp only [HomologicalComplex.id_f, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.1 ≫ g.1, fun x i j => by
    simp only [HomologicalComplex.comp_f, reassoc_of% (f.2 x i j), g.2 x i j, Category.assoc]⟩

/-- `K_V`-homotopy: a homotopy `s` with `ι_x s = -s ι_x` (degree `-1`, `K_V`-linear).
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §9.3.1, p. 44.
Catalogue: rt-def-dg-category-p-eq-derived-category-d. -/
def homotopic : HomRel (KoszulModule ρ) := fun F G f g => ∃ s : Homotopy f.1 g.1,
  ∀ x i j l, (F.ι x).hom i j ≫ s.hom j l = -(s.hom i j ≫ (G.ι x).hom j l)

/-- Finite complexes (strictly bounded on both sides).
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, Cor. 45, p. 45.
Catalogue: rt-def-dg-category-t-ii. -/
def isFinite : ObjectProperty (KoszulModule ρ) := fun F =>
  ∃ a b : ℤ, F.complex.IsStrictlyGE a ∧ F.complex.IsStrictlyLE b

/-- Quasi-isomorphisms of complexes with a `K_V`-action in an abelian category `B`: the maps
inducing isomorphisms on all cohomology objects. The `K_V`-action plays no part.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §9.3.1, p. 44.
Catalogue: rt-def-dg-category-p-eq-derived-category-d. -/
def quasiIso {B : Type*} [Category B] [Abelian B] [Linear k B] {ρ : V →ₗ[k] (𝟭 B ⟶ 𝟭 B)} :
    MorphismProperty (KoszulModule ρ) := fun _ _ f => QuasiIso f.1
end KoszulModule

variable {t : Type*} [AddCommGroup t] [Module k t] {R : Type*} [CommRing R] [Algebra k R]
  (ρ : t × t →ₗ[k] (𝟭 C ⟶ 𝟭 C)) (act : R →ₐ[k] End (𝟭 C)) (φ : t × t →ₗ[k] R)

/-- `T̂_II`: finite complexes in `T̂` with a `K_{t²}`-action, `t²` acting by torus monodromy `ρ`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, Cor. 45, p. 45.
Catalogue: rt-def-dg-category-t-ii. -/
abbrev FreeMonodromicTiltingII : Type _ := (KoszulModule.isFinite (ρ := ρ)).FullSubcategory

/-- `T̂II^(2)`: finite complexes in `T̂` with a `K_{t²} ⊗ Λ(t[1])`-action, `t²` acting by `ρ`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §10.3.1, p. 50.
Catalogue: rt-def-dg-categories-t-ii-t-ii. -/
abbrev FreeMonodromicTiltingIITwo : Type _ :=
  (KoszulModule.isFinite (ρ := ρ ∘ₗ LinearMap.fst k (t × t) t)).FullSubcategory

/-- `T̂II^(3)`: finite complexes in `T̂` with a `K_{t²} ⊗ Λ(t²[1])`-action, `t²` acting by `ρ`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §10.3.1, p. 50.
Catalogue: rt-def-dg-categories-t-ii-t-ii. -/
abbrev FreeMonodromicTiltingIIThree : Type _ :=
  (KoszulModule.isFinite (ρ := ρ ∘ₗ LinearMap.fst k (t × t) (t × t))).FullSubcategory

/-- `Coh^Ǧ_{Kt2}(St)`: finite complexes in `C = Coh^Ǧ(Ŝt)` with a `K_{t²}`-action extending that
of the linear functions `t² = (ť*)²`, pulled back by `φ` along `St → ť²`, through `act`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, p. 46, prose.
Catalogue: rt-def-category-coh-kt2. -/
abbrev CohKoszul : Type _ := (KoszulModule.isFinite (ρ := act.toLinearMap ∘ₗ φ)).FullSubcategory

/-- `Ho(Coh^Ǧ_{Kt2}(St))`: `Coh^Ǧ_{Kt2}(St)` modulo `K_{t²}`-homotopy.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, p. 46, prose.
Catalogue: rt-def-category-coh-kt2. -/
abbrev CohKoszul.Ho : Type _ :=
  Quotient (fun (F G : CohKoszul act φ) (f g : F ⟶ G) => KoszulModule.homotopic f.hom g.hom)

/-- `Ho(Coh^Ǧ_{Kt2}(St))` is the quotient category (stated, for instance search).
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, p. 46, prose.
Catalogue: rt-def-category-coh-kt2. -/
instance : Category (CohKoszul.Ho act φ) := CategoryTheory.Quotient.category _
end CategoryTheory

namespace CategoryTheory.Triangulated.PerverseFourFunctorFormalism
variable {S : Type u} [Category.{v} S] [CartesianMonoidalCategory S] [BraidedCategory S]
  {D : S → Type u₁} [∀ X, Category.{v₁} (D X)] [∀ X, Preadditive (D X)]
  [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (P : PerverseFourFunctorFormalism S D) (A : S) (X : S) [GrpObj A] [IsCommMonObj A] [ModObj A X]
  {k : Type*} [CommRing k] [∀ X, Linear k (D X)] {a : Type*} [AddCommGroup a] [Module k a]
  (ρ : a →ₗ[k] (𝟭 (P.unipotentlyMonodromic A (X := X)).FullSubcategory ⟶ 𝟭 _))

/-- `P^eq`: finite (bounded) complexes in `P_mon` with a `K_a`-action, `a = Lie(A)` acting by
log-monodromy `ρ` (bounded: Lemma 44 uses `Forg : D(P^eq) → D^b(P_mon)`).
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §9.3.1, p. 44.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, Lemma 44, p. 44.
Catalogue: rt-def-dg-category-p-eq-derived-category-d. -/
abbrev EquivariantMonodromic : Type _ := (KoszulModule.isFinite (ρ := ρ)).FullSubcategory

/-- The inclusion `P_mon ⊆ Perv(X)` in the category of perverse sheaves.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §9.3.1, p. 44.
Catalogue: rt-def-dg-category-p-eq-derived-category-d. -/
abbrev ComplementaryLemmas.toPerverse : (P.unipotentlyMonodromic A (X := X)).FullSubcategory ⥤
    (P.perverse X).heart.FullSubcategory :=
  ObjectProperty.ιOfLE fun _ h => h.1

variable [IsTriangulated (D X)]

/-- The quasi-isomorphisms of `P^eq`: the maps inducing isomorphisms on the cohomology
objects, taken in the abelian category of perverse sheaves on `X`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §9.3.1, p. 44.
Catalogue: rt-def-dg-category-p-eq-derived-category-d. -/
def ComplementaryLemmas.equivariantQuasiIso : MorphismProperty (P.EquivariantMonodromic A X ρ) :=
  letI := _root_.ComplementaryLemmas.HeartAbelian.abelianFullSubcategory (P.perverse X)
  fun _ _ f => QuasiIso (((toPerverse P A X).mapHomologicalComplex _).map f.hom.1)

/-- `D(P^eq) = Ho(P^eq)/Ho_acycl(P^eq)`: the category `P^eq` with its quasi-isomorphisms inverted,
where cohomology is taken in the category of perverse sheaves on `X`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §9.3.1, p. 44.
Catalogue: rt-def-dg-category-p-eq-derived-category-d. -/
abbrev EquivariantMonodromic.DerivedCategory : Type _ :=
  (ComplementaryLemmas.equivariantQuasiIso P A X ρ).Localization
end CategoryTheory.Triangulated.PerverseFourFunctorFormalism
