import Canon.Lemmas.ComplementaryLemmas.TensorCasimir
import Canon.RepresentationTheory.Hecke.Cyclotomic
import Canon.RepresentationTheory.Lie.CategoryO.Projective
import Canon.RepresentationTheory.Lie.CategoryO.Verma
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.RingQuot
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Tower

universe u

open CategoryTheory TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Ariki–Koike relations on `T_0, …, T_{n-1}`: `∏_s (T_0 - Q_s) = 0`, `(T_i - q)(T_i + 1) = 0`,
the four-term braid relation `T_0 T_1 T_0 T_1 = T_1 T_0 T_1 T_0`, the braid relations and far
commutativity.
See more: Webster, *Knot invariants and higher representation theory*, p. 93, prose.
Catalogue: qt-def-ariki-koike-algebra. -/
inductive ArikiKoikeAlgebra.Rel {R : Type*} [CommRing R] (q : R) {r : ℕ} (Q : Fin r → R) (n : ℕ) :
    FreeAlgebra R (Fin n) → FreeAlgebra R (Fin n) → Prop
  | /-- `∏_s (T_0 - Q_s) = 0`. -/
    cyclotomic (i : Fin n) (hi : i.val = 0) : ArikiKoikeAlgebra.Rel q Q n
      (List.ofFn fun s => FreeAlgebra.ι R i - algebraMap R _ (Q s)).prod 0
  | /-- `(T_i - q)(T_i + 1) = 0` for `i ≥ 1`. -/
    quadratic (i : Fin n) (hi : i.val ≠ 0) : ArikiKoikeAlgebra.Rel q Q n
      ((FreeAlgebra.ι R i - algebraMap R _ q) * (FreeAlgebra.ι R i + 1)) 0
  | /-- The four-term braid relation `T_0 T_1 T_0 T_1 = T_1 T_0 T_1 T_0`. -/
    fourBraid (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1) : ArikiKoikeAlgebra.Rel q Q n
      (FreeAlgebra.ι R i * FreeAlgebra.ι R j * FreeAlgebra.ι R i * FreeAlgebra.ι R j)
      (FreeAlgebra.ι R j * FreeAlgebra.ι R i * FreeAlgebra.ι R j * FreeAlgebra.ι R i)
  | /-- `T_i T_{i+1} T_i = T_{i+1} T_i T_{i+1}` for `i ≥ 1`. -/
    braid (i j : Fin n) (hi : i.val ≠ 0) (hj : j.val = i.val + 1) : ArikiKoikeAlgebra.Rel q Q n
      (FreeAlgebra.ι R i * FreeAlgebra.ι R j * FreeAlgebra.ι R i)
      (FreeAlgebra.ι R j * FreeAlgebra.ι R i * FreeAlgebra.ι R j)
  | /-- `T_i T_j = T_j T_i` for `j ≥ i + 2`. -/
    comm (i j : Fin n) (h : i.val + 2 ≤ j.val) : ArikiKoikeAlgebra.Rel q Q n
      (FreeAlgebra.ι R i * FreeAlgebra.ι R j) (FreeAlgebra.ι R j * FreeAlgebra.ι R i)

/-- The *Ariki–Koike algebra* (cyclotomic Hecke algebra of `G(r,1,n)`) in [AK94]'s presentation,
the second form of Webster's `Ĥ^λ_n` (the first is `CyclotomicAffineHecke`).
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-ariki-koike-algebra. -/
abbrev ArikiKoikeAlgebra (R : Type*) [CommRing R] (q : R) {r : ℕ} (Q : Fin r → R) (n : ℕ) :=
  RingQuot (ArikiKoikeAlgebra.Rel q Q n)

/-- Webster's *cyclotomic affine Hecke algebra* `Ĥ^λ_d`, `ζ` a unit: the quotient of the affine
Hecke algebra of `GL_d` at `q = ζ` by the two-sided ideal of `∏_i (X_1 - ζ^i)^{α_i}`,
`α_i = α_i^∨(λ)` (`i ∈ ℤ`, `ζ_i = ζ^i`), that is Canon's cyclotomic Hecke algebra
`AffineHecke.Cyclotomic k d ζ` with cyclotomic parameter `Σ_i α_i δ_{ζ^i}`.
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-ariki-koike-algebra. -/
abbrev CyclotomicAffineHecke (k : Type*) [CommRing k] (ζ : kˣ) (α : ℤ →₀ ℕ) (d : ℕ) : Type _ :=
  AffineHecke.Cyclotomic k d ζ (α.mapDomain fun i => ζ ^ i)

/-- Webster's `Ĥ^λ_d` for `ζ ∈ ℤ` (the degenerate case): the quotient of the degenerate affine
Hecke algebra `DegenerateAffineHecke k d` by `∏_i (X_1 - (ζ + i))^{α_i}`, `α_i = α_i^∨(λ)`.
See more: Webster, *Knot invariants and higher representation theory*, p. 93, prose.
Catalogue: qt-def-ariki-koike-algebra. -/
abbrev DegenerateCyclotomicAffineHecke (k : Type*) [CommRing k] (ζ : ℤ) (α : ℤ →₀ ℕ) (d : ℕ) :
    Type _ :=
  DegenerateAffineHecke.Cyclotomic k d (α.mapDomain fun i => ((ζ + i : ℤ) : k))

namespace ArikiKoikeAlgebra

variable {R : Type*} [CommRing R] {r : ℕ}

/-- The generator `T_i` (`T_0 = X_1`), and `0` for `i ≥ n`.
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-ariki-koike-algebra. -/
def gen (q : R) (Q : Fin r → R) (n i : ℕ) : ArikiKoikeAlgebra R q Q n :=
  if h : i < n then RingQuot.mkAlgHom R _ (FreeAlgebra.ι R ⟨i, h⟩) else 0

/-- `Σ_{w ∈ S} T_w` for the symmetric group `S` on the letters `a, …, a+m-1`, by distinguished
coset representatives: `x_{m+1} = x_m Σ_{j ≤ m} T_{a+m} ⋯ T_{a+m-j+1}`.
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
def blockSum (q : R) (Q : Fin r → R) (n a : ℕ) : ℕ → ArikiKoikeAlgebra R q Q n
  | 0 => 1
  | m + 1 => blockSum q Q n a m * ((List.range (m + 1)).map fun j =>
      ((List.range j).map fun t => gen q Q n (a + m - t)).prod).sum

/-- `x_μ = Σ_{w ∈ S_μ} T_w` for a composition `μ` of the letters from `a` on.
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
def youngSum (q : R) (Q : Fin r → R) (n : ℕ) : ℕ → List ℕ → ArikiKoikeAlgebra R q Q n
  | _, [] => 1
  | a, m :: ms => blockSum q Q n a m * youngSum q Q n (a + m) ms

/-- The Jucys–Murphy elements `L_1 = T_0`, `L_{k+1} = q⁻¹ T_k L_k T_k` (0-indexed).
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
def jucysMurphy (q : Rˣ) (Q : Fin r → R) (n : ℕ) : ℕ → ArikiKoikeAlgebra R (q : R) Q n
  | 0 => gen (q : R) Q n 0
  | k + 1 =>
    (↑q⁻¹ : R) • (gen (q : R) Q n (k + 1) * jucysMurphy q Q n k * gen (q : R) Q n (k + 1))

/-- DJM's `m_λ = u⁺_λ x_λ`, `u⁺_λ = ∏_{s ≥ 2} ∏_{k ≤ |λ^(1)|+⋯+|λ^(s-1)|} (L_k - Q_s)`, for a
tuple `λ = (λ^(1), …, λ^(r))` of lists. No hypothesis `|λ| = n` is imposed: when `|λ| > n`
the product may call `gen` at an index `≥ n`, which is `0`, so `m_λ` can be a junk value.
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
def permutationElement (q : Rˣ) (Q : Fin r → R) (n : ℕ) (lam : Fin r → List ℕ) :
    ArikiKoikeAlgebra R (q : R) Q n :=
  (List.ofFn fun s : Fin r => ((List.range ((List.ofFn lam).take s.val).flatten.sum).map fun k =>
      jucysMurphy q Q n k - algebraMap R _ (Q s)).prod).prod *
    youngSum (q : R) Q n 0 (List.ofFn lam).flatten

/-- The right `H`-module `⊕_{λ∈Λ} m_λ H` (a product over the finite set `Λ` of the right ideals
`m_λ H`), with its own additive group so that its endomorphisms form a ring.
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
def QSchurModule (q : Rˣ) (Q : Fin r → R) (n : ℕ) (Λ : Finset (Fin r → List ℕ)) : Type _ :=
  ∀ lam : Λ, Submodule.span (ArikiKoikeAlgebra R (q : R) Q n)ᵐᵒᵖ {permutationElement q Q n lam.1}

namespace QSchurModule

variable (q : Rˣ) (Q : Fin r → R) (n : ℕ) (Λ : Finset (Fin r → List ℕ))

/-- The additive group of `⊕_{λ∈Λ} m_λ H`.
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
instance instAddCommGroup : AddCommGroup (QSchurModule q Q n Λ) :=
  inferInstanceAs (AddCommGroup (∀ lam : Λ,
    Submodule.span (ArikiKoikeAlgebra R (q : R) Q n)ᵐᵒᵖ {permutationElement q Q n lam.1}))

/-- The right `H`-module structure of `⊕_{λ∈Λ} m_λ H`.
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
noncomputable instance instModule :
    Module (ArikiKoikeAlgebra R (q : R) Q n)ᵐᵒᵖ (QSchurModule q Q n Λ) :=
  inferInstanceAs (Module _ (∀ lam : Λ,
    Submodule.span (ArikiKoikeAlgebra R (q : R) Q n)ᵐᵒᵖ {permutationElement q Q n lam.1}))

/-- The `R`-module structure of `⊕_{λ∈Λ} m_λ H`.
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
noncomputable instance instModuleBase : Module R (QSchurModule q Q n Λ) :=
  inferInstanceAs (Module R (∀ lam : Λ,
    Submodule.span (ArikiKoikeAlgebra R (q : R) Q n)ᵐᵒᵖ {permutationElement q Q n lam.1}))

/-- The `H`- and `R`-actions on `⊕_{λ∈Λ} m_λ H` commute.
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
instance instSMulCommClass :
    SMulCommClass (ArikiKoikeAlgebra R (q : R) Q n)ᵐᵒᵖ R (QSchurModule q Q n Λ) :=
  inferInstanceAs (SMulCommClass _ R (∀ lam : Λ,
    Submodule.span (ArikiKoikeAlgebra R (q : R) Q n)ᵐᵒᵖ {permutationElement q Q n lam.1}))

/-- The `R`-action on `⊕_{λ∈Λ} m_λ H` factors through `H`.
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
instance instIsScalarTower :
    IsScalarTower R (ArikiKoikeAlgebra R (q : R) Q n)ᵐᵒᵖ (QSchurModule q Q n Λ) :=
  inferInstanceAs (IsScalarTower R _ (∀ lam : Λ,
    Submodule.span (ArikiKoikeAlgebra R (q : R) Q n)ᵐᵒᵖ {permutationElement q Q n lam.1}))

end QSchurModule

/-- The *cyclotomic `q`-Schur algebra* `S(Λ) = End_H(⊕_{λ∈Λ} m_λ H)` of [DJM98], an `R`-algebra.
Here `Λ` is any finite set, with no hypothesis `|λ| = n`; see `permutationElement`.
See more: webster-knot-invariants-higher-rep, p. 93, prose.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
abbrev CyclotomicQSchurAlgebra (q : Rˣ) (Q : Fin r → R) (n : ℕ) (Λ : Finset (Fin r → List ℕ)) :=
  Module.End (ArikiKoikeAlgebra R (q : R) Q n)ᵐᵒᵖ (QSchurModule q Q n Λ)

end ArikiKoikeAlgebra

namespace Pyramid

/-- The index of the first box of column `c` in the column reading.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
def colStart (π : List ℕ) (c : ℕ) : ℕ := (π.take c).sum

/-- The column containing box `i` of the column reading.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
def columnOf (π : List ℕ) (i : ℕ) : ℕ :=
  ((List.range π.length).filter fun c => colStart π (c + 1) ≤ i).length

/-- Column-strict: entries strictly decrease down each column.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
def IsColumnStrict (π : List ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ c r, r + 1 < π.getD c 0 → a (colStart π c + r + 1) < a (colStart π c + r)

/-- Tableaux semi-standard on each Young diagram `λ_i` (given by its column heights), entries in
`[1,n]`: column-strict, rows (counted from the bottom) weakly increasing inside each diagram.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
def IsSemistandardInBlocks (lams : List (List ℕ)) (n : ℕ) (a : ℕ → ℤ) : Prop :=
  IsColumnStrict lams.flatten a ∧ (∀ i < lams.flatten.sum, 1 ≤ a i ∧ a i ≤ n) ∧
    ∀ c s, c + 1 ∉ (List.range lams.length).map (fun j => ((lams.take j).map List.length).sum) →
      s < lams.flatten.getD (c + 1) 0 →
        a (colStart lams.flatten c + lams.flatten.getD c 0 - 1 - s) ≤
          a (colStart lams.flatten (c + 1) + lams.flatten.getD (c + 1) 0 - 1 - s)

/-- The column reading with column `k` deleted.
See more: webster-knot-invariants-higher-rep, p. 95, prose.
Catalogue: qt-def-enright-shelton-equivalence. -/
def removeColumn (π : List ℕ) (k : ℕ) (a : ℕ → ℤ) : ℕ → ℤ :=
  fun i => if i < colStart π k then a i else a (i + π.getD k 0)

/-- The pyramid `π'` of Definition 9.19: columns `c, c+1` of `π` merged into one column whose
height is the sum of theirs.
See more: webster-knot-invariants-higher-rep, Definition 9.19.
Catalogue: qt-def-the-es-cup-functor-k-and-the-es-cap-functor-t. -/
def mergeColumns (π : List ℕ) (c : ℕ) : List ℕ :=
  π.take c ++ (π.getD c 0 + π.getD (c + 1) 0) :: π.drop (c + 2)

end Pyramid

namespace ModuleCat

section Induction

variable {K : Type u} [Field K] {A B : Type u} [Ring A] [Ring B] [Algebra K A] [Algebra K B]

open scoped ModuleCat

/-- The relations `f(a) ⊗ m - 1 ⊗ a m` of `B ⊗_A M`, inside `B ⊗_K M`.
See more: webster-knot-invariants-higher-rep, p. 92, prose.
Catalogue: qt-def-parabolic-induction-functor-category-o. -/
def inductionRelations (f : A →ₐ[K] B) (M : ModuleCat.{u} A) : Submodule B (B ⊗[K] M) :=
  Submodule.span B (Set.range fun p : A × M => f p.1 ⊗ₜ[K] p.2 - (1 : B) ⊗ₜ[K] (p.1 • p.2))

/-- Induction `B ⊗_A -` along a `K`-algebra map `f : A → B`.
See more: webster-knot-invariants-higher-rep, p. 92, prose.
Catalogue: qt-def-parabolic-induction-functor-category-o. -/
noncomputable def inductionFunctor (f : A →ₐ[K] B) : ModuleCat.{u} A ⥤ ModuleCat.{u} B where
  obj M := ModuleCat.of B (B ⊗[K] M ⧸ inductionRelations f M)
  map {M M'} g := ModuleCat.ofHom <| Submodule.mapQ _ _
    (AlgebraTensorModule.lTensor B B (g.hom.restrictScalars K)) <| Submodule.span_le.mpr <| by
      rintro _ ⟨⟨a, m⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨a, g m⟩, by
        simp only [AlgebraTensorModule.coe_lTensor, map_sub, LinearMap.lTensor_tmul,
          LinearMap.coe_restrictScalars, map_smul]⟩
  map_id _ := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    AlgebraTensorModule.ext fun _ _ => rfl
  map_comp _ _ := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    AlgebraTensorModule.ext fun _ _ => rfl

end Induction

section Derived

variable {A : Type u} [Ring A]

/-- Bounded complexes with terms in `P` (or zero).
See more: webster-knot-invariants-higher-rep, p. 95, prose.
Catalogue: qt-def-zuckerman-functor-2. -/
def boundedComplexesIn (P : ObjectProperty (ModuleCat.{u} A)) :
    ObjectProperty (CochainComplex (ModuleCat.{u} A) ℤ) := fun C =>
  (∀ i, P (C.X i) ∨ Limits.IsZero (C.X i)) ∧
    ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Limits.IsZero (C.X i)

/-- Quasi-isomorphisms between bounded complexes in `P`.
See more: webster-knot-invariants-higher-rep, p. 95, prose.
Catalogue: qt-def-zuckerman-functor-2. -/
abbrev derivedW (P : ObjectProperty (ModuleCat.{u} A)) :=
  (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)).inverseImage
    (boundedComplexesIn P).ι

/-- `D^b(P)`: bounded complexes in `P` localised at the quasi-isomorphisms.
See more: webster-knot-invariants-higher-rep, p. 95, prose.
Catalogue: qt-def-zuckerman-functor-2. -/
abbrev BoundedDerived (P : ObjectProperty (ModuleCat.{u} A)) := (derivedW P).Localization

/-- The forgetful functor `D^b(P') → D^b(P)` for `P' ≤ P`.
See more: webster-knot-invariants-higher-rep, p. 95, prose.
Catalogue: qt-def-zuckerman-functor-2. -/
noncomputable def derivedInclusion {P P' : ObjectProperty (ModuleCat.{u} A)} (h : P' ≤ P) :
    BoundedDerived P' ⥤ BoundedDerived P :=
  Localization.Construction.lift (ObjectProperty.ιOfLE (fun _ hC =>
    ⟨fun i => (hC.1 i).imp_left (h _), hC.2⟩) ⋙ (derivedW P).Q)
    fun _ _ _ hf => (derivedW P).Q_inverts _ hf

/-- The *(derived) Zuckerman functor* `D^b(P) → D^b(P')`, left adjoint of the forgetful functor;
for `P' = O^𝔭'`, `P = O^𝔭` (`𝔭 ⊆ 𝔭'`) the derived largest `𝔭'`-finite quotient.
See more: webster-knot-invariants-higher-rep, p. 95, prose.
Catalogue: qt-def-zuckerman-functor-2. -/
noncomputable def derivedZuckerman {P P' : ObjectProperty (ModuleCat.{u} A)} (h : P' ≤ P)
    [(derivedInclusion h).IsRightAdjoint] : BoundedDerived P ⥤ BoundedDerived P' :=
  (derivedInclusion h).leftAdjoint

/-- A module placed in degree `0`, as an object of `D^b(P)`.
See more: webster-knot-invariants-higher-rep, p. 95, prose.
Catalogue: qt-def-enright-shelton-equivalence. -/
noncomputable def BoundedDerived.ofModule {P : ObjectProperty (ModuleCat.{u} A)}
    (M : ModuleCat.{u} A)
    (hM : boundedComplexesIn P ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)) :
    BoundedDerived P :=
  (derivedW P).Q.obj ⟨_, hM⟩

end Derived

end ModuleCat

namespace ComplementaryLemmas

open ModuleCat (BoundedDerived boundedComplexesIn derivedW)

variable {A B : Type u} [Ring A] [Ring B]

/-- The cochain complexes of objects of `P` with finitely many terms other than zero. -/
def boundedComplexes (P : ObjectProperty (ModuleCat.{u} A)) :
    ObjectProperty (CochainComplex P.FullSubcategory ℤ) := fun C =>
  ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Limits.IsZero (C.X i)

/-- A bounded complex of objects of `P`, as an object of `D^b(P)`. -/
noncomputable def toBoundedDerived (P : ObjectProperty (ModuleCat.{u} A)) :
    (boundedComplexes P).FullSubcategory ⥤ BoundedDerived P :=
  (boundedComplexesIn P).lift ((boundedComplexes P).ι ⋙ P.ι.mapHomologicalComplex _) (fun C =>
    ⟨fun i => .inl (C.obj.X i).property, C.property.imp fun _ h => h.imp fun _ h i hi =>
      P.ι.map_isZero (h i hi)⟩) ⋙ (derivedW P).Q

/-- A functor applied to each term of a bounded complex. -/
noncomputable def mapBoundedComplexes {P : ObjectProperty (ModuleCat.{u} A)}
    {P' : ObjectProperty (ModuleCat.{u} B)} (E : P.FullSubcategory ⥤ P'.FullSubcategory)
    [E.PreservesZeroMorphisms] :
    (boundedComplexes P).FullSubcategory ⥤ (boundedComplexes P').FullSubcategory :=
  (boundedComplexes P').lift ((boundedComplexes P).ι ⋙ E.mapHomologicalComplex _) fun C =>
    C.property.imp fun _ h => h.imp fun _ h i hi => E.map_isZero (h i hi)

end ComplementaryLemmas

namespace UniversalEnvelopingAlgebra

open ComplementaryLemmas (toBoundedDerived mapBoundedComplexes)
open ModuleCat (BoundedDerived derivedInclusion derivedZuckerman inductionFunctor)

section Induction

variable {K : Type u} [Field K]

/-- *Parabolic induction* `ind_l^𝔤 = U(𝔤) ⊗_{U(q)} -`, `l`-modules pulled back along `π : q → l`.
See more: webster-knot-invariants-higher-rep, p. 92, prose.
Catalogue: qt-def-parabolic-induction-functor-category-o. -/
noncomputable def parabolicInduction {L l : Type u} [LieRing L] [LieAlgebra K L] [LieRing l]
    [LieAlgebra K l] (q : LieSubalgebra K L) (π : q →ₗ⁅K⁆ l) :
    ModuleCat.{u} (UniversalEnvelopingAlgebra K l) ⥤
      ModuleCat.{u} (UniversalEnvelopingAlgebra K L) :=
  ModuleCat.restrictScalars (lift K ((ι K).comp π)).toRingHom ⋙
    inductionFunctor (lift K ((ι K).comp q.incl))

end Induction

variable (K : Type u) [Field K]

local notation "𝒰" N => UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K)

/-- The block upper-triangular parabolic `𝔭 ⊆ gl_N` of a pyramid (`𝔟` for `[1,…,1]`).
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
def glParabolic (N : ℕ) (π : List ℕ) : LieSubalgebra K (Matrix (Fin N) (Fin N) K) :=
  lieSubalgebraOfSubalgebra K _
    (Matrix.blockTriangularSubalgebra K K fun i : Fin N => Pyramid.columnOf π i)

/-- The diagonal Cartan `𝔥 ⊆ gl_N`.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
def glCartan (N : ℕ) : LieSubalgebra K (Matrix (Fin N) (Fin N) K) :=
  glParabolic K N (List.replicate N 1) ⊓ lieSubalgebraOfSubalgebra K _
    (Matrix.blockTriangularSubalgebra K K fun i : Fin N => OrderDual.toDual i)

/-- The `ρ`-shifted weight of a tableau: `e_ii ↦ a_i + i` (0-indexed) on the diagonal Cartan.
See more: webster-knot-invariants-higher-rep, p. 88, prose.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
noncomputable def glWeight (N : ℕ) (a : ℕ → ℤ) : Module.Dual K (glCartan K N) :=
  ∑ i : Fin N, ((a i + i : ℤ) : K) •
    (LinearMap.proj i ∘ₗ Matrix.diagLinearMap (Fin N) K K ∘ₗ (glCartan K N).incl.toLinearMap)

/-- The Verma module `M(a)` of `gl_N`: Canon's `vermaModuleOfWeight` for the Borel of upper
triangular matrices and the weight `glWeight a` (`e_ii` acts on the generator by `a_i + i`).
See more: webster-knot-invariants-higher-rep, p. 88, prose.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
noncomputable def glVermaModule (N : ℕ) (a : ℕ → ℤ) : ModuleCat.{u} (𝒰 N) :=
  ModuleCat.of _ (vermaModuleOfWeight (glCartan K N) (glParabolic K N (List.replicate N 1))
    inf_le_left (glWeight K N a))

/-- The parabolic Verma `M^p(a)`: the largest `p`-finite quotient of the Verma module `M(a)`.
See more: webster-knot-invariants-higher-rep, p. 88, prose.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
noncomputable def glParabolicVerma (N : ℕ) (π : List ℕ) (a : ℕ → ℤ) : ModuleCat.{u} (𝒰 N) :=
  (bernsteinFunctor (glParabolic K N π)).obj (glVermaModule K N a)

/-- The central character of `M(a)`: the central elements killing its highest weight vector.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
def glCentralCharacter (N : ℕ) (a : ℕ → ℤ) : Ideal (Subalgebra.center K (𝒰 N)) where
  carrier := {z | (z : 𝒰 N) • (Submodule.Quotient.mk 1 : vermaModuleOfWeight (glCartan K N)
    (glParabolic K N (List.replicate N 1)) inf_le_left (glWeight K N a)) = 0}
  add_mem' {x y} hx hy := by
    change _ = _ at hx hy ⊢
    rw [Subalgebra.coe_add, add_smul, hx, hy, add_zero]
  zero_mem' := by simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, zero_smul]
  smul_mem' c z hz := by
    change _ = _ at hz ⊢
    rw [smul_eq_mul, Subalgebra.coe_mul, mul_smul, hz, smul_zero]

/-- The ideal cutting out `O_n`: the central characters of `M(a)`, `a ∈ [1,n]^N`.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
def glTruncationIdeal (N n : ℕ) : Ideal (Subalgebra.center K (𝒰 N)) :=
  ⨅ a : Fin N → Fin n, glCentralCharacter K N fun i => if h : i < N then (a ⟨i, h⟩ : ℤ) + 1 else 0

/-- A block of `O^p`: modules of `O^p` on which the centre acts through powers of `θ`; for
`θ = glTruncationIdeal N n` this is `O^p_n`.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
def glBlock (N : ℕ) (π : List ℕ) (θ : Ideal (Subalgebra.center K (𝒰 N))) :
    ObjectProperty (ModuleCat.{u} (𝒰 N)) := fun M =>
  parabolicCategoryO (glCartan K N) (glParabolic K N (List.replicate N 1)) (glParabolic K N π) M ∧
    primaryComponent θ M = ⊤

/-- A projective cover in `O^p` of `M^p(a)`, `a` semi-standard in the blocks of `λ`.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
def IsTableauProjective (lams : List (List ℕ)) (n : ℕ) (P : ParabolicCategoryO.{u, u, u}
    (glCartan K lams.flatten.sum) (glParabolic K _ (List.replicate lams.flatten.sum 1))
    (glParabolic K _ lams.flatten)) : Prop :=
  Projective P ∧ ∃ a, Pyramid.IsSemistandardInBlocks lams n a ∧
    ∃ p : P.obj ⟶ glParabolicVerma K _ lams.flatten a, Function.Surjective p.hom ∧
      ∀ S : Submodule _ P.obj, S ⊔ LinearMap.ker p.hom = ⊤ → S = ⊤

/-- `O^p_λ`: the modules of `O^p` presented by the projectives `IsTableauProjective λ n`.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
def parabolicOLambda (lams : List (List ℕ)) (n : ℕ) : ObjectProperty (ParabolicCategoryO.{u, u, u}
    (glCartan K lams.flatten.sum) (glParabolic K _ (List.replicate lams.flatten.sum 1))
    (glParabolic K _ lams.flatten)) := fun M =>
  ∃ (k m : ℕ) (P : Fin k → _) (Q : Fin m → _), (∀ i, IsTableauProjective K lams n (P i)) ∧
    (∀ j, IsTableauProjective K lams n (Q j)) ∧
    ∃ (f : (∀ j, (Q j).obj) →ₗ[𝒰 lams.flatten.sum] ∀ i, (P i).obj)
      (g : (∀ i, (P i).obj) →ₗ[𝒰 lams.flatten.sum] M.obj),
      Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g

/-- The defining representation `V = K^N` of `gl_N`.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
noncomputable def glNaturalModule (N : ℕ) : ModuleCat.{u} (𝒰 N) :=
  (ModuleCat.restrictScalars (lift K (AlgHom.toLieHom (Matrix.toLinAlgEquiv' :
    Matrix (Fin N) (Fin N) K ≃ₐ[K] ((Fin N → K) →ₗ[K] Fin N → K)).toAlgHom)).toRingHom).obj
    (ModuleCat.of (Module.End K (Fin N → K)) (Fin N → K))

/-- `f_• = pr_n(V ⊗ -)`.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
noncomputable def fBullet (N n : ℕ) : ModuleCat.{u} (𝒰 N) ⥤ ModuleCat.{u} (𝒰 N) :=
  Bialgebra.tensoringFunctor K (glNaturalModule K N) ⋙ primaryProjection (glTruncationIdeal K N n)

open scoped ModuleCat in
/-- The tensor Casimir `Ω = Σ_{i,j} e_ij ⊗ e_ji` on `V ⊗ M` (`x_1` of the source).
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
noncomputable def tensorCasimir (N : ℕ) (V M : ModuleCat.{u} (𝒰 N)) : Module.End K (V ⊗[K] M) :=
  ∑ i : Fin N, ∑ j : Fin N,
    TensorProduct.map (Algebra.lsmul K K V (ι K (Matrix.single i j (1 : K))))
      (Algebra.lsmul K K M (ι K (Matrix.single j i (1 : K))))

/-- `f_i M ⊆ f_• M`: the generalised `i`-eigenspace of `Ω`.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
noncomputable def fSummand (N n : ℕ) (i : ℤ) (M : ModuleCat.{u} (𝒰 N)) : Submodule (𝒰 N)
    (primaryComponent (glTruncationIdeal K N n) (Bialgebra.TensorObj K (glNaturalModule K N) M)) :=
  (Submodule.span _ (Bialgebra.TensorObj.equiv K _ M '' (Module.End.maxGenEigenspace
    (tensorCasimir K N (glNaturalModule K N) M) (i : K) : Set _))).comap (Submodule.subtype _)

open scoped ModuleCat in
/-- The functor `f_i`, the subfunctor `M ↦ f_i M` of `f_•`: `f_•(g) = id_V ⊗ g` commutes with `Ω`,
so it maps generalised `i`-eigenvectors to generalised `i`-eigenvectors.
See more: webster-knot-invariants-higher-rep, p. 91, prose.
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
noncomputable def fFunctor (N n : ℕ) (i : ℤ) : ModuleCat.{u} (𝒰 N) ⥤ ModuleCat.{u} (𝒰 N) where
  obj M := ModuleCat.of _ (fSummand K N n i M)
  map {M M'} g := ModuleCat.ofHom <| ((fBullet K N n).map g).hom.restrict fun x hx => by
    let G := (g.hom.restrictScalars K).lTensor (glNaturalModule K N)
    have hΩ : (tensorCasimir K N (glNaturalModule K N) M').comp G =
        G.comp (tensorCasimir K N (glNaturalModule K N) M) := by
      refine TensorProduct.ext' fun v m => ?_
      simp only [tensorCasimir, ι_apply, LinearMap.coe_comp, LinearMap.coe_sum,
        Function.comp_apply, LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars,
        Finset.sum_apply, map_tmul, Algebra.lsmul_coe, map_sum, map_smul, G]
    have hE : ∀ (μ : K), ∀ t ∈ Module.End.maxGenEigenspace
        (tensorCasimir K N (glNaturalModule K N) M) μ, G t ∈ Module.End.maxGenEigenspace
          (tensorCasimir K N (glNaturalModule K N) M') μ := by
      intro μ t ht
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp ht
      refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, ?_⟩
      have hc : (tensorCasimir K N (glNaturalModule K N) M' - μ • 1).comp G =
          G.comp (tensorCasimir K N (glNaturalModule K N) M - μ • 1) := by
        rw [LinearMap.sub_comp, LinearMap.comp_sub, hΩ, LinearMap.smul_comp,
          LinearMap.comp_smul, Module.End.one_eq_id, Module.End.one_eq_id, LinearMap.id_comp,
          LinearMap.comp_id]
      have := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hc k) t
      simp only [LinearMap.coe_comp, Function.comp_apply] at this
      rw [this, hk, map_zero]
    let T : Bialgebra.TensorObj K (glNaturalModule K N) M →ₗ[𝒰 N]
        Bialgebra.TensorObj K (glNaturalModule K N) M' :=
      ((Bialgebra.tensoringFunctor K (glNaturalModule K N)).map g).hom
    have key : ∀ μ : K, Submodule.span (𝒰 N) (Bialgebra.TensorObj.equiv K _ M ''
        (Module.End.maxGenEigenspace (tensorCasimir K N (glNaturalModule K N) M) μ)) ≤
        (Submodule.span (𝒰 N) (Bialgebra.TensorObj.equiv K _ M' ''
          (Module.End.maxGenEigenspace (tensorCasimir K N (glNaturalModule K N) M') μ))).comap T :=
      fun μ => Submodule.span_le.mpr fun _ ⟨t, ht, e⟩ =>
        e ▸ Submodule.subset_span ⟨G t, hE μ t ht, rfl⟩
    unfold fSummand at hx ⊢
    exact key _ hx
  map_id M := ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <|
    congrArg (fun φ => φ.hom x.1) ((fBullet K N n).map_id M)
  map_comp g g' := ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <|
    congrArg (fun φ => φ.hom x.1) ((fBullet K N n).map_comp g g')

open scoped ModuleCat in
/-- The endomorphism `x_1` of `f_• M`: the tensor Casimir `Ω` on `V ⊗ M`, which commutes with
`gl_N`. -/
noncomputable def _root_.ComplementaryLemmas.fBulletCasimir (N n : ℕ) (M : ModuleCat.{u} (𝒰 N)) :
    (fBullet K N n).obj M ⟶ (fBullet K N n).obj M :=
  let V := glNaturalModule K N
  (primaryProjection (glTruncationIdeal K N n)).map
    (X := (Bialgebra.tensoringFunctor K V).obj M) (Y := (Bialgebra.tensoringFunctor K V).obj M)
    (ModuleCat.ofHom
      { toFun := fun t => tensorCasimir K N V M t
        map_add' := map_add (tensorCasimir K N V M)
        map_smul' := fun u t => by
          let F : (𝒰 N) ⊗[K] (𝒰 N) →ₐ[K] Module.End K (V ⊗[K] M) :=
            (Module.endTensorEndAlgHom (R := K) (S := K) (A := K)).comp
              (Algebra.TensorProduct.map (Algebra.lsmul K K V) (Algebra.lsmul K K M))
          have hF : F (∑ i : Fin N, ∑ j : Fin N, ι K (Matrix.single i j (1 : K)) ⊗ₜ[K]
              ι K (Matrix.single j i (1 : K))) = tensorCasimir K N V M := by
            simp only [map_sum, F, tensorCasimir]
            rfl
          have h := congrArg F (ComplementaryLemmas.TensorCasimir.commute_comul K N u).eq
          rw [map_mul, map_mul, hF] at h
          exact LinearMap.congr_fun h t })

/-- A functor `ζ` between blocks of `gl_N` and `gl_N'` commutes with `f_•`: there are natural
isomorphisms `ζ(f_• M) ≅ f_• ζ(M)`, and they carry `x_1` to `x_1`. -/
def _root_.ComplementaryLemmas.CommutesWithFBullet {N N' : ℕ} (n : ℕ)
    {P : ObjectProperty (ModuleCat.{u} (𝒰 N))} {P' : ObjectProperty (ModuleCat.{u} (𝒰 N'))}
    (ζ : P.FullSubcategory ⥤ P'.FullSubcategory) : Prop :=
  ∃ e : ∀ (M : P.FullSubcategory) (h : P ((fBullet K N n).obj M.obj)),
      (ζ.obj ⟨_, h⟩).obj ≅ (fBullet K N' n).obj (ζ.obj M).obj,
    (∀ (M M' : P.FullSubcategory) (g : M ⟶ M') (h : P ((fBullet K N n).obj M.obj))
      (h' : P ((fBullet K N n).obj M'.obj)),
      (ζ.map (X := ⟨_, h⟩) (Y := ⟨_, h'⟩) (.mk ((fBullet K N n).map g.hom))).hom ≫ (e M' h').hom =
        (e M h).hom ≫ (fBullet K N' n).map (ζ.map g).hom) ∧
    ∀ (M : P.FullSubcategory) (h : P ((fBullet K N n).obj M.obj)),
      (ζ.map (X := ⟨_, h⟩) (Y := ⟨_, h⟩) (.mk (ComplementaryLemmas.fBulletCasimir K N n M.obj))).hom ≫
        (e M h).hom = (e M h).hom ≫ ComplementaryLemmas.fBulletCasimir K N' n (ζ.obj M).obj

open scoped ModuleCat in
/-- The *Enright–Shelton equivalence* `ζ : O^p_n ≃ O^{p'}_n` of abelian blocks, `p'` of `π`
without its column `k` of height `n`, sending `M^p(a)` to `M^{p'}(a)` with that column removed,
together with the equivalence of bounded derived categories that it induces: the one that applies
`ζ` to each term of a complex.
See more: webster-knot-invariants-higher-rep, p. 95, prose.
Catalogue: qt-def-enright-shelton-equivalence. -/
structure EnrightSheltonEquivalence (N N' : ℕ) (π : List ℕ) (k n : ℕ) where
  /-- Column `k` has height `n`. -/
  hcol : π.getD k 0 = n
  /-- `N' = N - n`. -/
  hN : N' + n = N
  /-- The equivalence of the abelian blocks `O^p_n ≃ O^{p'}_n`. -/
  blockEquiv : (glBlock K N π (glTruncationIdeal K N n)).FullSubcategory ≌
    (glBlock K N' (π.eraseIdx k) (glTruncationIdeal K N' n)).FullSubcategory
  /-- The equivalence of blocks is linear over `K`. -/
  linear : blockEquiv.functor.Linear K
  /-- Parabolic Vermas go to parabolic Vermas with column `k` removed. -/
  verma : ∀ a, Pyramid.IsColumnStrict π a → ∀ h h', Nonempty (blockEquiv.functor.obj
    ⟨glParabolicVerma K N π a, h⟩ ≅
      ⟨glParabolicVerma K N' (π.eraseIdx k) (Pyramid.removeColumn π k a), h'⟩)
  /-- `ζ` commutes with the functor `f_•` and its endomorphism `x_1`. -/
  translation : ComplementaryLemmas.CommutesWithFBullet K n blockEquiv.functor
  /-- The equivalence `D^b(O^p_n) ≃ D^b(O^{p'}_n)`. -/
  equiv : BoundedDerived (glBlock K N π (glTruncationIdeal K N n)) ≌
    BoundedDerived (glBlock K N' (π.eraseIdx k) (glTruncationIdeal K N' n))
  /-- On complexes it is the equivalence of blocks, applied to each term. -/
  equiv_complex : Nonempty (toBoundedDerived _ ⋙ equiv.functor ≅
    mapBoundedComplexes blockEquiv.functor ⋙ toBoundedDerived _)

variable {K} {N N'' : ℕ} {π : List ℕ} {c n : ℕ}

/-- The *ES-cup functor* `K = forget ∘ ζ⁻¹ : D^b(O^{π''}_n) → D^b(O^π_n)`, where
`π' = mergeColumns π c` merges columns `c, c+1` of `π` into one of height `n` (the Enright–Shelton
datum `ζ` for `π'` at column `c`), `π''` deletes it, and `h` is the inclusion `O^{π'}_n ⊆ O^π_n`.
See more: webster-knot-invariants-higher-rep, Definition 9.19.
Catalogue: qt-def-the-es-cup-functor-k-and-the-es-cap-functor-t. -/
noncomputable def esCup (ζ : EnrightSheltonEquivalence K N N'' (Pyramid.mergeColumns π c) c n)
    (h : glBlock K N (Pyramid.mergeColumns π c) (glTruncationIdeal K N n) ≤
      glBlock K N π (glTruncationIdeal K N n)) :
    BoundedDerived (glBlock K N'' ((Pyramid.mergeColumns π c).eraseIdx c)
      (glTruncationIdeal K N'' n)) ⥤ BoundedDerived (glBlock K N π (glTruncationIdeal K N n)) :=
  ζ.equiv.inverse ⋙ derivedInclusion h

/-- The *ES-cap functor* `T = ζ ∘ Zuckerman : D^b(O^π_n) → D^b(O^{π''}_n)`, `π'`, `π''` as for
`esCup`.
See more: webster-knot-invariants-higher-rep, Definition 9.19.
Catalogue: qt-def-the-es-cup-functor-k-and-the-es-cap-functor-t. -/
noncomputable def esCap (ζ : EnrightSheltonEquivalence K N N'' (Pyramid.mergeColumns π c) c n)
    (h : glBlock K N (Pyramid.mergeColumns π c) (glTruncationIdeal K N n) ≤
      glBlock K N π (glTruncationIdeal K N n))
    [(derivedInclusion h).IsRightAdjoint] :
    BoundedDerived (glBlock K N π (glTruncationIdeal K N n)) ⥤
      BoundedDerived (glBlock K N'' ((Pyramid.mergeColumns π c).eraseIdx c)
        (glTruncationIdeal K N'' n)) :=
  derivedZuckerman h ⋙ ζ.equiv.functor

end UniversalEnvelopingAlgebra
