import Canon.Algebra.Homology.DerivedCategory.Filtered
import Canon.Algebra.Homology.HomotopyCategory.Additive
import Canon.CategoryTheory.Triangulated.TStructure.Defs
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.Data.Int.Interval

open CategoryTheory Limits Triangulated

namespace CategoryTheory

variable (A : Type*) [Category* A] [Preadditive A]

/-- The mixed derived category `D^mix := K^b(A)`: bounded complexes over the additive category
`A` of parity complexes, morphisms modulo homotopy (for `D^mix(B∨\G∨/U∨,k)`,
`A = Parity^⊕_BS(B∨\G∨/U∨,k)`).
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §1.4, unnumbered (prose).
Catalogue: rt-con-mixed-perverse-sheaves-bruhat-constructible-k-sheaves. -/
abbrev MixedDerivedCategory : Type _ := HomotopyCategory.Bounded A

/-- An object of `A` as a complex concentrated in degree `0`, an object of `K^b(A)`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §5.1, unnumbered, equation (5.3).
Catalogue: rt-con-construction-functor-via-realization-functor. -/
noncomputable def MixedDerivedCategory.single [HasZeroObject A] : A ⥤ MixedDerivedCategory A :=
  ObjectProperty.lift _ (CochainComplex.singleFunctor A 0 ⋙ HomotopyCategory.quotient _ _)
    fun X ↦ ⟨0, 0, inferInstanceAs (((CochainComplex.singleFunctor A 0).obj X).IsStrictlyGE 0),
      inferInstanceAs (((CochainComplex.singleFunctor A 0).obj X).IsStrictlyLE 0)⟩

/-- A realization functor `real : K^b(A) ⥤ D` for an additive `ι : A ⥤ D` (the inclusion of
`Tilt^⊕_BS(U\G/B,k)` in `D^mix(I\G/B,k)`): a triangulated functor restricting to `ι` in degree
`0` (`K^b(A)` triangulated by the hypothesis on `HomotopyCategory.bounded A`).
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §5.1, unnumbered, equation (5.3).
Catalogue: rt-con-construction-functor-via-realization-functor. -/
structure MixedDerivedCategory.Realization [HasZeroObject A] [HasBinaryBiproducts A]
    [(HomotopyCategory.bounded A).IsTriangulated] {D : Type*} [Category* D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (ι : A ⥤ D) where
  /-- The functor `real`. -/
  functor : MixedDerivedCategory A ⥤ D
  /-- `real` commutes with the shifts. -/
  [commShift : functor.CommShift ℤ]
  /-- `real` is triangulated. -/
  [isTriangulated : functor.IsTriangulated]
  /-- `real(X[0]) ≅ ι X`, naturally in `X`. -/
  singleIso : MixedDerivedCategory.single A ⋙ functor ≅ ι

attribute [instance] MixedDerivedCategory.Realization.commShift
  MixedDerivedCategory.Realization.isTriangulated

variable {A} in
/-- `κ := real ∘ K^b(F) : K^b(A) ⥤ D`, for `F = κ̃′ : A ⥤ B` additive and `real` a realization
functor of `ι : B ⥤ D`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §5.1, unnumbered, equation (5.3).
Catalogue: rt-con-construction-functor-via-realization-functor. -/
abbrev MixedDerivedCategory.koszulDualityFunctor {B D : Type*} [Category* B] [Preadditive B]
    [HasZeroObject B] [HasBinaryBiproducts B] [(HomotopyCategory.bounded B).IsTriangulated]
    [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : A ⥤ B) [F.Additive]
    {ι : B ⥤ D} (real : MixedDerivedCategory.Realization B ι) : MixedDerivedCategory A ⥤ D :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ F.mapHomotopyCategory _) (fun K ↦ by
    obtain ⟨a, b, _, _⟩ := K.2
    exact ⟨a, b, inferInstanceAs (CochainComplex.IsStrictlyGE
      ((F.mapHomologicalComplex _).obj K.1.as) a), inferInstanceAs (CochainComplex.IsStrictlyLE
      ((F.mapHomologicalComplex _).obj K.1.as) b)⟩) ⋙ real.functor

/-- An object `(F, δ)` of `D^mix(U\G/U,k)`: a finitely supported sequence `(F^i)` in `A`
(`Parity^⊕_BS(B\G/B,k)` with morphisms `R^∨ ⊗ Hom^•`) and `δ = (δ^{ij} : F^i ⟶ F^j)` with
`δ ∘ δ = -κ`, `κ` the central curvature, each `δ^{ij}` of total bidegree `(1,0)` in the bigraded
`Hom` between sequences, whose grading sees the positions: `H n X Y ≤ (X ⟶ Y)` is the subgroup of
`R^∨ ⊗ Hom^•(X, Y)` giving a component at distance `n` total bidegree `(1,0)`, and
`δ^{ij} ∈ H (j - i)` (`H = fun _ _ _ ↦ ⊤` for an ungraded `A`).
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.3, unnumbered (prose).
Catalogue: rt-con-mixed-derived-category-d-mix-pairs-differential. -/
structure FreeMonodromicComplex (κ : 𝟭 A ⟶ 𝟭 A) (H : ℤ → ∀ X Y : A, AddSubgroup (X ⟶ Y)) where
  /-- The sequence `(F^i)_{i ∈ ℤ}`. -/
  X : ℤ → A
  /-- The support bounds: `F^i = 0` unless `lo ≤ i ≤ hi`. -/
  (lo hi : ℤ)
  /-- `F^i = 0` outside `[lo, hi]`. -/
  isZero_X : ∀ i, i < lo ∨ hi < i → IsZero (X i)
  /-- The components `δ^{ij}` of the differential. -/
  δ : ∀ i j, X i ⟶ X j
  /-- Each `δ^{ij}` has total bidegree `(1,0)`: it lies in `H (j - i)`. -/
  δ_mem : ∀ i j, δ i j ∈ H (j - i) (X i) (X j)
  /-- The curved law `δ ∘ δ = -κ`: `∑_j δ^{ij} ≫ δ^{jk}` is `-κ` on `F^i` if `i = k`, else `0`. -/
  δ_comp_δ : ∀ i k, ∑ j ∈ Finset.Icc lo hi, δ i j ≫ δ j k =
    if h : i = k then -(κ.app (X i) ≫ eqToHom (congrArg X h)) else 0

variable {Λ : Type*} (k : Type*) [Field k] (D : Type*) [Category* D] [Preadditive D] [Linear k D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (S : Λ → Type*) [∀ w, Category* (S w)] [∀ w, Preadditive (S w)] [∀ w, Linear k (S w)]
  [∀ w, HasZeroObject (S w)] [∀ w, HasShift (S w) ℤ]
  [∀ w (n : ℤ), (shiftFunctor (S w) n).Additive] [∀ w, Pretriangulated (S w)]

/-- A mixed derived category `D` over a field `k`, stratified by affine spaces `(X_w)_{w ∈ Λ}`
with the mixed derived categories `S w` and the closure order `le` (for `D^mix_(B)(G/B,k)`,
`le = cs.BruhatLE`). The data are the functors `i_w^*`, `i_w^!`, `j_{w!}`, `j_{w*}` between `D` and
the strata, the perverse t-structure `t_w` and the shifted constant sheaf `E_w` of each stratum,
and the Tate twists `⟨n⟩ = {-n}[n]`.

The constant sheaf of an affine space has only scalar endomorphisms, no other morphism to a shift
of one of its twists, and it generates `S w`; so `E_w` is not zero, up to a twist it is the only
such object of the heart of `t_w`, and `t_w` is the only t-structure whose heart contains its
twists. `X_v` lies in the closure of `X_w` exactly when the extension `j_{w*} E_w` has a non-zero
stalk along `X_v`; so `le` is determined by the functors.
Every object lives on finitely many strata, and every stratum has finitely many strata in its
closure. Not fixed by these data: which twist of the constant sheaf is `E_w` (the source takes
`k_{X_w}{dim X_w}`), and the coherence of the isomorphisms `⟨m + n⟩ ≅ ⟨m⟩ ⋙ ⟨n⟩`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.6, unnumbered (opening prose).
Catalogue: rt-def-perverse-t-structure. -/
structure MixedStratification (le : Λ → Λ → Prop) where
  /-- `i_w^*`. -/
  iStar : ∀ w, D ⥤ S w
  /-- `i_w^!`. -/
  iShriek : ∀ w, D ⥤ S w
  /-- `j_{w!}`. -/
  jShriek : ∀ w, S w ⥤ D
  /-- `j_{w*}`. -/
  jStar : ∀ w, S w ⥤ D
  /-- `i_w^*` commutes with the shifts. -/
  [iStar_commShift : ∀ w, (iStar w).CommShift ℤ]
  /-- `i_w^!` commutes with the shifts. -/
  [iShriek_commShift : ∀ w, (iShriek w).CommShift ℤ]
  /-- `j_{w!}` commutes with the shifts. -/
  [jShriek_commShift : ∀ w, (jShriek w).CommShift ℤ]
  /-- `j_{w*}` commutes with the shifts. -/
  [jStar_commShift : ∀ w, (jStar w).CommShift ℤ]
  /-- `i_w^*` is triangulated. -/
  iStar_isTriangulated : ∀ w, (iStar w).IsTriangulated
  /-- `i_w^!` is triangulated. -/
  iShriek_isTriangulated : ∀ w, (iShriek w).IsTriangulated
  /-- `j_{w!}` is triangulated. -/
  jShriek_isTriangulated : ∀ w, (jShriek w).IsTriangulated
  /-- `j_{w*}` is triangulated. -/
  jStar_isTriangulated : ∀ w, (jStar w).IsTriangulated
  /-- `i_w^*` is `k`-linear (and then so is its adjoint `j_{w*}`). -/
  iStar_linear : ∀ w, (iStar w).Linear k
  /-- `j_{w!}` is `k`-linear (and then so is its adjoint `i_w^!`). -/
  jShriek_linear : ∀ w, (jShriek w).Linear k
  /-- The adjunction `i_w^* ⊣ j_{w*}`. -/
  adjStar : ∀ w, iStar w ⊣ jStar w
  /-- The adjunction `j_{w!} ⊣ i_w^!`. -/
  adjShriek : ∀ w, jShriek w ⊣ iShriek w
  /-- `i_w^* j_{w*} → 𝟭` is an isomorphism: `j_{w*}` is fully faithful. -/
  isIso_counit : ∀ w, IsIso (adjStar w).counit
  /-- `𝟭 → i_w^! j_{w!}` is an isomorphism: `j_{w!}` is fully faithful. -/
  isIso_unit : ∀ w, IsIso (adjShriek w).unit
  /-- `i_w^* j_{w!} ≅ 𝟭`. -/
  jShriekIStarIso : ∀ w, jShriek w ⋙ iStar w ≅ 𝟭 (S w)
  /-- `i_w^! j_{w*} ≅ 𝟭`. -/
  jStarIShriekIso : ∀ w, jStar w ⋙ iShriek w ≅ 𝟭 (S w)
  /-- `i_v^* j_{w!} = 0` for `v ≠ w`. -/
  isZero_iStar_jShriek : ∀ {v w}, v ≠ w → ∀ X, IsZero ((iStar v).obj ((jShriek w).obj X))
  /-- `i_v^! j_{w*} = 0` for `v ≠ w`. -/
  isZero_iShriek_jStar : ∀ {v w}, v ≠ w → ∀ X, IsZero ((iShriek v).obj ((jStar w).obj X))
  /-- The strata are jointly conservative: `F = 0` when every `i_w^*F = 0`. -/
  isZero_of_forall_isZero_iStar : ∀ F, (∀ w, IsZero ((iStar w).obj F)) → IsZero F
  /-- Every object lives on finitely many strata. -/
  finite_support : ∀ F, {w | ¬ IsZero ((iStar w).obj F)}.Finite
  /-- The Tate twist `⟨n⟩`. -/
  tate : ℤ → D ⥤ D
  /-- `⟨0⟩ ≅ 𝟭`: the twists start at the identity. -/
  tateZeroIso : tate 0 ≅ 𝟭 D
  /-- `⟨m + n⟩ ≅ ⟨m⟩ ⋙ ⟨n⟩`: the twists form a `ℤ`-action. -/
  tateAddIso : ∀ m n, tate (m + n) ≅ tate m ⋙ tate n
  /-- `⟨n⟩` commutes with the shifts. -/
  [tate_commShift : ∀ n, (tate n).CommShift ℤ]
  /-- `⟨n⟩` is triangulated. -/
  tate_isTriangulated : ∀ n, (tate n).IsTriangulated
  /-- `⟨n⟩` is `k`-linear. -/
  tate_linear : ∀ n, (tate n).Linear k
  /-- The Tate twist `⟨n⟩_w` of the stratum `D^mix(X_w)`. -/
  tateStratum : ∀ w, ℤ → S w ⥤ S w
  /-- `i_w^*(F⟨n⟩) ≅ (i_w^*F)⟨n⟩_w`. -/
  iStarTateIso : ∀ w n, tate n ⋙ iStar w ≅ iStar w ⋙ tateStratum w n
  /-- `i_w^!(F⟨n⟩) ≅ (i_w^!F)⟨n⟩_w`. -/
  iShriekTateIso : ∀ w n, tate n ⋙ iShriek w ≅ iShriek w ⋙ tateStratum w n
  /-- `j_{w!}(G⟨n⟩_w) ≅ (j_{w!}G)⟨n⟩`. -/
  jShriekTateIso : ∀ w n, tateStratum w n ⋙ jShriek w ≅ jShriek w ⋙ tate n
  /-- `j_{w*}(G⟨n⟩_w) ≅ (j_{w*}G)⟨n⟩`. -/
  jStarTateIso : ∀ w n, tateStratum w n ⋙ jStar w ≅ jStar w ⋙ tate n
  /-- The perverse t-structure `t_w` on `D^mix(X_w)`. -/
  tStratum : ∀ w, TStructure (S w)
  /-- `⟨n⟩_w` is t-exact for `t_w`: it preserves `D^{≤0}(X_w)` ... -/
  tateStratum_le : ∀ w n X, (tStratum w).le 0 X → (tStratum w).le 0 ((tateStratum w n).obj X)
  /-- ... and `D^{≥0}(X_w)` (so the heart of `t_w`). -/
  tateStratum_ge : ∀ w n X, (tStratum w).ge 0 X → (tStratum w).ge 0 ((tateStratum w n).obj X)
  /-- `E_w = k_{X_w}{dim X_w}`. -/
  E : ∀ w, S w
  /-- `E_w` lies in the heart of `t_w`. -/
  E_mem_heart : ∀ w, (tStratum w).heart (E w)
  /-- `End(E_w) = k`. -/
  bijective_smul_id : ∀ w, Function.Bijective fun c : k ↦ c • 𝟙 (E w)
  /-- `Hom(E_w, E_w⟨n⟩[m]) = 0` unless `m = n = 0`. -/
  E_hom_eq_zero : ∀ w n (m : ℤ), n ≠ 0 ∨ m ≠ 0 →
    ∀ f : E w ⟶ ((tateStratum w n).obj (E w))⟦m⟧, f = 0
  /-- The twists `E_w⟨n⟩` generate `D^mix(X_w)`. -/
  E_generates : ∀ w, ObjectProperty.IsClassicalTriangulatedGenerator
    fun X : S w ↦ ∃ n, Nonempty (X ≅ (tateStratum w n).obj (E w))
  /-- The closure order is a partial order. -/
  isPartialOrder : IsPartialOrder Λ le
  /-- The closure of a stratum consists of finitely many strata. -/
  finite_le : ∀ w, {v | le v w}.Finite
  /-- `X_v` lies in the closure of `X_w` exactly when `i_v^* j_{w*} E_w ≠ 0`. -/
  le_iff : ∀ v w, le v w ↔ ¬ IsZero ((iStar v).obj ((jStar w).obj (E w)))

attribute [instance] MixedStratification.iStar_commShift MixedStratification.iShriek_commShift
  MixedStratification.jShriek_commShift MixedStratification.jStar_commShift
  MixedStratification.iStar_isTriangulated MixedStratification.iShriek_isTriangulated
  MixedStratification.jShriek_isTriangulated MixedStratification.jStar_isTriangulated

namespace MixedStratification

variable {k D S} {le : Λ → Λ → Prop} (M : MixedStratification k D S le)

instance _root_.ComplementaryLemmas.MixedStratification.iStarLinear (w : Λ) : (M.iStar w).Linear k :=
  M.iStar_linear w

instance _root_.ComplementaryLemmas.MixedStratification.jShriekLinear (w : Λ) : (M.jShriek w).Linear k :=
  M.jShriek_linear w

instance _root_.ComplementaryLemmas.MixedStratification.tateCommShift (n : ℤ) : (M.tate n).CommShift ℤ :=
  M.tate_commShift n

instance _root_.ComplementaryLemmas.MixedStratification.tateIsTriangulated (n : ℤ) :
    (M.tate n).IsTriangulated :=
  M.tate_isTriangulated n

instance _root_.ComplementaryLemmas.MixedStratification.tateLinear (n : ℤ) : (M.tate n).Linear k :=
  M.tate_linear n

/-- `ᵖD^{≤n}`: `i_w^*F ∈ ᵖD^{≤n}(X_w)` for every stratum.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.6, unnumbered (opening prose).
Catalogue: rt-def-perverse-t-structure. -/
def perverseLE (n : ℤ) : ObjectProperty D := fun F ↦ ∀ w, (M.tStratum w).le n ((M.iStar w).obj F)

/-- `ᵖD^{≥n}`: `i_w^!F ∈ ᵖD^{≥n}(X_w)` for every stratum.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.6, unnumbered (opening prose).
Catalogue: rt-def-perverse-t-structure. -/
def perverseGE (n : ℤ) : ObjectProperty D :=
  fun F ↦ ∀ w, (M.tStratum w).ge n ((M.iShriek w).obj F)

/-- A t-structure on `D` is the perverse one: its halves are `ᵖD^{≤n}`, `ᵖD^{≥n}`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.6, unnumbered (opening prose).
Catalogue: rt-def-perverse-t-structure. -/
def IsPerverseTStructure (t : TStructure D) : Prop :=
  ∀ n, t.le n = M.perverseLE n ∧ t.ge n = M.perverseGE n

/-- `Perv^mix`: the heart `ᵖD^{≤0} ∩ ᵖD^{≥0}` (e.g. `Perv^mix(B∨\G∨/U∨,k)`,
`Perv^mix(P_J∨\G∨/U∨,k)`, `Pervmix_(B)(G/B,k)`); the category is `M.perverse.FullSubcategory`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §6.3, unnumbered (prose).
Catalogue: rt-not-hearts-perverse-t-structures-dual-mixed-derived-categories. -/
def perverse : ObjectProperty D := M.perverseLE 0 ⊓ M.perverseGE 0

/-- The standard object `Δ_w := j_{w!} E_w`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.6, unnumbered (opening prose).
Catalogue: rt-def-perverse-t-structure. -/
def standard (w : Λ) : D := (M.jShriek w).obj (M.E w)

/-- The costandard object `∇_w := j_{w*} E_w`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.6, unnumbered (opening prose).
Catalogue: rt-def-perverse-t-structure. -/
def costandard (w : Λ) : D := (M.jStar w).obj (M.E w)

/-- Objects with an `f`-flag: the extension closure of the zero objects and the twists `f w⟨n⟩`
(`f = Δ` or `∇`).
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.4, unnumbered, prose after Proposition 2.1.
Catalogue: rt-not-subcategory-tilting-objects-tilt. -/
def filteredBy (f : Λ → D) : ObjectProperty D :=
  ObjectProperty.shiftsExtensionClosure
    (fun X ↦ IsZero X ∨ ∃ w n, Nonempty (X ≅ (M.tate n).obj (f w))) {0}

/-- `Tilt`: perverse objects with a standard and a costandard filtration.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.4, unnumbered, prose after Proposition 2.1.
Catalogue: rt-not-subcategory-tilting-objects-tilt. -/
def tilting : ObjectProperty D :=
  M.perverse ⊓ M.filteredBy M.standard ⊓ M.filteredBy M.costandard

/-- `T` is `S_w`: indecomposable tilting, supported on `X̄_w`, with `i_w^*T ≅ E_w`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §5.4, unnumbered (prose).
Catalogue: rt-con-categories-dmix-dmix-their-perverse-t-structures-indecomposa. -/
def IsIndecomposableTilting (w : Λ) (T : D) : Prop :=
  M.tilting T ∧ Indecomposable T ∧ Nonempty ((M.iStar w).obj T ≅ M.E w) ∧
    ∀ v, ¬ le v w → IsZero ((M.iStar v).obj T)

end MixedStratification

end CategoryTheory
