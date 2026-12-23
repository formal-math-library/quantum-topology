import Canon.Lemmas.LanglandsStatement.TrivialGroupSystem
import Canon.Lemmas.FurtherNotions.PrimitiveClass.TannakianPairs
import Canon.Lemmas.SatakeTheory.ClosedCohomology.ClassChange
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Point
import Canon.Lemmas.SatakeTheory.CompactDeRham.LevelPoints
import Canon.Lemmas.SatakeTheory.GrassmannianClassValues
import Canon.Lemmas.SatakeTheory.GrassmannianImage
import Canon.Lemmas.SatakeTheory.GrassmannianPartProper
import Canon.Lemmas.SatakeTheory.GrassmannianParts.GLTwo
import Canon.Lemmas.SatakeTheory.GrassmannianParts.TorusPoints
import Canon.Lemmas.SatakeTheory.GrassmannianParts.TrivialGroup
import Canon.SatakeTheory.GrassmannianClass

/-!
# Tests of the classes on the affine Grassmannian

The part of a level has the points of the loops of that level. Its classes see the affine
Grassmannian and not the ambient variety; the first level of `GL₂` has the Betti numbers of two
points, two lines and a quadric cone. Each class of a level has one restriction to the level before,
and the families of classes that restrict to each other have the Betti numbers of the affine
Grassmannian, one for each Iwahori orbit, which for `SL₂` are those of the loop space of the
three-sphere; a family that breaks off is no such class. Each class acts on the cohomology of the
Satake category in one way, the unit as the identity and, for the trivial group, only zero as zero.
The primitive classes are those that act as derivations for convolution, so the unit is none, and
their images in the Lie algebra do not depend on the identification with representations.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open scoped DirectSum

namespace SatakeTheory.GrassmannianClassTests

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H)

omit [CharZero k] in
/-- The point of a loop of level `n` lies in the part of level `n`. -/
theorem mem_grassmannianPart {n : ℕ} {g : LoopGroup k H k} (hg : ρ.IsBounded n g) :
    ρ.loopClosedPoint n g ∈ grassmannianPart ρ n :=
  subset_closure ⟨g, ⟨hg, Set.mem_univ _⟩, rfl⟩

omit [CharZero k] in
/-- The Schubert varieties of level `n` lie in the part of level `n`. -/
theorem schubertVariety_subset {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) (n : ℕ) (l : X →+ ℤ) :
    ρ.schubertVariety P n l ⊆ grassmannianPart ρ n :=
  closure_mono (Set.image_mono fun _ hg => ⟨hg.1, Set.mem_univ _⟩)

section Points

attribute [local instance] zariskiTopologyPoints

/-- **The closed points of the part of a level are the points of the loops of that level**, for a
connected reductive group. -/
theorem grassmannianPart_inter_closedPoints (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X) (n : ℕ) :
    grassmannianPart ρ n ∩ closedPoints (ρ.latticeAmbient n k).left = ρ.levelPoints n Set.univ :=
  ρ.closure_levelPoints_inter_closedPoints_eq hG P isClosed_univ

/-- **The parts of the levels form one ind-scheme**: the part of a level consists of the points of
the next level that lie in the smaller ambient variety, for a connected reductive group. -/
theorem ambientInclusion_mem_grassmannianPart_iff (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X) (n : ℕ)
    (x : (ρ.latticeAmbient n k).left) :
    (ρ.ambientInclusion n k).left x ∈ grassmannianPart ρ (n + 1) ↔ x ∈ grassmannianPart ρ n :=
  (LevelTransfer.mem_closure_levelPoints_iff ρ hG P isClosed_univ).symm

/-- **The part of level `n` of the multiplicative group has `2 n + 1` points**, one for each power
`t^m` with `|m| ≤ n`. -/
theorem ncard_grassmannianPart_gm : ∀ (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ),
    (grassmannianPart (gmRealisation K) n).ncard = 2 * n + 1 :=
  fun K _ _ n => SatakeTheory.ncard_grassmannianPart_gm K n

omit [CharZero k] in
/-- **The parts are stable under the group of arcs**, which acts on the ambient varieties by the
jets of arcs. -/
theorem jetTranslation_mem_grassmannianPart {n : ℕ} (h : ArcGroup k H k)
    {x : (ρ.latticeAmbient n k).left} (hx : x ∈ grassmannianPart ρ n) :
    (ρ.jetTranslation n (ArcGroup.jetPoint h (2 * n))).hom.left x ∈ grassmannianPart ρ n :=
  SatakeTheory.jetTranslation_mem_grassmannianPart ρ h hx

/-- **The parts of positive level of `GL₂` are infinite**: they hold the points of the loops
`[[1, c t⁻¹], [0, 1]]`. -/
theorem infinite_grassmannianPart_glTwo : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (n : ℕ), 1 ≤ n → (grassmannianPart (GLTwoSchubert.standard K) n).Infinite :=
  fun K _ _ _ _ hn => SatakeTheory.infinite_grassmannianPart_glTwo K hn

/-- **The translations `t^l` of the diagonal torus of `GL₂` do not fill the part of a positive
level**, nor does their closure. -/
theorem closure_translations_ne_grassmannianPart : ∀ (K : Type) [Field K] [CharZero K]
    [IsAlgClosed K] (n : ℕ), 1 ≤ n →
    closure ((GLTwoSchubert.standard K).levelPoints n (Set.range fun l =>
      loopQuotientPoint K (HopfAlgebra.GLTwoBorelTorus.G K) (CommAlgCat.of K K)
        ((HopfAlgebra.GLTwoBorelTorus.glTwo K).loopPoint l))) ≠
          grassmannianPart (GLTwoSchubert.standard K) n :=
  fun K _ _ _ _ hn => SatakeTheory.closure_translations_ne_grassmannianPart K hn

end Points

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) {a : ℕ}

section Restriction

/-- The classes of the inclusions are fundamental, whatever `γ` is. -/
theorem isFundamentalClass_inclusionClass (n : ℕ) :
    IsFundamentalClass (inclusionClass ρ γ n).2 := by
  by_cases h : IsFundamentalClass (γ n)
  · rw [show inclusionClass ρ γ n = ⟨_, γ n⟩ from if_pos h]
    exact h
  · rw [show inclusionClass ρ γ n = ⟨_, _⟩ from if_neg h]
    exact (ρ.exists_isFundamentalClass_ambientInclusion n).choose_spec.choose_spec

/-- **Each class of a level has exactly one restriction to the level before**, so the cohomology of
the affine Grassmannian is the limit of that of its levels along maps. -/
theorem existsUnique_restriction (n : ℕ)
    (x : closedCohomology (ρ.latticeAmbient (n + 1) k) (isClosed_grassmannianPart ρ (n + 1)) a) :
    ∃! y : closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a,
      IsRestriction (inclusionClass ρ γ n).2 x y :=
  have := ρ.isClosedImmersion_ambientInclusion n k
  existsUnique_isRestriction _ _ (CupTransfer.mem_grassmannianPart_succ n)
    (dimensionLocus_le_of_isFundamentalClass (isFundamentalClass_inclusionClass ρ γ n))
    (isFundamentalClass_inclusionClass ρ γ n) x

/-- **The cohomology of the affine Grassmannian does not depend on the classes of the inclusions**:
all fundamental classes restrict in the same way. -/
theorem grassmannianCohomology_eq {d' : ℕ → ℕ}
    (γ' : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      (d' n)) : grassmannianCohomology ρ γ a = grassmannianCohomology ρ γ' a := by
  have key : ∀ {d d' : ℕ → ℕ} (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      (d n)) (γ' : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      (d' n)), grassmannianCohomology ρ γ a ≤ grassmannianCohomology ρ γ' a := by
    intro d d' γ γ' x hx n
    have := ρ.isClosedImmersion_ambientInclusion n k
    have : Nonempty (ρ.latticeAmbient n k).left := ⟨ρ.loopClosedPoint n 1⟩
    exact (hx n).of_isFundamentalClass (CupTransfer.mem_grassmannianPart_succ n)
      (dimensionLocus_le_of_isFundamentalClass (isFundamentalClass_inclusionClass ρ γ n))
      (isFundamentalClass_inclusionClass ρ γ n) (isFundamentalClass_inclusionClass ρ γ' n)
  exact le_antisymm (key γ γ') (key γ' γ)

/-- A class that vanishes on a level vanishes on the level before. -/
theorem apply_eq_zero_of_succ {x : LevelClasses ρ a} (hx : x ∈ grassmannianCohomology ρ γ a)
    {n : ℕ} (h : x (n + 1) = 0) : x n = 0 :=
  (existsUnique_restriction ρ γ n 0).unique (h ▸ hx n) IsRestriction.zero

end Restriction

section Values

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

omit [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
include hG P in
/-- For a connected reductive group the levels carry classes in even degrees only. -/
theorem subsingleton_levelClasses_of_odd (ha : Odd a) : Subsingleton (LevelClasses ρ a) := by
  have h : ∀ n, Subsingleton
      (closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a) := fun n => by
    obtain ⟨hfin, hrank⟩ := finrank_closedCohomology_part hG P (ρ := ρ) (a := a) n
    refine Module.finrank_zero_iff.1 (hrank.trans ?_)
    rw [Set.eq_empty_of_forall_notMem (s := {l : X →+ ℤ | _}) fun l hl => ?_, Set.ncard_empty]
    exact Int.not_even_iff_odd.2 ((Int.odd_coe_nat a).2 ha) (hl.2 ▸ even_two_mul _)
  infer_instance

/-- **The first level of `GL₂` has the Betti numbers of two points, two lines and a quadric cone**:
the classes of level one of the families make up a space of dimension five, three and one in the
degrees zero, two and four. -/
theorem finrank_levelClasses_glTwo (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (a : ℕ) :
    Module.finrank k (LinearMap.range (LinearMap.proj 1 :
      LevelClasses (GLTwoSchubert.standard k) a →ₗ[k] _)) =
      if a = 0 then 5 else if a = 2 then 3 else if a = 4 then 1 else 0 := by
  rw [LinearMap.range_eq_top.2 (LinearMap.proj_surjective 1), finrank_top,
    ← finrank_glTwo_level_one k a]
  exact (exists_equiv_isCupProduct_iff _ _ a).choose.finrank_eq

include hG P in
/-- **The Betti numbers of the affine Grassmannian**: it is paved by the Iwahori orbits of the
translations `t^l`, so in degree `a` its cohomology has one dimension for each `l` with an orbit of
dimension `a / 2`. -/
theorem finrank_eq_ncard :
    Module.finrank k (grassmannianCohomology ρ γ a) =
      {l : X →+ ℤ | (a : ℤ) =
        2 * ∑ᶠ α ∈ P.positiveRoots, if l α < 0 then -l α - 1 else l α}.ncard := by
  rw [grassmannianCohomology_eq ρ γ fun n => (inclusionClass ρ γ n).2]
  exact finrank_grassmannianCohomology_eq hG P (isFundamentalClass_inclusionClass ρ γ)

include hG P in
/-- **Every class of a level is that of a class on the affine Grassmannian.** -/
theorem exists_mem_apply_eq (n : ℕ)
    (c : closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a) :
    ∃ x ∈ grassmannianCohomology ρ γ a, x n = c := by
  rw [grassmannianCohomology_eq ρ γ fun n => (inclusionClass ρ γ n).2]
  have hγ := isFundamentalClass_inclusionClass ρ γ
  let e := fun n => (exists_equiv_isCupProduct_iff (ρ.latticeAmbient n k)
    (isClosed_grassmannianPart ρ n) a).choose
  obtain ⟨x, hx, h⟩ := CupTransfer.exists_mem_grassmannianCohomology_of_level hG P hγ n (e n c)
  obtain ⟨y, rfl⟩ := (pairedLevels ρ a).surjective x
  exact ⟨y, (mem_grassmannianCohomology_iff hG P hγ).2 hx, (e n).injective h⟩

/-- **The affine Grassmannian of `SL₂` has one class in each even degree**, as the loop space of the
three-sphere: there is a connected reductive group with the characters `ℤ` and the positive root
`2`, with a lattice model, and its cohomology is this. -/
theorem exists_slTwo (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ (H : Type) (_ : CommRing H) (_ : HopfAlgebra k H) (P : HopfAlgebra.BorelTorus k H ℤ)
      (ρ : MatrixRealisation k H)
      (_ : ∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k)))
      (_ : ∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k)))
      (d : ℕ → ℕ) (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (structureModule (ρ.latticeAmbient n k))) (d n)),
      HopfAlgebra.IsReductive k H ∧ ConnectedSpace (PrimeSpectrum H) ∧ P.positiveRoots = {2} ∧
        ∀ a, Module.finrank k (grassmannianCohomology ρ γ a) = if Even a then 1 else 0 := by
  obtain ⟨H, _, _, hG, _, P, hP⟩ := exists_borelTorus_rankOne k (r := 2) (c := 1) rfl
  obtain ⟨ρ, _, _, d, γ, hγ⟩ := exists_model_isFundamentalClass hG
  exact ⟨H, _, _, P, ρ, _, _, d, γ, hG, ‹_›, hP, fun a =>
    (pairedCohomology hG P hγ).finrank_eq.trans
      (finrank_grassmannianCohomology_slTwo hG P hγ a hP)⟩

end Values

section Actions

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- A class of a level is determined by its class in the cohomology of the category. -/
theorem levelClass_injective (hγ : ∀ n, IsFundamentalClass (γ n)) (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start A.obj ≤ n) (e : ℤ) :
    Function.Injective (SatakeTheory.levelClass ρ γ P A hn e) := fun _ _ h =>
  DirectSum.of_injective (β := fun e => ((pointPushforward (ρ.latticeAmbient n k) e).obj
    (StableSystem.obj A.obj n) : Type u)) e
    ((LanglandsSatake.bijective_cohomologyLevel P ρ γ hγ A hn).1 h)

/-- **A family acts in at most one way.** -/
theorem action_unique (hγ : ∀ n, IsFundamentalClass (γ n)) {x : LevelClasses ρ a}
    {η η' : ρ.cohomology P γ ⟶ ρ.cohomology P γ} (hη : IsActionOf ρ γ P x η)
    (hη' : IsActionOf ρ γ P x η') : η = η' :=
  ((isActionOf_iff P).1 hη).unique hγ ((isActionOf_iff P).1 hη')

/-- **The cohomology of the affine Grassmannian acts on that of the Satake category**: each class
acts by cup product in exactly one way. -/
theorem existsUnique_isActionOf [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) (hγ : ∀ n, IsFundamentalClass (γ n)) (x : LevelClasses ρ a)
    (hx : x ∈ grassmannianCohomology ρ γ a) : ∃! η, IsActionOf ρ γ P x η := by
  obtain ⟨η, hη⟩ := exists_isActionOf (P := P) ((mem_grassmannianCohomology_iff hG P hγ).1 hx) hγ
  exact ⟨η, (isActionOf_iff P).2 hη, fun _ h => ((isActionOf_iff P).1 h).unique hγ hη⟩

/-- **The unit of the levels acts as the identity.** -/
theorem isActionOf_unit :
    IsActionOf ρ γ P (fun n => closedUnit (isClosed_grassmannianPart ρ n)) (𝟙 _) :=
  isActionOf_unitFamily γ P

/-- The class zero acts as zero and in no other way. -/
theorem isActionOf_zero (hγ : ∀ n, IsFundamentalClass (γ n))
    (η : ρ.cohomology P γ ⟶ ρ.cohomology P γ) :
    IsActionOf ρ γ P (0 : LevelClasses ρ a) η ↔ η = 0 := by
  have h0 : IsActionOf ρ γ P (0 : LevelClasses ρ a) 0 := (isActionOf_iff P).2 <| by
    rw [map_zero]
    exact fun A n hn _ e h => ⟨0, (map_zero _).trans (Paired.closedCup_zero h).symm,
      (map_zero (levelClass ρ γ P A hn (e + a))).symm⟩
  exact ⟨fun h => action_unique ρ γ P hγ h h0, fun h => h ▸ h0⟩

end Actions

section Primitive

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  [(ρ.cohomology P γ).Monoidal]

include hG hγ in
/-- **Primitive classes are those whose cup product is a derivation** for convolution. -/
theorem isPrimitiveClass_iff_isMonoidalDerivation {x : LevelClasses ρ a} :
    IsPrimitiveClass ρ γ P x ↔ ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
      x ∈ grassmannianCohomology ρ γ a ∧
        ∃ η, IsActionOf ρ γ P x η ∧ (ρ.cohomology P γ).IsMonoidalDerivation η :=
  (isPrimitiveClass_iff hG hγ).trans (and_congr_right' (and_congr
    (mem_grassmannianCohomology_iff hG P hγ).symm (exists_congr fun _ =>
      and_congr_left' (isActionOf_iff P).symm)))

include hG hγ in
/-- **The unit is not primitive.** -/
theorem not_isPrimitiveClass_unit :
    ¬ IsPrimitiveClass ρ γ P fun n => closedUnit (isClosed_grassmannianPart ρ n) := by
  rw [isPrimitiveClass_iff_isMonoidalDerivation ρ γ P hG hγ]
  rintro ⟨-, -, η, hη, h⟩
  obtain rfl := action_unique ρ γ P hγ hη (isActionOf_unit ρ γ P)
  exact one_ne_zero (α := k) ((ModuleCat.mono_iff_injective (Functor.LaxMonoidal.ε _)).1
    inferInstance (h.app_unit.trans (map_zero _).symm))

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {S : FDComod k A ⥤ ρ.SatakeCategory P}
  [S.Monoidal] {β : S ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule}

include hG hγ in
/-- A primitive class has at most one image in the Lie algebra. -/
theorem isLieAlgebraImage_unique {x : LevelClasses ρ a} {ξ ξ' : HopfAlgebra.PointDerivation k A}
    (h : IsLieAlgebraImage ρ γ P S β x ξ) (h' : IsLieAlgebraImage ρ γ P S β x ξ') : ξ = ξ' :=
  ((isLieAlgebraImage_iff hG hγ).1 h).2.2.2.eq ((isLieAlgebraImage_iff hG hγ).1 h').2.2.2
    fun _ _ hη hη' => hη.unique hγ hη'

variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] {S' : FDComod k A' ⥤ ρ.SatakeCategory P}
  [S'.Monoidal] {β' : S' ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule}

include hG hγ in
/-- **The images do not depend on the identification** of the Satake category with representations:
two of them differ by an isomorphism of the groups, which carries the images to each other. -/
theorem exists_bialgEquiv_isLieAlgebraImage_iff [S.IsEquivalence] [β.hom.IsMonoidal]
    [S'.IsEquivalence] [β'.hom.IsMonoidal] : ∃ φ : A ≃ₐc[k] A', ∀ (a : ℕ) (x : LevelClasses ρ a)
      (ξ : HopfAlgebra.PointDerivation k A'),
      IsLieAlgebraImage ρ γ P S β x (HopfAlgebra.PointDerivation.map (φ : A →ₐc[k] A') ξ) ↔
        IsLieAlgebraImage ρ γ P S' β' x ξ :=
  SatakeTheory.exists_bialgEquiv_isLieAlgebraImage_iff β β' hG hγ

end Primitive

section Trivial

open TrivialGroup

attribute [local instance] isIso_pointAmbient_hom preservesFiniteLimits_pointPushforward
  preservesFiniteColimits_pointPushforward

/-- For the trivial group the part of each level is the whole point. -/
theorem grassmannianPart_point : ∀ (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ),
    grassmannianPart (pointRealisation K) n = Set.univ := by
  intro K _ _ n
  have := RationalPoint.subsingleton ((pointRealisation K).latticeAmbient n K)
  refine Set.eq_univ_of_forall fun x => ?_
  rw [Subsingleton.elim x ((pointRealisation K).loopClosedPoint n 1)]
  exact mem_grassmannianPart _ fun _ a => a.elim0

/-- **Some part of a level is not the whole ambient variety.** -/
theorem grassmannianPart_proper : ∀ (K : Type u) [Field K] [IsAlgClosed K],
    ∃ (ρ : MatrixRealisation K K) (n : ℕ), grassmannianPart ρ n ≠ Set.univ :=
  fun K _ _ => exists_grassmannianPart_ne_univ K

/-- **The classes of a level see the affine Grassmannian alone**: some level of the trivial group
has an ambient variety with components of two dimensions, but one class of degree zero. -/
theorem exists_finrank_levelClasses_eq_one : ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K],
    ∃ (ρ : MatrixRealisation K K) (n p q : ℕ) (x y : (ρ.latticeAmbient n K).left), p ≠ q ∧
      x ∈ dimensionLocus (ρ.latticeAmbient n K) p ∧ y ∈ dimensionLocus (ρ.latticeAmbient n K) q ∧
        Module.finrank K
          (LinearMap.range (LinearMap.proj n : LevelClasses ρ 0 →ₗ[K] _)) = 1 := by
  intro K _ _ _
  obtain ⟨ρ, x, y, hx, hy⟩ := exists_ambient_two_dimensions K
  refine ⟨ρ, 1, 0, 1, x, y, zero_ne_one, hx, hy, ?_⟩
  rw [LinearMap.range_eq_top.2 (LinearMap.proj_surjective 1), finrank_top]
  exact (finrank_trivial_part ρ 0 1).trans (if_pos rfl)

/-- **The classes of the ambient varieties are no classes of the levels**: the levels of the trivial
group have none of degree two, even where the determinant line has a class on the ambient variety
of level one that is not zero. -/
theorem exists_subsingleton_levelClasses : ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K],
    ∃ (ρ : MatrixRealisation K K) (j : Fin ρ.count),
      ρ.determinantClass j 1 ≠ 0 ∧ Subsingleton (LevelClasses ρ 2) := by
  intro K _ _ _
  obtain ⟨ρ, j, h⟩ := exists_determinantClass_ne_zero K
  exact ⟨ρ, j, h, subsingleton_levelClasses_trivial ρ two_ne_zero⟩

/-- **Some family of classes on the levels is no class on the affine Grassmannian**, whatever the
classes of the inclusions are: for the trivial group one that vanishes from the first level on. -/
theorem exists_notMem : ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (d : ℕ → ℕ)
    (γ : ∀ n, Ext (structureModule ((pointRealisation K).latticeAmbient (n + 1) K))
      ((pushforwardDModule ((pointRealisation K).ambientInclusion n K)).obj
        (structureModule ((pointRealisation K).latticeAmbient n K))) (d n)),
    ∃ x : LevelClasses (pointRealisation K) 0,
      x ∉ grassmannianCohomology (pointRealisation K) γ 0 := by
  intro K _ _ _ d γ
  refine ⟨Function.update 0 0 (closedUnit (isClosed_grassmannianPart _ 0)), fun hx => ?_⟩
  refine closedUnit_point_ne_zero ⟨_, mem_grassmannianPart (pointRealisation K)
    (LanglandsSatake.isBounded_one _ 0)⟩ (isClosed_grassmannianPart (pointRealisation K) 0) ?_
  have h := apply_eq_zero_of_succ _ γ hx (n := 0) (Function.update_of_ne one_ne_zero _ _)
  rwa [Function.update_self] at h

/-- The units of the levels are a class on the affine Grassmannian. -/
theorem closedUnit_mem : ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K],
    (fun n => closedUnit (isClosed_grassmannianPart (pointRealisation K) n)) ∈
      grassmannianCohomology (pointRealisation K) (TrivialGroup.levelClass K) 0 :=
  fun _ _ _ _ => unitFamily_mem _

/-- **For the trivial group the class zero acts as zero and in no other way.** -/
theorem isActionOf_zero_iff : ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (η : (pointRealisation K).cohomology (borelTorus K) (TrivialGroup.levelClass K) ⟶
      (pointRealisation K).cohomology (borelTorus K) (TrivialGroup.levelClass K)),
    IsActionOf (pointRealisation K) (TrivialGroup.levelClass K) (borelTorus K)
      (0 : LevelClasses (pointRealisation K) 0) η ↔ η = 0 :=
  fun K _ _ _ => isActionOf_zero _ _ _ (isFundamentalClass_levelClass K)

set_option maxHeartbeats 1000000 in
-- degrees are compared by unfolding
/-- **For the trivial group a family of degree zero that acts as zero is zero on high levels.** -/
theorem eventually_eq_zero_of_isActionOf_zero : ∀ (K : Type u) [Field K] [CharZero K]
    [IsAlgClosed K] (x : LevelClasses (pointRealisation K) 0),
    IsActionOf (pointRealisation K) (TrivialGroup.levelClass K) (borelTorus K) x 0 →
      ∃ N, ∀ n, N ≤ n → x n = 0 := by
  intro K _ _ _ x hx
  obtain ⟨N, hN⟩ := functionsSystem_mem K
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h, hh⟩ :=
    RationalPoint.exists_degreeZero_ne_zero ((pointRealisation K).latticeAmbient n K)
  obtain ⟨h', hxh, h0⟩ := hx (unitObject K) n (Nat.zero_le n) (hN n hn) 0 h
  obtain rfl : h' = 0 := levelClass_injective _ _ _ (isFundamentalClass_levelClass K) _ _ _
    (h0.symm.trans (map_zero _).symm)
  have hL := livesOnPart_of_isSatakeModule (hN n hn)
  have hunit := (isCupProduct_iff_pairedLevels _ hL _ _ _).1
    (isCupProduct_closedUnit (isClosed_grassmannianPart _ n) hL.1 hL.2 h)
  have hne : (fun p m => h p ⟨m.1, m.2.trans (congrArg _ (add_zero 0))⟩ :
      (pointPushforward ((pointRealisation K).latticeAmbient n K) (0 + (0 : ℕ))).obj
        (StableSystem.obj (unitObject K).obj n)) ≠ 0 := fun h1 => hh (funext fun p =>
    funext fun m => congrFun (congrFun h1 p) ⟨m.1, m.2.trans (congrArg _ (add_zero _).symm)⟩)
  replace hxh := (isCupProduct_iff_pairedLevels _ hL _ _ _).1 hxh
  set e := (exists_equiv_isCupProduct_iff ((pointRealisation K).latticeAmbient n K)
    (isClosed_grassmannianPart (pointRealisation K) n) 0).choose
  have huniq := fun y : Paired.closedCohomology ((pointRealisation K).latticeAmbient n K)
    (isClosed_grassmannianPart (pointRealisation K) n) 0 => existsUnique_isCupProduct hL.1 hL.2 y h
  have hu : closedUnit (isClosed_grassmannianPart (pointRealisation K) n) ≠ 0 := fun h1 => by
    rw [h1, map_zero] at hunit
    exact hne ((huniq 0).unique hunit ((map_zero _).trans (Paired.closedCup_zero h).symm))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
    ((finrank_trivial_part (pointRealisation K) 0 n).trans (if_pos rfl)) hu (x n)
  rw [← hc, map_smul] at hxh
  rcases smul_eq_zero.1 ((huniq _).unique (hunit.smul c) hxh) with rfl | h3
  · exact hc.symm.trans (zero_smul _ _)
  · exact absurd h3 hne

end Trivial

end SatakeTheory.GrassmannianClassTests

end
