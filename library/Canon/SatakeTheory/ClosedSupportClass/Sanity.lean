import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClass
import Canon.Lemmas.SatakeTheory.ClosedClassComponents
import Canon.Lemmas.SatakeTheory.ClosedClassSmall
import Canon.Lemmas.SatakeTheory.ClosedClassWhole
import Canon.Lemmas.SatakeTheory.ClosedCohomology.AmbientCup
import Canon.Lemmas.SatakeTheory.ClosedCohomology.ClosedUnit
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Image
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Pairing
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Whole
import Canon.Lemmas.SatakeTheory.CohomologyNotions.CupPureDimension
import Canon.Lemmas.SatakeTheory.CohomologyNotions.TopClass
import Canon.Lemmas.SatakeTheory.CompactDeRham.Point
import Canon.SatakeTheory.ClosedSupportClass
import Canon.Lemmas.SatakeTheory.ClosedCohomology.CupProduct

/-!
# Tests of the cohomology of a closed subset and its cup product

The constant sheaf on a closed subset is determined by its universal property. On the whole variety
it is the structure sheaf, and the cohomology is the ring of its self-extensions, with a perfect
Poincaré pairing; on the empty subset it is zero. The cohomology ring of a closed subset does not
depend on the ambient variety, so a closed point of any variety has the cohomology of a point. A
point of the projective line has no cohomology in degree two, though the line has. The cup product
is associative, bilinear and natural and has a unit. On a variety of dimension `d` the cup products
with elements of `H^e(X, O_X)` are the products of the cohomology ring; the restriction of a class
on the variety multiplies as the class does; and on a holonomic module on the subset cup products
exist and are unique, but not on every module.
-/

namespace SatakeTheory.ClosedSupportClassTests

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement DerivedCategory TopologicalSpace

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} (hZ : IsClosed Z)

/-- **The constant sheaf on `Z` lives on `Z`**, and every map of the structure sheaf to a holonomic
complex that lives on `Z` factors through it in exactly one way. -/
theorem constantComplex_universal :
    holonomicComplexes X (constantComplex X hZ) ∧
    supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X) (constantComplex X hZ) ∧
    ∀ N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)),
      holonomicComplexes X N →
      supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X) N →
      ∀ f : (singleFunctor _ 0).obj (structureModule X) ⟶ N,
        ∃! g : constantComplex X hZ ⟶ N, toConstantComplex X hZ ≫ g = f :=
  ⟨holonomicComplexes_constantComplex X hZ, supportOutside_constantComplex X hZ,
    fun _ hN hN' => (bijective_toConstantComplex_comp hN hN').existsUnique⟩

variable {X} in
/-- **There is only one constant sheaf on `Z`**: every other restriction of the structure sheaf to
`Z` is isomorphic to it, in exactly one way. -/
theorem constantComplex_unique
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {t : (singleFunctor _ 0).obj (structureModule X) ⟶ K} (ht : IsConstantComplex ⟨Z, hZ⟩ t) :
    ∃! e : constantComplex X hZ ≅ K, toConstantComplex X hZ ≫ e.hom = t :=
  (isConstantComplex_toConstantComplex X hZ).existsUnique_iso ht

/-- **On the whole variety the constant sheaf is the structure sheaf.** -/
theorem isIso_toConstantComplex_univ : IsIso (toConstantComplex X (isClosed_univ (X := X.left))) :=
  isIso_toConstantComplex X _ rfl

/-- **The cohomology of the whole variety** is the ring of self-extensions of the structure
sheaf. -/
theorem exists_equiv_ext_univ :
    ∃ e : ∀ a : ℕ, closedCohomology X (isClosed_univ (X := X.left)) a ≃ₗ[k]
        Ext (structureModule X) (structureModule X) a,
      (∀ (a : ℕ) (x : closedCohomology X (isClosed_univ (X := X.left)) a),
        toConstantComplex X _ ≫ x = (e a x).hom ≫ (toConstantComplex X _)⟦(a : ℤ)⟧' ) ∧
      ∀ (a b c : ℕ) (h : a + b = c) (x : closedCohomology X (isClosed_univ (X := X.left)) a)
        (y : closedCohomology X (isClosed_univ (X := X.left)) b),
          e c (closedCup x y c (by omega)) = (e a x).comp (e b y) h :=
  exists_equiv_ext X _ rfl

/-- **The empty subset has no cohomology.** -/
theorem subsingleton_closedCohomology_empty (a : ℕ) :
    Subsingleton (closedCohomology X (isClosed_empty (X := X.left)) a) :=
  ⟨fun x y => (isZero_constantComplex X _ rfl).eq_of_src (Y := (constantComplex X _)⟦(a : ℤ)⟧) x y⟩

/-- **Poincaré duality**: the cohomology of a smooth proper variety of dimension `d` has the same
dimension in the degrees `a` and `2 d - a`. -/
theorem finrank_closedCohomology_univ (d : ℕ) [SmoothOfRelativeDimension d X.hom] {a b : ℕ}
    (h : a + b = 2 * d) :
    Module.finrank k (closedCohomology X (isClosed_univ (X := X.left)) a) =
      Module.finrank k (closedCohomology X (isClosed_univ (X := X.left)) b) := by
  obtain ⟨e, -⟩ := exists_equiv_ext_univ X
  rw [(e a).finrank_eq, (e b).finrank_eq, finrank_ext_symm X d h]

/-- **The Poincaré pairing is nondegenerate**: on a smooth proper variety of dimension `d` every
class other than zero has a product other than zero in degree `2 d`. -/
theorem exists_closedCup_ne_zero [IsAlgClosed k] (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    {a b : ℕ} (h : a + b = 2 * d) {x : closedCohomology X (isClosed_univ (X := X.left)) a}
    (hx : x ≠ 0) : ∃ y : closedCohomology X (isClosed_univ (X := X.left)) b,
      closedCup (a := a) x y ((2 * d : ℕ) : ℤ) (by omega) ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_trace (X := X) d
  have := isIso_toConstantComplex_univ X
  have := isIso_sectionsSupportedInι (structureModule X) (dimensionLocus_eq_top X d)
  exact exists_comp_ne_zero (C := DerivedCategory _) ((singleFunctor _ 0).map
    (sectionsSupportedInι (structureModule X) (dimensionLocus X d)) ≫ toConstantComplex X _)
    (by omega) t (ht _ ((holonomicComplexes X).le_shift (a : ℤ) _
      (holonomicComplexes_constantComplex X _))).1 hx

/-- **A point has the field as its cohomology**, in degree zero. -/
theorem finrank_point (a : ℕ) :
    haveI : Smooth (Point.point k).hom := inferInstanceAs (Smooth (𝟙 _))
    haveI : IsProper (Point.point k).hom := inferInstanceAs (IsProper (𝟙 _))
    Module.finrank k (closedCohomology (Point.point k)
      (isClosed_univ (X := (Point.point k).left)) a) = if a = 0 then 1 else 0 := by
  have : Smooth (Point.point k).hom := inferInstanceAs (Smooth (𝟙 _))
  have : IsProper (Point.point k).hom := inferInstanceAs (IsProper (𝟙 _))
  obtain ⟨e, -⟩ := exists_equiv_ext_univ (Point.point k)
  rw [(e a).finrank_eq]
  obtain _ | a := a
  · let f : k ≃ₗ[k] (structureModule (Point.point k) ⟶ structureModule (Point.point k)) :=
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 _)) bijective_smul_id
    exact ((Ext.linearEquiv₀ (R := k)).trans f.symm).finrank_eq.trans (Module.finrank_self k)
  · have := Ext.subsingleton_of_projective (structureModule (Point.point k))
      (structureModule (Point.point k)) a
    exact Module.finrank_zero_of_subsingleton

/-- **The projective line has a line of classes in degree two.** -/
theorem finrank_projectiveLine (K : Type u) [Field K] [CharZero K] :
    haveI : Smooth (projectiveLine K).hom := SmoothOfRelativeDimension.smooth 1 _
    Module.finrank K (closedCohomology (projectiveLine K)
      (isClosed_univ (X := (projectiveLine K).left)) 2) = 1 := by
  have : Smooth (projectiveLine K).hom := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨e, -⟩ := exists_equiv_ext_univ (projectiveLine K)
  rw [(e 2).finrank_eq, finrank_ext_projectiveLine]

/-- **A closed subset of dimension at most `e` has no cohomology above degree `2 e`**, however
large the variety. -/
theorem subsingleton_of_small [IsAlgClosed k] (n : ℕ) [SmoothOfRelativeDimension n X.hom] {e a : ℕ}
    (hdim : topologicalKrullDim Z ≤ (e : ℕ)) (ha : 2 * e < a) :
    Subsingleton (closedCohomology X hZ a) := by
  obtain ⟨Φ, -⟩ := exists_equiv_isCupProduct_iff X hZ a
  refine Φ.toEquiv.subsingleton_congr.2 (subsingleton_of_forall_eq 0 fun x => funext fun m => ?_)
  by_cases hm : m = n
  · exact closedCohomology_apply_eq_zero_of_small hZ
      (fun z _ => by rw [hm, dimensionLocus_eq_top]; exact Set.mem_univ z) hdim ha x
  · exact closedCohomology_apply_eq_zero_of_disjoint hZ
      (by rw [dimensionLocus_eq_bot X n hm]; exact Set.disjoint_empty _) x

/-- **A point of the projective line has no cohomology in degree two**, though the line has. -/
theorem subsingleton_point_projectiveLine (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {p : (projectiveLine K).left} (hp : IsClosed ({p} : Set (projectiveLine K).left)) :
    haveI : Smooth (projectiveLine K).hom := SmoothOfRelativeDimension.smooth 1 _
    Subsingleton (closedCohomology (projectiveLine K) hp 2) := by
  have : Smooth (projectiveLine K).hom := SmoothOfRelativeDimension.smooth 1 _
  exact subsingleton_of_small _ hp 1 (e := 0)
    ((topologicalKrullDim_zero_of_discreteTopology _).trans (by simp)) (by omega)

section Ambient

attribute [local instance] preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion
  preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion

variable {X} {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [IsProper Y.hom]

/-- **The cohomology ring of a closed subset does not depend on the ambient variety**: along a
closed immersion of one codimension, a closed subset and its image have the same. -/
theorem exists_equiv_of_closedImmersion [IsAlgClosed k] (i : Y ⟶ X) [IsClosedImmersion i.left]
    {d : ℕ} (hd : ∀ n, dimensionLocus Y n ≤ i.left ⁻¹ᵁ dimensionLocus X (n + d)) {W : Set Y.left}
    (hW : IsClosed W) (hZ : IsClosed (i.left '' W)) :
    ∃ e : ∀ a : ℕ, closedCohomology X hZ a ≃ₗ[k] closedCohomology Y hW a,
      ∀ (a b c : ℕ) (h : a + b = c) (x : closedCohomology X hZ a) (y : closedCohomology X hZ b),
        e c (closedCup x y c (by omega)) = closedCup (e a x) (e b y) c (by omega) :=
  exists_equiv_image hW hZ rfl hd

/-- **A smooth closed subvariety** has the ring of self-extensions of its own structure sheaf as its
cohomology. -/
theorem exists_equiv_ext_subvariety [IsAlgClosed k] (i : Y ⟶ X) [IsClosedImmersion i.left]
    {d : ℕ} (hd : ∀ n, dimensionLocus Y n ≤ i.left ⁻¹ᵁ dimensionLocus X (n + d))
    (hY : IsClosed (Set.range i.left)) :
    ∃ e : ∀ a : ℕ, closedCohomology X hY a ≃ₗ[k] Ext (structureModule Y) (structureModule Y) a,
      ∀ (a b c : ℕ) (h : a + b = c) (x : closedCohomology X hY a) (y : closedCohomology X hY b),
        e c (closedCup x y c (by omega)) = (e a x).comp (e b y) h := by
  obtain ⟨e, he⟩ := exists_equiv_image (g := i) isClosed_univ hY Set.image_univ.symm hd
  obtain ⟨e', -, he'⟩ := exists_equiv_ext_univ Y
  exact ⟨fun a => (e a).trans (e' a), fun a b c h x y =>
    (congrArg (e' c) (he a b c h x y)).trans (he' a b c h _ _)⟩

omit [CharZero k] in
/-- A closed point is a closed immersion of the point. -/
theorem exists_immersion_point [IsAlgClosed k] {z : X.left} (hz : IsClosed ({z} : Set X.left)) :
    ∃ (i : Point.point k ⟶ X) (d : ℕ), IsClosedImmersion i.left ∧ Set.range i.left = {z} ∧
      ∀ n, dimensionLocus (Point.point k) n ≤ i.left ⁻¹ᵁ dimensionLocus X (n + d) := by
  let i : Point.point k ⟶ X :=
    Over.homMk (pointOfClosedPoint X.hom z hz) (pointOfClosedPoint_comp X.hom z hz)
  have hi : ∀ y, i.left y = z := fun y => pointOfClosedPoint_apply X.hom z hz y
  have : IsClosedImmersion (i.left ≫ X.hom) := by
    rw [Over.w i]
    exact inferInstanceAs (IsClosedImmersion (𝟙 _))
  have : Nonempty (Point.point k).left := inferInstanceAs (Nonempty (Spec (CommRingCat.of k)))
  obtain ⟨d, hd⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_dimensionLocus X).ge (TopologicalSpace.Opens.mem_top z))
  refine ⟨i, d, IsClosedImmersion.of_comp i.left X.hom, Set.range_eq_singleton_iff.2 hi,
    fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    intro y _
    change i.left y ∈ dimensionLocus X (0 + d)
    rwa [hi, zero_add]
  · have : SmoothOfRelativeDimension 0 (Point.point k).hom :=
      inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
    rw [dimensionLocus_eq_bot (Point.point k) 0 hn]
    exact bot_le

/-- **A closed point of any variety has the field as its cohomology**, in degree zero. -/
theorem finrank_closedPoint [IsAlgClosed k] {z : X.left} (hz : IsClosed ({z} : Set X.left))
    (a : ℕ) : Module.finrank k (closedCohomology X hz a) = if a = 0 then 1 else 0 := by
  have : Smooth (Point.point k).hom := inferInstanceAs (Smooth (𝟙 _))
  have : IsProper (Point.point k).hom := inferInstanceAs (IsProper (𝟙 _))
  obtain ⟨i, d, _, hi, hd⟩ := exists_immersion_point hz
  obtain ⟨e, -⟩ := exists_equiv_image (g := i) isClosed_univ hz (hi.symm.trans Set.image_univ.symm)
    hd
  exact (e a).finrank_eq.trans (finrank_point a)

/-- **A closed subset has cohomology in degree zero when it is not empty.** -/
theorem nontrivial_closedCohomology_zero_iff [IsAlgClosed k] :
    Nontrivial (closedCohomology X hZ 0) ↔ Z.Nonempty := by
  constructor
  · intro h
    by_contra hne
    obtain rfl := Set.not_nonempty_iff_eq_empty.1 hne
    exact not_subsingleton _ (subsingleton_closedCohomology_empty X 0)
  intro hne
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨z, hz, hzc⟩ := hZ.exists_closed_singleton hne
  by_contra hs
  rw [not_nontrivial_iff_subsingleton] at hs
  have h₀ : 𝟙 (constantComplex X hZ) = 0 :=
    (ShiftedHom.homEquiv ((0 : ℕ) : ℤ) Nat.cast_zero).injective (hs.elim _ _)
  have hz' : supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
      (constantComplex X hzc) := LanglandsSatake.supportOutside_mono
    (R := differentialOperatorSheaf X) (fun x (hx : x ∉ Z) (h : x ∈ ({z} : Set X.left)) =>
      hx (h ▸ hz)) (supportOutside_constantComplex X hzc)
  obtain ⟨g, hg⟩ := (bijective_toConstantComplex_comp
    (holonomicComplexes_constantComplex X hzc) hz').2 (toConstantComplex X hzc)
  have h₁ : toConstantComplex X hzc = 0 := hg.symm.trans <| by
    rw [← Category.id_comp g, h₀, Limits.zero_comp]
    exact Limits.comp_zero
  have h₂ : IsZero (constantComplex X hzc) := (IsZero.iff_id_eq_zero _).2
    ((bijective_toConstantComplex_comp (holonomicComplexes_constantComplex X hzc)
      (supportOutside_constantComplex X hzc)).1 (by simp [h₁]))
  have h₃ : Subsingleton (closedCohomology X hzc 0) := ⟨fun x y =>
    h₂.eq_of_src (Y := (constantComplex X hzc)⟦((0 : ℕ) : ℤ)⟧) x y⟩
  have h₄ := finrank_closedPoint hzc 0
  rw [Module.finrank_zero_of_subsingleton] at h₄
  exact zero_ne_one h₄

end Ambient

variable {X hZ}

section Ring

variable {M N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))} {p q r : ℕ}
  {b : ℤ} (x x' : closedCohomology X hZ p) (y : closedCohomology X hZ q)
  (g g' : ShiftedHom (constantComplex X hZ) M b)

/-- **The identity acts as the identity**, in every degree and with no sign. -/
theorem closedCup_id : closedCup (a := 0) (ShiftedHom.mk₀ ((0 : ℕ) : ℤ) Nat.cast_zero
    (𝟙 (constantComplex X hZ))) g b (by simp) = g :=
  ShiftedHom.mk₀_id_comp _ _ _

/-- The unit is a unit on the right too. -/
theorem closedCup_of_unit : closedCup x (closedUnit hZ) p (by simp) = x :=
  ShiftedHom.comp_mk₀_id _ _ _

/-- **The product of two classes acts as one after the other.** -/
theorem closedCup_closedCup {c d : ℤ} (h : b + q = c) (h' : c + p = d) (hr : p + q = r) :
    closedCup x (closedCup y g c h) d h' =
      closedCup (a := r) (closedCup x y r (by omega)) g d (by omega) :=
  (ShiftedHom.comp_assoc (C := DerivedCategory _) x y g _ h (by omega)).symm

/-- Cup products add and scale in the class. -/
theorem closedCup_linear (t : k) {c : ℤ} (h : b + p = c) :
    closedCup (t • x + x') g c h = t • closedCup x g c h + closedCup x' g c h :=
  (ShiftedHom.add_comp (C := DerivedCategory _) _ _ _ _).trans
    (congrArg (· + _) (ShiftedHom.smul_comp (C := DerivedCategory _) _ _ _ _))

/-- Cup products add and scale in the class that is multiplied. -/
theorem closedCup_linear_right (t : k) {c : ℤ} (h : b + p = c) :
    closedCup x (t • g + g') c h = t • closedCup x g c h + closedCup x g' c h :=
  (ShiftedHom.comp_add (C := DerivedCategory _) _ _ _ _).trans
    (congrArg (· + _) (ShiftedHom.comp_smul (C := DerivedCategory _) _ _ _ _))

/-- Cup products are natural in the coefficients. -/
theorem closedCup_map (f : M ⟶ N) {c : ℤ} (h : b + p = c) :
    closedCup x (g ≫ f⟦b⟧' ) c h = closedCup x g c h ≫ f⟦c⟧' :=
  ShiftedHom.comp_postcomp (C := DerivedCategory _) x g h f

end Ring

section Product

variable {a : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {e : ℤ}

/-- **On a holonomic module that lives on `Z` every class has exactly one cup product.** -/
theorem existsUnique_cup [IsAlgClosed k] (hM : IsHolonomicDModule M)
    (hoff : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V)
    (x : closedCohomology X hZ a) (h : (pointPushforward X e).obj M) :
    ∃! h', IsCupProduct x h h' := by
  obtain ⟨Φ, hΦ⟩ := exists_equiv_isCupProduct_iff X hZ a
  simp only [hΦ x M hM hoff e h]
  exact existsUnique_isCupProduct hM hoff (Φ x) h

/-- **Classes on `Z` with coefficients in a holonomic module on `Z` are the classes on the variety**
with these coefficients, so that a product of such classes is a composition on `Z`. -/
theorem bijective_ambientClass (hM : IsHolonomicDModule M)
    (hoff : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) (i : ℤ) :
    Function.Bijective fun (g : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) i)
      (n : ℕ) => ambientClass n g := by
  have := isTriangulated_supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
  have hN : holonomicComplexes X (((singleFunctor _ 0).obj M)⟦i⟧) :=
    (holonomicComplexes X).le_shift i _ (LanglandsStatement.holonomicComplexes_single (X := X) hM)
  have hN' : supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
      (((singleFunctor _ 0).obj M)⟦i⟧) :=
    (supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)).le_shift i _
      (supportOutside_of_isZeroOn hZ hoff)
  exact (Function.Bijective.piMap fun n =>
    bijective_extOfHom (k := k) (structureModuleOfDim X n) M i).comp (bijective_parts hN hN')

/-- **The cup product is the composition on `Z`**: it is computed with any classes on `Z` that give
the two elements. -/
theorem isCupProduct_iff_exists [IsAlgClosed k] (hM : IsHolonomicDModule M)
    (hoff : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V)
    (x : closedCohomology X hZ a) (h : (pointPushforward X e).obj M)
    (h' : (pointPushforward X (e + a)).obj M) :
    IsCupProduct x h h' ↔ ∃ g : ∀ n : ℕ, ShiftedHom (constantComplex X hZ)
        ((singleFunctor _ 0).obj M) ((n : ℤ) + e), (∀ n, ambientClass n (g n) = h n) ∧
      ∀ n, ambientClass n (closedCup x (g n) _ (add_assoc _ _ _)) = h' n := by
  refine ⟨fun H => ?_, fun ⟨g, hg, hg'⟩ => ?_⟩
  · choose g hg using fun n => (H n).1
    exact ⟨g, hg, fun n => (H n).2 (g n) (hg n)⟩
  · obtain ⟨h'', H, -⟩ := existsUnique_cup hM hoff x h
    rwa [← funext fun n => ((H n).2 (g n) (hg n)).symm.trans (hg' n)]

variable (X hZ) in
/-- **Every class on the variety has exactly one restriction to `Z`.** -/
theorem existsUnique_restriction_to (c : Ext (structureModule X) (structureModule X) a) :
    ∃! x : closedCohomology X hZ a,
      toConstantComplex X hZ ≫ x = c.hom ≫ (toConstantComplex X hZ)⟦(a : ℤ)⟧' :=
  existsUnique_classRestriction hZ c

/-- **The cup products with the restriction of a class on the variety are the products with that
class**, wherever they exist. -/
theorem isCupProduct_iff_of_restriction {c : Ext (structureModule X) (structureModule X) a}
    {x : closedCohomology X hZ a}
    (hx : toConstantComplex X hZ ≫ x = c.hom ≫ (toConstantComplex X hZ)⟦(a : ℤ)⟧' )
    (h : (pointPushforward X e).obj M) (h' : (pointPushforward X (e + a)).obj M) :
    IsCupProduct x h h' ↔ (∀ n : ℕ, ∃ g : ShiftedHom (constantComplex X hZ)
        ((singleFunctor _ 0).obj M) ((n : ℤ) + e), ambientClass n g = h n) ∧
      h' = fun n => cupInDegree X (classOfDim X c n) _ _ (add_assoc _ _ _) M (h n) := by
  refine ⟨fun H => ⟨fun n => (H n).1, funext fun n => ?_⟩, fun H n => ⟨H.1 n, fun g hg => ?_⟩⟩
  · obtain ⟨⟨g, hg⟩, H⟩ := H n
    rw [← H g hg, ambientClass_closedCup hx, hg]
  · rw [ambientClass_closedCup hx, hg, H.2]

end Product

section Whole

variable (X) {a : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {e : ℤ}

/-- On the whole variety every class comes from the constant sheaf. -/
theorem exists_ambientClass_univ (n : ℕ) {i : ℤ} (h : IntExt (structureModuleOfDim X n) M i) :
    ∃ g : ShiftedHom (constantComplex X (isClosed_univ (X := X.left)))
      ((singleFunctor _ 0).obj M) i, ambientClass n g = h := by
  have := isIso_toConstantComplex_univ X
  obtain ⟨φ, rfl⟩ := (bijective_extOfHom (k := k) _ _ i).2 h
  refine ⟨inv (toConstantComplex X (isClosed_univ (X := X.left))) ≫
    (singleFunctor _ 0).map (structureModuleRetraction X n) ≫ φ, congrArg (extOfHom k _ M i) ?_⟩
  rw [IsIso.hom_inv_id_assoc, ← Functor.map_comp_assoc, ι_comp_retraction,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- **On the whole variety cup products are Yoneda products**, for every module. -/
theorem isCupProduct_univ_iff {c : Ext (structureModule X) (structureModule X) a}
    {x : closedCohomology X (isClosed_univ (X := X.left)) a}
    (hx : toConstantComplex X _ ≫ x = c.hom ≫ (toConstantComplex X _)⟦(a : ℤ)⟧' )
    (h : (pointPushforward X e).obj M) (h' : (pointPushforward X (e + a)).obj M) :
    IsCupProduct x h h' ↔
      h' = fun n => cupInDegree X (classOfDim X c n) _ _ (add_assoc _ _ _) M (h n) :=
  (isCupProduct_iff_of_restriction hx h h').trans
    (and_iff_right fun n => exists_ambientClass_univ X n (h n))

/-- **On the whole variety cup products are those with a class of the variety.** -/
theorem isCupProduct_univ_iff_pointPushforwardCup
    {c : Ext (structureModule X) (structureModule X) a}
    {x : closedCohomology X (isClosed_univ (X := X.left)) a}
    (hx : toConstantComplex X _ ≫ x = c.hom ≫ (toConstantComplex X _)⟦(a : ℤ)⟧' )
    (h : (pointPushforward X e).obj M) (h' : (pointPushforward X (e + a)).obj M) :
    IsCupProduct x h h' ↔ ((pointPushforwardCup X c).app M).hom
        (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e h) =
      DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) (e + a) h' := by
  rw [isCupProduct_univ_iff X hx, pointPushforwardCup_lof_apply]
  exact ⟨fun H => congrArg _ H.symm, fun H => (DirectSum.of_injective
    (β := fun e => ((pointPushforward X e).obj M : Type u)) _ H).symm⟩

/-- **On a variety of dimension `d`**, where `H^e(X, O_X)` is the cohomology of degree `d + e`,
these are the products of the cohomology ring. -/
theorem exists_equiv_isCupProduct_iff_closedCup (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    ∃ E : ∀ {b : ℕ} {e : ℤ}, (b : ℤ) = d + e → (closedCohomology X (isClosed_univ (X := X.left)) b
        ≃ₗ[k] (pointPushforward X e).obj (structureModule X)),
      ∀ {a b c : ℕ} {e : ℤ} (h : (b : ℤ) + a = c) (hb : (b : ℤ) = d + e)
        (hc : (c : ℤ) = d + (e + a)) (x : closedCohomology X (isClosed_univ (X := X.left)) a)
        (y : closedCohomology X (isClosed_univ (X := X.left)) b)
        (z : closedCohomology X (isClosed_univ (X := X.left)) c),
        IsCupProduct x (E hb y) (E hc z) ↔ closedCup x y c h = z := by
  obtain ⟨φ, hφ, hmul⟩ := exists_equiv_ext_univ X
  refine ⟨fun {b e} hb => (φ b).trans (pointPushforwardEquiv X d (structureModule X) hb).symm,
    fun {a b c e} h hb hc x y z => ?_⟩
  rw [isCupProduct_univ_iff_pointPushforwardCup X (hφ a x)]
  have hn : a + b = c := by omega
  refine (Eq.congr_left (pointPushforwardCup_lof X d (structureModule X) (φ a x) hb hn
    (φ b y))).trans ((DirectSum.of_injective _).eq_iff.trans ?_)
  exact (LinearEquiv.injective _).eq_iff.trans ((Eq.congr_left (hmul a b c hn x y).symm).trans
    (φ c).injective.eq_iff)

end Whole

section Empty

variable {a : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {e : ℤ}

/-- Classes that come from the empty subset are zero. -/
theorem ambientClass_empty (n : ℕ) {i : ℤ}
    (g : ShiftedHom (constantComplex X (isClosed_empty (X := X.left)))
      ((singleFunctor _ 0).obj M) i) : ambientClass n g = 0 := by
  have h : (singleFunctor _ 0).map (sectionsSupportedInι (structureModule X)
      (dimensionLocus X n)) ≫ toConstantComplex X _ ≫ g = 0 := by
    rw [(isZero_constantComplex X _ rfl).eq_of_src g 0, Limits.comp_zero, Limits.comp_zero]
  exact (congrArg (extOfHom k _ M i) h).trans (map_zero _)

/-- **For the empty subset only zero has a cup product**: on a module that does not live on the
subset there are classes without. -/
theorem isCupProduct_empty_iff (x : closedCohomology X (isClosed_empty (X := X.left)) a)
    (h : (pointPushforward X e).obj M) (h' : (pointPushforward X (e + a)).obj M) :
    IsCupProduct x h h' ↔ h = 0 ∧ h' = 0 := by
  refine ⟨fun H => ⟨funext fun n => ?_, funext fun n => ?_⟩, ?_⟩
  · obtain ⟨⟨g, hg⟩, -⟩ := H n
    exact hg.symm.trans (ambientClass_empty n g)
  · obtain ⟨⟨g, hg⟩, H⟩ := H n
    exact (H g hg).symm.trans (ambientClass_empty n _)
  · rintro ⟨rfl, rfl⟩ n
    exact ⟨⟨0, ambientClass_empty n _⟩, fun g _ => ambientClass_empty n _⟩

end Empty

section Restriction

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [IsProper Y.hom] {i : Y ⟶ X}
  [PreservesFiniteLimits (pushforwardDModule i)] [PreservesFiniteColimits (pushforwardDModule i)]
  {W : Set Y.left} {hW : IsClosed W} {d : ℕ}
  {γ : Ext (structureModule X) ((pushforwardDModule i).obj (structureModule Y)) d} {p q r : ℕ}

/-- **The unit restricts to the unit.** -/
theorem isRestriction_unit : IsRestriction γ (closedUnit hZ) (closedUnit hW) :=
  isRestriction_closedUnit hZ hW γ

/-- **Restriction is multiplicative.** -/
theorem isRestriction_closedCup {x : closedCohomology X hZ p} {x' : closedCohomology X hZ q}
    {y : closedCohomology Y hW p} {y' : closedCohomology Y hW q} (h : IsRestriction γ x y)
    (h' : IsRestriction γ x' y') (hr : p + q = r) :
    IsRestriction (a := r) γ (closedCup x x' r (by omega)) (closedCup y y' r (by omega)) :=
  fun s hs => comp_comp_eq_of_exchange (C := DerivedCategory _) (D := DerivedCategory _) _ (h s hs)
    (h' s hs) (by omega)

/-- **Along a closed immersion every class has exactly one restriction.** -/
theorem existsUnique_restriction_class [IsAlgClosed k] [IsClosedImmersion i.left]
    (hi : ∀ y ∈ W, i.left y ∈ Z) (hγ : IsFundamentalClass γ)
    (hd : ∀ n, dimensionLocus Y n ≤ i.left ⁻¹ᵁ dimensionLocus X (n + d))
    (x : closedCohomology X hZ p) : ∃! y : closedCohomology Y hW p, IsRestriction γ x y :=
  existsUnique_isRestriction hW hZ hi hd hγ x

end Restriction

/-- **Duality**: over an algebraically closed field the classes of a closed subset are the
functionals on the extensions of the structure sheaf with supports in it, and cup products with a
class are those that its functional gives. -/
theorem exists_equiv_paired [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsProper X.hom] {Z : Set X.left} (hZ : IsClosed Z) (a : ℕ) :
    ∃ Φ : closedCohomology X hZ a ≃ₗ[k] Paired.closedCohomology X hZ a,
      ∀ (x : closedCohomology X hZ a) (M : SheafOfModules.{u} (differentialOperatorSheaf X)),
        IsHolonomicDModule M →
        (∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) →
        ∀ (e : ℤ) (h : (pointPushforward X e).obj M) (h' : (pointPushforward X (e + a)).obj M),
          IsCupProduct x h h' ↔ Paired.IsCupProduct (Φ x) h h' :=
  exists_equiv_isCupProduct_iff X hZ a

end

end SatakeTheory.ClosedSupportClassTests
