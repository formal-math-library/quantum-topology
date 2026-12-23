import Canon.AlgebraicGeometry.AffineGrassmannian.IwahoriGroup.Sanity
import Canon.Lemmas.ComplementaryLemmas.CrystalValues
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.AffinePerverse
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.DeltaCrystal
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.DisjointUnion
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PerverseDegree
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Point
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PointSimple
import Canon.Lemmas.SatakeTheory.Existence.QuotientFrames
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.EquivariantCrystals

/-!
# Tests of equivariant D-modules

* On affine `n`-space `O[l]` is equivariant exactly for `l = -n`, for every action.
* A D-module that is equivariant for a group is equivariant for every group that acts through it.
  So on the affine flag variety the D-modules that are equivariant for the Iwahori group are so for
  its pro-unipotent radical.
* A group with one element only over every reduced algebra, like a formal group, puts no condition
  on D-modules.
* If the group acts simply transitively, for instance on itself, the equivariant D-modules are the
  constant ones.
* Equivariant D-modules are monodromic, and extensions of monodromic D-modules are monodromic.
* The delta D-module on the line is not monodromic for translations, so it is not equivariant.
* The D-modules on `Y` with an action of `G` consist of the `D(Gⁿ × Y)`.
* The cosets of the trivial subgroup are the group, and those of the Iwahori group are the affine
  flag variety.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsStatement CategoryTheory.ShriekSheafFormalism

namespace ComplementaryLemmas.EquivariantCrystal.Sanity

/-! ### Inverse images -/

/-- Every object is isomorphic to a value of an equivalence. -/
theorem exists_iso_app_of_isEquivalence {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : InfinityCat.IsEquivalence f) (y : Y _⦋0⦌) :
    ∃ x, Nonempty (hoObj y ≅ hoObj (f.app _ x)) := by
  obtain ⟨_, _, g, -, h⟩ := hf
  exact ⟨g.app _ y, (InfinityCat.nonempty_hoObj_iso_of_areNaturallyEquivalent h y).map Iso.symm⟩

/-- A map carries isomorphic objects to isomorphic objects. -/
theorem nonempty_iso_app {X Y : SSet.{u}} (f : X ⟶ Y) {x y : X _⦋0⦌}
    (i : Nonempty (hoObj x ≅ hoObj y)) : Nonempty (hoObj (f.app _ x) ≅ hoObj (f.app _ y)) :=
  i.map (hoFunctor.map f).toFunctor.mapIso

variable {k : Type u} [Field k] [CharZero k] {K K' : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  (A : ActedFunctor K)

/-- Inverse images along composites. -/
theorem dmodPullback_comp_app {X Y Z : ClassicalPrestack k}
    (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (g : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (V : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌) :
    (dmodPullback (f.comp g)).app _ V = (dmodPullback f).app _ ((dmodPullback g).app _ V) :=
  congrArg (fun h => h.app (op ⦋0⦌) V)
    (Prestack.underlyingPullback_comp (deRhamMap f) (deRhamMap g))

/-! ### Groups without reduced points -/

omit [CharZero k] in
/-- Over an algebra on which the group has one element only, the points of a functor and of its
quotient agree. -/
theorem isEquivalence_fibre_actedAtlas (R : CommAlgCat.{u} k) [hR : Subsingleton (K.obj R)] :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (SatakeTheory.actedAtlas A) R)).IsEquivalence where
  faithful := ⟨fun h => Functor.Fiber.hom_ext (CategoryOfElements.ext _ _ _
    (congrArg (fun e => ActedFunctor.QuotientPoint.Hom.base (A := A) e.1) h))⟩
  full := ⟨fun {a b} ψ => by
    have hb : Subsingleton (K.obj b.1.1) := by
      have : b.1.1 = R := b.2
      rw [this]
      exact hR
    obtain ⟨φ, hφ⟩ := SatakeTheory.exists_map_actedAtlas A (z := a.1) (w := b.1) ψ.1 (hb.elim _ _)
    refine ⟨⟨φ, ((SatakeTheory.actedAtlas A).isHomLift_iff _ _).1 ?_⟩, Subtype.ext hφ⟩
    exact hφ ▸ ψ.2⟩
  essSurj := ⟨fun y => ⟨⟨⟨_, y.1.point⟩, y.2⟩, ⟨Iso.refl _⟩⟩⟩

/-- If the group has one element only over every reduced algebra, like the trivial group and the
formal groups, every D-module is equivariant. -/
theorem mem_equivariantObjects_iff_of_subsingleton [IsAlgClosed k]
    (hK : ∀ R : CommAlgCat.{u} k, IsReduced R → Subsingleton (K.obj R))
    (F : (Prestack.QCoh (ofFunctor A.space).deRham : SSet.{u + 1}) _⦋0⦌) :
    F ∈ equivariantObjects A ↔ IsPerverse (ofFunctor A.space) F := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  refine ⟨And.left, fun hF => ⟨hF, exists_iso_app_of_isEquivalence
    (isEquivalence_pullback_deRhamMap (SatakeTheory.actedAtlas A) fun R hR => ?_) F⟩⟩
  have := hK R hR
  exact isEquivalence_fibre_actedAtlas A R

/-! ### Smaller groups -/

omit [CharZero k] in
/-- The atlas of a quotient is that of the quotient by a smaller group, followed by the map of the
quotients. -/
theorem actedAtlas_comap (φ : K' ⟶ K) :
    (SatakeTheory.actedAtlas (A.comap φ)).comp
      (quotientMapOver (A' := A.comap φ) (A := A) φ (𝟙 A.space) fun _ _ _ => rfl) =
      SatakeTheory.actedAtlas A := by
  have h : ((SatakeTheory.actedAtlas (A.comap φ)).comp
      (quotientMapOver (A' := A.comap φ) (A := A) φ (𝟙 A.space) fun _ _ _ => rfl)).toFunctor =
      (SatakeTheory.actedAtlas A).toFunctor :=
    ActedFunctor.QuotientPoint.functor_ext (fun _ => rfl) (fun _ => HEq.rfl)
      fun f => heq_of_eq (map_one (φ.app _).hom)
  generalize (SatakeTheory.actedAtlas (A.comap φ)).comp
      (quotientMapOver (A' := A.comap φ) (A := A) φ (𝟙 A.space) fun _ _ _ => rfl) = F at h
  obtain ⟨F, hF⟩ := F
  obtain rfl : F = _ := h
  rfl

variable [IsAlgClosed k]

/-- A D-module that is equivariant for a group is equivariant for every group that acts through it,
in particular for its subgroups. -/
theorem equivariantObjects_subset_comap (φ : K' ⟶ K) :
    equivariantObjects A ⊆ equivariantObjects (A.comap φ) := by
  rintro F ⟨hF, E, ⟨i⟩⟩
  let q := quotientMapOver (A' := A.comap φ) (A := A) φ (𝟙 A.space) fun _ _ _ => rfl
  refine ⟨hF, (dmodPullback q).app _ E, ⟨i ≪≫ eqToIso (congrArg hoObj ?_)⟩⟩
  exact (congrArg (fun f => (dmodPullback f).app (op ⦋0⦌) E) (actedAtlas_comap A φ).symm).trans
    (dmodPullback_comp_app _ q E)

/-! ### Monodromic D-modules -/

/-- Equivariant D-modules are monodromic. -/
theorem equivariantObjects_subset_monodromicObjects : equivariantObjects A ⊆ monodromicObjects A :=
  fun _ hF => ⟨hF.1, fun _ h _ _ => h hF⟩

/-- **A D-module is monodromic if a submodule and its quotient are.** -/
theorem mem_monodromicObjects_of_triangle {T}
    (hT : IsCoexactTriangle (Prestack.QCoh (ofFunctor A.space).deRham : SSet.{u + 1}) T)
    (h₀ : squareCorner _ T 0 0 ∈ monodromicObjects A)
    (h₁ : squareCorner _ T 1 1 ∈ monodromicObjects A)
    (h : IsPerverse (ofFunctor A.space) (squareCorner _ T 1 0)) :
    squareCorner _ T 1 0 ∈ monodromicObjects A :=
  ⟨h, fun P hP hc he => he T hT (h₀.2 P hP hc he) (h₁.2 P hP hc he)⟩

/-- A D-module that is monodromic for a group is monodromic for every group that acts through it. -/
theorem monodromicObjects_subset_comap (φ : K' ⟶ K) :
    monodromicObjects A ⊆ monodromicObjects (A.comap φ) :=
  fun _ hF => ⟨hF.1, fun P h => hF.2 P ((equivariantObjects_subset_comap A φ).trans h)⟩

/-- For a group without reduced points but the unit all D-modules are monodromic. -/
theorem mem_monodromicObjects_iff_of_subsingleton
    (hK : ∀ R : CommAlgCat.{u} k, IsReduced R → Subsingleton (K.obj R))
    (F : (Prestack.QCoh (ofFunctor A.space).deRham : SSet.{u + 1}) _⦋0⦌) :
    F ∈ monodromicObjects A ↔ IsPerverse (ofFunctor A.space) F :=
  ⟨And.left, fun hF => equivariantObjects_subset_monodromicObjects A
    ((mem_equivariantObjects_iff_of_subsingleton A hK F).2 hF)⟩

/-! ### Simply transitive actions -/

omit [IsAlgClosed k] in
/-- The map to the point. -/
def toPoint (X : ClassicalPrestack k) :
    X.toBasedCategory ⥤ᵇ (affineSpacePrestack k 0).toBasedCategory where
  toFunctor := X.p ⋙ pointsOfAlgebras k
  w := rfl

omit [IsAlgClosed k] in
/-- The group acts simply transitively over every reduced algebra. -/
def IsTorsor : Prop :=
  ∀ R : CommAlgCat.{u} k, IsReduced R →
    Nonempty (A.space.obj R) ∧ ∀ x y : A.space.obj R, ∃! g : K.obj R, A.act R g x = y

omit [CharZero k] [IsAlgClosed k] in
/-- A group acts simply transitively on itself. -/
theorem isTorsor_leftMultiplication : IsTorsor (leftMultiplication K) := fun R _ =>
  ⟨⟨(1 : K.obj R)⟩, fun (x y : K.obj R) => ⟨y * x⁻¹, inv_mul_cancel_right y x,
    fun _ hg => eq_mul_inv_of_mul_eq hg⟩⟩

variable {A}

omit [IsAlgClosed k] in
/-- Over a reduced algebra the quotient by a simply transitive action is a point. -/
theorem isEquivalence_fibre_toPoint (hA : IsTorsor A) (R : CommAlgCat.{u} k) (hR : IsReduced R) :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (toPoint (quotient A)) R)).IsEquivalence where
  faithful := ⟨fun {a b} f g _ => by
    obtain ⟨⟨B, x⟩, hB⟩ := a
    obtain ⟨⟨C, y⟩, hC⟩ := b
    obtain rfl : B = R := hB
    obtain rfl : C = B := hC
    obtain ⟨⟨f, p, hp⟩, hf⟩ := f
    obtain ⟨⟨g, q, hq⟩, hg⟩ := g
    have key (φ : (⟨C, x⟩ : A.QuotientPoint) ⟶ ⟨C, y⟩) (h : (quotient A).p.IsHomLift (𝟙 C) φ) :
        𝟙 C = φ.base := @IsHomLift.eq_of_isHomLift _ _ _ _ (quotient A).p ⟨C, x⟩ ⟨C, y⟩ (𝟙 C) φ h
    obtain rfl : 𝟙 C = f := key _ hf
    obtain rfl : 𝟙 C = g := key _ hg
    obtain rfl : p = q := ((hA C hR).2 _ y).unique hp hq
    rfl⟩
  full := ⟨fun {a b} ψ => by
    obtain ⟨⟨B, x⟩, hB⟩ := a
    obtain ⟨⟨C, y⟩, hC⟩ := b
    obtain rfl : B = R := hB
    obtain rfl : C = B := hC
    obtain ⟨g, hg, -⟩ := (hA C hR).2 (A.space.map (𝟙 C) x) y
    let φ : (⟨C, x⟩ : A.QuotientPoint) ⟶ ⟨C, y⟩ := ⟨𝟙 C, g, hg⟩
    refine ⟨⟨φ, IsHomLift.map (quotient A).p φ⟩, ?_⟩
    refine Functor.Fiber.hom_ext (CategoryOfElements.ext _ _ _ ?_)
    exact @IsHomLift.eq_of_isHomLift _ _ _ _ (affineSpacePrestack k 0).p
      ((pointsOfAlgebras k).obj C) ((pointsOfAlgebras k).obj C) (𝟙 C) ψ.1 ψ.2⟩
  essSurj := ⟨fun y => by
    obtain ⟨⟨B, f⟩, hB⟩ := y
    obtain rfl : B = R := hB
    obtain ⟨x⟩ := (hA B hR).1
    obtain rfl : fromPointRing k B = f := (subsingleton_affineSpaceRing_zero_hom k B).elim _ _
    exact ⟨⟨⟨B, x⟩, rfl⟩, ⟨Iso.refl _⟩⟩⟩

/-- **If the group acts simply transitively, for instance on itself, the equivariant D-modules are
the constant ones**, the inverse images of D-modules on the point. -/
theorem mem_equivariantObjects_iff_of_isTorsor (hA : IsTorsor A)
    (F : (Prestack.QCoh (ofFunctor A.space).deRham : SSet.{u + 1}) _⦋0⦌) :
    F ∈ equivariantObjects A ↔ IsPerverse (ofFunctor A.space) F ∧
      ∃ V : (Prestack.QCoh (affineSpacePrestack k 0).deRham : SSet.{u + 1}) _⦋0⦌,
        Nonempty (hoObj F ≅ hoObj ((dmodPullback (toPoint (ofFunctor A.space))).app _ V)) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have h := dmodPullback_comp_app (SatakeTheory.actedAtlas A) (toPoint (quotient A))
  have he : InfinityCat.IsEquivalence (dmodPullback (toPoint (quotient A))) :=
    isEquivalence_pullback_deRhamMap _ fun R hR => isEquivalence_fibre_toPoint hA R hR
  refine and_congr_right fun _ => ⟨fun ⟨E, hE⟩ => ?_, fun ⟨V, hV⟩ => ?_⟩
  · obtain ⟨V, hV⟩ := exists_iso_app_of_isEquivalence he E
    refine ⟨V, ?_⟩
    have := nonempty_iso_app (dmodPullback (SatakeTheory.actedAtlas A)) hV
    rw [← h V] at this
    exact hE.elim fun i => this.map fun j => i ≪≫ j
  · refine ⟨(dmodPullback (toPoint (quotient A))).app _ V, ?_⟩
    rw [← h V]
    exact hV

/-! ### Affine spaces -/

omit [IsAlgClosed k] in
/-- The inverse image of `O[l]` is `O[l]`. -/
theorem underlyingPullback_freeSheaf {Y Z : Prestack k} (f : Y ⟶ Z) (l : ℤ) :
    (Prestack.underlyingPullback f).app _ (Prestack.freeSheaf Z l) = Prestack.freeSheaf Y l := by
  let e := InfinityCat.homVertexEquiv (C := Prestack.dgPoints Y) (D := moduleFamily k)
  refine Subtype.ext (Subtype.ext (Prod.ext (e.symm.injective ?_) rfl))
  refine (InfinityCat.homVertexEquiv_symm_pre_app (Prestack.dgPointsMap f) _).trans ?_
  refine (congrArg (Prestack.dgPointsMap f ≫ ·)
    ((InfinityCat.homVertexEquiv _ _).symm_apply_apply _)).trans
    (Eq.trans ?_ (e.symm_apply_apply _).symm)
  rw [← Category.assoc, Prestack.dgPointsMap_algebra]

/-- On affine `n`-space `O[l]` is perverse exactly for `l = -n`. -/
theorem isPerverse_freeSheaf_iff (n : ℕ) (l : ℤ) : IsPerverse (affineSpacePrestack k n)
    (Prestack.freeSheaf (affineSpacePrestack k n).deRham l) ↔ l = -n := by
  have h {d : ℕ} {y} (hy : IsSmoothQuasiFiniteChart (affineSpacePrestack k n) d y) (m : ℤ) :
      ValueVanishes _ (Prestack.freeSheaf (affineSpacePrestack k n).deRham l) y m ↔ m ≠ l :=
    have := hy.1.isDomain
    Prestack.homologyVanishes_freeSheaf_iff _ l hy.1.discrete m
  refine ⟨fun hp => ?_, fun hl => ?_⟩
  · first
      | exact LanglandsTheory.eq_neg_of_isPerverse (fun _ _ hy => h hy) hp
      | exact by_contra fun hl => (h (LanglandsTheory.isChart_affineSpaceChart n) l).1
          (LanglandsTheory.isPerverse_affineSpace_iff.1 hp l hl) rfl
      | exact by_contra fun hl => (h (LanglandsTheory.isChart_affineSpaceChart n) l).1
          (isPerverse_affineSpace_iff.1 hp l hl) rfl
      | exact LanglandsTheory.eq_neg_of_isPerverse (fun hy => h hy) hp
  · have hv (m : ℤ) (hm : m ≠ -n) := (h (LanglandsTheory.isChart_affineSpaceChart n) m).2
      (by omega)
    first
      | exact LanglandsTheory.isPerverse_affineSpace_iff.2 hv
      | exact isPerverse_affineSpace_iff.2 hv
      | exact LanglandsTheory.isPerverse_of_valueVanishes hv

/-- **On affine `n`-space the shift `O[l]` is equivariant exactly for `l = -n`**, for every
action. -/
theorem freeSheaf_mem_equivariantObjects_iff (n : ℕ) (l : ℤ) (A : ActedFunctor K)
    (hA : A.space = coyoneda.obj (op (affineSpaceRing k n))) :
    Prestack.freeSheaf _ l ∈ equivariantObjects A ↔ l = -n := by
  obtain ⟨Y, act, natural⟩ := A
  obtain rfl : Y = _ := hA
  exact (and_iff_left ⟨Prestack.freeSheaf _ l,
    ⟨eqToIso (congrArg hoObj (underlyingPullback_freeSheaf _ _).symm)⟩⟩).trans
      (isPerverse_freeSheaf_iff n l)

variable (k) in
omit [IsAlgClosed k] in
/-- The additive group. -/
def additiveGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Multiplicative R)
  map f := GrpCat.ofHom (AddMonoidHom.toMultiplicative f.hom.toRingHom.toAddMonoidHom)

/-- The points of the line over an algebra are its elements. -/
def lineCoordinate (R : CommAlgCat.{u} k) : (affineSpaceRing k 1 ⟶ R) ≃ R where
  toFun x := x.hom ((affineSpaceRingEquiv k 1).symm (MvPolynomial.X 0))
  invFun r := CommAlgCat.ofHom ((MvPolynomial.aeval fun _ => r).comp
    (affineSpaceRingEquiv k 1).toAlgHom)
  left_inv x := by
    have h : x.hom.comp (affineSpaceRingEquiv k 1).symm.toAlgHom = MvPolynomial.aeval fun _ =>
        x.hom ((affineSpaceRingEquiv k 1).symm (MvPolynomial.X 0)) :=
      MvPolynomial.algHom_ext fun i => by
        rw [Subsingleton.elim i 0, MvPolynomial.aeval_X]
        rfl
    refine CommAlgCat.hom_ext (AlgHom.ext fun a => (DFunLike.congr_fun h _).symm.trans ?_)
    exact congrArg x.hom ((affineSpaceRingEquiv k 1).symm_apply_apply a)
  right_inv r := by
    refine (congrArg (MvPolynomial.aeval fun _ => r)
      ((affineSpaceRingEquiv k 1).apply_symm_apply (MvPolynomial.X 0))).trans ?_
    exact MvPolynomial.aeval_X _ _

/-- The point of the line with a given coordinate moved by an element of the algebra. -/
def translate (R : CommAlgCat.{u} k) (a : R) (x : affineSpaceRing k 1 ⟶ R) :
    affineSpaceRing k 1 ⟶ R :=
  (lineCoordinate R).symm (a + lineCoordinate R x)

variable (k) in
omit [IsAlgClosed k] in
/-- The translations of the line. -/
def translations : ActedFunctor (additiveGroup k) where
  space := coyoneda.obj (op (affineSpaceRing k 1))
  act R :=
    { toFun := translate R
      map_one' := funext fun x => by
        refine (congrArg (lineCoordinate R).symm (zero_add _)).trans ?_
        exact (lineCoordinate R).symm_apply_apply x
      map_mul' := fun (g h : R) => funext fun x => by
        refine congrArg (lineCoordinate R).symm ((add_assoc g h _).trans ?_)
        exact congrArg (g + ·) ((lineCoordinate R).apply_symm_apply _).symm }
  natural {R S} f g x := (lineCoordinate S).injective <| by
    refine Eq.trans ?_ ((lineCoordinate S).apply_symm_apply _).symm
    refine Eq.trans ?_ (map_add f.hom (show R from g) (lineCoordinate R x))
    exact congrArg f.hom ((lineCoordinate R).apply_symm_apply _)

omit [IsAlgClosed k] in
/-- The translations act simply transitively. -/
theorem isTorsor_translations : IsTorsor (translations k) := fun R _ =>
  ⟨⟨(lineCoordinate R).symm 0⟩, fun x y =>
    ⟨(lineCoordinate R y - lineCoordinate R x : R),
      (lineCoordinate R).symm_apply_eq.2 (sub_add_cancel _ _), fun _ hg =>
        eq_sub_of_add_eq (G := R) ((lineCoordinate R).symm_apply_eq.1 hg)⟩⟩

omit [IsAlgClosed k] in
/-- Isomorphic D-modules vanish in the same degrees at a point. -/
theorem valueVanishes_iff_of_iso {X : ClassicalPrestack k}
    {F G : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌} (i : hoObj F ≅ hoObj G)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ValueVanishes X F y n ↔ ValueVanishes X G y n := by
  have h := MainEquivalence.PerverseExamples.valueVanishes_iff_of_isShift (n := 0)
    (show InfinityCat.IsShift _ 0 F G from ⟨i⟩) y n
  rw [h, sub_zero]

omit [IsAlgClosed k] in
/-- If the value of a constant D-module over some algebra with `H₀ ≠ 0` has no homology in degree
`n`, neither have the values at rational points. -/
theorem valueVanishes_constant {X : ClassicalPrestack k}
    (V : (Prestack.QCoh (affineSpacePrestack k 0).deRham : SSet.{u + 1}) _⦋0⦌)
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} [Nontrivial S.1.zeroHomology]
    {y y' : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex (groundSemifree k))
    (hy' : (Prestack.dgPoints.algebra X.deRham).app _ y' = algebraVertex S) {n : ℤ}
    (h : ValueVanishes X ((dmodPullback (toPoint X)).app _ V) y' n) :
    ValueVanishes X ((dmodPullback (toPoint X)).app _ V) y n := by
  have h₀ (z : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) :
      (Prestack.dgPoints.algebra (affineSpacePrestack k 0).deRham).app _
        ((Prestack.dgPointsMap (deRhamMap (toPoint X))).app _ z) =
      (Prestack.dgPoints.algebra X.deRham).app _ z :=
    congrArg (fun f => f.app (op ⦋0⦌) z) (Prestack.dgPointsMap_algebra (deRhamMap (toPoint X)))
  have h₁ := (h₀ y).trans hy
  have h₂ := (h₀ y').trans hy'
  have h₃ := (valueVanishes_dmodPullback_iff _ V _ n).1 h
  exact (valueVanishes_dmodPullback_iff _ V _ n).2 (valueVanishes_point_of_nontrivial h₁ h₂ h₃)

/-- **The delta D-module at the origin of the line is not monodromic for translations.** -/
theorem isDeltaCrystal_notMem_monodromicObjects
    {F : (Prestack.QCoh (affineSpacePrestack k 1).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : IsDeltaCrystal (affineSpacePrestack k 1) (affineSpaceRationalPoint k 1 0) F) :
    F ∉ monodromicObjects (translations k) := fun h => by
  let X := affineSpacePrestack k 1
  obtain ⟨y, hy, ⟨j⟩⟩ := GrassmannianValueFixtures.exists_point_over X
    (affineSpaceRationalPoint k 1 0) ⟨Iso.refl _⟩
  refine (hF.2.2 y (isChart_ground X hy) ⟨j⟩).not_valueVanishes
    (h.2 {G | ValueVanishes X G y 0} (fun G hG => ?_)
      (isClosedUnderFilteredColimits_valueVanishes X y 0)
      fun _ hT => valueVanishes_of_isCoexactTriangle hT)
  obtain ⟨hG, V, ⟨i⟩⟩ := (mem_equivariantObjects_iff_of_isTorsor isTorsor_translations G).1 hG
  have h₁ := LanglandsTheory.isChart_affineSpaceChart (k := k) 1
  have : Nontrivial (polynomialDGAlgebra k 1).1.zeroHomology := h₁.1.isDomain.toNontrivial
  have h₂ : ValueVanishes X G (affineSpaceChart k 1) 0 := hG.2 1 _ h₁ 0 (by simp [excludedDegrees])
  exact (valueVanishes_iff_of_iso i y 0).2 (valueVanishes_constant V hy
    (S := polynomialDGAlgebra k 1) rfl ((valueVanishes_iff_of_iso i _ 0).1 h₂))

variable (k) in
/-- There is such a D-module, so not all D-modules on the line are monodromic for translations. -/
theorem exists_notMem_monodromicObjects : ∃ F, IsPerverse (affineSpacePrestack k 1) F ∧
    F ∉ monodromicObjects (translations k) := by
  obtain ⟨F, h₁, h₂, h₃⟩ := exists_originCrystal k 1
  have hF : IsPerverse (affineSpacePrestack k 1) F := by
    first
      | exact (isDeltaCrystal_of_values h₁ h₂).1
      | exact LanglandsTheory.isPerverse_affineSpace_iff.2 fun m => (h₃ m).2
      | exact isPerverse_affineSpace_iff.2 fun m => (h₃ m).2
      | exact LanglandsTheory.isPerverse_of_valueVanishes (n := 1) fun m => (h₃ m).2
  exact ⟨F, hF,
    isDeltaCrystal_notMem_monodromicObjects (isDeltaCrystal_of_values h₁ h₂)⟩

variable (k) in
/-- So not all D-modules on the line are equivariant for translations. -/
theorem exists_notMem_translations : ∃ F, IsPerverse (affineSpacePrestack k 1) F ∧
    F ∉ equivariantObjects (translations k) :=
  (exists_notMem_monodromicObjects k).imp fun _ =>
    And.imp_right (mt fun h => equivariantObjects_subset_monodromicObjects _ h)

/-! ### D-modules with an action -/

section Actions

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (A : ActedFunctor G)

/-- **The `n`-simplices of the simplicial functor of an action are `Gⁿ × Y`**: the vertices of
`(y, g)` are `y` and the `gᵢ y`. -/
theorem exists_actionNerve_iso :
    ∃ θ : ∀ n : ℕ, SatakeTheory.actedPowers A n ≅ (actionNerve A).obj (op ⦋n⦌),
      ∀ (n : ℕ) (R : CommAlgCat.{u} k) (y : A.space.obj R) (g : Fin n → G.obj R),
        ((actionNerve A).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op).app R ((θ n).hom.app R (y, g)) =
            (θ 0).hom.app R (y, Fin.elim0) ∧
          ∀ i : Fin n, ((actionNerve A).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.succ).op).app R
            ((θ n).hom.app R (y, g)) = (θ 0).hom.app R (A.act R (g i) y, Fin.elim0) := by
  have act_mul (R : CommAlgCat.{u} k) (g h : G.obj R) (y : A.space.obj R) :
      A.act R (g * h) y = A.act R g (A.act R h y) := congrFun (map_mul (A.act R) g h) y
  have act_one (R : CommAlgCat.{u} k) (y : A.space.obj R) : A.act R 1 y = y :=
    congrFun (map_one (A.act R)) y
  let e (n : ℕ) (R : CommAlgCat.{u} k) : (SatakeTheory.actedPowers A n).obj R ≃
      ((actionNerve A).obj (op ⦋n⦌)).obj R :=
    { toFun := fun x => ⟨(fun i => A.act R ((Fin.cons 1 x.2 : Fin (n + 1) → G.obj R) i) x.1,
          fun i j => (Fin.cons 1 x.2 : Fin (n + 1) → G.obj R) j *
            ((Fin.cons 1 x.2 : Fin (n + 1) → G.obj R) i)⁻¹),
        fun i j => by rw [← act_mul, inv_mul_cancel_right],
        fun i j l => by rw [← mul_assoc, inv_mul_cancel_right]⟩
      invFun := fun p => (p.1.1 0, fun i => p.1.2 0 i.succ)
      left_inv := fun x => Prod.ext (act_one R x.1) (funext fun i => by
        change (Fin.cons 1 x.2 : Fin (n + 1) → G.obj R) i.succ * (1 : G.obj R)⁻¹ = x.2 i
        rw [inv_one, mul_one, Fin.cons_succ])
      right_inv := fun p => by
        have h0 : p.1.2 0 0 = 1 := mul_eq_left.1 (p.2.2 0 0 0)
        have h : (Fin.cons 1 (fun i => p.1.2 0 i.succ) : Fin (n + 1) → G.obj R) = p.1.2 0 :=
          funext fun i => Fin.cases h0.symm (fun _ => rfl) i
        refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
        · change A.act R ((Fin.cons 1 (fun i => p.1.2 0 i.succ) : Fin (n + 1) → G.obj R) i) _ = _
          rw [h]
          exact p.2.1 0 i
        · change (Fin.cons 1 (fun i => p.1.2 0 i.succ) : Fin (n + 1) → G.obj R) j *
            ((Fin.cons 1 (fun i => p.1.2 0 i.succ) : Fin (n + 1) → G.obj R) i)⁻¹ = _
          rw [h]
          exact mul_inv_eq_of_eq_mul (p.2.2 0 i j).symm }
  have vertex {R : CommAlgCat.{u} k} (p q : ((actionNerve A).obj (op ⦋0⦌)).obj R)
      (h : p.1.1 0 = q.1.1 0) : p = q := by
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
    · rwa [Subsingleton.elim (α := Fin 1) i 0]
    · rw [Subsingleton.elim (α := Fin 1) i 0, Subsingleton.elim (α := Fin 1) j 0]
      exact (mul_eq_left.1 (p.2.2 0 0 0)).trans (mul_eq_left.1 (q.2.2 0 0 0)).symm
  refine ⟨fun n => NatIso.ofComponents (fun R => (e n R).toIso) fun {R S} f => ?_,
    fun n R y g => ⟨vertex _ _ rfl, fun i => vertex _ _ (act_one R _).symm⟩⟩
  refine ConcreteCategory.hom_ext _ _ fun x => (e n S).symm.injective ?_
  change (e n S).symm (e n S _) = _
  rw [Equiv.symm_apply_apply]
  refine Prod.ext (congrArg (A.space.map f) (act_one R x.1).symm) (funext fun i => ?_)
  change G.map f (x.2 i) = G.map f (x.2 i * 1⁻¹)
  rw [inv_one, mul_one]

variable (k) in
/-- D-modules on functors of points, with inverse images. -/
def crystals [Algebra ℚ k] : (CommAlgCat.{u} k ⥤ Type u)ᵒᵖ ⥤ SSet.{u + 1} where
  obj Y := (Prestack.QCoh (ofFunctor Y.unop).deRham : SSet.{u + 1})
  map f := dmodPullback (ofFunctorMap f.unop)
  map_id _ := Prestack.underlyingPullback_id _
  map_comp f g := Prestack.underlyingPullback_comp (deRhamMap (ofFunctorMap g.unop))
    (deRhamMap (ofFunctorMap f.unop))

/-- **The `n`-th level of the D-modules on `Y` with an action of `G` is `D(Gⁿ × Y)`.** -/
theorem nonempty_actedCrystals_iso [Algebra ℚ k] (n : ℕ) :
    Nonempty ((actedCrystals A).obj ⦋n⦌ ≅
      (Prestack.QCoh (ofFunctor (SatakeTheory.actedPowers A n)).deRham : SSet.{u + 1})) := by
  obtain ⟨θ, -⟩ := exists_actionNerve_iso A
  exact ⟨(crystals k).mapIso (θ n).op⟩

/-- For the trivial subgroup the cosets are the group, acting on itself. -/
theorem exists_iso_cosets_of_trivial (S : SubgroupFunctor G) (hS : ∀ R, S.carrier R = ⊥) :
    ∃ θ : (leftMultiplication G).space ≅ S.cosets.space, ∀ R g x,
      θ.hom.app R ((leftMultiplication G).act R g x) = S.cosets.act R g (θ.hom.app R x) := by
  have h (R : CommAlgCat.{u} k) : Function.Bijective
      (QuotientGroup.mk : G.obj R → G.obj R ⧸ S.carrier R) := by
    refine ⟨fun a b hab => ?_, QuotientGroup.mk_surjective⟩
    have := QuotientGroup.eq.1 hab
    rw [hS, Subgroup.mem_bot] at this
    exact inv_mul_eq_one.1 this
  exact ⟨NatIso.ofComponents (fun R => (Equiv.ofBijective _ (h R)).toIso) fun _ => rfl,
    fun _ _ _ => rfl⟩

end Actions

/-! ### The affine flag variety -/

section FlagVariety

open AlgebraicGeometry HopfAlgebra

section

variable {k H HB HN : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing HB]
  [HopfAlgebra k HB] [CommRing HN] [HopfAlgebra k HN]

/-- The points of the cosets of the Iwahori group are those of the affine flag variety. -/
theorem cosets_iwahori (q : H →ₐc[k] HB) (R : CommAlgCat.{u} k) :
    (iwahori k q).cosets.space.obj R = AffineFlag k H q R := rfl

end

variable {k H HB HN : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [CommRing HB] [HopfAlgebra k HB] [CommRing HN] [HopfAlgebra k HN] (q : H →ₐc[k] HB)

/-- **On the affine flag variety the D-modules that are equivariant for the Iwahori group are so for
its pro-unipotent radical**, the case of the unipotent radical `N` of `B`. -/
theorem iwahoriEquivariant_subset (r : HB →ₐc[k] HN) :
    AffineFlag.iwahoriEquivariant q q ⊆ AffineFlag.iwahoriEquivariant q (r.comp q) :=
  equivariantObjects_subset_comap ((iwahori k q).cosets.comap (iwahori k q).ι)
    (K' := (iwahori k (r.comp q)).toFunctor)
    { app := fun R => GrpCat.ofHom (Subgroup.inclusion (IwahoriGroupTests.iwahori_comp_le q r R)) }

/-- They are monodromic. -/
theorem iwahoriEquivariant_subset_monodromic :
    AffineFlag.iwahoriEquivariant q q ⊆ AffineFlag.iwahoriMonodromic q :=
  equivariantObjects_subset_monodromicObjects _

end FlagVariety

end ComplementaryLemmas.EquivariantCrystal.Sanity

end
