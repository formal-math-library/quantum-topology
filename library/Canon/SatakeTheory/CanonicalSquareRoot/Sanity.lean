import Canon.ClassicalLanglands.Curve.RiemannRoch
import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.PointTranslate
import Canon.Lemmas.ClassicalLanglands.Connection.DerivativeAlong
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.Curve.DifferentialsComparison
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Degree
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.SatakeTheory.CanonicalSquareRoot
import Canon.SatakeTheory.CanonicalSquareRoot

/-!
# Tests for square roots of the canonical bundle

* The line bundles of the square roots are the halves of the canonical class in the Picard group.
* Any two square roots differ by a line bundle with trivial square, and every such twist of a square
  root is one. A square root is isomorphic to its Serre dual.
* Square roots are the same as theta characteristics for the sheaf of differentials.
* A smooth projective connected curve of genus `g` over an algebraically closed field of
  characteristic zero has exactly `2 ^ (2g)` square roots up to isomorphism; each has degree
  `g - 1`. Two isomorphisms `L ⊗ L ≅ ω` differ by an automorphism of `L`.
* The projective line has one square root up to isomorphism, which has degree `-1`. It is neither
  the structure sheaf nor the canonical bundle.
-/

noncomputable section

universe w w' u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module
open AlgebraicGeometry.Scheme (canonicalBundle LineClass)
open ClassicalLanglands.CurveBridge

namespace SatakeTheory.CanonicalSquareRootTests

section General

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {f : X ⟶ Spec R} [SmoothOfRelativeDimension 1 f]

/-- The canonical bundle of a smooth curve with a square root is a line bundle. -/
theorem isInvertible_canonicalBundle (r : CanonicalSquareRoot f) :
    (canonicalBundle f).IsInvertible :=
  (r.lineBundle.2.tensorObj r.lineBundle.2).of_iso r.iso

/-- The line bundles of the square roots are the halves of the canonical class in the Picard
group. -/
theorem exists_lineBundle_eq_iff (hω : (canonicalBundle f).IsInvertible) (L : X.LineBundle) :
    (∃ r : CanonicalSquareRoot f, r.lineBundle = L) ↔
      LineClass.mk L.obj L.2 ^ 2 = LineClass.mk (canonicalBundle f) hω := by
  rw [pow_two, LineClass.mk_mul_mk, LineClass.mk_eq_mk_iff]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r.iso⟩
  · rintro ⟨e⟩
    exact ⟨⟨L, e⟩, rfl⟩

/-- The structure sheaf has the structure of a square root if and only if the canonical bundle is
trivial. -/
theorem exists_lineBundle_eq_trivial_iff :
    (∃ r : CanonicalSquareRoot f, r.lineBundle = .trivial X) ↔
      Nonempty (canonicalBundle f ≅ structureModule X) := by
  constructor
  · rintro ⟨⟨_, e⟩, rfl⟩
    exact ⟨e.symm ≪≫ tensorUnitIso _⟩
  · rintro ⟨e⟩
    exact ⟨⟨.trivial X, tensorUnitIso _ ≪≫ e.symm⟩, rfl⟩

/-- The twist of a square root by a line bundle `A` is one if and only if `A` is a square root of
the structure sheaf. -/
theorem exists_lineBundle_eq_tensorObj_iff (r : CanonicalSquareRoot f) (A : X.LineBundle) :
    (∃ r' : CanonicalSquareRoot f, r'.lineBundle = ⟨_, r.lineBundle.2.tensorObj A.2⟩) ↔
      Nonempty (tensorObj A.obj A.obj ≅ structureModule X) := by
  have hω := isInvertible_canonicalBundle r
  rw [exists_lineBundle_eq_iff hω, ← LineClass.mk_mul_mk r.lineBundle.2 A.2, mul_pow,
    (exists_lineBundle_eq_iff hω _).1 ⟨r, rfl⟩, mul_eq_left, pow_two, LineClass.mk_mul_mk]
  exact LineClass.mk_eq_one_iff

/-- Any two square roots differ by a square root of the structure sheaf. -/
theorem exists_tensorObj_iso (r r' : CanonicalSquareRoot f) :
    ∃ A : X.LineBundle, Nonempty (tensorObj A.obj A.obj ≅ structureModule X) ∧
      Nonempty (r'.lineBundle.obj ≅ tensorObj r.lineBundle.obj A.obj) := by
  have hω := isInvertible_canonicalBundle r
  obtain ⟨A, hA, e⟩ := LineClass.mk_surjective
    ((LineClass.mk _ r.lineBundle.2)⁻¹ * LineClass.mk _ r'.lineBundle.2)
  refine ⟨⟨A, hA⟩, LineClass.mk_eq_one_iff (hL := hA.tensorObj hA) |>.1 ?_,
    LineClass.mk_eq_mk_iff (hL := r'.lineBundle.2) (hM := r.lineBundle.2.tensorObj hA) |>.1 ?_⟩
  · rw [← LineClass.mk_mul_mk hA hA, ← pow_two, e, mul_pow, inv_pow,
      (exists_lineBundle_eq_iff hω _).1 ⟨r, rfl⟩, (exists_lineBundle_eq_iff hω _).1 ⟨r', rfl⟩,
      inv_mul_cancel]
  · rw [← LineClass.mk_mul_mk r.lineBundle.2 hA, e, mul_inv_cancel_left]

/-- The line bundle of a square root is isomorphic to its Serre dual. -/
theorem nonempty_dual_tensorObj_iso (r : CanonicalSquareRoot f) :
    Nonempty (tensorObj (dual r.lineBundle.obj) (canonicalBundle f) ≅ r.lineBundle.obj) := by
  have hω := isInvertible_canonicalBundle r
  rw [← LineClass.mk_eq_mk_iff (hL := r.lineBundle.2.dual.tensorObj hω) (hM := r.lineBundle.2),
    ← LineClass.mk_mul_mk r.lineBundle.2.dual hω, ← LineClass.inv_mk r.lineBundle.2,
    ← (exists_lineBundle_eq_iff hω _).1 ⟨r, rfl⟩, pow_two, inv_mul_cancel_left]

/-- Square roots are the theta characteristics of the sheaf of differentials. -/
theorem exists_equiv_thetaCharacteristic :
    ∃ e : CanonicalSquareRoot f ≃ Scheme.ThetaCharacteristic f,
      ∀ r, (e r).root = r.lineBundle.obj :=
  let i := Scheme.DifferentialsComparison.relativeDifferentialsIso f
  ⟨{  toFun r := ⟨r.lineBundle.obj, r.iso ≪≫ i.symm, r.lineBundle.2⟩
      invFun t := ⟨⟨t.root, t.isInvertible⟩, t.iso ≪≫ i⟩
      left_inv _ := congrArg (CanonicalSquareRoot.mk _) <| Iso.ext <|
        (Category.assoc _ _ _).trans ((congrArg _ i.inv_hom_id).trans (Category.comp_id _))
      right_inv _ := congrArg (Scheme.ThetaCharacteristic.mk _ · _) <| Iso.ext <|
        (Category.assoc _ _ _).trans ((congrArg _ i.hom_inv_id).trans (Category.comp_id _)) },
    fun _ => rfl⟩

local instance sectionsCommRing (U : (TopologicalSpace.Opens X)ᵒᵖ) :
    CommRing (X.ringCatSheaf.obj.obj U) :=
  inferInstanceAs (CommRing Γ(X, U.unop))

/-- The first exterior power of a module is the module. -/
theorem nonempty_det_one_iso (M : X.Modules) : Nonempty (det M 1 ≅ M) := by
  let e : _root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val 1 ≅ M.val :=
    _root_.PresheafOfModules.isoMk (fun U => ModuleCat.exteriorPower.iso₁ (M.val.obj U))
      fun U V i => ModuleCat.exteriorPower.hom_ext (M := M.val.obj U) <|
        ModuleCat.AlternatingMap.ext fun m => by
          refine (congrArg (ModuleCat.exteriorPower.iso₁ (M.val.obj V)).hom
            (_root_.PresheafOfModules.exteriorPower_map_ιMulti (R := X.presheaf) M.val 1 i m)).trans
              ?_
          refine (ModuleCat.exteriorPower.iso₁_hom_apply _).trans ?_
          exact (congrArg (M.val.map i) (ModuleCat.exteriorPower.iso₁_hom_apply m)).symm
  exact ⟨(_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso e ≪≫
    (asIso (_root_.PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app M⟩

end General

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsSmoothProjectiveCurve f]

/-- Two isomorphisms from the square of a line bundle to the canonical bundle differ by an
automorphism of the line bundle. -/
theorem exists_tensorMap_comp_eq (L : X.LineBundle)
    (a b : tensorObj L.obj L.obj ≅ canonicalBundle f) :
    ∃ i : L.obj ≅ L.obj, tensorMap i.hom i.hom ≫ a.hom = b.hom := by
  have := StatementNotions.isIntegral_of_curve f
  have hT := L.2.tensorObj L.2
  obtain ⟨c, hc⟩ := exists_eq_smul_of_linear (a := fun W => ((b.hom ≫ a.inv).app W).hom) hT
    (fun h s => res_app _ h s) fun W r s => Hom.app_smul _ r s
  have hφ : b.hom ≫ a.inv = scale (tensorObj L.obj L.obj) c := hom_ext _ _ fun U => by
    ext s
    exact hc U s
  obtain ⟨t, rfl⟩ := (bijective_appTop_of_universallyClosed f).2 c
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2 t
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_eq_mul_self t
  let ψ : k →+* Γ(X, ⊤) := f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hr : r ≠ 0 := by
    rintro rfl
    obtain ⟨U, hU, e, he⟩ := hT.exists_isGenerator (genericPoint X)
    have : Nonempty U := ⟨⟨_, hU⟩⟩
    have h0 : scale (tensorObj L.obj L.obj) 0 ≫ a.hom ≫ b.inv = 𝟙 _ := by
      rw [mul_zero, map_zero, map_zero] at hφ
      rw [← hφ, Category.assoc, a.inv_hom_id_assoc, b.hom_inv_id]
    have he0 : e = 0 := by
      have h1 := congrArg (fun φ : tensorObj L.obj L.obj ⟶ tensorObj L.obj L.obj => φ.app U e) h0
      exact h1.symm.trans ((congrArg ((a.hom ≫ b.inv).app U) ((scale_app _ _ e).trans
        ((congrArg (· • e) (map_zero _)).trans (zero_smul _ e)))).trans (map_zero _))
    exact one_ne_zero ((he U le_rfl).1 (a₁ := 1) (a₂ := 0) (by simp [he0]))
  refine ⟨scaleIso L.obj (ψ r) (ψ r⁻¹) (by rw [← map_mul, mul_inv_cancel₀ hr, map_one]), ?_⟩
  have h2 : tensorMap (scale L.obj (ψ r)) (scale L.obj (ψ r)) = b.hom ≫ a.inv := by
    rw [tensorMap_scale, ← map_mul, hφ]
    rfl
  exact (congrArg (· ≫ a.hom) h2).trans ((Category.assoc _ _ _).trans
    ((congrArg _ a.inv_hom_id).trans (Category.comp_id _)))

variable [CharZero k] [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]

/-- On a curve of genus `g` there are exactly `2 ^ (2g)` square roots up to isomorphism. -/
theorem exists_canonicalSquareRoots :
    ∃ r : Fin (2 ^ (2 * finrank k (cohomologyModule f (structureModule X) 1))) →
        CanonicalSquareRoot f,
      (∀ i j, Nonempty ((r i).lineBundle.obj ≅ (r j).lineBundle.obj) → i = j) ∧
        ∀ s : CanonicalSquareRoot f, ∃ i, ∃ e : s.lineBundle.obj ≅ (r i).lineBundle.obj,
          tensorMap e.hom e.hom ≫ (r i).iso.hom = s.iso.hom := by
  have := StatementNotions.isIntegral_of_curve f
  have := StatementNotions.isLocallyNoetherian_of_curve f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  obtain ⟨L, hL, hinj, hsurj⟩ := exists_thetaCharacteristics_cohomology f
  refine ⟨fun i => ⟨⟨L i, (hL i).1.isInvertible⟩, (hL i).2.some⟩, hinj, fun s => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := hsurj s.lineBundle.obj (isLocallyFreeOfRank_one_iff.2 s.lineBundle.2) ⟨s.iso⟩
  obtain ⟨j, hj⟩ := exists_tensorMap_comp_eq f s.lineBundle
    (tensorMapIso e e ≪≫ (hL i).2.some) s.iso
  refine ⟨i, j ≪≫ e, Eq.trans ?_ hj⟩
  rw [Iso.trans_hom, Iso.trans_hom, tensorMap_comp, tensorMapIso_hom, Category.assoc]

/-- A square root has as many global sections as classes of degree one. -/
theorem finrank_cohomology_zero_eq (r : CanonicalSquareRoot f) :
    finrank k (cohomologyModule f r.lineBundle.obj 0) =
      finrank k (cohomologyModule f r.lineBundle.obj 1) := by
  have := StatementNotions.isIntegral_of_curve f
  have := StatementNotions.isLocallyNoetherian_of_curve f
  obtain ⟨t, ht⟩ := exists_trace_isPerfPair_cup f
  obtain ⟨⟨B, hB, -⟩, -⟩ := ht 1 r.lineBundle.obj (isLocallyFreeOfRank_one_iff.2 r.lineBundle.2)
  obtain ⟨e⟩ := nonempty_dual_tensorObj_iso r
  have e' := ((cohomologyFunctor f 1).mapIso e).toLinearEquiv
  rw [(LinearMap.toPerfPair B).finrank_eq, Subspace.dual_finrank_eq]
  exact e'.finrank_eq

/-- A square root on a curve of genus `g` has degree `g - 1`. -/
theorem hasLineDegree (r : CanonicalSquareRoot f) :
    r.lineBundle.obj.HasLineDegree f
      (finrank k (cohomologyModule f (structureModule X) 1) - 1) := by
  have := StatementNotions.isIntegral_of_curve f
  have := StatementNotions.isLocallyNoetherian_of_curve f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  obtain ⟨e⟩ := nonempty_det_one_iso r.lineBundle.obj
  refine HasLineDegree.of_iso ⟨‹_›, ‹_›, r.lineBundle.2.of_iso e.symm, fun U s hs => ?_⟩ e
  have h1 := (chi_eq_sectionDegree_add f (isLocallyFreeOfRank_one_iff.2 r.lineBundle.2) s hs).2.2
  rw [finrank_cohomology_zero_eq f r] at h1
  push_cast at h1
  linarith

end Curve

section ProjectiveLine

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

attribute [local instance] projectiveLine.isSmoothProjectiveCurve_hom

/-- The canonical bundle of the projective line has a square root. -/
theorem nonempty_projectiveLine : Nonempty (CanonicalSquareRoot (projectiveLine k).hom) :=
  have ⟨θ, hθ, ⟨e⟩⟩ := projectiveLine.exists_squareRoot k
  ⟨⟨θ, hθ.isInvertible⟩, e⟩

variable {k} (r r' : CanonicalSquareRoot (projectiveLine k).hom)

/-- The square root on the projective line has degree `-1`. -/
theorem hasLineDegree_projectiveLine :
    r.lineBundle.obj.HasLineDegree (projectiveLine k).hom (-1) := by
  let _ := HasDerivedCategory.standard (projectiveLine k).left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  have : Subsingleton (cohomologyModule (projectiveLine k).hom
      (structureModule (projectiveLine k).left) 1) :=
    projectiveLine.subsingleton_cohomology_one_unit k
  have h := hasLineDegree _ r
  rwa [finrank_zero_of_subsingleton, Nat.cast_zero, zero_sub] at h

/-- The projective line has only one square root up to isomorphism. -/
theorem exists_iso_projectiveLine :
    ∃ e : r.lineBundle.obj ≅ r'.lineBundle.obj,
      tensorMap e.hom e.hom ≫ r'.iso.hom = r.iso.hom := by
  obtain ⟨e⟩ := projectiveLine_nonempty_iso k (isLocallyFreeOfRank_one_iff.2 r.lineBundle.2)
    (isLocallyFreeOfRank_one_iff.2 r'.lineBundle.2) r.iso r'.iso
  obtain ⟨j, hj⟩ := exists_tensorMap_comp_eq _ r.lineBundle (tensorMapIso e e ≪≫ r'.iso) r.iso
  refine ⟨j ≪≫ e, Eq.trans ?_ hj⟩
  rw [Iso.trans_hom, Iso.trans_hom, tensorMap_comp, tensorMapIso_hom, Category.assoc]

/-- The square root on the projective line is not the structure sheaf. -/
theorem isEmpty_iso_structureModule :
    IsEmpty (r.lineBundle.obj ≅ structureModule (projectiveLine k).left) :=
  projectiveLine.isEmpty_squareRoot_iso k r.iso

/-- The square root on the projective line is not the canonical bundle. -/
theorem isEmpty_iso_canonicalBundle :
    IsEmpty (r.lineBundle.obj ≅ canonicalBundle (projectiveLine k).hom) := by
  refine ⟨fun e => ?_⟩
  have hω := isInvertible_canonicalBundle r
  have h := (exists_lineBundle_eq_iff hω _).1 ⟨r, rfl⟩
  rw [← LineClass.mk_eq_mk_iff (hL := r.lineBundle.2) (hM := hω) |>.2 ⟨e⟩, pow_two, mul_eq_left,
    LineClass.mk_eq_one_iff] at h
  exact (isEmpty_iso_structureModule r).false h.some

end ProjectiveLine

end SatakeTheory.CanonicalSquareRootTests

end
