import Canon.Lemmas.DefectTQFT.Walls.RegularTwist
import Canon.Lemmas.DefectTQFT.Walls.SmallPointed
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.DrinfeldCenter.FactorizationPivotal
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Injective
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Realisation
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Realise
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.FPGauss.Center
import Canon.Lemmas.TensorCat.FPGauss.Deligne
import Canon.Lemmas.TensorCat.FPGauss.PositiveTwist
import Canon.Lemmas.TensorCat.SurfaceDefectModels
import Canon.Lemmas.TensorCat.SurfaceDefects.DualDefect
import Canon.Lemmas.TensorCat.SurfaceDefects.SignedUnit
import Canon.Lemmas.TensorCat.VecG.CentralCharge
import Canon.Lemmas.TensorCat.VecG.GaussIntegrals
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecGBimoduleEnd
import Canon.Lemmas.TensorCat.WittDimension
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.Lemmas.TensorCat.ZeroMonoidal
import Canon.TensorCat.DrinfeldCenter.Sanity
import Canon.TensorCat.FusionCenter.Sanity
import Canon.TensorCat.SurfaceDefects.Defect
import Canon.TensorCat.TC.Indecomposable.Sanity
import Canon.TensorCat.WittRelation.Sanity

/-!
# Tests for surface defects

* The transparent defect of a modular category; a defect twisted by a braided autoequivalence;
  for charge conjugation of `ℤ/3` the two are not equivalent.
* The line of a pair of objects is bilinear in morphisms, for the scalars of the category of lines.
* A defect makes the two categories Witt related, so none separates Fibonacci from vector spaces.
* The Gauss sum of the first category times that of the reversed second is positive, so no defect
  separates `ℤ/3` from its mirror image.
* The embedding of a category in its centre is not carried to the reversed one by the identity;
  functors to a centre that are carried to each other by the identity have isomorphic values.
* The regular bimodule category of a fusion category has a dual; for `ℤ/3` the dual twisted by
  charge conjugation has the same lines and is not dual to it.
* Being dual is invariant under equivalence of defects and of bimodule categories, and two duals of
  one bimodule category are equivalent.
* The duals of the regular bimodule category are the defects equivalent to the transparent one;
  a braided autoequivalence of the centre gives the dual of the bimodule categories that realise it.
* Vector spaces as a bimodule category from the `G`-graded vector spaces to the vector spaces have a
  dual, with the representations of `G` as lines.
* Only indecomposable bimodule categories have duals, so a sum of two and the zero one have none,
  and no defect borders the zero category.
-/

noncomputable section

namespace TensorCat.SurfaceDefectSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open Functor.LaxMonoidal DrinfeldCenter
open scoped TensorProduct

universe w v u u₁ u₂

/-- A defect precomposed with a braided autoequivalence in its first argument. -/
def twistFirst {k : Type w} [Field k] {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] {D : Type u₂} [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [BraidedCategory D] (S : SurfaceDefect.{w, v, u} k C D)
    (σ : C ⥤ C) [σ.Braided] [σ.Additive] [σ.Linear k] [σ.IsEquivalence] :
    SurfaceDefect.{w, v, u} k C D where
  wall := S.wall
  isFusion := S.isFusion
  functor := σ.prod (𝟭 D) ⋙ S.functor
  monoidal :=
    letI := S.monoidal
    inferInstanceAs (σ.prod (𝟭 D) ⋙ S.functor).Monoidal
  isDeligneProduct := by
    obtain ⟨p, l, hi, hT⟩ := S.isDeligneProduct
    exact ⟨p, l, hi, IsDeligneProduct.prod_comp k hT σ (𝟭 D)⟩
  isProdBraided := by
    intro X X' Y Y'
    have h := @SurfaceDefect.isProdBraided k _ _ _ _ _ _ _ _ _ _ _ _ _ S
      (σ.obj X) (σ.obj X') Y Y'
    have hσ := Functor.LaxBraided.braided (F := σ) X X'
    let T := S.functor
    change (μ T (σ.obj X, Y) (σ.obj X', Y') ≫ T.map (Prod.mkHom (μ σ X X') (𝟙 (Y ⊗ Y')))) ≫
        T.map (Prod.mkHom (σ.map (β_ X X').hom) (β_ Y' Y).inv) =
      (β_ (T.obj (σ.obj X, Y)) (T.obj (σ.obj X', Y'))).hom ≫
        μ T (σ.obj X', Y') (σ.obj X, Y) ≫ T.map (Prod.mkHom (μ σ X' X) (𝟙 (Y' ⊗ Y)))
    rw [Category.assoc, ← T.map_comp, ← reassoc_of% h, ← T.map_comp]
    exact congrArg (fun f => μ T (σ.obj X, Y) (σ.obj X', Y') ≫ T.map f)
      (Prod.ext hσ ((Category.id_comp _).trans (Category.comp_id _).symm))

section Transparent

variable {k : Type w} [Field k] [IsAlgClosed k] (C : FinTensorCat.{w, v, u} k)
  [IsFusion k C.carrier] [BraidedCategory C.carrier] [RightRigidCategory C.carrier]
  [PivotalCategoryB C.carrier] [IsSpherical C.carrier]

/-- The transparent defect: the category itself with `(x, y) ↦ x ⊗ y`. -/
def transparent (hC : IsModular k (pivotalTwist C.carrier pivotalIso pivotalIso_naturality)) :
    SurfaceDefect.{w, v, u} k C.carrier C.carrier where
  wall := C
  isFusion := inferInstance
  functor := (ofBraided C.carrier).prod (ofReverseBraided C.carrier) ⋙
    tensor (DrinfeldCenter C.carrier)
  isDeligneProduct := ⟨inferInstance, inferInstance, DrinfeldCenter.isInherited k C.carrier,
    isDeligneProduct_ofBraided_ofReverseBraided_of_pivotalTwist hC⟩
  isProdBraided := isProdBraided_ofBraided_ofReverseBraided

/-- The transparent defect twisted by a braided autoequivalence. -/
abbrev twisted (hC : IsModular k (pivotalTwist C.carrier pivotalIso pivotalIso_naturality))
    (σ : C.carrier ⥤ C.carrier) [σ.Braided] [σ.Additive] [σ.Linear k] [σ.IsEquivalence] :
    SurfaceDefect.{w, v, u} k C.carrier C.carrier :=
  twistFirst (transparent C hC) σ

/-- A twisted defect equivalent to the transparent one fixes every class of objects. -/
theorem iso_of_isEquivalent_twisted
    (hC : IsModular k (pivotalTwist C.carrier pivotalIso pivotalIso_naturality))
    (σ : C.carrier ⥤ C.carrier) [σ.Braided] [σ.Additive] [σ.Linear k] [σ.IsEquivalence]
    (h : (twisted C hC σ).IsEquivalent (transparent C hC)) (x : C.carrier) :
    Nonempty (σ.obj x ≅ x) := by
  obtain ⟨(E : C.carrier ⥤ C.carrier), _, _, -, -, e, -⟩ := h
  let i : ∀ a b : C.carrier, E.obj (σ.obj a ⊗ b) ≅ a ⊗ b := fun a b => e.app (a, b)
  let u : σ.obj (𝟙_ C.carrier) ≅ 𝟙_ C.carrier := (Functor.Monoidal.εIso σ).symm
  let j : ∀ y, E.obj y ≅ y := fun y =>
    E.mapIso ((λ_ y).symm ≪≫ whiskerRightIso u.symm y) ≪≫ i (𝟙_ C.carrier) y ≪≫ λ_ y
  exact ⟨(j (σ.obj x)).symm ≪≫ E.mapIso (ρ_ (σ.obj x)).symm ≪≫ i x (𝟙_ C.carrier) ≪≫ ρ_ x⟩

end Transparent

variable {k : Type w} [Field k]

/-- Every defect is equivalent to itself. -/
theorem isEquivalent_refl {C D : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] (S : SurfaceDefect.{w, v, u} k C D) :
    S.IsEquivalent S := by
  refine ⟨𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance,
    NatIso.ofComponents (fun x => Iso.refl _), { }, fun x U => ?_⟩
  change 𝟙 _ ▷ U ≫ _ = 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ U ◁ 𝟙 _
  simp

/-- Equivalence of defects can be inverted. -/
theorem isEquivalent_symm {C D : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] {S T : SurfaceDefect.{w, v, u} k C D}
    (h : S.IsEquivalent T) : T.IsEquivalent S :=
  h.symm

/-- Equivalences of defects compose. -/
theorem isEquivalent_trans {C D : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] {S T U : SurfaceDefect.{w, v, u} k C D}
    (h : S.IsEquivalent T) (h' : T.IsEquivalent U) : S.IsEquivalent U :=
  h.trans h'

/-- Carrying along a monoidal functor and then along another is carrying along the composite. -/
theorem isCarriedAlong_comp {X W W' W'' : Type u} [Category.{v} X] [MonoidalCategory X]
    [Category.{v} W] [MonoidalCategory W] [Category.{v} W'] [MonoidalCategory W']
    [Category.{v} W''] [MonoidalCategory W''] {F : X ⥤ DrinfeldCenter W} [F.Monoidal]
    {G : X ⥤ DrinfeldCenter W'} [G.Monoidal] {H : X ⥤ DrinfeldCenter W''} [H.Monoidal]
    {E : W ⥤ W'} [E.Monoidal] {E' : W' ⥤ W''} [E'.Monoidal]
    (h : IsCarriedAlong F E G) (h' : IsCarriedAlong G E' H) : IsCarriedAlong F (E ⋙ E') H :=
  h.trans h'

/-- The identity carries the functor constant at the unit to itself. -/
theorem isCarriedAlong_signedUnit :
    IsCarriedAlong (SurfaceDefectModels.signedUnit SurfaceDefectModels.carry) (𝟭 _)
      (SurfaceDefectModels.signedUnit SurfaceDefectModels.carry) :=
  IsCarriedAlong.refl _

/-- The identity does not carry the functor constant at the unit to the same functor with the
carry cocycle as tensorator: the isomorphism would be a square root of `-1` in `ℤ`. -/
theorem not_isCarriedAlong_signedUnit :
    ¬ IsCarriedAlong (SurfaceDefectModels.signedUnit SurfaceDefectModels.one) (𝟭 _)
      (SurfaceDefectModels.signedUnit SurfaceDefectModels.carry) := by
  rintro ⟨e, he, -⟩
  let g : Discrete SurfaceDefectModels.Two := ⟨Multiplicative.ofAdd 1⟩
  let o : Discrete SurfaceDefectModels.Two := ⟨1⟩
  have hu := he.unit
  have ht := he.tensor g g
  let a : ℤ := (e.hom.app g) (1 : ℤ)
  let b : ℤ := (e.hom.app o) (1 : ℤ)
  have hb : b = 1 := by
    have := congrArg (fun f => f.hom (1 : ℤ)) hu
    exact this
  have hab : b = -(a * a) := by
    have := congrArg (fun f => f.hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) ht
    have hμ : ∀ (c : SurfaceDefectModels.SignCocycle) (x y : Discrete SurfaceDefectModels.Two)
        (t : TensorProduct ℤ ℤ ℤ),
        (μ (SurfaceDefectModels.signedUnit c ⋙ DrinfeldCenter.forget (ModuleCat ℤ)) x y).hom t =
          (c.sign x.as y.as : ℤ) • TensorProduct.lid ℤ ℤ t := fun c x y t => by
      have h : μ (SurfaceDefectModels.signedUnit c ⋙ DrinfeldCenter.forget (ModuleCat ℤ)) x y =
          𝟙 (𝟙_ (ModuleCat ℤ) ⊗ 𝟙_ (ModuleCat ℤ)) ≫
            ((c.sign x.as y.as : ℤ) • (λ_ (𝟙_ (ModuleCat ℤ))).hom) :=
        (Functor.LaxMonoidal.comp_μ (SurfaceDefectModels.signedUnit c)
          (DrinfeldCenter.forget (ModuleCat ℤ)) x y).trans (congrArg₂ (· ≫ ·) rfl
            ((congrArg (DrinfeldCenter.forget (ModuleCat ℤ)).map
              (show μ (SurfaceDefectModels.signedUnit c) x y = (c.sign x.as y.as : ℤ) •
                  (λ_ (𝟙_ (DrinfeldCenter (ModuleCat ℤ)))).hom from rfl)).trans
              ((DrinfeldCenter.forget (ModuleCat ℤ)).map_zsmul.trans rfl)))
      rw [h, Category.id_comp]
      rfl
    change (e.hom.app (g ⊗ g)).hom ((μ (SurfaceDefectModels.signedUnit SurfaceDefectModels.one ⋙
        DrinfeldCenter.forget (ModuleCat ℤ)) g g).hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) =
      (μ (SurfaceDefectModels.signedUnit SurfaceDefectModels.carry ⋙
        DrinfeldCenter.forget (ModuleCat ℤ)) g g).hom
          ((e.hom.app g ⊗ₘ e.hom.app g).hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) at this
    have h₂ := (congrArg (fun t => (e.hom.app (g ⊗ g)).hom t)
      (hμ SurfaceDefectModels.one g g ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)))).symm.trans
        (this.trans (hμ SurfaceDefectModels.carry g g (a ⊗ₜ[ℤ] a)))
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul] at h₂
    have hgo : g ⊗ g = o := Discrete.ext (by decide)
    have hb' : ∀ z, z = o → (e.hom.app z).hom (1 : ℤ) = b := by
      rintro _ rfl
      rfl
    exact (hb' _ hgo).symm.trans (h₂.trans (neg_one_smul ℤ (a * a)))
  nlinarith [mul_self_nonneg a]

/-- The identity does not carry `x ↦ (x, c_{x,-})` to `x ↦ (x, c_{-,x}⁻¹)` unless the braiding
is symmetric. -/
theorem centralize_of_isCarriedAlong {W : Type u} [Category.{v} W] [MonoidalCategory W]
    [BraidedCategory W]
    (h : IsCarriedAlong (ofBraided W) (𝟭 W) (ofReverseBraided W)) (x U : W) :
    Centralize x U := by
  obtain ⟨e, -, hh⟩ := h
  have h' : e.hom.app x ▷ U ≫ (β_ U x).inv = 𝟙 _ ≫ (β_ x U).hom ≫ 𝟙 _ ≫ U ◁ e.hom.app x :=
    hh x U
  let g : x ⟶ x := e.hom.app x
  have h₂ : g ▷ U ≫ (β_ U x).inv = g ▷ U ≫ (β_ x U).hom :=
    h'.trans (((Category.id_comp _).trans (congrArg ((β_ x U).hom ≫ ·) (Category.id_comp _))).trans
      (BraidedCategory.braiding_naturality_left g U).symm)
  have : IsIso g := inferInstanceAs (IsIso (e.app x).hom)
  rw [cancel_epi] at h₂
  change (β_ x U).hom ≫ (β_ U x).hom = 𝟙 _
  rw [← h₂]
  exact Iso.inv_hom_id _

/-- If the identity carries `F` to `G`, then `F x` and `G x` are isomorphic in the centre: their
half-braidings agree at all objects of `W`. -/
theorem nonempty_iso_of_isCarriedAlong {X W : Type u} [Category.{v} X] [MonoidalCategory X]
    [Category.{v} W] [MonoidalCategory W] {F G : X ⥤ DrinfeldCenter W} [F.Monoidal] [G.Monoidal]
    (h : IsCarriedAlong F (𝟭 W) G) (x : X) : Nonempty (F.obj x ≅ G.obj x) := by
  obtain ⟨e, -, hh⟩ := h
  let f : F.obj x ⟶ G.obj x := homMk (e.hom.app x) fun U => by simpa using hh x U
  have : IsIso ((DrinfeldCenter.forget W).map f) := inferInstanceAs (IsIso (e.app x).hom)
  have := isIso_of_reflects_iso f (DrinfeldCenter.forget W)
  exact ⟨asIso f⟩

/-- The line of a pair of objects is bilinear in morphisms, for the scalars of the category of
lines. -/
theorem forget_map_smul {C D : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] (S : SurfaceDefect.{w, v, u} k C D) {x x' : C}
    {y y' : D} (f : x ⟶ x') (g : y ⟶ y') (z : k) :
    (DrinfeldCenter.forget S.wall.carrier).map (S.functor.map (Prod.mkHom (z • f) g)) =
        z • (DrinfeldCenter.forget S.wall.carrier).map (S.functor.map (Prod.mkHom f g)) ∧
      (DrinfeldCenter.forget S.wall.carrier).map (S.functor.map (Prod.mkHom f (z • g))) =
        z • (DrinfeldCenter.forget S.wall.carrier).map (S.functor.map (Prod.mkHom f g)) := by
  obtain ⟨p, l, hi, hT⟩ := S.isDeligneProduct
  obtain ⟨e, he⟩ := hT.exists_homEquiv x x' y y'
  rw [← he, ← he, ← he, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, hi.2]
  exact ⟨rfl, rfl⟩

/-- A defect makes the two categories Witt related. -/
theorem isWittRelated_of_surfaceDefect {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [IsFusion k C] [IsFusion k D] (hC : HasTrivialMugerCenter C)
    (hD : HasTrivialMugerCenter D) (S : SurfaceDefect.{w, v, v + 1} k C D) :
    IsWittRelated k C D := by
  obtain ⟨p, l, hi, hT⟩ := S.isDeligneProduct
  have := S.isFusion
  obtain ⟨rfl, hl⟩ := (DrinfeldCenterSanity.isInherited_iff_eq k S.wall.carrier p l).1 hi
  cases hl
  exact ⟨inferInstance, inferInstance, hC, hD, DrinfeldCenter S.wall.carrier, _, _, _, _, _,
    S.functor, S.monoidal, hT, S.isProdBraided,
    FusionCenterSanity.isFusionCenter_drinfeldCenter S.wall.carrier⟩

/-- No defect separates the Fibonacci category from vector spaces. -/
theorem isEmpty_surfaceDefect_fib_vec :
    IsEmpty (SurfaceDefect.{0, 0, 1} ℂ (FSymbol.Fibonacci.Fib FSymbol.Fibonacci.complexDatum)
      (FGModuleCat.{0} ℂ)) :=
  haveI : IsFusion ℂ (FSymbol.Fibonacci.Fib FSymbol.Fibonacci.complexDatum) :=
    FSymbol.Fibonacci.Fib.isFusion _
  haveI : IsFusion ℂ (FGModuleCat.{0} ℂ) := fgModuleCat_isFusion
  ⟨fun S => WittRelationSanity.not_isWittRelated_fib_vec
    (isWittRelated_of_surfaceDefect FSymbol.Fibonacci.Fib.hasTrivialMugerCenter
      (WittGroupSanity.hasTrivialMugerCenter_obj (WittGroupSanity.vec ℂ)) S)⟩

/-- The Gauss sum of `C` times that of `D` with the reversed braiding is a positive number, the
dimension of the category of lines. -/
theorem exists_fpGaussSum_mul_eq {C D : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
    [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D]
    [RightRigidCategory D] [IsFusion ℂ D] (S : SurfaceDefect.{0, v, v + 1} ℂ C D) :
    ∃ r : ℝ, 0 < r ∧ fpGaussSum C * (letI := reverseBraiding D; fpGaussSum D) = r := by
  obtain ⟨p, l, hi, hT⟩ := S.isDeligneProduct
  have := S.isFusion
  obtain ⟨rfl, hl⟩ := (DrinfeldCenterSanity.isInherited_iff_eq ℂ S.wall.carrier p l).1 hi
  cases hl
  let _ : RigidCategory S.wall.carrier := IsMultitensor.rigidCategory ℂ S.wall.carrier
  have hZ : IsFusion ℂ (DrinfeldCenter S.wall.carrier) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  let _ : RigidCategory (DrinfeldCenter S.wall.carrier) :=
    IsMultitensor.rigidCategory ℂ (DrinfeldCenter S.wall.carrier)
  obtain ⟨r, hr, e⟩ := isTotallyPositive_globalDim ℂ S.wall.carrier
    (globalDim ℂ S.wall.carrier) (minpoly.aeval ℚ _)
  refine ⟨r, hr, ?_⟩
  rw [← e, ← fpGaussSum_drinfeldCenter S.wall.carrier]
  have hb := S.isProdBraided
  let := reverseBraiding D
  exact (fpGaussSum_eq_mul_of_isDeligneProduct hT hb).symm

/-- The regular bimodule category of a small fusion category has a dual. -/
theorem exists_isDualOf_regular {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (A : FinTensorCat.{w, v, v} k) [IsFusion k A.carrier] :
    ∃ S : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter A.carrier),
      S.IsDualOf (FinBimodCat.regular A) :=
  haveI : IsSemisimple (FinBimodCat.regular A).carrier :=
    inferInstanceAs (IsSemisimple A.carrier)
  (IndecomposableBimoduleSanity.isIndecomposable_regular A).exists_isDualOf

/-- The dual of the regular bimodule category of `ℤ/3`, twisted by charge conjugation of the
centre, keeps its category of lines and is no longer dual to it. -/
theorem not_isDualOf_twistFirst_conjCentre
    (S : SurfaceDefect.{0, 0, 0} ℂ (DrinfeldCenter DefectTQFT.SmallPointed.three.carrier)
      (DrinfeldCenter DefectTQFT.SmallPointed.three.carrier))
    (hS : S.IsDualOf (FinBimodCat.regular DefectTQFT.SmallPointed.three)) :
    ¬ (twistFirst S DefectTQFT.SmallPointed.conjCentre).IsDualOf
      (FinBimodCat.regular DefectTQFT.SmallPointed.three) := fun hT =>
  (DefectTQFT.forget_iso_of_isDualOf_twist _ S _ hS hT DefectTQFT.SmallPointed.conjCentre
    (Functor.Monoidal.εIso DefectTQFT.SmallPointed.conjCentre).symm (𝟭 _)
    (fun _ _ => Iso.refl _) DefectTQFT.SmallPointed.charge).elim
      DefectTQFT.SmallPointed.isEmpty_forget_conjCentre_charge_iso.false

/-- Two defects with one category of lines, only the first dual to the regular bimodule
category: the trivialisation matters. -/
theorem exists_wall_eq_and_not_isDualOf :
    ∃ S T : SurfaceDefect.{0, 0, 0} ℂ (DrinfeldCenter DefectTQFT.SmallPointed.three.carrier)
      (DrinfeldCenter DefectTQFT.SmallPointed.three.carrier),
      S.IsDualOf (FinBimodCat.regular DefectTQFT.SmallPointed.three) ∧ T.wall = S.wall ∧
        ¬ T.IsDualOf (FinBimodCat.regular DefectTQFT.SmallPointed.three) := by
  obtain ⟨S, hS⟩ := exists_isDualOf_regular DefectTQFT.SmallPointed.three
  exact ⟨S, twistFirst S DefectTQFT.SmallPointed.conjCentre, hS, rfl,
    not_isDualOf_twistFirst_conjCentre S hS⟩

section Dual

variable {A B : FinTensorCat.{w, v, v} k}
  {S T : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier)}
  {M N : FinBimodCat k A B}

/-- A defect equivalent to a dual of `M` is a dual of `M`. -/
theorem isDualOf_of_isEquivalent (h : S.IsEquivalent T) (hT : T.IsDualOf M) : S.IsDualOf M := by
  obtain ⟨E, _, _, _, _, hc⟩ := h
  obtain ⟨E', _, _, _, _, hc'⟩ := hT
  exact ⟨E ⋙ E', inferInstance, inferInstance, Functor.isEquivalence_trans E E', inferInstance,
    hc.trans hc'⟩

/-- A dual of `M` is a dual of every bimodule category equivalent to `M`. -/
theorem isDualOf_of_isEquivalent_bimodule (h : M.IsEquivalent N) (hS : S.IsDualOf M) :
    S.IsDualOf N := by
  obtain ⟨E, _, _, _, _, hc⟩ := hS
  obtain ⟨G₀, hGm, ⟨hGa, hGl, -⟩, hGe, e, he, hec⟩ := h.oppositeEndBimodule
  let G : M.oppositeEndCat.carrier ⥤ N.oppositeEndCat.carrier := G₀
  let _ : G.Monoidal := hGm
  have : G.Additive := hGa
  have : G.Linear k := hGl
  have : G.IsEquivalence := hGe
  have hcG : IsCarriedAlong M.oppositeEndCentreFunctor G N.oppositeEndCentreFunctor :=
    ⟨e, he, hec⟩
  exact ⟨E ⋙ G, inferInstance, inferInstance, Functor.isEquivalence_trans E G, inferInstance,
    hc.trans hcG⟩

/-- Two duals of one bimodule category are equivalent defects. -/
theorem isEquivalent_of_isDualOf (hS : S.IsDualOf M) (hT : T.IsDualOf M) : S.IsEquivalent T := by
  obtain ⟨E, _, _, _, _, hc⟩ := hS
  obtain ⟨E', _, _, _, hl, hc'⟩ := hT
  let ε := E'.asEquivalence
  let _ : ε.functor.Monoidal := ‹E'.Monoidal›
  let _ := ε.inverseMonoidal
  have := isMonoidal_inverseMonoidal ε
  have : ε.functor.Additive := ‹E'.Additive›
  have : ε.functor.Linear k := hl
  have : ε.inverse.Additive := ε.inverse_additive
  have : ε.inverse.Linear k := ε.inverseLinear k
  exact ⟨E ⋙ ε.inverse, inferInstance, inferInstance, Functor.isEquivalence_trans E ε.inverse,
    inferInstance, hc.trans (hc'.inverse ε)⟩

end Dual

section Centre

open FurtherTheory FurtherTheory.CentreAutoequivalence

variable [IsAlgClosed k] [CharZero k] (A : FinTensorCat.{w, v, v} k) [IsFusion k A.carrier]

/-- The centre of a fusion category as a tensor category. -/
def centreCat : FinTensorCat.{w, v, v} k :=
  haveI h : IsFusion k (DrinfeldCenter A.carrier) := isFusion_of_isFusion_of_charZero k
  { carrier := DrinfeldCenter A.carrier
    isFiniteAbelian := IsMultifusion.toIsFiniteAbelian
    tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid k _ h.rigid
    rigid := h.rigid }

/-- The defect of a braided autoequivalence `α` of the centre: the lines are the objects of the
centre, and `(x, y)` goes to `x ⊗ α y`. -/
def centreTwisted (α : DrinfeldCenter A.carrier ⥤ DrinfeldCenter A.carrier) [α.Braided]
    [α.Additive] [α.Linear k] [α.IsEquivalence] :
    SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter A.carrier) where
  wall := centreCat A
  isFusion := isFusion_of_isFusion_of_charZero k
  functor := twistedSquare (DrinfeldCenter A.carrier) α
  monoidal := (inferInstance : (twistedSquare (DrinfeldCenter A.carrier) α).Monoidal)
  isDeligneProduct :=
    haveI : IsFusion k (DrinfeldCenter A.carrier) := isFusion_of_isFusion_of_charZero k
    letI := IsMultitensor.rigidCategory k A.carrier
    ⟨inferInstance, inferInstance, DrinfeldCenter.isInherited k _,
      (isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter
        (hasTrivialMugerCenter_of_isFusion k inferInstance)).prod_comp k (𝟭 _) α⟩
  isProdBraided := isProdBraided_twistedSquare α

/-- The transparent defect of the theory of the centre: its lines are the objects of the centre,
and `(x, y)` goes to `x ⊗ y`. -/
abbrev centreTransparent :
    SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter A.carrier) :=
  centreTwisted A (𝟭 _)

variable {A}

/-- If the bimodule endofunctors of `M` are the `z ⊙ₗ -` for central objects `z`, and `α y ⊙ₗ -`
is `- ⊙ᵣ y`, then the defect of `α` is the dual of `M`. -/
theorem isDualOf_centreTwisted {M : FinBimodCat k A A}
    (α : DrinfeldCenter A.carrier ⥤ DrinfeldCenter A.carrier) [α.Braided]
    [α.Additive] [α.Linear k] [α.IsEquivalence]
    (hM : (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).IsEquivalence)
    (φ : α ⋙ M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat ≅
      M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat)
    (_ : NatTrans.IsMonoidal φ.hom) : (centreTwisted A α).IsDualOf M := by
  let P := M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat
  have h := isCarriedAlong_of_centralize M.leftCentreFunctor M.rightCentreFunctor
    M.centralize_leftCentre_rightCentre α φ
  exact ⟨P, (inferInstance : P.Monoidal), inferInstanceAs P.Additive, hM,
    inferInstanceAs (P.Linear k), h⟩

omit [IsAlgClosed k] [CharZero k] [IsFusion k A.carrier] in
/-- The bimodule endofunctors of the regular bimodule category are the `z ⊗ -` for central
objects `z`. -/
theorem isEquivalence_leftCentreFunctor_regular :
    ((FinBimodCat.regular A).leftCentreFunctor ⋙
      DrinfeldCenter.forget (FinBimodCat.regular A).oppositeEndCat).IsEquivalence := by
  let P : DrinfeldCenter A.carrier ⥤
      BimoduleFunctor k A.carrier A.carrier A.carrier A.carrier :=
    (FinBimodCat.regular A).leftCentreFunctor ⋙
      DrinfeldCenter.forget (FinBimodCat.regular A).oppositeEndCat
  let e : P ⋙ RegularEnd.evalUnit ≅ 𝟭 _ := NatIso.ofComponents
    (fun z => RegularEnd.isoOfComm (ρ_ ((forget A.carrier).obj z)) fun U => by
      change (ρ_ ((forget A.carrier).obj z)).hom ▷ U ≫ (halfBraiding z U).hom =
        ((RegularEnd.rightIso (P.obj z) U).inv ≫ (RegularEnd.leftIso (P.obj z) U).hom) ≫
          U ◁ (ρ_ ((forget A.carrier).obj z)).hom
      rw [Category.assoc]
      refine (cancel_epi (RegularEnd.rightIso (P.obj z) U).hom).1
        (Eq.trans ?_ (Iso.hom_inv_id_assoc _ _).symm)
      rw [RegularEnd.rightIso_hom, RegularEnd.leftIso_hom]
      change ((forget A.carrier).obj z ◁ (λ_ U).inv ≫ (α_ _ _ _).inv) ≫ _ =
        ((forget A.carrier).obj z ◁ (ρ_ U).inv ≫ (α_ _ _ _).inv ≫
          (halfBraiding z U).hom ▷ 𝟙_ A.carrier ≫ (α_ _ _ _).hom) ≫ _
      simp only [Category.assoc]
      monoidal)
    (fun f => DrinfeldCenter.hom_ext (rightUnitor_naturality ((forget A.carrier).map f)))
  have : (P ⋙ RegularEnd.evalUnit).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right P RegularEnd.evalUnit

/-- The duals of the regular bimodule category are the defects equivalent to the transparent
one. -/
theorem isDualOf_regular_iff
    {S : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter A.carrier)} :
    S.IsDualOf (FinBimodCat.regular A) ↔ S.IsEquivalent (centreTransparent A) := by
  obtain ⟨θ, hθ⟩ := exists_turning_regular A
  have h : (centreTransparent A).IsDualOf (FinBimodCat.regular A) :=
    isDualOf_centreTwisted (𝟭 _) isEquivalence_leftCentreFunctor_regular θ hθ
  exact ⟨fun hS => isEquivalent_of_isDualOf hS h, fun hS => isDualOf_of_isEquivalent hS h⟩

end Centre

/-- If the bimodule endofunctors of `M` form a fusion category, then `M` is indecomposable: the unit
of a fusion category has no idempotent endomorphisms besides `0` and `1`. -/
theorem isIndecomposable_of_isEquivalence {A B : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
    {W : Type u₁} [Category.{u₂} W] [Preadditive W] [Linear k W] [MonoidalCategory W]
    [IsFusion k W] (E : W ⥤ M.oppositeEndCat) [E.Monoidal] [E.Additive] [E.IsEquivalence] :
    M.IsIndecomposable := by
  let i : E.obj (𝟙_ W) ≅ 𝟙_ M.oppositeEndCat := (Functor.Monoidal.εIso E).symm
  have h0 : ∃ m : M.carrier, ¬ IsZero m := by
    by_contra! h
    refine (@Simple.not_isZero _ _ _ _ (IsFusion.simple_unit k W))
      ((IsZero.iff_id_eq_zero _).2 (E.map_injective ?_))
    exact BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m =>
      (h ((E.obj (𝟙_ W)).toFunctor.obj m)).eq_of_src _ _))
  refine FinBimodCat.isIndecomposable_of_idem h0 fun η hη => ?_
  let t : 𝟙_ M.oppositeEndCat ⟶ 𝟙_ M.oppositeEndCat := η
  have htt : t ≫ t = t := BimoduleFunctor.hom_ext (NatTrans.ext (funext hη))
  obtain ⟨s, hs⟩ := E.map_surjective (i.hom ≫ t ≫ i.inv)
  have hss : s ≫ s = s := E.map_injective (by simp [hs, reassoc_of% htt])
  obtain ⟨c, hc⟩ := (IsFusion.unit_end (k := k) (C := W)).2 s
  have hcc : IsIdempotentElem c := (IsFusion.unit_end (k := k) (C := W)).1 (by
    rw [map_mul, hc]
    exact hss)
  have ht : t = i.inv ≫ E.map s ≫ i.hom := by simp [hs]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with rfl | rfl
  · rw [map_zero] at hc
    have h : t = 0 := by rw [ht, ← hc]; simp
    exact Or.inl fun m => congrArg (fun θ : 𝟙 M ⟶ 𝟙 M => θ.1.app m) h
  · rw [map_one] at hc
    have h : t = 𝟙 _ := by rw [ht, ← hc]; simp [End.one_def]
    exact Or.inr fun m => congrArg (fun θ : 𝟙 M ⟶ 𝟙 M => θ.1.app m) h

/-- Only indecomposable bimodule categories have duals. -/
theorem isIndecomposable_of_isDualOf {A B : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
    {S : SurfaceDefect.{w, v, u} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier)}
    (hS : S.IsDualOf M) : M.IsIndecomposable := by
  obtain ⟨E, _, _, _, _, -⟩ := hS
  have := S.isFusion
  exact isIndecomposable_of_isEquivalence E

/-- The sum of two copies of the vector spaces has no dual. -/
theorem not_isDualOf_pairModules
    (S : SurfaceDefect.{w, w, w + 1} k (DrinfeldCenter (FinTensorCat.vect k).carrier)
      (DrinfeldCenter (FinTensorCat.vect k).carrier)) :
    ¬ S.IsDualOf (FinBimodEndSanity.modules k (k × k)) := fun h =>
  IndecomposableBimoduleSanity.not_isIndecomposable_pairModules k (isIndecomposable_of_isDualOf h)

section Rep

open FurtherTheory

variable (G : Type) [Group G] [Finite G]

/-- The vector spaces as a bimodule category from the `G`-graded vector spaces to the vector
spaces, with objects and morphisms in one universe. -/
abbrev smallVect := smallBimodCat (VecG.forgetBimodule ℂ G)

/-- Representations of `G` as bimodule endofunctors of the vector spaces. -/
def repFunctor : FDRep ℂ G ⥤ (smallVect G).oppositeEndCat :=
  VecG.repBimodFunctor ℂ G ⋙ smallOppositeEnd (VecG.forgetBimodule ℂ G)

instance : (repFunctor G).Monoidal :=
  inferInstanceAs (VecG.repBimodFunctor ℂ G ⋙ smallOppositeEnd (VecG.forgetBimodule ℂ G)).Monoidal

instance : (repFunctor G).IsEquivalence :=
  inferInstanceAs
    (VecG.repBimodFunctor ℂ G ⋙ smallOppositeEnd (VecG.forgetBimodule ℂ G)).IsEquivalence

instance : (repFunctor G).Additive :=
  haveI : (VecG.repBimodFunctor ℂ G).Additive :=
    ⟨fun {_ _ f g} => BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m =>
      (MonoidalPreadditive.whiskerLeft_add (C := FGModuleCat.{0} ℂ) (X := m) f.hom g.hom)))⟩
  haveI : (smallOppositeEnd (VecG.forgetBimodule ℂ G)).Additive :=
    ⟨fun {_ _ _ _} => BimoduleFunctor.hom_ext rfl⟩
  inferInstanceAs
    (VecG.repBimodFunctor ℂ G ⋙ smallOppositeEnd (VecG.forgetBimodule ℂ G)).Additive

/-- The vector spaces as a bimodule category from the `G`-graded vector spaces to the vector
spaces have a dual, and its lines are the representations of `G`. -/
theorem isDualOf_smallVect :
    (∃ S : SurfaceDefect.{0, 1, 1} ℂ _ _, S.IsDualOf (smallVect G)) ∧
    ∀ S : SurfaceDefect.{0, 1, 1} ℂ _ _, S.IsDualOf (smallVect G) →
      ∃ F : FDRep ℂ G ⥤ S.wall.carrier, F.IsEquivalence ∧ Nonempty F.Monoidal := by
  constructor
  · have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
    have := fdRep_isFusion ℂ G
    have : IsFusion ℂ (FinTensorCat.vecG ℂ (1 : mulCocycles₃ G ℂˣ)).carrier := VecG.isFusion
    have : IsFusion ℂ (FinTensorCat.vect ℂ).carrier := fgModuleCat_isFusion
    have := CentreAutoequivalence.isFusion_smallTensorCat
      (C := FinTensorCat.vecG ℂ (1 : mulCocycles₃ G ℂˣ))
    have := CentreAutoequivalence.isFusion_smallTensorCat (C := FinTensorCat.vect ℂ)
    have : IsSemisimple (smallVect G).carrier :=
      haveI : IsSemisimple (VecG.forgetBimodule ℂ G).carrier :=
        (inferInstance : IsSemisimple (FinTensorCat.vect ℂ).carrier)
      IsSemisimple.of_isEquivalence (smallBimodUp (VecG.forgetBimodule ℂ G))
    exact (isIndecomposable_of_isEquivalence (repFunctor G)).exists_isDualOf
  · rintro S ⟨E, _, _, _, _, -⟩
    let _ : E.asEquivalence.functor.Monoidal := ‹E.Monoidal›
    let _ := E.asEquivalence.inverseMonoidal
    exact ⟨repFunctor G ⋙ E.asEquivalence.inverse, inferInstance, ⟨inferInstance⟩⟩

end Rep

/-- A bimodule category without nonzero objects has no dual. -/
theorem not_isDualOf_zero {A B : FinTensorCat.{w, v, u} k}
    (S : SurfaceDefect.{w, v, u} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier)) :
    ¬ S.IsDualOf (FinBimodCat.zero A B) := by
  rintro ⟨E, _, _, hE, -, -⟩
  have := S.isFusion
  refine (@Simple.not_isZero _ _ _ _ (IsFusion.simple_unit k S.wall.carrier))
    ((IsZero.iff_id_eq_zero _).2 (E.map_injective ?_))
  exact BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m =>
    (FinBimodCat.zero_isZero _).eq_of_tgt _ _))

/-- Equivalent defects: pairs with isomorphic lines for the first have them for the second. -/
theorem iso_of_isEquivalent {C D : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] (S T : SurfaceDefect.{w, v, u} k C D)
    (h : S.IsEquivalent T) (x y : C × D)
    (i : (DrinfeldCenter.forget S.wall.carrier).obj (S.functor.obj x) ≅
      (DrinfeldCenter.forget S.wall.carrier).obj (S.functor.obj y)) :
    Nonempty ((DrinfeldCenter.forget T.wall.carrier).obj (T.functor.obj x) ≅
      (DrinfeldCenter.forget T.wall.carrier).obj (T.functor.obj y)) := by
  obtain ⟨E, _, _, -, -, e, -⟩ := h
  exact ⟨(e.app x).symm ≪≫ E.mapIso i ≪≫ e.app y⟩

/-- No defect separates two copies of the zero category: the unit of a centre would be zero. -/
theorem isEmpty_surfaceDefect_zero :
    IsEmpty (SurfaceDefect.{w, v, u} k ZeroCat.{v, u} ZeroCat.{v, u}) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨p, l, hi, hT⟩ := S.isDeligneProduct
  have := S.isFusion
  let U := (𝟙_ ZeroCat.{v, u}, 𝟙_ ZeroCat.{v, u})
  obtain ⟨e, -⟩ := hT.exists_homEquiv U.1 U.1 U.2 U.2
  have : Subsingleton ((U.1 ⟶ U.1) ⊗[k] (U.2 ⟶ U.2)) :=
    subsingleton_of_forall_eq 0 fun x => by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
      | add a b ha hb => rw [ha, hb, add_zero]
  have : Subsingleton (S.functor.obj U ⟶ S.functor.obj U) := e.symm.injective.subsingleton
  have h : (0 : k) • 𝟙 (S.functor.obj U) = 𝟙 _ := Subsingleton.elim _ _
  have h' : 𝟙 ((DrinfeldCenter.forget S.wall.carrier).obj (S.functor.obj U)) = 0 := by
    rw [← (DrinfeldCenter.forget S.wall.carrier).map_id, ← h, hi.2, zero_smul]
  exact @Simple.not_isZero _ _ _ _ (IsFusion.simple_unit k S.wall.carrier)
    (((IsZero.iff_id_eq_zero _).2 h').of_iso ((DrinfeldCenter.forget S.wall.carrier).mapIso
      (Functor.Monoidal.εIso S.functor) ≪≫ Iso.refl _))

open SurfaceDefectModels

/-- The defect between the centres of vector spaces. -/
def vectDefect (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] :
    SurfaceDefect.{w, w, w + 1} k (DrinfeldCenter (FinTensorCat.vect k).carrier)
      (DrinfeldCenter (FinTensorCat.vect k).carrier) where
  wall := FinTensorCat.vect k
  isFusion := fgModuleCat_isFusion
  functor := vectPair k
  isDeligneProduct := ⟨inferInstance, inferInstance, DrinfeldCenter.isInherited k _,
    isDeligneProduct_vectPair k⟩
  isProdBraided := isProdBraided_vectPair k

/-- The transparent defect of `ℤ/3` with `c(x, y) = ω ^ (x y)`. -/
abbrev transparentThree : SurfaceDefect.{0, 0, 1} ℂ three.carrier three.carrier :=
  transparent three isModular_three

/-- The charge conjugation defect of `ℤ/3`. -/
abbrev conjThree : SurfaceDefect.{0, 0, 1} ℂ three.carrier three.carrier :=
  twisted three isModular_three conj

/-- The transparent and the charge conjugation defect are two inequivalent defects. -/
theorem not_isEquivalent_conj : ¬ conjThree.IsEquivalent transparentThree := fun h =>
  (iso_of_isEquivalent_twisted three isModular_three conj h gen).elim isEmpty_conj_gen_iso.false

/-- The Gauss sum of `ℤ/3`. -/
theorem fpGaussSum_three : fpGaussSum three.carrier = 1 + 2 * (VecG.cubeRootUnit : ℂ) ^ 2 := by
  refine (VecG.isPositiveTwist_twist VecG.cyclicThreeComplex).fpGaussSum_eq.trans ?_
  have h := VecG.sum_twist_inv_pairingScalar_cyclicThreeComplex 1
  rw [VecG.gaussSum_twist]
  simpa [VecG.pairingScalar_cyclicThreeComplex, VecG.cyclicThreeComplex_braid] using h

/-- No defect separates `ℤ/3` from its mirror image: the product of the Gauss sums is `-3`. -/
theorem isEmpty_surfaceDefect_three_reverse :
    IsEmpty (@SurfaceDefect.{0, 0, 1} ℂ _ three.carrier _ _ _ _ _ three.carrier _ _ _ _
      (reverseBraiding three.carrier)) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨r, hr, e⟩ := @exists_fpGaussSum_mul_eq three.carrier three.carrier _ _ _ _ _ _ _ _ _ _ _
    (reverseBraiding three.carrier) _ _ S
  have e' : fpGaussSum three.carrier * fpGaussSum three.carrier = r := e
  have h3 : (r : ℂ) = (-3 : ℝ) := by
    rw [← e', fpGaussSum_three]
    push_cast
    linear_combination (4 * (VecG.cubeRootUnit : ℂ) ^ 2 - 4 * (VecG.cubeRootUnit : ℂ) + 4) *
      VecG.one_add_cubeRootUnit_add_sq
  have := Complex.ofReal_injective h3
  linarith

end TensorCat.SurfaceDefectSanity

end
