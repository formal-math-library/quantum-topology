import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.UnorientedRealisation
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.WhiskerLeft
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The unoriented closed comparison is monoidal

On the endomorphisms of the empty object, with composition as tensor product, the comparison of
closed Moore bordisms with bordisms without orientation is monoidal: the composite of two curves
is their sum and the horizontal composite of 2-cells the sum of their classes.

## Main definitions

* `MooreBordism.unorientedEndComparison`: the comparison on endomorphisms of the unit, with its
  monoidal structure.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.MooreBordism

open SymmetricMonoidalBicategoryData

variable {ε : Type} [InvolutiveNeg ε]

/-- The curve of the identity of the empty object has no points. -/
instance isEmpty_curve_id :
    IsEmpty (MooreBordism.id (BordismPoints.empty : BordismPoints ε)).curve.carrier :=
  ⟨fun z ↦ ((MooreBordism.id (BordismPoints.empty : BordismPoints ε)).toSubmanifold.incl_mem z).2⟩

/-- The diffeomorphism between the empty manifold and the curve of the identity of the empty
object. -/
def unitDiffeomorph : (ClosedManifold.empty 1).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
    (MooreBordism.id (BordismPoints.empty : BordismPoints ε)).curve.carrier where
  toEquiv := @Equiv.equivOfIsEmpty (ClosedManifold.empty 1).carrier _ inferInstance isEmpty_curve_id
  contMDiff_toFun x := isEmptyElim (α := (ClosedManifold.empty 1).carrier) x
  contMDiff_invFun x := isEmpty_curve_id.elim x

/-- The empty manifold as the object of the identity of the empty object. -/
def unitUnorientedIso :
    𝟙_ (UnorientedBord 1) ≅
      (MooreBordism.id (BordismPoints.empty : BordismPoints ε)).toUnorientedObj :=
  UnorientedBord.isoOfDiffeomorph (X := 𝟙_ (UnorientedBord 1)) unitDiffeomorph

variable [Unique ε]

variable (ε) in
/-- The comparison with bordisms without orientation, on endomorphisms of the unit object. -/
abbrev unorientedEndComparison : ((unit : BordismPoints ε) ⟶ unit) ⥤ UnorientedBord 1 :=
  unorientedClosedComparison ε

instance : (unorientedEndComparison ε).Faithful where
  map_injective h := (unorientedClosedComparison ε).map_injective h

instance : (unorientedEndComparison ε).Full where
  map_surjective x := (unorientedClosedComparison ε).map_surjective x

/-- An identification of equal closed Moore bordisms goes to the cylinder of the map of the
curves which keeps the points. -/
theorem map_eqToHom_eq_ofDiffeomorph {M M' : MooreBordism (BordismPoints.empty (ε := ε))
      BordismPoints.empty} (h : M = M')
    (σ : M.curve.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.curve.carrier)
    (hσ : ∀ x, M'.toSubmanifold.incl (σ x) = M.toSubmanifold.incl x) :
    (unorientedClosedComparison ε).map (eqToHom h) = UnorientedBord.ofDiffeomorph σ := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact (UnorientedBord.ofDiffeomorph_eq_id (X := M.toUnorientedObj) fun x ↦
    M.toSubmanifold.incl_injective (hσ x)).symm

variable (ε) in
/-- The monoidal structure of the comparison on endomorphisms of the unit object. -/
def unorientedEndComparisonCore : (unorientedEndComparison ε).CoreMonoidal where
  εIso := unitUnorientedIso
  μIso M N := unorientedCompIso M N
  μIso_hom_natural_left {M M'} x N := by
    have h := TwoCell.toUnorientedBord_hcomp x (TwoCell.mk (TwoBordism.id N))
    rw [TwoCell.toUnorientedBord_mk_id] at h
    exact h
  μIso_hom_natural_right {M M'} N x := by
    have h := TwoCell.toUnorientedBord_hcomp (TwoCell.mk (TwoBordism.id N)) x
    rw [TwoCell.toUnorientedBord_mk_id] at h
    exact h
  associativity M N P := by
    let e₀ := ((M.compDiffeomorph N).sumCongr (Diffeomorph.refl (𝓡 1) P.curve.carrier ∞)).trans
      ((M.comp N).compDiffeomorph P)
    let e₁ := (Diffeomorph.sumAssoc (𝓡 1) M.curve.carrier ∞ N.curve.carrier P.curve.carrier).trans
      (((Diffeomorph.refl (𝓡 1) M.curve.carrier ∞).sumCongr (N.compDiffeomorph P)).trans
        (M.compDiffeomorph (N.comp P)))
    have hval : ∀ z, (M.comp (N.comp P)).toSubmanifold.incl (e₁ z) =
        ((M.comp N).comp P).toSubmanifold.incl (e₀ z) := by
      rintro ((x | x) | x)
      · exact (M.incl_compDiffeomorph_inl _ x).trans
          ((((M.comp N).incl_compDiffeomorph_inl P _).trans (M.incl_compDiffeomorph_inl N x)).symm)
      · refine (M.incl_compDiffeomorph_inr _ _).trans ?_
        refine Eq.trans ?_
          (((M.comp N).incl_compDiffeomorph_inl P _).trans (M.incl_compDiffeomorph_inr N x)).symm
        exact congrArg _ (N.incl_compDiffeomorph_inl P x)
      · refine (M.incl_compDiffeomorph_inr _ _).trans ?_
        refine Eq.trans ?_ ((M.comp N).incl_compDiffeomorph_inr P x).symm
        refine (congrArg _ (N.incl_compDiffeomorph_inr P x)).trans ?_
        exact Prod.ext (show _ + N.length + M.length = _ + (M.length + N.length) by ring) rfl
    show UnorientedBord.sumHom (UnorientedBord.ofDiffeomorph (M.compDiffeomorph N)) (𝟙 _) ≫
        UnorientedBord.ofDiffeomorph ((M.comp N).compDiffeomorph P) ≫
          (unorientedClosedComparison ε).map (eqToHom (MooreBordism.comp_assoc M N P)) =
      UnorientedBord.ofDiffeomorph (Diffeomorph.sumAssoc (𝓡 1) _ ∞ _ _) ≫
        UnorientedBord.sumHom (𝟙 _) (UnorientedBord.ofDiffeomorph (N.compDiffeomorph P)) ≫
          UnorientedBord.ofDiffeomorph (M.compDiffeomorph (N.comp P))
    have hid : ∀ X : UnorientedBord 1,
        𝟙 X = UnorientedBord.ofDiffeomorph (Diffeomorph.refl (𝓡 1) X.manifold.carrier ∞) :=
      fun X ↦ (UnorientedBord.ofDiffeomorph_eq_id fun _ ↦ rfl).symm
    rw [map_eqToHom_eq_ofDiffeomorph (MooreBordism.comp_assoc M N P) (e₀.symm.trans e₁)
      fun x ↦ by
        obtain ⟨z, rfl⟩ := e₀.surjective x
        show (M.comp (N.comp P)).toSubmanifold.incl (e₁ (e₀.symm (e₀ z))) = _
        rw [e₀.symm_apply_apply]
        exact hval z]
    rw [hid P.toUnorientedObj, hid M.toUnorientedObj, UnorientedBord.sumHom_ofDiffeomorph,
      UnorientedBord.sumHom_ofDiffeomorph]
    refine ((congrArg _ (UnorientedBord.ofDiffeomorph_comp _ _)).trans
      (UnorientedBord.ofDiffeomorph_comp _ _)).trans (Eq.trans ?_
        ((congrArg _ (UnorientedBord.ofDiffeomorph_comp _ _)).trans
          (UnorientedBord.ofDiffeomorph_comp _ _)).symm)
    exact UnorientedBord.ofDiffeomorph_congr fun z ↦ congrArg e₁ (e₀.symm_apply_apply z)
  left_unitality M := by
    let e := (Diffeomorph.sumComm (𝓡 1) (ClosedManifold.empty 1).carrier ∞ M.curve.carrier).trans
      (Diffeomorph.sumEmpty (𝓡 1) M.curve.carrier ∞)
    let f := (unitDiffeomorph.sumCongr (Diffeomorph.refl (𝓡 1) M.curve.carrier ∞)).trans
      ((MooreBordism.id (BordismPoints.empty : BordismPoints ε)).compDiffeomorph M)
    show UnorientedBord.ofDiffeomorph (X := 𝟙_ _ ⊗ M.toUnorientedObj) (Y := M.toUnorientedObj) e =
      UnorientedBord.sumHom (UnorientedBord.ofDiffeomorph (X := 𝟙_ _)
          (Y := (MooreBordism.id (BordismPoints.empty : BordismPoints ε)).toUnorientedObj)
          unitDiffeomorph)
          (𝟙 M.toUnorientedObj) ≫
        UnorientedBord.ofDiffeomorph
          ((MooreBordism.id (BordismPoints.empty : BordismPoints ε)).compDiffeomorph M) ≫
          (unorientedClosedComparison ε).map (eqToHom (MooreBordism.id_comp M))
    rw [← UnorientedBord.ofDiffeomorph_eq_id (X := M.toUnorientedObj)
        (φ := Diffeomorph.refl _ _ _) fun _ ↦ rfl,
      map_eqToHom_eq_ofDiffeomorph (MooreBordism.id_comp M) (f.symm.trans e) fun x ↦ by
        obtain ⟨z, rfl⟩ := f.surjective x
        show M.toSubmanifold.incl (e (f.symm (f z))) = _
        rw [f.symm_apply_apply]
        rcases z with z | z
        · exact isEmptyElim (α := (ClosedManifold.empty 1).carrier) z
        · refine Eq.trans ?_
            ((MooreBordism.id BordismPoints.empty).incl_compDiffeomorph_inr M z).symm
          exact Prod.ext (add_zero _).symm rfl]
    refine Eq.trans ?_ ((congrArg₂ CategoryStruct.comp (UnorientedBord.sumHom_ofDiffeomorph _ _)
      (UnorientedBord.ofDiffeomorph_comp _ _)).trans (UnorientedBord.ofDiffeomorph_comp _ _)).symm
    exact UnorientedBord.ofDiffeomorph_congr fun z ↦ (congrArg e (f.symm_apply_apply z)).symm
  right_unitality M := by
    let e := Diffeomorph.sumEmpty (M' := (ClosedManifold.empty 1).carrier) (𝓡 1) M.curve.carrier ∞
    let f := ((Diffeomorph.refl (𝓡 1) M.curve.carrier ∞).sumCongr unitDiffeomorph).trans
      (M.compDiffeomorph (MooreBordism.id (BordismPoints.empty : BordismPoints ε)))
    show UnorientedBord.ofDiffeomorph (X := M.toUnorientedObj ⊗ 𝟙_ _) (Y := M.toUnorientedObj) e =
      UnorientedBord.sumHom (𝟙 M.toUnorientedObj)
          (UnorientedBord.ofDiffeomorph (X := 𝟙_ _)
            (Y := (MooreBordism.id (BordismPoints.empty : BordismPoints ε)).toUnorientedObj)
            unitDiffeomorph) ≫
        UnorientedBord.ofDiffeomorph
          (M.compDiffeomorph (MooreBordism.id (BordismPoints.empty : BordismPoints ε))) ≫
          (unorientedClosedComparison ε).map (eqToHom (MooreBordism.comp_id M))
    rw [← UnorientedBord.ofDiffeomorph_eq_id (X := M.toUnorientedObj)
        (φ := Diffeomorph.refl _ _ _) fun _ ↦ rfl,
      map_eqToHom_eq_ofDiffeomorph (MooreBordism.comp_id M) (f.symm.trans e) fun x ↦ by
        obtain ⟨z, rfl⟩ := f.surjective x
        show M.toSubmanifold.incl (e (f.symm (f z))) = _
        rw [f.symm_apply_apply]
        rcases z with z | z
        · exact (M.incl_compDiffeomorph_inl _ z).symm
        · exact isEmptyElim (α := (ClosedManifold.empty 1).carrier) z]
    refine Eq.trans ?_ ((congrArg₂ CategoryStruct.comp (UnorientedBord.sumHom_ofDiffeomorph _ _)
      (UnorientedBord.ofDiffeomorph_comp _ _)).trans (UnorientedBord.ofDiffeomorph_comp _ _)).symm
    exact UnorientedBord.ofDiffeomorph_congr fun z ↦ (congrArg e (f.symm_apply_apply z)).symm

/-- The comparison on endomorphisms of the unit object is monoidal. -/
instance : (unorientedEndComparison ε).Monoidal :=
  (unorientedEndComparisonCore ε).toMonoidal

end Canon.MooreBordism
