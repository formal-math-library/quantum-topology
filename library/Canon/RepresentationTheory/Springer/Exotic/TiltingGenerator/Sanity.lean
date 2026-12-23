import Canon.RepresentationTheory.Springer.Exotic.TiltingGenerator
import Canon.CategoryTheory.Triangulated.FiberCofiber
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

universe u

open CategoryTheory Limits

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

/-- Coherent sheaves are quasi-coherent: `Coh(X) ⊆ qCoh(X)`. Catches `coherent` defined by a
property that does not imply quasi-coherence, or that forgets finite presentation.
Catalogue: rt-not-coh-contained-qcoh-rhom-y-shorthand-fiber-product-convention. -/
theorem coherent_isQuasicoherent {X : Scheme.{u}} [IsLocallyNoetherian X] (M : X.Modules)
    (hM : X.coherent M) : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) M := by
  have : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) M := hM
  obtain ⟨σ, -⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  exact σ.isQuasicoherent

/-- An object of `D^b(Coh(X))` has cohomology sheaves vanishing outside a finite range. Catches
`boundedDerivedCoh` without the boundedness condition (`D^-` or `D` with coherent cohomology). Catalogue: rt-not-coh-contained-qcoh-rhom-y-shorthand-fiber-product-convention. -/
theorem boundedDerivedCoh_isZero_homology {X : Scheme.{u}} [IsLocallyNoetherian X]
    (K : DerivedCategory X.Modules) (hK : X.boundedDerivedCoh K) :
    ∃ a b : ℤ, ∀ n, n < a ∨ b < n →
      IsZero ((DerivedCategory.homologyFunctor X.Modules n).obj K) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -⟩ := hK
  exact ⟨a, b, fun n hn =>
    hn.elim (fun h => (K.isGE_iff a).1 ha n h) (fun h => (K.isLE_iff b).1 hb n h)⟩

/-- Every cohomology sheaf of an object of `D^b(Coh(X))` is quasi-coherent. Catches
`boundedDerivedCoh` with no condition on the cohomology sheaves (`D^b(X.Modules)`) or with the
coherence condition on a wrong object.
Catalogue: rt-not-coh-contained-qcoh-rhom-y-shorthand-fiber-product-convention. -/
theorem boundedDerivedCoh_homology_isQuasicoherent {X : Scheme.{u}} [IsLocallyNoetherian X]
    (K : DerivedCategory X.Modules) (hK : X.boundedDerivedCoh K) (n : ℤ) :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf)
      ((DerivedCategory.homologyFunctor X.Modules n).obj K) :=
  coherent_isQuasicoherent _ (hK.2 n)

/-- `boundedDerivedCoh` is the existing `Scheme.boundedCoherent` of
`Canon.CategoryTheory.Triangulated.FiberCofiber` (`D^b_coh(𝒪_X-Mod)`), read with
`HasDerivedCategory.standard`: the two are the same property, by definition. Catches a
`boundedDerivedCoh` that drifts from the shared `D^b(Coh(X))`.
Catalogue: rt-not-coh-contained-qcoh-rhom-y-shorthand-fiber-product-convention. -/
theorem boundedDerivedCoh_iff_boundedCoherent {X : Scheme.{u}} [IsLocallyNoetherian X]
    (K : DerivedCategory X.Modules) : X.boundedDerivedCoh K ↔ X.boundedCoherent K :=
  Iff.rfl

end AlgebraicGeometry.Scheme

namespace ModuleCat

/-- An object of `D^b(Coh(A))` has cohomology vanishing outside a finite range. Catches
`ModuleCat.boundedCoherent` without the boundedness condition.
Catalogue: rt-def-tilting-generator. -/
theorem boundedCoherent_isZero_homology {A : Type u} [Ring A]
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : ModuleCat.boundedCoherent A K) :
    ∃ a b : ℤ, ∀ n, n < a ∨ b < n →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj K) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -⟩ := hK
  exact ⟨a, b, fun n hn =>
    hn.elim (fun h => (K.isGE_iff a).1 ha n h) (fun h => (K.isLE_iff b).1 hb n h)⟩

/-- Every cohomology module of an object of `D^b(Coh(A))` is finitely generated. Catches
`ModuleCat.boundedCoherent` that drops the finiteness of the cohomology (`D^b(Mod A)` in place of
`D^b(mod^fg A)`). Catalogue: rt-def-tilting-generator. -/
theorem boundedCoherent_homology_finite {A : Type u} [Ring A]
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : ModuleCat.boundedCoherent A K) (n : ℤ) :
    Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj K) := by
  have := hK.2 n
  infer_instance

end ModuleCat

namespace AlgebraicGeometry.Scheme

/-- Degenerate case: base change along the empty scheme is exact (`𝒪(V) = 0` is projective).
Catches `IsExactBaseChange` taking Tor of the wrong pair of modules, e.g. `𝒪(W)` with itself, or with the degree condition inverted (`i = 0` in place of `i > 0`).
Catalogue: rt-con-categories-bc-bc-exact-base-changes-g-schemes-s-s. -/
theorem isExactBaseChange_emptyTo {Y Z : Scheme.{u}} (π : Y ⟶ Z) :
    IsExactBaseChange (Scheme.emptyTo Z) π := by
  intro U V W hV hW i hi
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have hz : IsZero ((ModuleCat.restrictScalars ((Scheme.emptyTo Z).appLE U.1 V.1 hV).hom).obj
      (ModuleCat.of Γ(∅, V.1) Γ(∅, V.1))) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ (inferInstanceAs (Subsingleton Γ(∅, V.1)))
  have := hz.projective
  exact Functor.isZero_leftDerived_obj_projective_succ _ n _

/-- Characterisation (the flat case, in its projective form): base change along `s` is exact
when every `𝒪(V)` (`V ⊆ s⁻¹U` affine) is a projective `𝒪(U)`-module. Catches `IsExactBaseChange`
testing Tor of a module not coming from `S` or in degree `0`.
Catalogue: rt-con-categories-bc-bc-exact-base-changes-g-schemes-s-s. -/
theorem isExactBaseChange_of_projective {S Y Z : Scheme.{u}} (s : S ⟶ Z) (π : Y ⟶ Z)
    (h : ∀ (U : Z.affineOpens) (V : S.affineOpens) (hV : V.1 ≤ s ⁻¹ᵁ U.1),
      Projective ((ModuleCat.restrictScalars (s.appLE U.1 V.1 hV).hom).obj
        (ModuleCat.of Γ(S, V.1) Γ(S, V.1)))) :
    IsExactBaseChange s π := by
  intro U V W hV hW i hi
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have := h U V hV
  exact Functor.isZero_leftDerived_obj_projective_succ _ n _

/-- Members of `BC` are affine and Noetherian. Catches `exactBaseChanges` dropping the
affineness or the Noetherian hypothesis.
Catalogue: rt-con-categories-bc-bc-exact-base-changes-g-schemes-s-s. -/
theorem exactBaseChanges_isAffine_isNoetherian {Y Z : Scheme.{u}} (π : Y ⟶ Z) (S : Over Z)
    (hS : exactBaseChanges π S) : IsAffine S.left ∧ IsNoetherian S.left :=
  ⟨hS.1, hS.2.1⟩

/-- An affine Noetherian `Z`-scheme with exact base change lies in `BC`. Catches
`exactBaseChanges` with an extra condition beyond the source's three (or an altered one).
Catalogue: rt-con-categories-bc-bc-exact-base-changes-g-schemes-s-s. -/
theorem exactBaseChanges_of {Y Z : Scheme.{u}} (π : Y ⟶ Z) (S : Over Z) [IsAffine S.left]
    [IsNoetherian S.left] (h : IsExactBaseChange S.hom π) : exactBaseChanges π S :=
  ⟨inferInstance, inferInstance, h⟩

section TStructure

open ZeroObject

variable {Y : Scheme.{u}} [IsLocallyNoetherian Y] [Y.boundedDerivedCoh.IsTriangulated]

/-- The shift `[1]` is right t-exact for every t-structure, so it is braid positive. Catches
`IsBraidPositive` with the direction reversed (`σ α` reflecting `D^{≤0}`) or asking for left
t-exactness (`D^{≥0}`), both of which `[1]` fails.
Catalogue: rt-def-exotic-t-structure. -/
theorem isBraidPositive_shift_one
    (t : Triangulated.TStructure Y.boundedDerivedCoh.FullSubcategory) :
    IsBraidPositive (fun _ : Unit => shiftFunctor Y.boundedDerivedCoh.FullSubcategory (1 : ℤ))
      t := fun _ K hK =>
  t.le_monotone (show (-1 : ℤ) ≤ 0 by omega) _ (t.le_shift 0 1 (-1) (by omega) K hK)

/-- Degenerate case: the trivial action (all `σ α` the identity) is braid positive for every
t-structure. Catches `IsBraidPositive` asking for more than right t-exactness of each `σ α`
(e.g. t-exactness of a non-identity composite, or strict containment).
Catalogue: rt-def-exotic-t-structure. -/
theorem isBraidPositive_id (I : Type)
    (t : Triangulated.TStructure Y.boundedDerivedCoh.FullSubcategory) :
    IsBraidPositive (fun _ : I => 𝟭 Y.boundedDerivedCoh.FullSubcategory) t := fun _ _ h => h

/-- Non-instance: the empty pair of halves is not a t-structure on `D^b(Coh(Y))`, hence not an
exotic one. Catches a carrier for `t` that records only a predicate (no truncation triangles), for
which `⊥` would qualify. Catalogue: rt-def-exotic-t-structure. -/
theorem tStructure_le_zero_ne_bot
    (t : Triangulated.TStructure Y.boundedDerivedCoh.FullSubcategory) : t.le 0 ≠ ⊥ := by
  intro h
  obtain ⟨K, -, hK, -⟩ := t.exists_triangle_zero_one 0
  exact (h ▸ hK :)

/-- Non-instance: an object in both `D^{≤0}` and `D^{≥1}` of a t-structure is zero, so the full
pair `(⊤, ⊤)` is not a t-structure either. Catches a carrier for `t` that does not require
`Hom(D^{≤0}, D^{≥1}) = 0`. Catalogue: rt-def-exotic-t-structure. -/
theorem tStructure_isZero_of_le_zero_of_ge_one
    (t : Triangulated.TStructure Y.boundedDerivedCoh.FullSubcategory)
    (K : Y.boundedDerivedCoh.FullSubcategory) (h0 : t.le 0 K) (h1 : t.ge 1 K) : IsZero K := by
  rw [IsZero.iff_id_eq_zero]
  exact t.zero' _ h0 h1

end TStructure

section Pushforward

variable {Y S : Scheme.{u}} (f : Y ⟶ S) [((Modules.pushforward f).mapHomologicalComplex
  (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).HasRightDerivedFunctor
  (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))]

/-- Characterisation: `Rf_*` is a right derived functor of `f_*` on complexes. Catches an
underived `f_*` (applied to `H^0` and placed in degree `0`) or a left derived functor.
Catalogue: rt-def-exotic-t-structure. -/
theorem derivedPushforward_isRightDerivedFunctor :
    ∃ α : (Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ f.derivedPushforward,
      f.derivedPushforward.IsRightDerivedFunctor α
        (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
  ⟨Functor.totalRightDerivedUnit _ DerivedCategory.Q _, by
    unfold Hom.derivedPushforward; infer_instance⟩

variable [IsLocallyNoetherian Y] [Y.boundedDerivedCoh.IsTriangulated] {I : Type*}
  {σ : I → Y.boundedDerivedCoh.FullSubcategory ⥤ Y.boundedDerivedCoh.FullSubcategory}
  {t : Triangulated.TStructure Y.boundedDerivedCoh.FullSubcategory}

/-- For an exotic t-structure, `Rf_*` of an object of `D^{≤0}` has no cohomology in degrees
`> 0`. Catches `IsExoticTStructure` asking `Rf_*` to be left t-exact on `D^{≤0}` (`IsGE` in place
of `IsLE`). Catalogue: rt-def-exotic-t-structure. -/
theorem IsExoticTStructure.isZero_homology (h : IsExoticTStructure f σ t)
    (K : Y.boundedDerivedCoh.FullSubcategory) (hK : t.le 0 K) (i : ℤ) (hi : 0 < i) :
    IsZero ((DerivedCategory.homologyFunctor S.Modules i).obj (f.derivedPushforward.obj K.obj)) :=
  ((f.derivedPushforward.obj K.obj).isLE_iff 0).1 (h.2.1 K hK) i hi

/-- For an exotic t-structure, `Rf_*` of an object of `D^{≥0}` has no cohomology in degrees
`< 0`. Catches `IsExoticTStructure` that asks only right t-exactness of `Rf_*` (the `D^{≥0}` half
dropped or swapped). Catalogue: rt-def-exotic-t-structure. -/
theorem IsExoticTStructure.isZero_homology_of_ge (h : IsExoticTStructure f σ t)
    (K : Y.boundedDerivedCoh.FullSubcategory) (hK : t.ge 0 K) (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.homologyFunctor S.Modules i).obj (f.derivedPushforward.obj K.obj)) :=
  ((f.derivedPushforward.obj K.obj).isGE_iff 0).1 (h.2.2 K hK) i hi

/-- An exotic t-structure is braid positive. Catches `IsExoticTStructure` that forgets the braid
positivity clause (only t-exactness of `Rf_*`). Catalogue: rt-def-exotic-t-structure. -/
theorem IsExoticTStructure.isBraidPositive (h : IsExoticTStructure f σ t) :
    IsBraidPositive σ t :=
  h.1

end Pushforward

section Pullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [((Modules.pullback f).mapHomologicalComplex
  (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).HasLeftDerivedFunctor
  (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))]

/-- Characterisation: `Lf^*` is a left derived functor of `f^*` on complexes, through
`totalLeftDerivedCounit`. Catches an underived `f^*` (applied to `H^0` and placed in degree `0`) or a right derived functor. Catalogue: rt-not-base-change-notation-g-s-n-s-e-s-e-s. -/
theorem derivedPullback_isLeftDerivedFunctor :
    ∃ α : DerivedCategory.Q ⋙ f.derivedPullback ⟶
        (Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q,
      f.derivedPullback.IsLeftDerivedFunctor α
        (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
  ⟨Functor.totalLeftDerivedCounit _ DerivedCategory.Q _, by
    unfold Hom.derivedPullback; infer_instance⟩

end Pullback

/-- The derived pull-back along the identity is the identity: `L(𝟙_X)^* K ≅ K` for every
`K ∈ D(X)`. The functor `𝟙^*` on complexes already inverts quasi-isomorphisms (it is isomorphic
to the identity through `Modules.pullbackId`), so its total left derived counit is an isomorphism
(`Functor.isIso_of_isLeftDerivedFunctor_of_inverts`). Catches an underived pull-back (`f^*` of
`H^0` placed in degree `0`), which sends `K` with `H^1 K ≠ 0` to an object with `H^1 = 0`.
Catalogue: rt-not-base-change-notation-g-s-n-s-e-s-e-s. -/
theorem derivedPullback_id_obj {X : Scheme.{u}}
    [((Modules.pullback (𝟙 X)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))]
    (K : DerivedCategory X.Modules) : Nonempty ((Hom.derivedPullback (𝟙 X)).obj K ≅ K) := by
  let e := NatIso.mapHomologicalComplex (Modules.pullbackId X) (ComplexShape.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso _ _
  have hF : (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)).IsInvertedBy
      ((Modules.pullback (𝟙 X)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) :=
    (MorphismProperty.IsInvertedBy.iff_of_iso _
      (Functor.isoWhiskerRight e DerivedCategory.Q)).2 (Localization.inverts DerivedCategory.Q _)
  have : IsIso (Functor.totalLeftDerivedCounit
      ((Modules.pullback (𝟙 X)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))) :=
    Functor.isIso_of_isLeftDerivedFunctor_of_inverts _ _ hF
  let L := DerivedCategory.Q.objPreimage K
  exact ⟨(Hom.derivedPullback (𝟙 X)).mapIso (DerivedCategory.Q.objObjPreimageIso K).symm ≪≫
    (asIso (Functor.totalLeftDerivedCounit
      ((Modules.pullback (𝟙 X)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)))).app L ≪≫
    DerivedCategory.Q.mapIso (e.app L) ≪≫ DerivedCategory.Q.objObjPreimageIso K⟩

namespace Modules

variable {X : Scheme.{u}} (E : X.Modules) [(homComplex E).HasRightDerivedFunctor
  (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))]

/-- Characterisation: `RHom(E, -)` is a right derived functor of `Hom(E, -)` on complexes.
Catches a degree shift in `homComplex` and an underived `RHom` (`Hom(E, H^0 -)` in degree
`0`). Catalogue: rt-def-tilting-generator. -/
theorem rHom_isRightDerivedFunctor :
    ∃ α : (preadditiveCoyonedaObj E).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ E.rHom,
      E.rHom.IsRightDerivedFunctor α
        (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  ⟨(homComplex E).totalRightDerivedUnit DerivedCategory.Q _, by
    unfold rHom; infer_instance⟩

variable [IsLocallyNoetherian X] {E}

/-- A tilting generator generates: an object of `D^b(Coh(X))` with `RHom(E, K) = 0` is zero.
This rules out a definition of `IsTiltingGenerator` that omits faithfulness.
Catalogue: rt-def-tilting-generator. -/
theorem IsTiltingGenerator.isZero_of_isZero_rHom (hE : E.IsTiltingGenerator)
    (K : DerivedCategory X.Modules) (hK : X.boundedDerivedCoh K) (h : IsZero (E.rHom.obj K)) :
    IsZero K := by
  have := hE.faithful
  let K' : X.boundedDerivedCoh.FullSubcategory := ⟨K, hK⟩
  have h1 : (𝟙 K' : K' ⟶ K') = X.boundedDerivedCoh.fullyFaithfulι.preimage 0 :=
    (X.boundedDerivedCoh.ι ⋙ E.rHom).map_injective (h.eq_of_src _ _)
  rw [IsZero.iff_id_eq_zero]
  simpa using congrArg X.boundedDerivedCoh.ι.map h1

/-- `RHom(E, -)` reflects isomorphisms between objects of `D^b(Coh(X))`. Catches
`IsTiltingGenerator` without full faithfulness. Catalogue: rt-def-tilting-generator. -/
theorem IsTiltingGenerator.nonempty_iso (hE : E.IsTiltingGenerator)
    (K L : DerivedCategory X.Modules) (hK : X.boundedDerivedCoh K) (hL : X.boundedDerivedCoh L)
    (e : E.rHom.obj K ≅ E.rHom.obj L) : Nonempty (K ≅ L) := by
  have := hE.full
  have := hE.faithful
  exact ⟨X.boundedDerivedCoh.ι.mapIso
    ((Functor.FullyFaithful.ofFullyFaithful (X.boundedDerivedCoh.ι ⋙ E.rHom)).preimageIso
      (X := ⟨K, hK⟩) (Y := ⟨L, hL⟩) e)⟩

/-- `T_E^{≤n}`: `RHom(E, K)` has no cohomology in degrees `> n`. Catches `tiltingLE` with the
halves swapped (`IsGE`). Catalogue: rt-def-e-t-structure-t-e-locally-free-t-structures. -/
theorem tiltingLE_isZero_homology (n : ℤ) (K : DerivedCategory X.Modules)
    (hK : E.tiltingLE n K) (i : ℤ) (hi : n < i) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj (E.rHom.obj K)) :=
  ((E.rHom.obj K).isLE_iff n).1 hK.2 i hi

/-- `T_E^{≥n}`: `RHom(E, K)` has no cohomology in degrees `< n`. Catches `tiltingGE` with the
halves swapped (`IsLE`). Catalogue: rt-def-e-t-structure-t-e-locally-free-t-structures. -/
theorem tiltingGE_isZero_homology (n : ℤ) (K : DerivedCategory X.Modules)
    (hK : E.tiltingGE n K) (i : ℤ) (hi : i < n) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj (E.rHom.obj K)) :=
  ((E.rHom.obj K).isGE_iff n).1 hK.2 i hi

/-- `T_E^{≤n} ⊆ T_E^{≤n+1}` (lower halves increase with `n`). Catches `tiltingLE` indexed in the
wrong direction (`IsGE` or `IsLE (-n)`).
Catalogue: rt-def-e-t-structure-t-e-locally-free-t-structures. -/
theorem tiltingLE_succ (n : ℤ) (K : DerivedCategory X.Modules) (hK : E.tiltingLE n K) :
    E.tiltingLE (n + 1) K := by
  have := hK.2
  exact ⟨hK.1, DerivedCategory.TStructure.t.isLE_of_le _ n (n + 1) (by omega)⟩

/-- For an exotic tilting generator, `RHom(E, σ_α K)` has no cohomology in degrees `> 0` when
`K ∈ T_E^{≤0}`. Catches `IsExoticTiltingGenerator` imposing braid positivity on the upper halves
`T_E^{≥0}`. Catalogue: rt-def-exotic-tilting-generator. -/
theorem IsExoticTiltingGenerator.isZero_homology {I : Type*}
    {σ : I → DerivedCategory X.Modules ⥤ DerivedCategory X.Modules}
    (h : E.IsExoticTiltingGenerator σ) (α : I) (K : DerivedCategory X.Modules)
    (hK : E.tiltingLE 0 K) (i : ℤ) (hi : 0 < i) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj (E.rHom.obj ((σ α).obj K))) :=
  tiltingLE_isZero_homology 0 _ (h.2 α K hK) i hi

/-- An exotic tilting generator is a tilting generator. Catches `IsExoticTiltingGenerator` that
keeps only the braid-positivity clause. Catalogue: rt-def-exotic-tilting-generator. -/
theorem IsExoticTiltingGenerator.isTiltingGenerator {I : Type*}
    {σ : I → DerivedCategory X.Modules ⥤ DerivedCategory X.Modules}
    (h : E.IsExoticTiltingGenerator σ) : E.IsTiltingGenerator :=
  h.1

/-- Degenerate case: for the trivial action (every `σ α` the identity) an exotic tilting generator
is exactly a tilting generator. This rules out a definition of `IsExoticTiltingGenerator` with
conditions beyond those that become vacuous for the trivial action.
Catalogue: rt-def-exotic-tilting-generator. -/
theorem isExoticTiltingGenerator_id_iff (I : Type*) :
    E.IsExoticTiltingGenerator (fun _ : I => 𝟭 (DerivedCategory X.Modules)) ↔
      E.IsTiltingGenerator :=
  ⟨And.left, fun h => ⟨h, fun _ _ hK => hK⟩⟩

end Modules

/-- `T_E` for a locally free tilting generator `E` is a locally free t-structure. Catches
`IsLocallyFreeTStructure` with a condition beyond the source's (tilting, vector bundle, halves
`T_E`). Catalogue: rt-def-e-t-structure-t-e-locally-free-t-structures. -/
theorem isLocallyFreeTStructure_of {X : Scheme.{u}} [IsLocallyNoetherian X] (E : X.Modules)
    [(Modules.homComplex E).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))]
    (hE : E.IsTiltingGenerator) (hl : SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) E) :
    X.IsLocallyFreeTStructure E.tiltingLE E.tiltingGE :=
  ⟨E, inferInstance, hE, hl, rfl, rfl⟩

/-- A locally free t-structure is `T_E` for a vector bundle `E` (coherent and locally free).
Catches `IsLocallyFreeTStructure` dropping the local freeness of `E` or the tilting clause.
Catalogue: rt-def-e-t-structure-t-e-locally-free-t-structures. -/
theorem IsLocallyFreeTStructure.exists_vectorBundle {X : Scheme.{u}} [IsLocallyNoetherian X]
    {le ge : ℤ → ObjectProperty (DerivedCategory X.Modules)}
    (h : X.IsLocallyFreeTStructure le ge) :
    ∃ (E : X.Modules) (_ : (Modules.homComplex E).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))),
      X.coherent E ∧ SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) E ∧
        E.tiltingLE = le ∧ E.tiltingGE = ge := by
  obtain ⟨E, _, hE, hl, h1, h2⟩ := h
  exact ⟨E, inferInstance, hE.coherent, hl, h1, h2⟩

/-- Degenerate case: restricting to the empty scheme kills `A⁰`, since `End(E|_∅)ᵐᵒᵖ` is the zero
ring. Catches `noncommutativeSpringerResolution` that forgets the restriction to `Ñ` (`(End E)ᵐᵒᵖ`). Catalogue: rt-def-noncommutative-springer-resolution. -/
theorem subsingleton_noncommutativeSpringerResolution_emptyTo {Y : Scheme.{u}} (E : Y.Modules) :
    Subsingleton (E.noncommutativeSpringerResolution (Scheme.emptyTo Y)) := by
  have : Subsingleton (End ((Modules.pullback (Scheme.emptyTo Y)).obj E)) := by
    refine ⟨fun f g => Modules.hom_ext f g fun U => ?_⟩
    have : Subsingleton Γ((Modules.pullback (Scheme.emptyTo Y)).obj E, U) :=
      Module.subsingleton Γ(∅, U) _
    ext x
    exact Subsingleton.elim _ _
  infer_instance

/-- Degenerate case: restriction along the identity gives the noncommutative Grothendieck
resolution, `A⁰ ≃* A = (End E)ᵐᵒᵖ`. Catches a dropped opposite (`End(E|_Ñ)`).
Catalogue: rt-def-noncommutative-springer-resolution. -/
theorem nonempty_noncommutativeSpringerResolution_id {Y : Scheme.{u}} (E : Y.Modules) :
    Nonempty (E.noncommutativeSpringerResolution (𝟙 Y) ≃* (End E)ᵐᵒᵖ) :=
  ⟨MulEquiv.op ((Modules.pullbackId (X := Y)).app E).conj⟩

/-- The `Γ(Z, ⊤)`-algebra structure of `A⁰ = End(E|_Z)ᵐᵒᵖ` (the `𝒪(N)`-algebra structure for
`Z = Ñ`): a global function `r` acts on the sections over `U` by its restriction `r|_U`. Catches an
`A⁰` whose algebra structure is not the one of `globalSMul` on `E|_Z`.
Catalogue: rt-def-noncommutative-springer-resolution. -/
theorem noncommutativeSpringerResolution_algebraMap_app {X Z : Scheme.{u}} (E : X.Modules)
    (i : Z ⟶ X) (r : Γ(Z, ⊤)) (U : Z.Opens) (x : Γ((Modules.pullback i).obj E, U)) :
    (algebraMap Γ(Z, ⊤) (E.noncommutativeSpringerResolution i) r).unop.app U x =
      (Z.presheaf.map (homOfLE le_top).op r : Γ(Z, U)) • x :=
  rfl

/-- Global functions are central in `A⁰ = End(E|_Z)ᵐᵒᵖ` (it is an `𝒪(N)`-algebra). Catches an `A⁰`
carrying no `Γ(Z, ⊤)`-algebra structure (e.g. `(End E)ᵐᵒᵖ` is a `Γ(X, ⊤)`-algebra, not a
`Γ(Z, ⊤)`-algebra). Catalogue: rt-def-noncommutative-springer-resolution. -/
theorem noncommutativeSpringerResolution_algebraMap_mul_comm {X Z : Scheme.{u}}
    (E : X.Modules) (i : Z ⟶ X) (r : Γ(Z, ⊤)) (φ : E.noncommutativeSpringerResolution i) :
    algebraMap Γ(Z, ⊤) _ r * φ = φ * algebraMap Γ(Z, ⊤) _ r :=
  Algebra.commutes r φ

section Empty

open ZeroObject

/-- A functor into a category all of whose objects are zero has a right derived functor
(the constant functor at `0` is a left Kan extension along any localisation). -/
theorem hasRightDerivedFunctor_of_isZero {C H : Type*} [Category C] [Category H]
    [HasZeroObject H] (h : ∀ A : H, IsZero A) (F : C ⥤ H) (W : MorphismProperty C)
    [W.HasLocalization] : F.HasRightDerivedFunctor W := by
  let e : Functor.LeftExtension W.Q F :=
    Functor.LeftExtension.mk ((Functor.const _).obj 0)
      { app := fun _ => (h _).to_ _, naturality := fun _ _ _ => (h _).eq_of_src _ _ }
  have hi : IsInitial e := IsInitial.ofUniqueHom
    (fun Y => StructuredArrow.homMk
      { app := fun _ => (h _).from_ _, naturality := fun _ _ _ => (h _).eq_of_src _ _ }
      (by ext; exact (h _).eq_of_src _ _))
    (fun Y m => by ext; exact (h _).eq_of_src _ _)
  exact ⟨hi.hasInitial⟩

/-- A functor into a category all of whose objects are zero has a left derived functor
(the constant functor at `0` is a right Kan extension along any localisation). -/
theorem hasLeftDerivedFunctor_of_isZero {C H : Type*} [Category C] [Category H]
    [HasZeroObject H] (h : ∀ A : H, IsZero A) (F : C ⥤ H) (W : MorphismProperty C)
    [W.HasLocalization] : F.HasLeftDerivedFunctor W := by
  let e : Functor.RightExtension W.Q F :=
    Functor.RightExtension.mk ((Functor.const _).obj 0)
      { app := fun _ => (h _).from_ _, naturality := fun _ _ _ => (h _).eq_of_tgt _ _ }
  have hi : IsTerminal e := IsTerminal.ofUniqueHom
    (fun Y => CostructuredArrow.homMk
      { app := fun _ => (h _).to_ _, naturality := fun _ _ _ => (h _).eq_of_tgt _ _ }
      (by ext; exact (h _).eq_of_tgt _ _))
    (fun Y m => by ext; exact (h _).eq_of_tgt _ _)
  exact ⟨hi.hasTerminal⟩

/-- If every object of `C` is zero, so is every object of `D(C)`. -/
theorem isZero_derivedCategory_of_isZero {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (h : ∀ A : C, IsZero A) (K : DerivedCategory C) : IsZero K := by
  have hL : IsZero (DerivedCategory.Q.objPreimage K) := by
    rw [IsZero.iff_id_eq_zero]
    ext i
    exact (h _).eq_of_src _ _
  exact (DerivedCategory.Q.map_isZero hL).of_iso (DerivedCategory.Q.objObjPreimageIso K).symm

/-- Every sheaf of modules on the empty scheme is zero. -/
theorem Modules.isZero_empty (M : (∅ : Scheme.{u}).Modules) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine Modules.hom_ext _ _ fun U => ?_
  have : Subsingleton Γ(M, U) := Module.subsingleton Γ(∅, U) _
  ext x
  exact Subsingleton.elim _ _

/-- The empty scheme is locally Noetherian (its rings of sections are zero). -/
instance isLocallyNoetherian_empty : IsLocallyNoetherian (∅ : Scheme.{u}) where
  component_noetherian U := by
    have : Subsingleton Γ(∅, U.1) := inferInstance
    infer_instance

/-- Degenerate case: every sheaf of modules on the empty scheme is coherent (the empty cover
presents it). Catches `coherent` replaced by a property that fails on `∅`, e.g. quasi-coherence
read through a nonempty cover.
Catalogue: rt-not-coh-contained-qcoh-rhom-y-shorthand-fiber-product-convention. -/
theorem Modules.coherent_empty (M : (∅ : Scheme.{u}).Modules) :
    (∅ : Scheme.{u}).coherent M := by
  let σ : SheafOfModules.QuasicoherentData.{u, u, u, u} M :=
    { I := PEmpty.{u + 1}
      X := PEmpty.elim
      coversTop := fun _ x _ => isEmptyElim x
      presentation := fun i => i.elim }
  exact SheafOfModules.IsFinitePresentation.mk (M := M)
    ⟨σ, SheafOfModules.QuasicoherentData.IsFinitePresentation.mk (q := σ)
      (by intro i; exact PEmpty.elim i)⟩

/-- Degenerate case: every object of `D(∅)` lies in `D^b(Coh(∅))`. Catches `boundedDerivedCoh`
with a condition that the zero category fails (e.g. nonvanishing, or a mutated boundedness).
Catalogue: rt-not-coh-contained-qcoh-rhom-y-shorthand-fiber-product-convention. -/
theorem Modules.boundedDerivedCoh_empty (K : DerivedCategory (∅ : Scheme.{u}).Modules) :
    (∅ : Scheme.{u}).boundedDerivedCoh K :=
  ⟨⟨⟨0, (K.isGE_iff 0).2 fun _ _ => Modules.isZero_empty _⟩,
    ⟨0, (K.isLE_iff 0).2 fun _ _ => Modules.isZero_empty _⟩⟩,
    fun _ => Modules.coherent_empty _⟩

/-- Degenerate case: over the zero ring every object of `D(A)` lies in `D^b(Coh(A))`. Catches
`ModuleCat.boundedCoherent` with a condition that the zero category fails.
Catalogue: rt-def-tilting-generator. -/
theorem _root_.ModuleCat.boundedCoherent_of_subsingleton (A : Type u) [Ring A] [Subsingleton A]
    (K : DerivedCategory (ModuleCat.{u} A)) : ModuleCat.boundedCoherent A K :=
  have h (M : ModuleCat.{u} A) : IsZero M :=
    @ModuleCat.isZero_of_subsingleton _ _ _ (Module.subsingleton A M)
  ⟨⟨⟨0, (K.isGE_iff 0).2 fun _ _ => h _⟩, ⟨0, (K.isLE_iff 0).2 fun _ _ => h _⟩⟩,
    fun _ => @Module.FinitePresentation.of_subsingleton _ _ _ _ _ (Module.subsingleton A _)⟩

/-- On the empty scheme `End(M)ᵐᵒᵖ` is the zero ring. -/
instance Modules.subsingleton_end_empty (M : (∅ : Scheme.{u}).Modules) :
    Subsingleton (End M)ᵐᵒᵖ :=
  have : Subsingleton (End M) := ⟨(Modules.isZero_empty M).eq_of_src⟩
  inferInstance

/-- On the empty scheme `D(End(M)ᵐᵒᵖ)` has only zero objects. -/
theorem isZero_derivedCategory_end_empty (M : (∅ : Scheme.{u}).Modules)
    (K : DerivedCategory (ModuleCat.{u} (End M)ᵐᵒᵖ)) : IsZero K :=
  isZero_derivedCategory_of_isZero (fun A =>
    @ModuleCat.isZero_of_subsingleton _ _ _ (Module.subsingleton (End M)ᵐᵒᵖ A)) K

/-- On the empty scheme `RHom(M, -)` exists (its target has only zero objects). -/
instance Modules.hasRightDerivedFunctor_homComplex_empty (M : (∅ : Scheme.{u}).Modules) :
    (Modules.homComplex M).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
  hasRightDerivedFunctor_of_isZero (isZero_derivedCategory_end_empty M) _ _

/-- The derived pull-back to the empty scheme exists (its target has only zero
objects). -/
instance Modules.hasLeftDerivedFunctor_pullback_emptyTo (Y : Scheme.{u}) :
    ((Modules.pullback (Scheme.emptyTo Y)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
  hasLeftDerivedFunctor_of_isZero (isZero_derivedCategory_of_isZero Modules.isZero_empty) _ _

/-- Degenerate case: the derived pull-back along `∅ ⟶ Y` lands in `D(∅)`, where every object is
zero. A typing check only: it holds for every functor `D(Y) ⥤ D(∅)` (the proof never unfolds
`derivedPullback`), so it catches nothing about the definition; a `derivedPullback` with source
and target exchanged is a type error, not a failure of this proposition.
Catalogue: rt-not-base-change-notation-g-s-n-s-e-s-e-s. -/
theorem isZero_derivedPullback_emptyTo {Y : Scheme.{u}} (K : DerivedCategory Y.Modules) :
    IsZero ((Scheme.emptyTo Y).derivedPullback.obj K) :=
  isZero_derivedCategory_of_isZero Modules.isZero_empty _

/-- `𝒪_∅`, the structure sheaf of the empty scheme. -/
noncomputable abbrev Modules.unitEmpty : (∅ : Scheme.{u}).Modules :=
  SheafOfModules.unit _

/-- DEGENERATE witness: `𝒪_∅` is a tilting generator of `D^b(Coh(∅)) = 0`
(`End(𝒪_∅) = 0`, both sides of `RHom(𝒪_∅, -)` are the zero category). It shows the
fields of `IsTiltingGenerator` are jointly satisfiable and nothing more; the source's tilting
bundles need `RΓ` on an affine scheme. Catches fields that no `E` can satisfy jointly, and a
changed faithfulness field. Catalogue: rt-def-tilting-generator. -/
theorem isTiltingGenerator_unitEmpty : Modules.unitEmpty.{u}.IsTiltingGenerator where
  coherent := Modules.coherent_empty _
  mapsTo _ _ := ModuleCat.boundedCoherent_of_subsingleton _ _
  full := ⟨fun _ => ⟨ObjectProperty.fullyFaithfulι _ |>.preimage
    ((isZero_derivedCategory_of_isZero Modules.isZero_empty _).to_ _),
    (isZero_derivedCategory_end_empty _ _).eq_of_src _ _⟩⟩
  faithful := ⟨fun _ => (ObjectProperty.ι _).map_injective
    ((isZero_derivedCategory_of_isZero Modules.isZero_empty _).eq_of_src _ _)⟩
  essSurj _ _ := ⟨0, Modules.boundedDerivedCoh_empty _,
    ⟨(isZero_derivedCategory_end_empty _ _).iso (isZero_derivedCategory_end_empty _ _)⟩⟩

/-- Degenerate case of `T_E`: on `∅`, every object lies in `T_{𝒪_∅}^{≤n}` for every `n`
(`RHom(𝒪_∅, -)` lands in the zero category). This rules out a definition of `tiltingLE` with
conditions beyond bounded coherent cohomology and `RHom(E, K)` lying in degrees `≤ n`, or with
the halves swapped.
Catalogue: rt-def-e-t-structure-t-e-locally-free-t-structures. -/
theorem Modules.tiltingLE_unitEmpty (n : ℤ) (K : DerivedCategory (∅ : Scheme.{u}).Modules) :
    Modules.unitEmpty.{u}.tiltingLE n K :=
  ⟨Modules.boundedDerivedCoh_empty K, ((Modules.unitEmpty.rHom.obj K).isLE_iff n).2 fun _ _ =>
    @ModuleCat.isZero_of_subsingleton _ _ _
      (Module.subsingleton (End Modules.unitEmpty)ᵐᵒᵖ _)⟩

/-- Degenerate case of `T_E`: on `∅`, every object lies in `T_{𝒪_∅}^{≥n}` for every `n`. This
rules out a definition of `tiltingGE` with conditions beyond bounded coherent cohomology and
`RHom(E, K)` lying in degrees `≥ n`.
Catalogue: rt-def-e-t-structure-t-e-locally-free-t-structures. -/
theorem Modules.tiltingGE_unitEmpty (n : ℤ) (K : DerivedCategory (∅ : Scheme.{u}).Modules) :
    Modules.unitEmpty.{u}.tiltingGE n K :=
  ⟨Modules.boundedDerivedCoh_empty K, ((Modules.unitEmpty.rHom.obj K).isGE_iff n).2 fun _ _ =>
    @ModuleCat.isZero_of_subsingleton _ _ _
      (Module.subsingleton (End Modules.unitEmpty)ᵐᵒᵖ _)⟩

/-- DEGENERATE witness: `𝒪_∅` is an exotic tilting generator for every family `σ`. Catches
`IsExoticTiltingGenerator` with a clause that the zero category fails.
Catalogue: rt-def-exotic-tilting-generator. -/
theorem isExoticTiltingGenerator_unitEmpty {I : Type*}
    (σ : I → DerivedCategory (∅ : Scheme.{u}).Modules ⥤
      DerivedCategory (∅ : Scheme.{u}).Modules) :
    Modules.unitEmpty.{u}.IsExoticTiltingGenerator σ :=
  ⟨isTiltingGenerator_unitEmpty, fun _ _ _ => Modules.tiltingLE_unitEmpty 0 _⟩

/-- A free sheaf of modules on finitely many generators is finitely presented. -/
theorem Modules.isFinitePresentation_free {X : Scheme.{u}} (I : Type u) [Finite I] :
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) (SheafOfModules.free I) := by
  let P := SheafOfModules.presentationOfIsCokernelFree (R := X.ringCatSheaf)
    (0 : SheafOfModules.free PEmpty.{u + 1} ⟶ SheafOfModules.free I) (𝟙 _) (by simp)
    (CokernelCofork.IsColimit.ofId _ rfl)
  exact SheafOfModules.IsFinitePresentation.mk.{u, u, u}
    ⟨P.quasicoherentData, SheafOfModules.QuasicoherentData.IsFinitePresentation.mk
      (q := P.quasicoherentData) fun _ =>
        { isFiniteType_generators := ⟨inferInstanceAs (Finite I)⟩
          isFiniteType_relations := ⟨inferInstanceAs (Finite PEmpty.{u + 1})⟩ }⟩

/-- Degenerate case: every zero sheaf of modules is coherent. Catches `coherent` replaced by a
property failing on `0`. Catalogue:
rt-not-coh-contained-qcoh-rhom-y-shorthand-fiber-product-convention. -/
theorem Modules.coherent_of_isZero {X : Scheme.{u}} [IsLocallyNoetherian X] (M : X.Modules)
    (hM : IsZero M) : X.coherent M := by
  have h0 : IsZero (SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}) := by
    rw [IsZero.iff_id_eq_zero]
    exact (SheafOfModules.freeHomEquiv _).injective (funext fun i => i.elim)
  exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso (h0.iso hM)
    (Modules.isFinitePresentation_free _)

/-- On a nonempty scheme the structure sheaf `𝒪_X` is not zero. -/
theorem Modules.not_isZero_unit {X : Scheme.{u}} [Nonempty X] :
    ¬ IsZero (SheafOfModules.unit X.ringCatSheaf : X.Modules) := by
  intro h
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  have h1 : (1 : Γ(X, ⊤)) = 0 :=
    congrArg (fun φ : O ⟶ O => (Modules.Hom.app φ ⊤).hom (show Γ(O, ⊤) from (1 : Γ(X, ⊤))))
      (h.eq_of_src (𝟙 O) 0)
  exact one_ne_zero h1

/-- On every scheme `RHom(0, -)` exists (`End(0) = 0`, so its target has only zero
objects). -/
instance Modules.hasRightDerivedFunctor_homComplex_zero (X : Scheme.{u}) :
    (Modules.homComplex (0 : X.Modules)).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) := by
  have : Subsingleton (End (0 : X.Modules)) := ⟨(isZero_zero _).eq_of_src⟩
  exact hasRightDerivedFunctor_of_isZero (isZero_derivedCategory_of_isZero fun A =>
    @ModuleCat.isZero_of_subsingleton _ _ _
      (Module.subsingleton (End (0 : X.Modules))ᵐᵒᵖ A)) _ _

/-- Non-instance: on a nonempty locally Noetherian scheme the zero sheaf is not a tilting
generator. `RHom(0, -)` kills everything, while `𝒪_X[0]` is a nonzero object of
`D^b(Coh(X))`, so `RHom(0, -)` is not faithful on `D^b(Coh(X))`. Catches `IsTiltingGenerator`
without faithfulness/generation, and `coherent` or `boundedDerivedCoh` excluding `𝒪_X[0]`. Catalogue: rt-def-tilting-generator. -/
theorem Modules.not_isTiltingGenerator_zero {X : Scheme.{u}} [IsLocallyNoetherian X]
    [Nonempty X] : ¬ (0 : X.Modules).IsTiltingGenerator := by
  intro hE
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have hO : X.coherent O :=
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      (coproductUniqueIso (fun _ : PUnit.{u + 1} => SheafOfModules.unit X.ringCatSheaf))
      (Modules.isFinitePresentation_free PUnit.{u + 1})
  let K := (DerivedCategory.singleFunctor X.Modules 0).obj O
  have hK : X.boundedDerivedCoh K := by
    refine ⟨⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩, fun n => ?_⟩
    rcases lt_trichotomy n 0 with h | rfl | h
    · exact Modules.coherent_of_isZero _ (K.isZero_of_isGE 0 n h)
    · exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app O).symm hO
    · exact Modules.coherent_of_isZero _ (K.isZero_of_isLE 0 n h)
  have : Subsingleton (End (0 : X.Modules)) := ⟨(isZero_zero _).eq_of_src⟩
  have hz : IsZero K := hE.isZero_of_isZero_rHom K hK
    (isZero_derivedCategory_of_isZero (fun A => @ModuleCat.isZero_of_subsingleton _ _ _
      (Module.subsingleton (End (0 : X.Modules))ᵐᵒᵖ A)) _)
  exact Modules.not_isZero_unit (((DerivedCategory.homologyFunctor X.Modules 0).map_isZero
    hz).of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app O).symm)

/-- `𝒪_∅` is locally free (the empty cover presents it). -/
theorem Modules.isLocallyFree_unitEmpty :
    SheafOfModules.IsLocallyFree (R := (∅ : Scheme.{u}).ringCatSheaf) Modules.unitEmpty.{u} := by
  let q : SheafOfModules.LocalGeneratorsData.{u} Modules.unitEmpty.{u} :=
    { I := PEmpty.{u + 1}
      X := PEmpty.elim
      coversTop := fun _ x _ => isEmptyElim x
      generators := fun i => i.elim }
  have : q.IsLocallyFreeData :=
    SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.mk (q := q) fun i => PEmpty.elim i
  exact q.isLocallyFree

/-- Degenerate case and exclusion of a locally free t-structure: on `∅` the pair `(le, ge)` is a
locally free t-structure exactly when both halves are everything (`T_{𝒪_∅}`, since every `E` on
`∅` has `RHom(E, -) = 0`). Catches `IsLocallyFreeTStructure` whose halves are not `T_E`'s, swapped
halves, and a dropped local freeness clause.
Catalogue: rt-def-e-t-structure-t-e-locally-free-t-structures. -/
theorem isLocallyFreeTStructure_empty_iff
    (le ge : ℤ → ObjectProperty (DerivedCategory (∅ : Scheme.{u}).Modules)) :
    (∅ : Scheme.{u}).IsLocallyFreeTStructure le ge ↔
      le = (fun _ _ => True) ∧ ge = (fun _ _ => True) := by
  constructor
  · rintro ⟨E, _, -, -, rfl, rfl⟩
    refine ⟨funext fun n => funext fun K => eq_true ⟨Modules.boundedDerivedCoh_empty K,
      ((E.rHom.obj K).isLE_iff n).2 fun _ _ => ?_⟩,
      funext fun n => funext fun K => eq_true ⟨Modules.boundedDerivedCoh_empty K,
      ((E.rHom.obj K).isGE_iff n).2 fun _ _ => ?_⟩⟩ <;>
    exact @ModuleCat.isZero_of_subsingleton _ _ _ (Module.subsingleton (End E)ᵐᵒᵖ _)
  · rintro ⟨rfl, rfl⟩
    exact ⟨Modules.unitEmpty, inferInstance, isTiltingGenerator_unitEmpty,
      Modules.isLocallyFree_unitEmpty,
      funext fun n => funext fun K => eq_true (Modules.tiltingLE_unitEmpty n K),
      funext fun n => funext fun K => eq_true (Modules.tiltingGE_unitEmpty n K)⟩

end Empty

end AlgebraicGeometry.Scheme
