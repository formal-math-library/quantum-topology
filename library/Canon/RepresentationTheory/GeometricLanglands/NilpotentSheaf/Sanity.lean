import Canon.Lemmas.ComplementaryLemmas.BettiAction.ComplexAction
import Canon.Lemmas.ComplementaryLemmas.PrincipalTriple.Borel
import Canon.Lemmas.Lie.TrigonometricRMatrix.Equivalence
import Canon.RepresentationTheory.GeometricLanglands.NilpotentSheaf
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

universe w v u u₀ u₁ u₂ u₃

open CategoryTheory Limits Pretriangulated ZeroObject

noncomputable section

namespace AlgebraicGeometry.Bun.Sheaves

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢] {A : HiggsCoefficient p 𝒢}
  {U : ObjectProperty (Bun p 𝒢)} (E : Bun.Sheaves.{w, v} p A U)

/-- A zero sheaf is nilpotent (`SS(0) = ∅ ⊆ Nilp`).
Catalogue: rt-def-nilpotent-sheaf. -/
theorem nilpotent_of_isZero {F : E.Shv} (hF : IsZero F) : E.nilpotent F := by
  intro a ha
  rw [E.singSupp_of_isZero hF] at ha
  exact False.elim ha

/-- `F[n]` is nilpotent iff `F` is.
Catalogue: rt-def-nilpotent-sheaf. -/
theorem nilpotent_shift_iff (F : E.Shv) (n : ℤ) : E.nilpotent (F⟦n⟧) ↔ E.nilpotent F := by
  simp only [nilpotent, E.singSupp_shift]

/-- `ShvNilp(U) ⊆ Shv(U)` is a triangulated subcategory: it contains `0`, is stable under shifts
and under extensions.
Catalogue: rt-def-category-shvnilp-sheaves-nilpotent-singular-support. -/
theorem nilpotent_isTriangulated : E.nilpotent.IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, E.nilpotent_of_isZero (isZero_zero _)⟩
  isStableUnderShiftBy n := ⟨fun F hF => (E.nilpotent_shift_iff F n).2 hF⟩
  ext₂' T hT h₁ h₃ := E.nilpotent.le_isoClosure _ fun a ha => by
    rcases E.singSupp_le_sup T hT a ha with h | h
    · exact h₁ a h
    · exact h₃ a h

/-- The essential image of `ι : ShvNilp(U) ↪ Shv(U)` is exactly the nilpotent sheaves.
Catalogue: rt-def-category-shvnilp-sheaves-nilpotent-singular-support. -/
theorem essImage_ι_iff (F : E.Shv) :
    (ObjectProperty.ι _ : E.NilpotentSheaf ⥤ E.Shv).essImage F ↔ E.nilpotent F := by
  constructor
  · rintro ⟨G, ⟨e⟩⟩ a ha
    rw [← E.singSupp_eq_of_iso e] at ha
    exact G.2 a ha
  · intro hF
    exact ⟨⟨F, hF⟩, ⟨Iso.refl _⟩⟩

/-- `nilpotent` is the library's `nilpotentSheaves SS Nilp`.
Catalogue: rt-def-nilpotent-sheaf. -/
theorem nilpotent_eq_nilpotentSheaves :
    E.nilpotent = GeometricLanglands.nilpotentSheaves
      (fun F => (E.singSupp F : Set (HiggsStack p A))) (globalNilpotentCone p A) :=
  rfl

section Projector

open scoped MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

variable {C : Type*} [Category C] [MonoidalCategory C] {N : Type*} [Category N]
  [MonoidalCategory.MonoidalLeftAction C N] [MonoidalCategory.MonoidalRightAction C N]
  (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) (unitZ : E.Shv ⥤ N)
  [unitZ.IsLeftAdjoint] [(oblvHecke (HeckeEigen.oblv β) unitZ).IsRightAdjoint]
  (e : HeckeEigen β ≌ E.NilpotentSheaf)

/-- `P` is left adjoint to `oblvHecke ∘ e⁻¹ : ShvNilp → Shv` (AGKRRV 13.1.10: `P^enh_Z` is left
adjoint to `oblvHecke`); `oblvHecke` uses `Γ`, not the `Γ^!` that gives `ι`.
Catalogue: rt-con-beilinson-s-spectral-projector. -/
theorem spectralProjector_adj_oblvHecke :
    Nonempty (E.spectralProjector β unitZ e ⊣ e.inverse ⋙ oblvHecke (HeckeEigen.oblv β) unitZ) :=
  ⟨(Adjunction.ofIsRightAdjoint (oblvHecke (HeckeEigen.oblv β) unitZ)).comp e.toAdjunction⟩

/-- `P` is a left inverse of `ι`: `P ∘ ι ≅ Id` (AGKRRV 13.4.7, 15.4.5), from the source's
`P^enh ∘ (Id ⊗ Γ^!) ∘ oblv_{Hecke,Z} ≅ Id` on `Hecke(LocSys^restr, Shv)` (`hP`, carried with the
input) and `e` identifying `(Id ⊗ Γ^!) ∘ oblv_{Hecke,Z}` with `ι` (`hγ`, Prop. 13.3.9).
Catalogue: rt-con-beilinson-s-spectral-projector. -/
theorem spectralProjector_ι (γ : N ⥤ E.Shv)
    (hγ : e.functor ⋙ E.nilpotent.ι ≅ HeckeEigen.oblv β ⋙ γ)
    (hP : HeckeEigen.oblv β ⋙ γ ⋙ HeckeEigen.spectralProjector β unitZ ≅ 𝟭 _) :
    Nonempty (E.nilpotent.ι ⋙ E.spectralProjector β unitZ e ≅ 𝟭 _) :=
  ⟨Functor.isoWhiskerRight ((Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight e.counitIso.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft e.inverse hγ) (HeckeEigen.spectralProjector β unitZ ⋙ e.functor) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft e.inverse
      ((Functor.associator (HeckeEigen.oblv β ⋙ γ) _ e.functor).symm ≪≫
        Functor.isoWhiskerRight hP e.functor ≪≫ Functor.leftUnitor _) ≪≫
    e.counitIso⟩

/-- `P` lands in `ShvNilp`: `ι P(F)` is nilpotent for every `F`.
Catalogue: rt-con-beilinson-s-spectral-projector. -/
theorem nilpotent_spectralProjectorEnd (F : E.Shv) :
    E.nilpotent ((E.spectralProjectorEnd β unitZ e).obj F) :=
  ((E.spectralProjector β unitZ e).obj F).property

variable (γ : N ⥤ E.Shv) (hγ : e.functor ⋙ E.nilpotent.ι ≅ HeckeEigen.oblv β ⋙ γ)
  (hP : HeckeEigen.oblv β ⋙ γ ⋙ HeckeEigen.spectralProjector β unitZ ≅ 𝟭 _)

include hγ hP in
/-- `ι P` fixes nilpotent sheaves: `ι P(F) ≅ F` for `F ∈ ShvNilp`.
Catalogue: rt-con-beilinson-s-spectral-projector. -/
theorem spectralProjectorEnd_iso {F : E.Shv} (hF : E.nilpotent F) :
    Nonempty ((E.spectralProjectorEnd β unitZ e).obj F ≅ F) := by
  obtain ⟨i⟩ := E.spectralProjector_ι β unitZ e γ hγ hP
  exact ⟨E.nilpotent.ι.mapIso (i.app ⟨F, hF⟩)⟩

include hγ hP in
/-- `ι P` is idempotent: `(ι P)(ι P) ≅ ι P` (Remark 15.4.6).
Catalogue: rt-con-beilinson-s-spectral-projector. -/
theorem spectralProjectorEnd_idem :
    Nonempty (E.spectralProjectorEnd β unitZ e ⋙ E.spectralProjectorEnd β unitZ e ≅
      E.spectralProjectorEnd β unitZ e) := by
  obtain ⟨i⟩ := E.spectralProjector_ι β unitZ e γ hγ hP
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (E.spectralProjector β unitZ e)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i E.nilpotent.ι ≪≫
      Functor.leftUnitor _)⟩

/-- Conditional (Betti, all sheaves: AGKRRV 18.2.6, Cor. 18.2.9): if `P ⊣ ι`, then `P` is the
library's Betti nilpotent projection `nilpotentProjection SS Nilp .betti`. In general `P` is not
an adjoint of `ι` (Prop. 17.2.3).
Catalogue: rt-con-beilinson-s-spectral-projector. -/
theorem spectralProjector_iso_nilpotentProjection
    (adj : E.spectralProjector β unitZ e ⊣ E.nilpotent.ι) :
    Nonempty (E.spectralProjector β unitZ e ≅ GeometricLanglands.nilpotentProjection
      (fun F => (E.singSupp F : Set (HiggsStack p A))) (globalNilpotentCone p A) .betti
      adj.isRightAdjoint) :=
  have := adj.isRightAdjoint
  ⟨adj.leftAdjointUniq (Adjunction.ofIsRightAdjoint E.nilpotent.ι)⟩

end Projector

section ProjectorBot

open scoped MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

variable {C : Type*} [Category C] [MonoidalCategory C] {N : Type*} [Category N]
  [MonoidalCategory.MonoidalLeftAction C N] [MonoidalCategory.MonoidalRightAction C N]
  (E : Bun.Sheaves.{w, v} p A ⊥)
  (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) (unitZ : E.Shv ⥤ N)
  [unitZ.IsLeftAdjoint] [(oblvHecke (HeckeEigen.oblv β) unitZ).IsRightAdjoint]
  (e : HeckeEigen β ≌ E.NilpotentSheaf)

/-- Degenerate: over the empty substack `U = ⊥` every sheaf is nilpotent, `ι` is an
equivalence, and `ι P ≅ Id`.
Catalogue: rt-con-beilinson-s-spectral-projector. -/
theorem spectralProjectorEnd_iso_id_of_bot (γ : N ⥤ E.Shv)
    (hγ : e.functor ⋙ E.nilpotent.ι ≅ HeckeEigen.oblv β ⋙ γ)
    (hP : HeckeEigen.oblv β ⋙ γ ⋙ HeckeEigen.spectralProjector β unitZ ≅ 𝟭 _) :
    Nonempty (E.spectralProjectorEnd β unitZ e ≅ 𝟭 E.Shv) := by
  obtain ⟨i⟩ := E.spectralProjector_ι β unitZ e γ hγ hP
  have : E.nilpotent.ι.IsEquivalence :=
    { essSurj := ⟨fun F => ⟨⟨F, fun a ha => (E.singSupp_le F ha).elim⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact ⟨Functor.isoWhiskerRight ((Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight E.nilpotent.ι.asEquivalence.counitIso.symm _ ≪≫
      Functor.associator E.nilpotent.ι.inv E.nilpotent.ι _ ≪≫
      Functor.isoWhiskerLeft E.nilpotent.ι.inv i ≪≫ Functor.rightUnitor _) E.nilpotent.ι ≪≫
    E.nilpotent.ι.asEquivalence.counitIso⟩

end ProjectorBot

/-- Restricted automorphic sheaves are nilpotent.
Catalogue: rt-def-restricted-automorphic-category. -/
theorem restricted_le_nilpotent (constr : ObjectProperty E.Shv) :
    E.restricted constr ≤ E.nilpotent :=
  fun _ h => h.1

/-- The zero sheaf is ind-constructible (for any `Shv^constr`, even empty).
Catalogue: rt-def-restricted-automorphic-category. -/
theorem indConstructible_zero (constr : ObjectProperty E.Shv) :
    E.indConstructible constr 0 :=
  (le_sInf fun Q hQ (Y : E.Shv) (hY : Y = 0) => by
    have := hQ.2.1
    have := hQ.2.2.1
    exact hY ▸ ObjectProperty.prop_zero Q : (· = (0 : E.Shv)) ≤ E.indConstructible constr) _ rfl

/-- The zero sheaf lies in the restricted automorphic category.
Catalogue: rt-def-restricted-automorphic-category. -/
theorem restricted_zero (constr : ObjectProperty E.Shv) : E.restricted constr 0 :=
  ⟨E.nilpotent_of_isZero (isZero_zero _), E.indConstructible_zero constr⟩

/-- If every sheaf is constructible, the restricted category is all of `ShvNilp`.
Catalogue: rt-def-restricted-automorphic-category. -/
theorem restricted_top : E.restricted ⊤ = E.nilpotent := by
  funext F
  exact propext ⟨fun h => h.1, fun h => ⟨h,
    (le_sInf fun Q hQ (Y : E.Shv) (hY : Y = F) => hY ▸ hQ.1 F trivial :
      (· = F) ≤ E.indConstructible ⊤) _ rfl⟩⟩

section Model

variable (C : Type w) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [Pretriangulated C] in
/-- `F[n] ≅ 0` iff `F ≅ 0`. -/
theorem isZero_shift_iff {F : C} (n : ℤ) : IsZero (F⟦n⟧) ↔ IsZero F :=
  ⟨fun h => ((shiftFunctor C (-n)).map_isZero h).of_iso
      ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app F).symm,
    fun h => (shiftFunctor C n).map_isZero h⟩

/-- The model `Shv(Bun_𝒢) = C`, with `SS(F) = Q` for `F ≠ 0` and `SS(0) = ∅`, for a
substack `Q ⊆ Higgs_𝒢`. -/
abbrev model (Q : ObjectProperty (HiggsStack p A))
    (hQ : ∀ {a b : HiggsStack p A} (_ : a ⟶ b), Q b → Q a) : Bun.Sheaves.{w, v} p A ⊤ where
  Shv := C
  singSupp := fun F a => ¬ IsZero F ∧ Q a
  singSupp_le _ _ _ := trivial
  singSupp_of_hom _ _ _ φ h := ⟨h.1, hQ φ h.2⟩
  singSupp_eq_of_iso e := by
    funext a
    exact propext ⟨fun h => ⟨fun hG => h.1 (hG.of_iso e), h.2⟩,
      fun h => ⟨fun hF => h.1 (hF.of_iso e.symm), h.2⟩⟩
  singSupp_of_isZero hF := by
    funext a
    exact propext ⟨fun h => h.1 hF, False.elim⟩
  singSupp_shift F n := by
    funext a
    exact propext ⟨fun h => ⟨fun hF => h.1 ((isZero_shift_iff C n).2 hF), h.2⟩,
      fun h => ⟨fun hF => h.1 ((isZero_shift_iff C n).1 hF), h.2⟩⟩
  singSupp_le_sup T hT a h := by
    by_cases h₁ : IsZero T.obj₁
    · by_cases h₃ : IsZero T.obj₃
      · exact (h.1 (Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃)).elim
      · exact Or.inr ⟨h₃, h.2⟩
    · exact Or.inl ⟨h₁, h.2⟩

/-- Non-instance: if `T*Bun_𝒢` has a Higgs pair outside `Nilp`, a nonzero sheaf with singular
support all of `T*Bun_𝒢` is not nilpotent.
Catalogue: rt-def-nilpotent-sheaf. -/
theorem not_nilpotent_model_top (a : HiggsStack p A) (ha : ¬ globalNilpotentCone p A a) {F : C}
    (hF : ¬ IsZero F) :
    ¬ (model C (⊤ : ObjectProperty (HiggsStack p A)) fun _ h => h).nilpotent F :=
  fun h => ha (h a ⟨hF, trivial⟩)

end Model

/-- The zero objects of `Shv(U)` form a triangulated subcategory. -/
instance isZero_isTriangulated : ObjectProperty.IsTriangulated (IsZero (C := E.Shv)) where
  isStableUnderShiftBy n := ⟨fun _ hF => (isZero_shift_iff E.Shv n).2 hF⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ (Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃)

/-- The zero objects of `Shv(U)` are closed under coproducts. -/
theorem isZero_isClosedUnderColimitsOfShape (J : Type v) :
    ObjectProperty.IsClosedUnderColimitsOfShape (IsZero (C := E.Shv)) (Discrete J) :=
  ObjectProperty.IsClosedUnderColimitsOfShape.mk' (by
    rintro _ ⟨F, hF⟩
    exact (IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun j => (hF j).eq_of_src _ _))

/-- Degenerate: `Ind(∅)` is exactly the zero sheaves.
Catalogue: rt-def-restricted-automorphic-category. -/
theorem indConstructible_bot_iff (F : E.Shv) : E.indConstructible ⊥ F ↔ IsZero F := by
  constructor
  · intro h
    exact (sInf_le (show IsZero (C := E.Shv) ∈ {Q : ObjectProperty E.Shv | ⊥ ≤ Q ∧
        Q.IsClosedUnderIsomorphisms ∧ Q.IsTriangulated ∧
        ∀ J : Type v, Q.IsClosedUnderColimitsOfShape (Discrete J)} from
      ⟨bot_le, inferInstance, inferInstance, fun J => E.isZero_isClosedUnderColimitsOfShape J⟩) :
      E.indConstructible ⊥ ≤ IsZero) F h
  · intro hF
    exact (le_sInf fun Q hQ (Y : E.Shv) (hY : IsZero Y) => by
      have := hQ.2.1
      have := hQ.2.2.1
      exact ObjectProperty.prop_of_isZero Q hY :
        IsZero (C := E.Shv) ≤ E.indConstructible ⊥) F hF

end AlgebraicGeometry.Bun.Sheaves

namespace GeometricLanglands

open AlgebraicGeometry

variable {k : Type u₁} [CommRing k] {G : Type u₂} [Group G] {X : Type u₃} [TopologicalSpace X]

section LocallyConstant

/-- The restriction `Fun(Π₁(X), C) → Fun(X, C)` of local systems to the points. -/
abbrev pointRestriction (X : Type u₃) [TopologicalSpace X] (C : Type*) [Category C] :
    (FundamentalGroupoid X ⥤ C) ⥤ (Discrete X ⥤ C) :=
  (Functor.whiskeringLeft _ _ C).obj (Discrete.functor fun x => ⟨x⟩)

/-- Non-instance: if every `H(V, F)` is a family `f` over the points of `X` with
`f(a) ≇ f(b)` for a path `a ⤳ b`, `F` is not Hecke-locally-constant.
Catalogue: rt-def-hecke-locally-constant-sheaves-bung. -/
theorem not_heckeLocallyConstant_const {C : Type*} [Category C] (f : X → C)
    {a b : FundamentalGroupoid X} (γ : a ⟶ b) (hf : ¬ Nonempty (f a.as ≅ f b.as))
    (V : Rep.{u₁} k G) (F : C) :
    ¬ heckeLocallyConstant ((Functor.const (Rep.{u₁} k G)).obj
      ((Functor.const C).obj (Discrete.functor f))) (pointRestriction X C) F := by
  intro h
  obtain ⟨L, ⟨e⟩⟩ := h V
  exact hf ⟨(e.app ⟨a.as⟩).symm ≪≫ asIso (L.map γ) ≪≫ e.app ⟨b.as⟩⟩

/-- A Hecke eigensheaf is Hecke-locally-constant. For `Shv = Mod_k`, `Shv_X = Fun(X, Mod_k)`
and `e` the restriction of local systems to the points, if `H(V, F) ≅ E_V ⊠ F` pointwise,
`x ↦ E_V(x) ⊗ F`, for local systems `E_V : Π₁(X) ⥤ Mod_k`, then `F` is Hecke-locally-constant
(witness `E_V ⊗ F`).
Catalogue: rt-def-hecke-locally-constant-sheaves-bung. -/
theorem heckeLocallyConstant_of_eigen {Y : Type u₁} [TopologicalSpace Y]
    (EV : Rep.{u₁} k G → (FundamentalGroupoid Y ⥤ ModuleCat.{u₁} k))
    (H : Rep.{u₁} k G ⥤ ModuleCat.{u₁} k ⥤ (Discrete Y ⥤ ModuleCat.{u₁} k)) (F : ModuleCat.{u₁} k)
    (eigen : ∀ V, Nonempty ((H.obj V).obj F ≅
      Discrete.functor fun y => MonoidalCategory.tensorObj ((EV V).obj ⟨y⟩) F)) :
    heckeLocallyConstant H (pointRestriction Y (ModuleCat.{u₁} k)) F := fun V =>
  let ⟨i⟩ := eigen V
  ⟨EV V ⋙ MonoidalCategory.tensorRight F,
    ⟨(Discrete.natIso (fun _ => Iso.refl _) :
      (pointRestriction Y (ModuleCat.{u₁} k)).obj (EV V ⋙ MonoidalCategory.tensorRight F) ≅
        Discrete.functor fun y => MonoidalCategory.tensorObj ((EV V).obj ⟨y⟩) F) ≪≫ i.symm⟩⟩

/-- Degenerate (dimension zero): over a point every object is Hecke-locally-constant, for any
Hecke functors `H`, against the restriction of local systems to points.
Catalogue: rt-def-hecke-locally-constant-sheaves-bung. -/
theorem heckeLocallyConstant_punit {C : Type*} [Category C]
    (H : Rep.{u₁} k G ⥤ C ⥤ (Discrete PUnit.{u₃ + 1} ⥤ C)) (F : C) :
    heckeLocallyConstant H (pointRestriction PUnit.{u₃ + 1} C) F := fun V =>
  ⟨(Functor.const _).obj (((H.obj V).obj F).obj ⟨PUnit.unit⟩),
    ⟨Discrete.natIso fun ⟨⟨⟩⟩ => Iso.refl _⟩⟩

end LocallyConstant

end GeometricLanglands

namespace ComplementaryLemmas.LisseHeckeAction

universe u₄ u₅ v₄ v₅

open AlgebraicGeometry GeometricLanglands
open scoped MonoidalCategory

variable {G : Type u₂} [Group G] {X : Type u₃} [TopologicalSpace X] {S' X' : Scheme.{u}}
  {p : X' ⟶ S'} {𝒢 : Over X'} [GrpObj 𝒢] {A : HiggsCoefficient p 𝒢}

section General

variable {k : Type u₁} [CommRing k] {U : ObjectProperty (Bun p 𝒢)} {E : Bun.Sheaves.{w, v} p A U}
  [Linear k E.Shv] {Q : LocallyDiscrete FintypeCat.{u₀} → Type u₄} [∀ I, Category.{v₄} (Q I)]
  {ShvX : LocallyDiscrete FintypeCat.{u₀} → Type u₅} [∀ I, Category.{v₅} (ShvX I)]
  {Hecke : ∀ I, (repPowers k G).obj I ⥤ E.Shv ⥤ ShvX I} {ext : ∀ I, Q I ⥤ ShvX I}
  {fib : ∀ I : LocallyDiscrete FintypeCat.{u₀},
    Q I ⥤ FundamentalGroupoid (I.as → X) ⥤ E.NilpotentSheaf}

/-- The value of a Hecke functor at a nilpotent sheaf is an external product, whose fibres are the
local system of the action. -/
theorem exists_fibres_apply (H : LisseHeckeAction k G X E Hecke ext fib)
    (I : LocallyDiscrete FintypeCat.{u₀}) (V : (repPowers k G).obj I) (F : E.NilpotentSheaf) :
    ∃ q : Q I, Nonempty ((ext I).obj q ≅ ((Hecke I).obj V).obj F.obj) ∧
      Nonempty ((fib I).obj q ≅
        (H.app I).obj V ⋙ ObjectProperty.ι _ ⋙ (evaluation _ _).obj F) :=
  let ⟨K, ⟨e⟩, ⟨e'⟩⟩ := H.exists_fibres I
  ⟨(K.obj V).obj F, ⟨(e.app V).app F⟩, ⟨(e'.app V).app F⟩⟩

/-- An action exists only if the Hecke functors take nilpotent sheaves to external products. -/
theorem essImage_hecke (H : LisseHeckeAction k G X E Hecke ext fib)
    (I : LocallyDiscrete FintypeCat.{u₀}) (V : (repPowers k G).obj I) {F : E.Shv}
    (hF : E.nilpotent F) : (ext I).essImage (((Hecke I).obj V).obj F) :=
  let ⟨q, h, _⟩ := exists_fibres_apply H I V ⟨F, hF⟩
  ⟨q, h⟩

/-- An action exists only if the trivial representation takes a nilpotent sheaf `F` to an external
product with constant fibres `F`. -/
theorem exists_constant (H : LisseHeckeAction k G X E Hecke ext fib)
    (I : LocallyDiscrete FintypeCat.{u₀}) (F : E.NilpotentSheaf) :
    ∃ q : Q I, Nonempty ((ext I).obj q ≅ ((Hecke I).obj (𝟙_ (Rep.{u₁} k (I.as → G)))).obj F.obj) ∧
      Nonempty ((fib I).obj q ≅ (Functor.const _).obj F) := by
  obtain ⟨q, h, ⟨e⟩⟩ := exists_fibres_apply H I (𝟙_ (Rep.{u₁} k (I.as → G))) F
  have := H.monoidal I
  let T := (Functor.whiskeringRight (FundamentalGroupoid (I.as → X))
    (LinearCocontinuousEndofunctor k E.NilpotentSheaf) _).obj
      (ObjectProperty.ι _ ⋙ (evaluation _ _).obj F)
  exact ⟨q, h, ⟨e ≪≫ (T.mapIso (Functor.Monoidal.εIso (H.app I))).symm⟩⟩

/-- **Uniqueness.** The Hecke functors determine the action as a family of functors, with the
monodromy of its local systems. -/
theorem nonempty_app_iso [∀ I, (ext I).Full] [∀ I, (ext I).Faithful]
    (H H' : LisseHeckeAction k G X E Hecke ext fib) (I : LocallyDiscrete FintypeCat.{u₀}) :
    Nonempty (H.app I ≅ H'.app I) := by
  obtain ⟨K, ⟨e⟩, ⟨f⟩⟩ := H.exists_fibres I
  obtain ⟨K', ⟨e'⟩, ⟨f'⟩⟩ := H'.exists_fibres I
  let i : K ≅ K' := Functor.fullyFaithfulCancelRight _ (e ≪≫ e'.symm)
  let j := Functor.isoWhiskerRight (f.symm ≪≫ Functor.isoWhiskerRight i _ ≪≫ f')
    (flipFunctor _ _ _)
  let h := (ObjectProperty.fullyFaithfulι (linearCocontinuousEndofunctors k
    E.NilpotentSheaf)).whiskeringRight (FundamentalGroupoid (I.as → X))
  exact ⟨@Functor.fullyFaithfulCancelRight _ _ _ _ _ _ _ _ _ h.full h.faithful j⟩

/-- Nilpotent sheaves are Hecke-locally-constant: for the local systems on `X^I` of nilpotent
sheaves, embedded into the sheaves on `Bun_G × X^I` by `e`, an action exists only if the values of
the Hecke functors at nilpotent sheaves are locally constant along `X^I`. -/
theorem heckeLocallyConstant_of_nilpotent {e : ∀ I : LocallyDiscrete FintypeCat.{u₀},
      (FundamentalGroupoid (I.as → X) ⥤ E.Shv) ⥤ ShvX I}
    (H : LisseHeckeAction k G X E Hecke
      (fun I => (Functor.whiskeringRight _ _ _).obj E.nilpotent.ι ⋙ e I) fun _ => 𝟭 _)
    (I : LocallyDiscrete FintypeCat.{u₀}) {F : E.Shv} (hF : E.nilpotent F) :
    heckeLocallyConstant (Hecke I) (e I) F := fun V =>
  let ⟨q, h⟩ := essImage_hecke H I V hF
  ⟨q ⋙ E.nilpotent.ι, h⟩

end General

section Eigensheaf

variable (k : Type u₁) [Field k] {Y : Type u₃} [TopologicalSpace Y]

/-- The functor `M ↦ M ⊗ L` from vector spaces to local systems. -/
def tensorLocalSystem (L : FundamentalGroupoid Y ⥤ ModuleCat.{u₁} k) :
    ModuleCat.{u₁} k ⥤ FundamentalGroupoid Y ⥤ ModuleCat.{u₁} k :=
  (L ⋙ MonoidalCategory.tensoringRight _).flip

instance (L : FundamentalGroupoid Y ⥤ ModuleCat.{u₁} k) : (tensorLocalSystem k L).Additive where
  map_add {_ _ f g} := by
    ext x : 2
    exact MonoidalPreadditive.add_whiskerRight f g

variable (Y) in
/-- The external product of a complex of vector spaces with a local system on `Y`. -/
def externalProduct : (FundamentalGroupoid Y ⥤ ModuleCat.{u₁} k) ⥤
    HomotopyCategory (ModuleCat.{u₁} k) (ComplexShape.up ℤ) ⥤
      HomotopyCategory (FundamentalGroupoid Y ⥤ ModuleCat.{u₁} k) (ComplexShape.up ℤ) where
  obj L := (tensorLocalSystem k L).mapHomotopyCategory _
  map {L L'} f := NatTrans.mapHomotopyCategory (F := tensorLocalSystem k L)
    (G := tensorLocalSystem k L') ((flipFunctor _ _ _).map (Functor.whiskerRight f _)) _
  map_id L := by
    refine Eq.trans ?_ (NatTrans.mapHomotopyCategory_id _ (tensorLocalSystem k L))
    congr 1
    ext M x : 4
    exact MonoidalCategory.whiskerLeft_id _ _
  map_comp {L L' L''} f g := by
    refine Eq.trans ?_ (NatTrans.mapHomotopyCategory_comp _ _ _)
    congr 1
    ext M x : 4
    exact MonoidalCategory.whiskerLeft_comp _ _ _

variable (Y) in
/-- The fibres of a complex of local systems on `Y`. -/
def fibres : HomotopyCategory (FundamentalGroupoid Y ⥤ ModuleCat.{u₁} k) (ComplexShape.up ℤ) ⥤
    FundamentalGroupoid Y ⥤ HomotopyCategory (ModuleCat.{u₁} k) (ComplexShape.up ℤ) :=
  Functor.flip
    { obj x := ((evaluation _ (ModuleCat.{u₁} k)).obj x).mapHomotopyCategory _
      map γ := NatTrans.mapHomotopyCategory ((evaluation _ _).map γ) _
      map_id x := by rw [CategoryTheory.Functor.map_id, NatTrans.mapHomotopyCategory_id]
      map_comp γ γ' := by
        rw [CategoryTheory.Functor.map_comp, NatTrans.mapHomotopyCategory_comp] }

/-- The fibres of the external product of `M` with the local system of a representation `V`
are the tensor products of `M` with `V`. -/
theorem nonempty_fibres_iso (σ : FundamentalGroupoid X ⥤ SingleObj G)
    (P : ObjectProperty (HomotopyCategory (ModuleCat.{u₁} k) (ComplexShape.up ℤ))) (hP : ∀ K, P K)
    (I : LocallyDiscrete FintypeCat.{u₀}) :
    Nonempty (((associatedModules (k := k) (powerLocalSystem σ I.as) ⋙
      externalProduct k (I.as → X)) ⋙ (Functor.whiskeringLeft _ _ _).obj P.ι) ⋙
        (Functor.whiskeringRight _ _ _).obj (fibres k (I.as → X) ⋙
          (Functor.whiskeringRight _ _ _).obj (P.lift (𝟭 _) hP)) ≅
      (complexAction k P hP σ).app I ⋙ (Functor.whiskeringRight _ _ _).obj (ObjectProperty.ι _) ⋙
        flipFunctor _ _ _) := by
  refine ⟨NatIso.ofComponents (fun V => NatIso.ofComponents (fun F => NatIso.ofComponents
    (fun x => Iso.refl _) ?_) ?_) ?_⟩
  · intro x y γ
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro F F' f
    obtain ⟨⟨f⟩⟩ := f
    ext x : 2
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro V V' f
    ext F x : 4
    exact (Category.comp_id _).trans (Category.id_comp _).symm

variable (Q : ObjectProperty (HiggsStack p A))
  (hQ : ∀ {a b : HiggsStack p A} (_ : a ⟶ b), Q b → Q a)

/-- The sheaves `M ⊗ E` for one sheaf `E` with singular support `Q` and the complexes `M` of
vector spaces. -/
abbrev eigensheaves : Bun.Sheaves.{u₁ + 1, u₁} p A ⊤ :=
  Bun.Sheaves.model (HomotopyCategory (ModuleCat.{u₁} k) (ComplexShape.up ℤ)) Q hQ

instance : Linear k (eigensheaves k Q hQ).Shv :=
  inferInstanceAs (Linear k (HomotopyCategory (ModuleCat.{u₁} k) (ComplexShape.up ℤ)))

/-- The Hecke functors of an eigensheaf `E` with eigenvalue `σ`. A representation `V` takes
`M ⊗ E` to the external product of `M ⊗ E` with the local system that `σ` makes of `V`. -/
def eigenHecke (σ : FundamentalGroupoid X ⥤ SingleObj G) (I : LocallyDiscrete FintypeCat.{u₀}) :
    (repPowers.{u₀} k G).obj I ⥤ (eigensheaves k Q hQ).Shv ⥤
      HomotopyCategory (FundamentalGroupoid (I.as → X) ⥤ ModuleCat.{u₁} k) (ComplexShape.up ℤ) :=
  associatedModules (powerLocalSystem σ I.as) ⋙ externalProduct k (I.as → X)

variable (hN : Q ≤ globalNilpotentCone p A)

include hN in
/-- They are nilpotent when `E` is. -/
theorem nilpotent_eigensheaves (F : (eigensheaves k Q hQ).Shv) :
    (eigensheaves k Q hQ).nilpotent F := fun _ ha => hN _ ha.2

/-- **Example.** Let `E` be a nilpotent Hecke eigensheaf with eigenvalue `σ`. On the sheaves
`M ⊗ E`, for complexes `M` of vector spaces, the Hecke functors give rise to an action of `Rep(G)`.
The sheaves on `Bun_G × X^I` that occur are the complexes of local systems on `X^I`, tensored with
`E`.
Catalogue: rt-con-hecke-action-action-rep-x-lisse-shvnilp. -/
theorem exists_eigenAction (σ : FundamentalGroupoid X ⥤ SingleObj G) :
    ∃ H : LisseHeckeAction k G X (eigensheaves k Q hQ) (eigenHecke k Q hQ σ) (fun _ => 𝟭 _)
      fun I => fibres k (I.as → X) ⋙ (Functor.whiskeringRight _ _ _).obj
        (ObjectProperty.lift _ (𝟭 _) (nilpotent_eigensheaves k Q hQ hN)),
        H.toDiagramAction = complexAction k _ (nilpotent_eigensheaves k Q hQ hN) σ :=
  ⟨⟨_, fun I => ⟨eigenHecke k Q hQ σ I ⋙ (Functor.whiskeringLeft _ _ _).obj
    (eigensheaves k Q hQ).nilpotent.ι, ⟨Functor.isoWhiskerLeft _ Functor.whiskeringRightObjIdIso ≪≫
      Functor.rightUnitor _⟩, nonempty_fibres_iso k σ _ _ I⟩⟩, rfl⟩

end Eigensheaf

end ComplementaryLemmas.LisseHeckeAction

namespace ComplementaryLemmas.CanonicalSubspaces

open LieAlgebra LieAlgebra.PrincipalTriple

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {𝔟 : LieSubalgebra ℂ 𝔤}

/-- The element `e` spans part of the degree `1`. -/
theorem e_mem_space (τ : PrincipalTriple 𝔟) : (⟨τ.e, τ.e_mem⟩ : 𝔟) ∈ τ.space 1 :=
  ⟨lie_self _, by simpa using τ.isSl2Triple.lie_h_e_smul ℂ⟩

variable [FiniteDimensional ℂ 𝔤]

/-- There is nothing in negative degrees. -/
theorem space_eq_bot_of_neg (τ : PrincipalTriple 𝔟) {i : ℤ} (hi : i < 0) : τ.space i = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  by_contra h0
  have hp : τ.isSl2Triple.HasPrimitiveVectorWith (x : 𝔤) (2 * i : ℂ) :=
    ⟨fun h => h0 (Subtype.ext h), hx.2, hx.1⟩
  obtain ⟨n, hn⟩ := hp.exists_nat
  have : (2 * i : ℤ) = n := by exact_mod_cast hn
  omega

/-- The map `e^{ad x}` is a polynomial in `ad x`. -/
theorem expAdjoint_mem_adjoin (x : 𝔤) : expAdjoint x 1 ∈ Algebra.adjoin ℂ {ad ℂ 𝔤 x} := by
  let _ := moduleTopology ℂ (Module.End ℂ 𝔤)
  have _ : IsModuleTopology ℂ (Module.End ℂ 𝔤) := ⟨rfl⟩
  have _ := IsModuleTopology.isTopologicalRing ℂ (Module.End ℂ 𝔤)
  have _ := IsModuleTopology.toContinuousSMul ℂ (Module.End ℂ 𝔤)
  have _ : T2Space (Module.End ℂ 𝔤) :=
    .of_injective_continuous (Module.finBasis ℂ (Module.End ℂ 𝔤)).equivFun.injective
      (IsModuleTopology.continuous_of_linearMap
        (Module.finBasis ℂ (Module.End ℂ 𝔤)).equivFun.toLinearMap)
  let _ := Algebra.compHom (Module.End ℂ 𝔤) (algebraMap ℚ ℂ)
  have _ : IsScalarTower ℚ ℂ (Module.End ℂ 𝔤) := IsScalarTower.of_compHom ℚ ℂ _
  refine NormedSpace.exp_mem (R := ℂ) ?_ ?_
  · exact (Subalgebra.toSubmodule (Algebra.adjoin ℂ {ad ℂ 𝔤 x})).closed_of_finiteDimensional
  · rw [one_smul]
    exact Algebra.self_mem_adjoin_singleton ℂ _

/-- The map `e^{ad x}` for `x ∈ 𝔟` preserves `𝔟`. -/
theorem expAdjoint_mem {x y : 𝔤} (hx : x ∈ 𝔟) (hy : y ∈ 𝔟) : expAdjoint x 1 y ∈ 𝔟 := by
  have h := expAdjoint_mem_adjoin x
  generalize expAdjoint x 1 = φ at h ⊢
  induction h using Algebra.adjoin_induction generalizing y with
  | mem f hf => exact (Set.mem_singleton_iff.1 hf) ▸ 𝔟.lie_mem hx hy
  | algebraMap c => exact 𝔟.smul_mem c hy
  | add f g _ _ hf hg => exact 𝔟.add_mem (hf hy) (hg hy)
  | mul f g _ _ hf hg => exact hf (hg hy)

/-- The map `e^{ad x}` is an automorphism of `𝔤`. -/
theorem exists_expAdjoint_apply (x : 𝔤) : ∃ φ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤, ∀ y, expAdjoint x 1 y = φ y :=
  let ⟨φ, hφ, _⟩ := exists_expAdjoint_path x
  ⟨φ 1, fun y => (LinearMap.congr_fun (hφ 1) y).symm⟩

omit [FiniteDimensional ℂ 𝔤] in
/-- An automorphism takes principal nilpotent elements to such elements. -/
theorem isPrincipalNilpotent_map (φ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) {h e f : 𝔤} (t : IsSl2Triple h e f)
    (he : IsPrincipalNilpotent ℂ e) : IsPrincipalNilpotent ℂ (φ e) := by
  have had (y : 𝔤) : ad ℂ 𝔤 (φ e) (φ y) = φ (ad ℂ 𝔤 e y) := (LieEquiv.map_lie φ e y).symm
  refine ⟨?_, ?_, fun y => ?_⟩
  · obtain ⟨n, hn⟩ := he.1
    have hpow (m : ℕ) (y : 𝔤) : (ad ℂ 𝔤 (φ e) ^ m) (φ y) = φ ((ad ℂ 𝔤 e ^ m) y) := by
      induction m generalizing y with
      | zero => rfl
      | succ m ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, had, ih]
    refine ⟨n, LinearMap.ext fun y => ?_⟩
    rw [← φ.apply_symm_apply y, hpow, hn, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  · have h2 : φ e = ⁅φ ((2 : ℂ)⁻¹ • h), φ e⁆ := by
      rw [← LieEquiv.map_lie, smul_lie, t.lie_h_e_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]
    rw [h2]
    exact LieSubmodule.lie_mem_lie trivial trivial
  · have hk : (ad ℂ 𝔤 (φ e)).ker = (ad ℂ 𝔤 e).ker.map φ.toLinearEquiv.toLinearMap := by
      ext z
      constructor
      · intro hz
        refine ⟨φ.symm z, φ.injective ((had _).symm.trans ?_), φ.apply_symm_apply z⟩
        rw [φ.apply_symm_apply]
        exact (LinearMap.mem_ker.1 hz).trans (map_zero φ).symm
      · rintro ⟨y, hy, rfl⟩
        exact (had y).trans ((congrArg φ hy).trans (map_zero φ))
    rw [hk, LinearEquiv.finrank_map_eq]
    exact he.2.2 y

/-- The triple to which `e^{ad x}`, for `x ∈ 𝔟`, takes a triple `τ`. -/
def conj {x : 𝔤} (hx : x ∈ 𝔟) (τ : PrincipalTriple 𝔟) : PrincipalTriple 𝔟 where
  h := expAdjoint x 1 τ.h
  e := expAdjoint x 1 τ.e
  f := expAdjoint x 1 τ.f
  isSl2Triple := by
    obtain ⟨φ, hφ⟩ := exists_expAdjoint_apply x
    have t := τ.isSl2Triple
    simp only [hφ]
    exact
      { h_ne_zero := fun h => t.h_ne_zero (φ.injective (h.trans (map_zero φ).symm))
        lie_e_f := by rw [← LieEquiv.map_lie, t.lie_e_f]
        lie_h_e_nsmul := by rw [← LieEquiv.map_lie, t.lie_h_e_nsmul, map_nsmul]
        lie_h_f_nsmul := by rw [← LieEquiv.map_lie, t.lie_h_f_nsmul, map_neg, map_nsmul] }
  isPrincipalNilpotent := by
    obtain ⟨φ, hφ⟩ := exists_expAdjoint_apply x
    rw [hφ]
    exact isPrincipalNilpotent_map φ τ.isSl2Triple τ.isPrincipalNilpotent
  h_mem := expAdjoint_mem hx τ.h_mem
  e_mem := expAdjoint_mem hx τ.e_mem

/-- The map `e^{ad x}`, for `x ∈ 𝔟`, takes the canonical subspace of `τ` to that of the triple to
which it takes `τ`. -/
theorem expAdjoint_mem_space {x : 𝔤} (hx : x ∈ 𝔟) (τ : PrincipalTriple 𝔟) {i : ℤ} {v : 𝔟}
    (hv : v ∈ τ.space i) :
    (⟨expAdjoint x 1 v, expAdjoint_mem hx v.2⟩ : 𝔟) ∈ (conj hx τ).space i := by
  obtain ⟨φ, hφ⟩ := exists_expAdjoint_apply x
  constructor
  · change ⁅expAdjoint x 1 τ.e, expAdjoint x 1 v⁆ = 0
    rw [hφ, hφ, ← LieEquiv.map_lie, hv.1, map_zero]
  · change ⁅expAdjoint x 1 τ.h, expAdjoint x 1 v⁆ = (2 * i : ℂ) • expAdjoint x 1 (v : 𝔤)
    rw [hφ, hφ, ← LieEquiv.map_lie, hv.2, map_smul]

/-- Two triples with the same `h` and `e` are equal. -/
theorem ext_of_h_e {τ τ' : PrincipalTriple 𝔟} (hh : τ.h = τ'.h) (he : τ.e = τ'.e) : τ = τ' := by
  suffices hf : τ.f = τ'.f by
    cases τ
    cases τ'
    congr
  have t := τ.isSl2Triple
  have t' := τ'.isSl2Triple
  by_contra h0
  have hp : t.HasPrimitiveVectorWith (τ.f - τ'.f) (-2 : ℂ) := by
    refine ⟨sub_ne_zero.2 h0, ?_, ?_⟩
    · rw [lie_sub, t.lie_h_f_nsmul, hh, t'.lie_h_f_nsmul]
      module
    · rw [lie_sub, t.lie_e_f, he, t'.lie_e_f, hh, sub_self]
  obtain ⟨n, hn⟩ := hp.exists_nat
  have : (-2 : ℤ) = n := by exact_mod_cast hn
  omega

/-- The product `e^{ad x₁} ⋯ e^{ad xₙ}`. -/
def expProd (l : List 𝔤) : Module.End ℂ 𝔤 :=
  l.foldr (fun x φ => expAdjoint x 1 ∘ₗ φ) LinearMap.id

theorem expProd_append (l l' : List 𝔤) : expProd (l ++ l') = expProd l ∘ₗ expProd l' := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change expAdjoint x 1 ∘ₗ expProd (l ++ l') = _
    rw [ih]
    rfl

theorem expAdjoint_neg_comp (x : 𝔤) : expAdjoint (-x) 1 ∘ₗ expAdjoint x 1 = LinearMap.id := by
  have h : expAdjoint (-x) 1 = expAdjoint x (-1) := by
    simp [expAdjoint]
  ext y
  rw [h, LinearMap.comp_apply, ← (hasDerivAt_expAdjoint x y 0 (-1)).2.2 1, neg_add_cancel,
    (hasDerivAt_expAdjoint x y 0 0).2.1, LinearMap.id_apply]

/-- The inverse of a product of exponentials is one. -/
theorem expProd_reverse_comp (l : List 𝔤) :
    expProd (l.map Neg.neg).reverse ∘ₗ expProd l = LinearMap.id := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.reverse_cons, expProd_append]
    change (expProd _ ∘ₗ (expAdjoint (-x) 1 ∘ₗ LinearMap.id)) ∘ₗ (expAdjoint x 1 ∘ₗ expProd l) = _
    ext y
    have h := LinearMap.congr_fun (expAdjoint_neg_comp x) (expProd l y)
    exact (congrArg (expProd (l.map Neg.neg).reverse) h).trans (LinearMap.congr_fun ih y)

theorem expProd_injective (l : List 𝔤) : Function.Injective (expProd l) :=
  Function.LeftInverse.injective fun y => LinearMap.congr_fun (expProd_reverse_comp l) y

/-- A product of exponentials of elements of `𝔟` takes a triple to a triple. -/
theorem exists_eq_expProd {l : List 𝔤} (hl : ∀ x ∈ l, x ∈ 𝔟) (τ : PrincipalTriple 𝔟) :
    ∃ τ' : PrincipalTriple 𝔟, τ'.h = expProd l τ.h ∧ τ'.e = expProd l τ.e := by
  induction l with
  | nil => exact ⟨τ, rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨τ', hh, he⟩ := ih hl
    exact ⟨conj hx τ', congrArg (expAdjoint x 1) hh, congrArg (expAdjoint x 1) he⟩

/-- The products of exponentials take the elements of a family in `V^abs` into each other. -/
theorem expProd_apply_of_mem_absSpace {i : ℤ} {v : ∀ τ : PrincipalTriple 𝔟, τ.space i}
    (hv : v ∈ absSpace 𝔟 i) {l : List 𝔤} (hl : ∀ x ∈ l, x ∈ 𝔟) {τ τ' : PrincipalTriple 𝔟}
    (hh : expProd l τ.h = τ'.h) (he : expProd l τ.e = τ'.e) :
    expProd l (v τ : 𝔟) = ((v τ' : 𝔟) : 𝔤) := by
  induction l generalizing τ' with
  | nil =>
    obtain rfl := ext_of_h_e hh he
    rfl
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨τ₁, h₁, e₁⟩ := exists_eq_expProd hl τ
    have hh' : expAdjoint x 1 τ₁.h = τ'.h := (congrArg (expAdjoint x 1) h₁).trans hh
    have he' : expAdjoint x 1 τ₁.e = τ'.e := (congrArg (expAdjoint x 1) e₁).trans he
    have hc : conj hx τ₁ = τ' := ext_of_h_e hh' he'
    exact (congrArg (expAdjoint x 1) (ih hl h₁.symm e₁.symm)).trans
      (hv τ₁ τ' x hx hh' he' (congrArg LieAlgebra.PrincipalTriple.f hc))

/-- A product of exponentials of elements of `𝔟` that takes the triple `τ` to `τ'` takes the
canonical subspace of `τ` to that of `τ'`. -/
theorem expProd_mem_space {l : List 𝔤} (hl : ∀ x ∈ l, x ∈ 𝔟) {τ τ' : PrincipalTriple 𝔟}
    (hh : expProd l τ.h = τ'.h) (he : expProd l τ.e = τ'.e) {i : ℤ} {v : 𝔟} (hv : v ∈ τ.space i) :
    ∃ w ∈ τ'.space i, (w : 𝔤) = expProd l v := by
  induction l generalizing τ' with
  | nil =>
    obtain rfl := ext_of_h_e hh he
    exact ⟨v, hv, rfl⟩
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨τ₁, h₁, e₁⟩ := exists_eq_expProd hl τ
    obtain ⟨w, hw, hwv⟩ := ih hl h₁.symm e₁.symm
    have hc : conj hx τ₁ = τ' := ext_of_h_e ((congrArg (expAdjoint x 1) h₁).trans hh)
      ((congrArg (expAdjoint x 1) e₁).trans he)
    exact ⟨_, hc ▸ expAdjoint_mem_space hx τ₁ hw, congrArg (expAdjoint x 1) hwv⟩

/-- If the group generated by the `e^{ad x}`, `x ∈ 𝔟`, acts simply transitively on the triples, then
`V^abs` is canonically isomorphic to the canonical subspace of every triple. -/
theorem bijective_eval (h₁ : ∀ τ τ' : PrincipalTriple 𝔟, ∃ l : List 𝔤, (∀ x ∈ l, x ∈ 𝔟) ∧
      expProd l τ.h = τ'.h ∧ expProd l τ.e = τ'.e)
    (h₂ : ∀ (τ : PrincipalTriple 𝔟) (l : List 𝔤), (∀ x ∈ l, x ∈ 𝔟) → expProd l τ.h = τ.h →
      expProd l τ.e = τ.e → expProd l = LinearMap.id) (τ : PrincipalTriple 𝔟) (i : ℤ) :
    Function.Bijective fun v : absSpace 𝔟 i => v.1 τ := by
  constructor
  · intro v w hvw
    refine Subtype.ext (funext fun τ' => ?_)
    obtain ⟨l, hl, hh, he⟩ := h₁ τ τ'
    refine Subtype.ext (Subtype.ext ?_)
    rw [← expProd_apply_of_mem_absSpace v.2 hl hh he, ← expProd_apply_of_mem_absSpace w.2 hl hh he]
    exact congrArg (fun u : τ.space i => expProd l (u : 𝔟)) hvw
  · intro w
    choose l hl hh he using h₁ τ
    choose u hu huw using fun τ' => expProd_mem_space (hl τ') (hh τ') (he τ') w.2
    refine ⟨⟨fun τ' => ⟨u τ', hu τ'⟩, fun τ₁ τ₂ x hx hx₁ hx₂ _ => ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
    · change expAdjoint x 1 (u τ₁ : 𝔤) = u τ₂
      rw [huw, huw]
      have hinv (y : 𝔤) : expProd ((l τ₂).map Neg.neg).reverse (expProd (l τ₂) y) = y :=
        LinearMap.congr_fun (expProd_reverse_comp (l τ₂)) y
      have happ (y : 𝔤) : expProd (((l τ₂).map Neg.neg).reverse ++ x :: l τ₁) y =
          expProd ((l τ₂).map Neg.neg).reverse (expAdjoint x 1 (expProd (l τ₁) y)) :=
        LinearMap.congr_fun (expProd_append _ _) y
      refine expProd_injective ((l τ₂).map Neg.neg).reverse (Eq.trans ?_ (hinv _).symm)
      rw [← happ, h₂ τ (((l τ₂).map Neg.neg).reverse ++ x :: l τ₁) ?_ ?_ ?_, LinearMap.id_apply]
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
          exact neg_mem (hl τ₂ z hz)
        · rcases List.mem_cons.1 hy with rfl | hy
          exacts [hx, hl τ₁ y hy]
      · rw [happ, hh, hx₁, ← hh τ₂, hinv]
      · rw [happ, he, hx₂, ← he τ₂, hinv]
    · exact (huw τ).trans (LinearMap.congr_fun (h₂ τ (l τ) (hl τ) (hh τ) (he τ)) (w : 𝔟))

section SpecialLinear

open LieAlgebra.SpecialLinear PrincipalTriple

/-- The subalgebra of the upper triangular matrices in `sl_n`. -/
def borel (n : ℕ) : LieSubalgebra ℂ (sl (Fin n) ℂ) where
  carrier := {x | ∀ i j, j < i → x.1 i j = 0}
  add_mem' ha hb i j hij := (congrArg₂ (· + ·) (ha i j hij) (hb i j hij)).trans (add_zero 0)
  zero_mem' _ _ _ := rfl
  smul_mem' c _ ha i j hij := (congrArg (c * ·) (ha i j hij)).trans (mul_zero c)
  lie_mem' {a b} ha hb i j hij := by
    change (a.1 * b.1 - b.1 * a.1) i j = 0
    rw [Matrix.sub_apply, (upper n).mul_mem ha hb i j hij, (upper n).mul_mem hb ha i j hij,
      sub_zero]

/-- The standard triple of `sl_n` for `n ≥ 2`. -/
def standard (n : ℕ) : PrincipalTriple (borel (n + 2)) where
  h := slH (n + 2)
  e := slE (n + 2)
  f := slF (n + 2)
  isSl2Triple := isSl2Triple_std
  isPrincipalNilpotent := isPrincipalNilpotent_stdE (by omega)
  h_mem i j hij := Matrix.diagonal_apply_ne _ hij.ne'
  e_mem i j hij := if_neg (by have := Fin.lt_def.1 hij; omega)

variable {n : ℕ} {𝔟 : LieSubalgebra ℂ (sl (Fin n) ℂ)}
  (h𝔟 : ∀ x, x ∈ 𝔟 ↔ ∀ i j, j < i → x.1 i j = 0)

include h𝔟

/-- The degrees of the canonical subspaces of the Borel subalgebra of `sl_n` are the exponents
`1, …, n - 1`, each once. -/
theorem finrank_space (τ : PrincipalTriple 𝔟) (i : ℤ) :
    Module.finrank ℂ (τ.space i) = if 0 < i ∧ i < n then 1 else 0 := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [space_eq_bot_of_neg τ hi, finrank_bot, if_neg (by omega)]
  lift i to ℕ using hi
  have h := finrank_invariants h𝔟 τ.isSl2Triple τ.h_mem τ.e_mem τ.isPrincipalNilpotent i
  have hs : (τ.space i).map 𝔟.toSubmodule.subtype = 𝔟.toSubmodule ⊓
      (ad ℂ (sl (Fin n) ℂ) τ.e).ker ⊓ Module.End.eigenspace (ad ℂ (sl (Fin n) ℂ) τ.h) (2 * i) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y.2, hy.1⟩, Module.End.mem_eigenspace_iff.2 hy.2⟩
    · rintro ⟨⟨hx, hx'⟩, hx''⟩
      exact ⟨⟨x, hx⟩, ⟨hx', Module.End.mem_eigenspace_iff.1 hx''⟩, rfl⟩
  rw [← hs] at h
  exact (Submodule.finrank_map_subtype_eq 𝔟.toSubmodule (τ.space i)).symm.trans
    (h.trans (if_congr (by rw [Nat.cast_pos, Nat.cast_lt]) rfl rfl))

/-- The canonical subspaces of the Borel subalgebra of `sl_n` have no part of degree zero. For the
triple of the block `sl₂` in `sl₃`, which is not principal, there would be one. -/
theorem space_zero_eq_bot (τ : PrincipalTriple 𝔟) : τ.space 0 = ⊥ :=
  Submodule.finrank_eq_zero.1 (finrank_space h𝔟 τ 0)

/-- For the Borel subalgebra of `sl_n` the space `V^abs` is canonically isomorphic to the canonical
subspace of every triple. -/
theorem bijective_eval_of_upper (τ : PrincipalTriple 𝔟) (i : ℤ) :
    Function.Bijective fun v : absSpace 𝔟 i => v.1 τ := by
  refine bijective_eval (fun τ τ' => ?_) (fun τ l hl hh he => ?_) τ i
  · obtain ⟨x, hx, y, hy, hh, he, -⟩ := exists_expAdjoint_eq h𝔟 τ.isSl2Triple τ.h_mem τ.e_mem
      τ.isPrincipalNilpotent τ'.isSl2Triple τ'.h_mem τ'.e_mem τ'.isPrincipalNilpotent
    exact ⟨[x, y], by simp [hx, hy], hh, he⟩
  · refine eq_one_of_mem_closure h𝔟 τ.isSl2Triple τ.h_mem τ.e_mem τ.isPrincipalNilpotent ?_ hh he
    clear hl hh he
    induction l with
    | nil => exact one_mem _
    | cons x l ih => exact mul_mem (Submonoid.subset_closure ⟨x, rfl⟩) ih

/-- The graded dimension of `V^abs` for `sl_n`: one for each of the exponents `1, …, n - 1`. -/
theorem finrank_absSpace (hn : 2 ≤ n) (i : ℤ) :
    Module.finrank ℂ (absSpace 𝔟 i) = if 0 < i ∧ i < n then 1 else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain rfl : 𝔟 = borel (n + 2) := LieSubalgebra.ext _ _ h𝔟
  let ev : absSpace (borel (n + 2)) i →ₗ[ℂ] (standard n).space i :=
    LinearMap.proj (standard n) ∘ₗ (absSpace (borel (n + 2)) i).subtype
  exact (LinearEquiv.ofBijective ev (bijective_eval_of_upper h𝔟 _ i)).finrank_eq.trans
    (finrank_space h𝔟 _ i)

end SpecialLinear

end ComplementaryLemmas.CanonicalSubspaces
