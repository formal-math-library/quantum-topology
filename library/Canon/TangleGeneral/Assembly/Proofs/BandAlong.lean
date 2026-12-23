import Canon.TangleGeneral.Assembly.Proofs.BandFibre
import Canon.TangleGeneral.Assembly.Proofs.BandReceiver
import Canon.TangleGeneral.Glued.Proofs.SlicesAlongIso

/-!
# Slices of a band inside the labels

A space isomorphic to the band over the parameters reads configurations on its slices as the band
does.  So there too reading at a vertex is a weak equivalence as soon as reading the theories on
the slice is one.

## Main definitions

* `TangleGeneral.Glued.alongSndMap`: maps over a product, on the families over its slices.

## Main results

* `TangleGeneral.isWeakEquivalence_slice_read_along`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherTangle TangleGeneral.Labels
open TangleGeneral.Glued
open TangleGeneral.Descent (Planes singularSpace singPlanes)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

namespace Glued

variable {S T Y V V₁ Y' Y₁' : SSet.{0}} {ε : V ⟶ S ⊗ T} {ε₁ : V₁ ⟶ S ⊗ T}

/-- A map over a product, on the families over its slices. -/
def alongSndMap (f : V₁ ⟶ V) (hf : f ≫ ε = ε₁) : alongSnd ε₁ ⟶ alongSnd ε :=
  pullback.map _ _ _ _ ((ihom S).map f) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← Functor.map_comp, hf]) (by simp)

/-- It lies over the parameters. -/
theorem alongSndMap_proj (f : V₁ ⟶ V) (hf : f ≫ ε = ε₁) :
    alongSndMap f hf ≫ alongSndProj ε = alongSndProj ε₁ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

variable {label : Y ⟶ T} {label' : Y' ⟶ S ⊗ T} {b : Y' ⟶ Y} {label₁' : Y₁' ⟶ S ⊗ T}
  {b₁ : Y₁' ⟶ Y}

/-- Reading on slices commutes with maps over the product. -/
theorem toSlices_alongSndMap (sq₁ : IsPullback label₁' b₁ (snd S T) label)
    (sq : IsPullback label' b (snd S T) label) (d₁ : Y₁' ⟶ V₁) (hd₁ : d₁ ≫ ε₁ = label₁')
    (d : Y' ⟶ V) (hd : d ≫ ε = label') (f : V₁ ⟶ V) (hf : f ≫ ε = ε₁) (g : Y₁' ⟶ Y')
    (hg : g ≫ label' = label₁') (hgb : g ≫ b = b₁) (h : d₁ ≫ f = g ≫ d) :
    toSlices sq₁ d₁ hd₁ ≫ alongSndMap f hf = toSlices sq d hd := by
  have hs : slicePoint sq₁ ≫ g = slicePoint sq := sq.hom_ext
    (by rw [Category.assoc, hg, slicePoint, slicePoint, sq₁.lift_fst, sq.lift_fst])
    (by rw [Category.assoc, hgb, slicePoint, slicePoint, sq₁.lift_snd, sq.lift_snd])
  refine pullback.hom_ext ?_ ?_
  · simp only [toSlices, alongSndMap, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    rw [← MonoidalClosed.curry_natural_right, Category.assoc, h, ← Category.assoc, hs]
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (alongSndMap_proj f hf)).trans
      (toSlices_proj _ _ _))).trans (toSlices_proj _ _ _).symm

end Glued

variable {r e n : ℕ} {T E : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ singularSpace P) (π : C(P × B, Planes r e n)) {X : Type} [TopologicalSpace X]
  (πX : C(X, Planes r e n)) (b : C(P × B, X)) (hb : ∀ z, πX (b z) = π z)
  {Z : Local.Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)

/-- The configurations over a space over the band, among those over the band. -/
def overBandAlong (u : E ⟶ singularSpace B ⊗ T) :
    overBand c (baseOver (bandBase q π)) (u ≫ snd (singularSpace B) T) ⟶
      overBand c (baseOver (bandBase q π)) (snd (singularSpace B) T) :=
  pullback.map _ _ _ _ (𝟙 _) u (𝟙 _) (by simp) (by simp)

/-- The values on a space over the band, among those on the band. -/
def valuesAlong (u : E ⟶ singularSpace B ⊗ T) :
    pullback (Descent.proj r c) ((u ≫ bandSimplices q b) ≫ singPlanes πX) ⟶
      pullback (Descent.proj r c) (bandPlaneSimplices q πX b) :=
  pullback.map _ _ _ _ (𝟙 _) u (𝟙 _) (by simp) (by simp)

/-- A configuration is its parameter with its map read there. -/
theorem overSimplex_eq {N : ℕ} {T' : SSet.{0}} {P' : (Functor.Elements T')ᵒᵖ ⥤ Local.Diagram N}
    {Z' : Local.Diagram N} {L : SimplexCategoryᵒᵖ} (x : OverSimplex P' Z' L) {s : T'.obj L}
    (h : T'.map (𝟙 L) x.base = s) : x = ⟨s, x.read (𝟙 L) h⟩ :=
  OverSimplex.ext' (by simpa using h) rfl

/-- Configurations over a space over the band are read there as on the band. -/
theorem bandHom_along (u : E ⟶ singularSpace B ⊗ T) :
    bandHom c (baseOver (bandBase q π)) (u ≫ snd (singularSpace B) T)
        ((u ≫ bandSimplices q b) ≫ singPlanes πX) (bandMembersAlong q π πX b hb u rfl rfl)
        (membersBase_bandMembersAlong q π πX b hb u rfl rfl) =
      overBandAlong q π c u ≫
        bandHom c (baseOver (bandBase q π)) (snd (singularSpace B) T) (bandPlaneSimplices q πX b)
          (bandMembers q π πX b hb) (membersBase_bandMembers q π πX b hb) := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (show overBandAlong q π c u ≫
    pullback.snd (configurationsLabel c (baseOver (bandBase q π))) (snd (singularSpace B) T) =
      pullback.snd _ _ ≫ u from pullback.lift_snd _ _ _) L) z
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (show overBandAlong q π c u ≫
    pullback.fst (configurationsLabel c (baseOver (bandBase q π))) (snd (singularSpace B) T) =
      pullback.fst _ _ from (pullback.lift_fst _ _ _).trans (Category.comp_id _)) L) z
  refine (bandSimplex_eq c _ _ _ _ (membersBase_bandMembers q π πX b hb)
    ((overBandAlong q π c u).app L z)
    (u.app L ((pullback.snd _ _ : overBand c (baseOver (bandBase q π))
      (u ≫ snd (singularSpace B) T) ⟶ E).app L z)) h₂
    (overBandMap c (baseOver (bandBase q π)) (u ≫ snd (singularSpace B) T) z)
    ((congrArg (fun v ↦ (pullback.fst _ _ : bandFibre q π c ⟶ bandSpace q π Z).app L v) h₁).trans
      (overSimplex_eq _ _))
    (bandSimplex c _ _ _ _ (membersBase_bandMembersAlong q π πX b hb u rfl rfl) z) rfl
    fun h ↦ ?_).symm
  refine (congrArg (· ≫ _) (Descent.act_id _ h)).trans ((Category.id_comp _).trans ?_)
  exact congrArg (fun v ↦ v ≫ overBandMap c (baseOver (bandBase q π))
    (u ≫ snd (singularSpace B) T) z) ((Category.id_comp _).trans (Category.comp_id _))

/-- **Reading at a vertex on a space isomorphic to the band is a weak equivalence** when reading
the theories on the slice is one. -/
theorem isWeakEquivalence_slice_read_along (θ : singularSpace B ⊗ T ≅ E) {p : E ⟶ T}
    (hθ : θ.hom ≫ p = snd (singularSpace B) T) (hp : p = θ.inv ≫ snd (singularSpace B) T)
    {ψ : E ⟶ singularSpace X} (hψ : ψ = θ.inv ≫ bandSimplices q b) (hZ : Local.IsTarget Z)
    (t : T _⦋0⦌) (hread : Canon.IsWeakEquivalence (Descent.reading c (slicePlanes q π t))) :
    Canon.IsWeakEquivalence
      (pullback.map (configurationsLabel c (baseOver (bandBase q π))) (SSet.const (X := Δ[0]) t)
        (alongSndProj (pullback.snd (Descent.proj r c) (ψ ≫ singPlanes πX) ≫ θ.inv)) (SSet.const t)
        (toSlices (isPullback_comp_iso_inv θ hθ
          (IsPullback.of_hasPullback (configurationsLabel c (baseOver (bandBase q π))) p).flip)
          (bandValue c (baseOver (bandBase q π)) p (ψ ≫ singPlanes πX)
            (bandMembersAlong q π πX b hb θ.inv hp hψ)
            (membersBase_bandMembersAlong q π πX b hb θ.inv hp hψ))
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ θ.inv) (bandValue_snd c _ _ _ _ _))))
        (𝟙 _) (𝟙 _) (by simp [toSlices_proj]) (by simp)) := by
  subst hp hψ
  have hf : valuesAlong q πX b c θ.inv ≫
      pullback.snd (Descent.proj r c) (bandPlaneSimplices q πX b) =
        pullback.snd _ _ ≫ θ.inv := pullback.lift_snd _ _ _
  have : IsIso (valuesAlong q πX b c θ.inv) := by
    unfold valuesAlong
    infer_instance
  have : IsIso (alongSndMap (valuesAlong q πX b c θ.inv) hf) := by
    unfold alongSndMap
    infer_instance
  have hd : bandValue c (baseOver (bandBase q π)) (θ.inv ≫ snd (singularSpace B) T)
        ((θ.inv ≫ bandSimplices q b) ≫ singPlanes πX)
        (bandMembersAlong q π πX b hb θ.inv rfl rfl)
        (membersBase_bandMembersAlong q π πX b hb θ.inv rfl rfl) ≫ valuesAlong q πX b c θ.inv =
      overBandAlong q π c θ.inv ≫
        bandValue c (baseOver (bandBase q π)) (snd (singularSpace B) T)
          (bandPlaneSimplices q πX b) (bandMembers q π πX b hb)
          (membersBase_bandMembers q π πX b hb) := by
    refine pullback.hom_ext ?_ ?_
    · simp only [valuesAlong, bandValue, pullback.map, Category.assoc, Category.comp_id,
        pullback.lift_fst, bandHom_along]
    · simp only [valuesAlong, bandValue, overBandAlong, pullback.map, Category.assoc,
        pullback.lift_snd, pullback.lift_snd_assoc]
  have key := toSlices_alongSndMap
    (isPullback_comp_iso_inv θ hθ (IsPullback.of_hasPullback
      (configurationsLabel c (baseOver (bandBase q π))) (θ.inv ≫ snd (singularSpace B) T)).flip)
    (IsPullback.of_hasPullback (configurationsLabel c (baseOver (bandBase q π)))
      (snd (singularSpace B) T)).flip _
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ θ.inv) (bandValue_snd c _ _ _ _
      (membersBase_bandMembersAlong q π πX b hb θ.inv rfl rfl))))
    _ (bandValue_snd c _ _ _ _ (membersBase_bandMembers q π πX b hb)) (valuesAlong q πX b c θ.inv)
    hf (overBandAlong q π c θ.inv) (pullback.lift_snd _ _ _)
    ((pullback.lift_fst _ _ _).trans (Category.comp_id _)) hd
  let j := pullback.map (alongSndProj (pullback.snd (Descent.proj r c)
      ((θ.inv ≫ bandSimplices q b) ≫ singPlanes πX) ≫ θ.inv)) (SSet.const (X := Δ[0]) t)
    (alongSndProj (pullback.snd (Descent.proj r c) (bandPlaneSimplices q πX b))) (SSet.const t)
    (alongSndMap (valuesAlong q πX b c θ.inv) hf) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, alongSndMap_proj]) (by simp)
  refine (Canon.IsWeakEquivalence.comp_iff_left (g := j) (.of_isIso j)).1 ?_
  refine Eq.subst (motive := Canon.IsWeakEquivalence) ?_
    (isWeakEquivalence_slice_read q π πX b hb c hZ t hread)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [j, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, key]

end TangleGeneral
