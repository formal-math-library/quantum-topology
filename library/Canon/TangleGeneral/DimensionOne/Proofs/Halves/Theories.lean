import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShapeValues
import Canon.TangleGeneral.Values.Proofs.BirthPath
import Canon.TangleGeneral.Values.Proofs.BirthPath.Reading

/-!
# The boundary of a birth from theories of configurations

Let theories on a diagram `G` be those on a part `P₀` with one cell attached, the part read from
configurations and the cell by its filler.  Let a shape `K` be locally two halves, the first read
from configurations, the second a shape in `G` which moves with the parameters, the two agreeing
through `P₀`.  Then the value on a part of `K` of a family with members in the attached step is
read from the configurations with fillers, up to homotopy.

## Main results

* `TangleGeneral.DimensionOne.rlp_lift_precomp`: maps out of a local pushout as pairs of maps.
* `TangleGeneral.DimensionOne.exists_birthReading`: the reading of the boundary of a birth.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace IsInjectivelyFibrant)
open TangleGeneral.Values (configurationFiller)
open CartesianMonoidalCategory (lift fst)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {J : Type} [SmallCategory J] {Z : J ⥤ SSet.{0}} {S : SSet.{0}}

/-- Maps out of a local pushout are, by a trivial fibration, pairs of maps agreeing on the
overlap. -/
theorem rlp_lift_precomp (hZ : IsInjectivelyFibrant Z) {A B C P : J ⥤ SSet.{0}} {a : A ⟶ B}
    {b : A ⟶ C} {u : B ⟶ P} {κ : C ⟶ P} (w : a ≫ u = b ≫ κ) [Mono (pushout.desc u κ w)]
    (h : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc u κ w) Z)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (pullback.lift (mapSpace.precomp u Z) (mapSpace.precomp κ Z)
        (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, w]) :
        mapSpace P Z ⟶ pullback (mapSpace.precomp a Z) (mapSpace.precomp b Z)) := by
  have := Canon.mapSpace.fibration_precomp (pushout.desc u κ w) hZ
  have := Canon.mapSpace.kanComplex (X := pushout a b) hZ
  have e : pullback.lift (mapSpace.precomp u Z) (mapSpace.precomp κ Z)
      (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, w]) =
      mapSpace.precomp (pushout.desc u κ w) Z ≫
        (Canon.mapSpace.isPullback_precomp (IsPushout.of_hasPushout a b) Z).isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst,
        ← Canon.mapSpace.precomp_comp, pushout.inl_desc]
    · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd,
        ← Canon.mapSpace.precomp_comp, pushout.inr_desc]
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ (Canon.IsWeakEquivalence.rlp_of_fibration h)
    (MorphismProperty.of_isIso _ _)

variable {V A B W R : J ⥤ SSet.{0}}

/-- **The boundary of a birth is read from configurations with fillers.**  `G` is locally `P₀`
with the cell `i` attached, with members `h` over the members `g` of `P₀` and `c` of the cell;
`γ`, `σ`, `α` read from configurations the theory on `P₀`, the parameter and the first half; `k`
is a family on the whole shape extending both halves.  The reading is, up to homotopy, the value
on `R` of every family on `K` read through a theory over the configuration with filler. -/
theorem exists_birthReading (hZ : IsInjectivelyFibrant Z) {b : A ⋙ tensorRight S ⟶ V} {i : A ⟶ B} {c : B ⋙ tensorRight S ⟶ W} {j : V ⟶ W}
    (w₁ : b ≫ j = Functor.whiskerRight i (tensorRight S) ≫ c) {Q : SSet.{0}}
    {β : Q ⟶ mapSpace A Z} (e : S ⊗ mapSpace V Z ⟶ Q)
    (he : e ≫ β = mapSpace.tensorEquiv A Z S _ (mapSpace.precomp b Z))
    -- theories
    {P₀ G : J ⥤ SSet.{0}} {a : A ⟶ P₀} {u : P₀ ⟶ G} {κ : B ⟶ G} (wκ : a ≫ u = i ≫ κ)
    [Mono (pushout.desc u κ wκ)]
    (hG : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc u κ wκ) Z))
    {g : P₀ ⋙ tensorRight S ⟶ V} {h : G ⋙ tensorRight S ⟶ W}
    (hg : g ≫ j = Functor.whiskerRight u (tensorRight S) ≫ h)
    (hc : Functor.whiskerRight κ (tensorRight S) ≫ h = c)
    (γ : Q ⟶ mapSpace P₀ Z) (hγa : γ ≫ mapSpace.precomp a Z = β)
    (hγ : e ≫ γ = mapSpace.tensorEquiv P₀ Z S _ (mapSpace.precomp g Z))
    (σ : Q ⟶ S) (hσ : e ≫ σ = fst S (mapSpace V Z))
    -- the two halves
    {K₀₁ K₀ K₁ K : J ⥤ SSet.{0}} {l₀ : K₀₁ ⟶ K₀} {l₁ : K₀₁ ⟶ K₁} {i₀ : K₀ ⟶ K} {i₁ : K₁ ⟶ K}
    (wK : l₀ ≫ i₀ = l₁ ≫ i₁) [Mono (pushout.desc i₀ i₁ wK)]
    (hK : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc i₀ i₁ wK) Z))
    {x₁ : K₁ ⋙ tensorRight S ⟶ G} {y : K₀₁ ⋙ tensorRight S ⟶ P₀}
    (hy : Functor.whiskerRight l₁ (tensorRight S) ≫ x₁ = y ≫ u)
    {x₀ : K₀ ⋙ tensorRight S ⟶ V} (α : Q ⟶ mapSpace K₀ Z)
    (hα : e ≫ α = mapSpace.tensorEquiv K₀ Z S _ (mapSpace.precomp x₀ Z))
    (hαy : α ≫ mapSpace.precomp l₀ Z = lift σ γ ≫ valueAt y)
    -- the family on the shape
    {k : K ⋙ tensorRight S ⟶ W} (hk₀ : Functor.whiskerRight i₀ (tensorRight S) ≫ k = x₀ ≫ j)
    (hk₁ : Functor.whiskerRight i₁ (tensorRight S) ≫ k = overParameter x₁ ≫ h)
    {r : R ⟶ K} {ρ : R ⋙ tensorRight S ⟶ W}
    (hρ : Functor.whiskerRight r (tensorRight S) ≫ k = ρ) :
    ∃ φ : pullback β (mapSpace.precomp i Z) ⟶ mapSpace R Z,
      Canon.IsHomotopic
        ((mapSpace.tensorEquiv R Z S _).symm (configurationFiller w₁ e he ≫ φ))
        (mapSpace.precomp ρ Z) ∧
      ∀ {L : SSet.{0}} (ψ : L ⟶ pullback β (mapSpace.precomp i Z)) (θ : L ⟶ mapSpace G Z)
        (q : L ⟶ mapSpace K Z),
        θ ≫ mapSpace.precomp u Z = ψ ≫ pullback.fst β (mapSpace.precomp i Z) ≫ γ →
        θ ≫ mapSpace.precomp κ Z = ψ ≫ pullback.snd β (mapSpace.precomp i Z) →
        q ≫ mapSpace.precomp i₀ Z = ψ ≫ pullback.fst β (mapSpace.precomp i Z) ≫ α →
        q ≫ mapSpace.precomp i₁ Z =
          lift (ψ ≫ pullback.fst β (mapSpace.precomp i Z) ≫ σ) θ ≫ valueAt x₁ →
        Canon.IsHomotopic (ψ ≫ φ) (q ≫ mapSpace.precomp r Z) := by
  let π := pullback.fst β (mapSpace.precomp i Z)
  let Gm : mapSpace G Z ⟶ pullback (mapSpace.precomp a Z) (mapSpace.precomp i Z) :=
    pullback.lift (mapSpace.precomp u Z) (mapSpace.precomp κ Z)
      (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, wκ])
  let m : pullback β (mapSpace.precomp i Z) ⟶
      pullback (mapSpace.precomp a Z) (mapSpace.precomp i Z) :=
    pullback.lift (π ≫ γ) (pullback.snd _ _)
      (by rw [Category.assoc, hγa]; exact pullback.condition)
  let res := pullback.fst m Gm
  have hres : (MorphismProperty.monomorphisms SSet.{0}).rlp res :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback m Gm).flip
      (rlp_lift_precomp hZ wκ hG)
  let H : mapSpace K Z ⟶ pullback (mapSpace.precomp l₀ Z) (mapSpace.precomp l₁ Z) :=
    pullback.lift (mapSpace.precomp i₀ Z) (mapSpace.precomp i₁ Z)
      (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, wK])
  have hH := rlp_lift_precomp hZ wK hK
  have hu : pullback.snd m Gm ≫ mapSpace.precomp u Z = res ≫ π ≫ γ := by
    have := congrArg (· ≫ pullback.fst _ _) (pullback.condition (f := m) (g := Gm))
    simpa only [Gm, m, res, Category.assoc, pullback.lift_fst] using this.symm
  let p : pullback m Gm ⟶ pullback (mapSpace.precomp l₀ Z) (mapSpace.precomp l₁ Z) :=
    pullback.lift (res ≫ π ≫ α) (lift (res ≫ π ≫ σ) (pullback.snd m Gm) ≫ valueAt x₁) (by
      simp only [Category.assoc, hαy, valueAt_precomp, hy, valueAt_comp,
        CartesianMonoidalCategory.comp_lift_assoc,
        CartesianMonoidalCategory.lift_whiskerLeft_assoc, hu])
  have := hH (initial.to (pullback m Gm)) (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (initial.to (mapSpace K Z)) (initial.to (pullback m Gm)) H p :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have := hres (initial.to (pullback β (mapSpace.precomp i Z)))
    (MorphismProperty.monomorphisms.infer_property _)
  have sq' : CommSq (initial.to (pullback m Gm)) (initial.to (pullback β (mapSpace.precomp i Z)))
      res (𝟙 _) := ⟨initialIsInitial.hom_ext _ _⟩
  have read : ∀ {L : SSet.{0}} (ψ : L ⟶ pullback β (mapSpace.precomp i Z))
      (θ : L ⟶ mapSpace G Z) (q : L ⟶ mapSpace K Z),
      θ ≫ mapSpace.precomp u Z = ψ ≫ π ≫ γ →
      θ ≫ mapSpace.precomp κ Z = ψ ≫ pullback.snd β (mapSpace.precomp i Z) →
      q ≫ mapSpace.precomp i₀ Z = ψ ≫ π ≫ α →
      q ≫ mapSpace.precomp i₁ Z = lift (ψ ≫ π ≫ σ) θ ≫ valueAt x₁ →
      Canon.IsHomotopic (ψ ≫ sq'.lift ≫ sq.lift) q := by
    intro L ψ θ q h₁ h₂ h₃ h₄
    let θ' : L ⟶ pullback m Gm := pullback.lift ψ θ (by
      refine pullback.hom_ext ?_ ?_
      · simp only [m, Gm, Category.assoc, pullback.lift_fst, h₁]
      · simp only [m, Gm, Category.assoc, pullback.lift_snd, h₂])
    have hθ' : θ' ≫ res = ψ := pullback.lift_fst _ _ _
    have e₁ : Canon.IsHomotopic (ψ ≫ sq'.lift) θ' := Canon.isHomotopic_of_rlp hres (by
      rw [Category.assoc, sq'.fac_right, Category.comp_id, hθ'])
    have e₂ : Canon.IsHomotopic (θ' ≫ sq.lift) q := Canon.isHomotopic_of_rlp hH (by
      rw [Category.assoc, sq.fac_right]
      refine pullback.hom_ext ?_ ?_
      · simp only [p, Category.assoc, pullback.lift_fst, h₃, reassoc_of% hθ']
      · simp only [p, Category.assoc, pullback.lift_snd, h₄,
          CartesianMonoidalCategory.comp_lift_assoc, reassoc_of% hθ']
        rw [show θ' ≫ pullback.snd m Gm = θ from pullback.lift_snd _ _ _])
    have := (e₁.postcomp sq.lift).trans e₂
    rwa [Category.assoc] at this
  refine ⟨sq'.lift ≫ sq.lift ≫ mapSpace.precomp r Z, ?_, fun ψ θ q h₁ h₂ h₃ h₄ ↦ ?_⟩
  · -- the value of a family is the one on its shape
    have hF : configurationFiller w₁ e he ≫ π = S ◁ mapSpace.precomp j Z ≫ e :=
      pullback.lift_fst _ _ _
    have key : Canon.IsHomotopic (configurationFiller w₁ e he ≫ sq'.lift ≫ sq.lift)
        (mapSpace.tensorEquiv K Z S _ (mapSpace.precomp k Z)) := by
      refine read _ (mapSpace.tensorEquiv G Z S _ (mapSpace.precomp h Z)) _ ?_ ?_ ?_ ?_
      · rw [← mapSpace.tensorEquiv_precomp, ← Canon.mapSpace.precomp_comp, ← hg,
          Canon.mapSpace.precomp_comp, Local.tensorEquiv_precompose, reassoc_of% hF, hγ]
      · rw [← mapSpace.tensorEquiv_precomp, ← Canon.mapSpace.precomp_comp, hc]
        exact (pullback.lift_snd _ _ _).symm
      · rw [← mapSpace.tensorEquiv_precomp, ← Canon.mapSpace.precomp_comp, hk₀,
          Canon.mapSpace.precomp_comp, Local.tensorEquiv_precompose, reassoc_of% hF, hα]
      · rw [← mapSpace.tensorEquiv_precomp, ← Canon.mapSpace.precomp_comp, hk₁,
          ← lift_fst_valueAt, reassoc_of% hF, hσ, CartesianMonoidalCategory.whiskerLeft_fst]
    have := Values.isHomotopic_tensorEquiv_symm hZ (key.postcomp (mapSpace.precomp r Z))
    simpa only [Category.assoc, ← mapSpace.tensorEquiv_precomp, Equiv.symm_apply_apply,
      ← Canon.mapSpace.precomp_comp, hρ] using this
  · simpa only [Category.assoc] using (read ψ θ q h₁ h₂ h₃ h₄).postcomp (mapSpace.precomp r Z)

end TangleGeneral.DimensionOne
