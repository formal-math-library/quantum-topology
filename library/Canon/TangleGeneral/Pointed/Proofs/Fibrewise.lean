import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.Tangle.Higher.EmptyLevel
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Fibrewise
import Canon.TangleGeneral.Assembly.Proofs.Relative
import Canon.TangleGeneral.Local.Proofs.Pointed

/-!
# Restrictions of maps read on the pointed maps

A map of Kan fibrations over a Kan complex is a weak equivalence if it is one on the homotopy
fibre over a point of each component.  Over a levelwise contractible base every component of
coherent transformations contains a constant one, so a restriction of coherent transformations is
a weak equivalence as soon as it is one on the pointed maps at each object.

## Main results

* `TangleGeneral.Pointed.isWeakEquivalence_of_hoFibres`
* `TangleGeneral.Pointed.isWeakEquivalence_mapSpace_of_fibres`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (toUnit toUnit_unique)

noncomputable section

namespace TangleGeneral.Pointed

/-- The map of homotopy fibre products over a map of sources over `Z`. -/
abbrev fibreMap {X Y Z W : SSet.{u}} {p : X ⟶ Z} {q : Y ⟶ Z} {f : X ⟶ Y} (w : f ≫ q = p)
    (g : W ⟶ Z) : hoPullback p g ⟶ hoPullback q g :=
  hoPullback.map f (𝟙 _) (𝟙 Z) ((Category.comp_id p).trans w.symm)
    ((Category.comp_id g).trans (Category.id_comp g).symm)

/-- Along a path the maps of homotopy fibres over its ends are weak equivalences together. -/
theorem isWeakEquivalence_fibreMap_of_path {X Y Z : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] {p : X ⟶ Z} {q : Y ⟶ Z} {f : X ⟶ Y} (w : f ≫ q = p)
    (γ : Δ[1] ⟶ Z) {g₀ g₁ : Δ[0] ⟶ Z} (h₀ : g₀ ≫ 𝟙 Z = intervalVertex 0 ≫ γ)
    (h₁ : g₁ ≫ 𝟙 Z = intervalVertex 1 ≫ γ) (h : HigherCat.IsWeakEquivalence (fibreMap w g₀)) :
    HigherCat.IsWeakEquivalence (fibreMap w g₁) := by
  have key : ∀ (v : Fin 2) {g : Δ[0] ⟶ Z} (hg : g ≫ 𝟙 Z = intervalVertex v ≫ γ),
      fibreMap w g ≫ hoPullback.map (𝟙 Y) (intervalVertex v) (𝟙 Z) (by simp) hg =
        hoPullback.map (𝟙 X) (intervalVertex v) (𝟙 Z) (by simp) hg ≫ fibreMap w γ := by
    intro v g hg
    exact hoPullback.hom_ext (by simp [fibreMap]) (by simp [fibreMap]) (by simp [fibreMap])
  have hγ : HigherCat.IsWeakEquivalence (fibreMap w γ) :=
    IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_map_const p γ 0 h₀)
      (key 0 h₀ ▸ h.comp (isWeakEquivalence_hoPullback_map_const q γ 0 h₀))
  exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_map_const q γ 1 h₁)
    ((key 1 h₁).symm ▸ (isWeakEquivalence_hoPullback_map_const p γ 1 h₁).comp hγ)

/-- Over a map into the base, the map of homotopy fibre products along two fibrations is a weak
equivalence exactly when the map of pullbacks is. -/
theorem isWeakEquivalence_fibreMap_iff {X Y Z W : SSet.{u}} {p : X ⟶ Z} {q : Y ⟶ Z} [Fibration p]
    [Fibration q] {f : X ⟶ Y} (w : f ≫ q = p) (g : W ⟶ Z) :
    HigherCat.IsWeakEquivalence (fibreMap w g) ↔ HigherCat.IsWeakEquivalence
      (pullback.map p g q g f (𝟙 W) (𝟙 Z) (by simp [w]) (by simp)) := by
  have sqp := IsPullback.of_hasPullback p g
  have sqq := IsPullback.of_hasPullback q g
  have hp := isWeakEquivalence_hoPullback_lift_of_fibration_fst sqp
  have hq := isWeakEquivalence_hoPullback_lift_of_fibration_fst sqq
  have e : pullback.map p g q g f (𝟙 W) (𝟙 Z) (by simp [w]) (by simp) ≫ hoPullback.lift sqq.w =
      hoPullback.lift sqp.w ≫ fibreMap w g := by
    rw [fibreMap, hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  exact ⟨fun h ↦ IsWeakEquivalence.of_comp_right hq (e ▸ hp.comp h),
    fun h ↦ IsWeakEquivalence.of_comp_left hp (e ▸ h.comp hq)⟩

/-- **A map of fibrations read on homotopy fibres.** A map of Kan fibrations over a Kan complex is
a weak equivalence if it is one on the homotopy fibre over a point in each component. -/
theorem isWeakEquivalence_of_hoFibres {X Y Z : SSet.{u}} [SSet.KanComplex Z] {p : X ⟶ Z}
    {q : Y ⟶ Z} [Fibration p] [Fibration q] {f : X ⟶ Y} (w : f ≫ q = p) (R : Set (Z _⦋0⦌))
    (hR : ∀ z, ∃ r ∈ R, SSet.π₀.mk r = SSet.π₀.mk z)
    (h : ∀ r ∈ R, HigherCat.IsWeakEquivalence (fibreMap w (SSet.const r : Δ[0] ⟶ Z))) :
    HigherCat.IsWeakEquivalence f := by
  have : SSet.KanComplex X := isFibrant_of_fibration p
  have : SSet.KanComplex Y := isFibrant_of_fibration q
  refine (HigherCat.Bridge.isWeakEquivalence_iff f).1
    (Canon.IsWeakEquivalence.of_fibres w fun z ↦ ?_)
  rw [HigherCat.Bridge.isWeakEquivalence_iff]
  obtain ⟨r, hr, hrz⟩ := hR z
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq Z hrz
  have hz : HigherCat.IsWeakEquivalence (fibreMap w (SSet.const z : Δ[0] ⟶ Z)) :=
    isWeakEquivalence_fibreMap_of_path w (SSet.yonedaEquiv.symm e.edge)
      (by rw [Category.comp_id, intervalVertex_zero_comp_edge])
      (by rw [Category.comp_id, intervalVertex_one_comp_edge]) (h r hr)
  exact (isWeakEquivalence_fibreMap_iff w (SSet.const z)).1 hz

variable {N : ℕ} {A₀ A B : NUpleSimplicialSpace.{u} N} {C : NUpleSimplicialSpace.{u} N}

/-- Over a levelwise contractible base every component of coherent transformations into a diagram
of Kan complexes contains the constant one at an object. -/
theorem exists_constAt_component (hC : ∀ d, SSet.KanComplex (C.obj d))
    (hA₀ : ∀ d, HigherCat.IsWeakEquivalence (toUnit (A₀.obj d))) (z : (coherentNat A₀ C) _⦋0⦌) :
    ∃ x : C.Obj, SSet.π₀.mk (coherentNat.ofNatTrans (A₀.constAt x)) = SSet.π₀.mk z := by
  have h : ∀ d, HigherCat.IsWeakEquivalence ((Local.toPoint A₀).app d) := fun d =>
    (Local.isWeakEquivalence_toUnit_representable_zero d).of_comp_right
      ((toUnit_unique ((Local.toPoint A₀).app d ≫ toUnit _) (toUnit (A₀.obj d))).symm ▸ hA₀ d)
  obtain ⟨c, hc⟩ := (HigherCat.Bridge.isWeakEquivalence_precomp h hC).bijective_mapπ₀.2
    (SSet.π₀.mk z)
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  let ev := coherentNat.evalAt (F := representable.{u} (zeroIndex N)) (G := C)
    (op (zeroIndex N)) (ULift.up (𝟙 (zeroIndex N)))
  refine ⟨ev.app _ c, ?_⟩
  have h₁ : SSet.π₀.mk
      (coherentNat.ofNatTrans ((representable.{u} (zeroIndex N)).constAt (ev.app _ c))) =
      SSet.π₀.mk c := by
    refine (Local.isWeakEquivalence_evalAt_representable (zeroIndex N) C).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine congrArg SSet.π₀.mk ((coherentNat.evalAt_ofNatTrans _ _ _).trans ?_)
    have e : toZero (zeroIndex N) = 𝟙 (zeroIndex N) := funext fun _ ↦ Subsingleton.elim _ _
    refine (const_app_vertex _ _).trans ?_
    rw [e, op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [← hc, ← h₁, SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk ?_
  rw [← NUpleSimplicialSpace.comp_constAt (Local.toPoint A₀)]
  exact (coherentNat.precomp_ofNatTrans _ _).symm

/-- **The same in the model of mapping spaces**, for the injectively fibrant replacement of the
target: the fibres are taken over the images of the constant transformations. -/
theorem isWeakEquivalence_mapSpace_of_fibres (hC : ∀ d, SSet.KanComplex (C.obj d))
    (hA₀ : ∀ d, HigherCat.IsWeakEquivalence (toUnit (A₀.obj d))) (i : A₀ ⟶ B) [Mono i]
    {X : SSet.{u}} {p : X ⟶ Canon.mapSpace A₀ (Canon.InjectiveReplacement.obj C)} [Fibration p]
    {f : X ⟶ Canon.mapSpace B (Canon.InjectiveReplacement.obj C)}
    (w : f ≫ Canon.mapSpace.precomp i (Canon.InjectiveReplacement.obj C) = p)
    (h : ∀ x : C.Obj, HigherCat.IsWeakEquivalence
      (fibreMap w (SSet.const ((HigherCat.Bridge.coherentNatIso A₀ C).hom.app _
        (coherentNat.ofNatTrans (A₀.constAt x))) : Δ[0] ⟶ _))) :
    Canon.IsWeakEquivalence f := by
  have hf := Canon.InjectiveReplacement.isInjectivelyFibrant hC
  have := Canon.mapSpace.kanComplex (X := A₀) hf
  have := Canon.mapSpace.fibration_precomp i hf
  refine (HigherCat.Bridge.isWeakEquivalence_iff f).2 (isWeakEquivalence_of_hoFibres w
    (Set.range fun x ↦ (HigherCat.Bridge.coherentNatIso A₀ C).hom.app _
      (coherentNat.ofNatTrans (A₀.constAt x))) (fun z ↦ ?_) fun _ ⟨x, hx⟩ ↦ hx ▸ h x)
  obtain ⟨x, hx⟩ := exists_constAt_component hC hA₀
    ((HigherCat.Bridge.coherentNatIso A₀ C).inv.app _ z)
  refine ⟨_, ⟨x, rfl⟩, ?_⟩
  have := congrArg (SSet.mapπ₀ (HigherCat.Bridge.coherentNatIso A₀ C).hom) hx
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, Iso.inv_hom_id] at this
  exact this

section Origin

open HigherTangle HigherBord

variable {k n : ℕ} {D : NUpleSimplicialSpace.{0} (k + n)}

/-- The empty tangles are a monomorphism into the framed tangles. -/
instance mono_empty (r e n : ℕ) : Mono (Tang.empty r e n) :=
  mono_of_mono_fac (Tang.empty_comp_intervals r e n)

end Origin

end TangleGeneral.Pointed
