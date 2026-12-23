import Canon.HigherCat.HomSpace
import Canon.TangleGeneral.Values.Proofs.Cube
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.ExponentialRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Injective

/-!
# Based fibres over the first direction

The levels with first entry `⦋1⦌` whose two ends are an object form a subdiagram of a diagram with
the first index fixed at `⦋1⦌`.  For an injectively fibrant diagram the pair of ends is an injective
fibration, so this strict fibre is injectively fibrant and serves as the space of loops at the
object.

## Main definitions

* `TangleGeneral.Values.endsMap X`: the two ends of the first direction.
* `TangleGeneral.Values.loopFibre X x`, `loopPoint X x`: the based fibre and its base point.
* `TangleGeneral.Values.basedPlane j X x`, `basedPoint j X x`: the based plane and its base object.

## Main results

* `TangleGeneral.Values.isInjectiveFibration_endsMap`
* `TangleGeneral.Values.isInjectivelyFibrant_loopFibre`
* `TangleGeneral.Values.isPullback_loopFibre`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat Limits
open CartesianMonoidalCategory (lift fst snd)
open CobordismGeneral.Values (consIndex)

noncomputable section

namespace TangleGeneral.Values

variable {n : ℕ}

/-- The map of indices at a vertex of the first entry. -/
def vertexIncl (n : ℕ) (v : Fin 2) : consIndex ⦋0⦌ n ⟶ consIndex ⦋1⦌ n :=
  Functor.whiskerRight
    ({ app := fun K ↦ ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 K) :
          ((⦋0⦌, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K))
       naturality := fun _ _ _ ↦ Prod.ext
          ((Category.id_comp _).trans (Category.comp_id _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) } :
      Prod.sectR ⦋0⦌ (Fin n → SimplexCategory) ⟶ Prod.sectR ⦋1⦌ (Fin n → SimplexCategory))
    (consFunctor n)

/-- An end of the first direction. -/
abbrev endMap (X : Local.Diagram (n + 1)) (v : Fin 2) :
    (consIndex ⦋1⦌ n).op ⋙ X ⟶ (consIndex ⦋0⦌ n).op ⋙ X :=
  Functor.whiskerRight (NatTrans.op (vertexIncl n v)) X

/-- The two ends of the first direction. -/
abbrev endsMap (X : Local.Diagram (n + 1)) :
    (consIndex ⦋1⦌ n).op ⋙ X ⟶ ((consIndex ⦋0⦌ n).op ⋙ X) ⊗ ((consIndex ⦋0⦌ n).op ⋙ X) :=
  lift (endMap X 0) (endMap X 1)

/-- An object, at both ends. -/
abbrev endsPoint (X : Local.Diagram (n + 1)) (x : NUpleSimplicialSpace.Obj X) :
    (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶
      ((consIndex ⦋0⦌ n).op ⋙ X) ⊗ ((consIndex ⦋0⦌ n).op ⋙ X) :=
  lift (NUpleSimplicialSpace.objPoint X x) (NUpleSimplicialSpace.objPoint X x)

/-- The constant maps of an entry to `⦋1⦌`. -/
def headEnds (n : ℕ) : Local.Sub (headPart ⦋1⦌ n) :=
  Local.Sub.ofMem
    (fun {d _} (f : d.unop 0 ⟶ ⦋1⦌) ↦ ∀ a b, f.toOrderHom a = f.toOrderHom b)
    (fun _ _ h ↦ h) fun _ _ _ h _ _ ↦ h _ _

/-- A simplex over the constant maps, for an extension over the two ends. -/
abbrev overEnds (W : Local.Diagram n) : Local.Diagram (n + 1) :=
  (headEnds n).toDiagram ⊗ (tailPart n ⋙ W)

variable {X : Local.Diagram (n + 1)} {A B : Local.Diagram n}

/-- The vertex of a constant map. -/
abbrev endVertex {d : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (f : ((headEnds n).toDiagram.obj d).obj l) : Fin 2 :=
  (f.1 : d.unop 0 ⟶ ⦋1⦌).toOrderHom 0

/-- Maps to the two ends, as a map out of the simplices over the constant maps. -/
def endsExtension (ψ : Fin 2 → (B ⟶ (consIndex ⦋0⦌ n).op ⋙ X)) : overEnds B ⟶ X where
  app d :=
    { app := fun l ↦ ↾fun z : ((headEnds n).toDiagram.obj d).obj l ×
            (B.obj ((tailPart n).obj d)).obj l ↦
        (X.map (headMapOf d (SimplexCategory.const (d.unop 0) ⦋0⦌ 0))).app l
          (((ψ (endVertex z.1)).app ((tailPart n).obj d)).app l z.2)
      naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        NatTrans.naturality_apply ((ψ (endVertex z.1)).app ((tailPart n).obj d) ≫
          X.map (headMapOf d (SimplexCategory.const (d.unop 0) ⦋0⦌ 0))) g z.2 }
  naturality d d' a := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    change (X.map (headMapOf d' (SimplexCategory.const (d'.unop 0) ⦋0⦌ 0))).app l
        (((ψ ((a.unop 0 ≫ (z.1.1 : d.unop 0 ⟶ ⦋1⦌)).toOrderHom 0)).app ((tailPart n).obj d')).app l
          ((B.map ((tailPart n).map a)).app l z.2)) =
      (X.map a).app l ((X.map (headMapOf d (SimplexCategory.const (d.unop 0) ⦋0⦌ 0))).app l
        (((ψ (endVertex z.1)).app ((tailPart n).obj d)).app l z.2))
    rw [show (a.unop 0 ≫ (z.1.1 : d.unop 0 ⟶ ⦋1⦌)).toOrderHom 0 = endVertex z.1 from z.1.2 _ _]
    refine (congrArg _ (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((ψ (endVertex z.1)).naturality ((tailPart n).map a)) l) z.2)).trans ?_
    change (X.map (headMapOf d' _)).app l
      ((X.map ((consIndex ⦋0⦌ n).op.map ((tailPart n).map a))).app l _) = _
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← X.map_comp, ← X.map_comp]
    refine congrArg (fun t ↦ (X.map t).app l _) ?_
    rw [← headMapOf_naturality a (SimplexCategory.const (d.unop 0) ⦋0⦌ 0)]
    exact congrArg (fun f ↦ _ ≫ headMapOf d' f) (Subsingleton.elim _ _)

/-- A map to the fixed first index agrees with its ends over the constant maps. -/
theorem endsExtension_eq (u : B ⟶ (consIndex ⦋1⦌ n).op ⋙ X) :
    endsExtension (fun v ↦ u ≫ endMap X v) =
      ((headEnds n).ι ▷ (tailPart n ⋙ B)) ≫ ((spreadAdjunction ⦋1⦌ n).homEquiv B X).symm u := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  let f : d.unop 0 ⟶ ⦋1⦌ := z.1.1
  let y := (u.app ((tailPart n).obj d)).app l z.2
  change (X.map (headMapOf d (SimplexCategory.const (d.unop 0) ⦋0⦌ 0))).app l
      ((X.map ((vertexIncl n (f.toOrderHom 0)).app ((tailPart n).obj d).unop).op).app l y) =
    (X.map (headMapOf d f)).app l y
  rw [← NatTrans.comp_app_apply, ← X.map_comp]
  refine congrArg (fun t ↦ (X.map t).app l y) (Quiver.Hom.unop_inj (funext fun j ↦ ?_))
  induction j using Fin.cases with
  | zero =>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a ↦ ?_))
    exact z.1.2 0 a
  | succ j =>
    change 𝟙 (d.unop j.succ) ≫ 𝟙 (d.unop j.succ) = 𝟙 (d.unop j.succ)
    exact Category.comp_id _

/-- **The pair of ends is an injective fibration.** -/
theorem isInjectiveFibration_endsMap (hX : Canon.IsInjectivelyFibrant X) :
    Canon.IsInjectiveFibration (endsMap X) := by
  intro A B i hi hw
  refine ⟨fun {u p} sq ↦ ?_⟩
  let ψ : Fin 2 → (B ⟶ (consIndex ⦋0⦌ n).op ⋙ X) := ![p ≫ fst _ _, p ≫ snd _ _]
  have hψ : ∀ v, i ≫ ψ v = u ≫ endMap X v := Fin.forall_fin_two.2
    ⟨by
      change i ≫ p ≫ fst _ _ = _
      rw [← Category.assoc, ← sq.w, Category.assoc, CartesianMonoidalCategory.lift_fst],
    by
      change i ≫ p ≫ snd _ _ = _
      rw [← Category.assoc, ← sq.w, Category.assoc, CartesianMonoidalCategory.lift_snd]⟩
  let c : (headEnds n).toDiagram ⟶ headPart ⦋1⦌ n := (headEnds n).ι
  let i' : tailPart n ⋙ A ⟶ tailPart n ⋙ B := Functor.whiskerLeft (tailPart n) i
  have : ∀ d, Mono (i.app d) := fun d ↦ inferInstance
  have : ∀ d, Mono (i'.app d) := fun d ↦ inferInstanceAs (Mono (i.app _))
  let Q := pushout (c ▷ (tailPart n ⋙ A)) ((headEnds n).toDiagram ◁ i')
  let e : Q ⟶ headPart ⦋1⦌ n ⊗ (tailPart n ⋙ B) :=
    pushout.desc (headPart ⦋1⦌ n ◁ i') (c ▷ (tailPart n ⋙ B)) (whisker_exchange c i').symm
  let f : Q ⟶ X := pushout.desc (((spreadAdjunction ⦋1⦌ n).homEquiv A X).symm u) (endsExtension ψ)
    (by
      rw [← endsExtension_eq]
      refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦
        ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
      exact congrArg (fun t : A ⟶ (consIndex ⦋0⦌ n).op ⋙ X ↦
        (X.map (headMapOf d (SimplexCategory.const (d.unop 0) ⦋0⦌ 0))).app l
          ((t.app ((tailPart n).obj d)).app l z.2)) (hψ (endVertex z.1)).symm)
  have hsq : ∀ d, IsPushout ((c ▷ (tailPart n ⋙ A)).app d)
      (((headEnds n).toDiagram ◁ i').app d)
      ((pushout.inl (c ▷ (tailPart n ⋙ A)) ((headEnds n).toDiagram ◁ i')).app d)
      ((pushout.inr (c ▷ (tailPart n ⋙ A)) ((headEnds n).toDiagram ◁ i')).app d) := fun d ↦
    (IsPushout.of_hasPushout (c ▷ (tailPart n ⋙ A)) ((headEnds n).toDiagram ◁ i')).map
      ((evaluation _ SSet.{0}).obj d)
  have hg : ∀ d, (pushout.inl (c ▷ (tailPart n ⋙ A)) ((headEnds n).toDiagram ◁ i')).app d ≫
      e.app d = ((headPart ⦋1⦌ n).obj d) ◁ i'.app d := fun d ↦ by
    rw [← NatTrans.comp_app, pushout.inl_desc]
    rfl
  have hh : ∀ d, (pushout.inr (c ▷ (tailPart n ⋙ A)) ((headEnds n).toDiagram ◁ i')).app d ≫
      e.app d = c.app d ▷ (tailPart n ⋙ B).obj d := fun d ↦ by
    rw [← NatTrans.comp_app, pushout.inr_desc]
    rfl
  have hm : ∀ d, Mono (e.app d) := fun d ↦ Canon.mono_of_isPushout_tensor (hsq d) (hg d) (hh d)
  have hwe : Canon.IsLevelwiseWeakEquivalence e := fun d ↦ by
    have hmono : ∀ (P : SSet.{0}) {S T : SSet.{0}} (k : S ⟶ T) [Mono k], Mono (P ◁ k) :=
      fun P {_ _} k _ ↦ ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
        (by simpa using w =≫ fst _ _) ((cancel_mono k).1 (by simpa using w =≫ snd _ _))⟩
    have : Mono (((headEnds n).toDiagram ◁ i').app d) :=
      hmono ((headEnds n).toDiagram.obj d) (i'.app d)
    have h₁ := Canon.IsWeakEquivalence.of_isPushout (hsq d)
      ((hw ((tailPart n).obj d)).whiskerLeft ((headEnds n).toDiagram.obj d))
    refine (Canon.IsWeakEquivalence.comp_iff_right h₁).1 ?_
    rw [hg]
    exact (hw ((tailPart n).obj d)).whiskerLeft _
  obtain ⟨w, hw'⟩ := hX e (NatTrans.mono_of_mono_app _) hwe f
  have h₁ : (headPart ⦋1⦌ n ◁ i') ≫ w = ((spreadAdjunction ⦋1⦌ n).homEquiv A X).symm u := by
    have := pushout.inl _ _ ≫= hw'
    rwa [pushout.inl_desc_assoc, pushout.inl_desc] at this
  have h₂ : (c ▷ (tailPart n ⋙ B)) ≫ w = endsExtension ψ := by
    have := pushout.inr _ _ ≫= hw'
    rwa [pushout.inr_desc_assoc, pushout.inr_desc] at this
  let u' := (spreadAdjunction ⦋1⦌ n).homEquiv B X w
  have hends : ∀ v, u' ≫ endMap X v = ψ v := fun v ↦ by
    have he : endsExtension (fun v ↦ u' ≫ endMap X v) = endsExtension ψ := by
      rw [endsExtension_eq, Equiv.symm_apply_apply, h₂]
    refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun b ↦ ?_)
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app he
      ((consIndex ⦋0⦌ n).op.obj K)) l)
      ((⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ v, fun _ _ ↦ rfl⟩, b) :
        ((headEnds n).toDiagram.obj ((consIndex ⦋0⦌ n).op.obj K)).obj l × (B.obj K).obj l)
    change (X.map (headMapOf ((consIndex ⦋0⦌ n).op.obj K) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).app l
        (((u' ≫ endMap X v).app K).app l b) =
      (X.map (headMapOf ((consIndex ⦋0⦌ n).op.obj K) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).app l
        (((ψ v).app K).app l b) at this
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, headMapOf_self]
      at this
    have e := fun t ↦ ConcreteCategory.congr_hom
      (NatTrans.congr_app (X.map_id ((consIndex ⦋0⦌ n).op.obj K)) l) t
    exact (e _).symm.trans (this.trans (e _))
  refine CommSq.HasLift.mk' ⟨u', ?_, ?_⟩
  · refine ((spreadAdjunction ⦋1⦌ n).homEquiv A X).symm.injective ?_
    rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    exact h₁
  · exact CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, CartesianMonoidalCategory.lift_fst]; exact hends 0)
      (by rw [Category.assoc, CartesianMonoidalCategory.lift_snd]; exact hends 1)

variable (X) (x : NUpleSimplicialSpace.Obj X)

/-- The simplices over `⦋1⦌` whose two ends are the object. -/
def loopSub : Local.Sub ((consIndex ⦋1⦌ n).op ⋙ X) :=
  Local.Sub.ofMem
    (fun {K l} z ↦ ((endsMap X).app K).app l z =
      ((endsPoint X x).app K).app l (SSet.stdSimplex.isTerminalObj₀.from Δ[0] |>.app l
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋0⦌ 0))))
    (fun {K _ _} g z h ↦ by
      rw [NatTrans.naturality_apply, h, ← NatTrans.naturality_apply]
      exact congrArg _ (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))
    fun {K K'} a {l} z h ↦ by
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app ((endsMap X).naturality a) l) z
      have e' := ConcreteCategory.congr_hom (NatTrans.congr_app ((endsPoint X x).naturality a) l)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋0⦌ 0))
      exact e.trans ((congrArg (((((consIndex ⦋0⦌ n).op ⋙ X) ⊗ ((consIndex ⦋0⦌ n).op ⋙ X)).map
        a).app l) h).trans e'.symm)

/-- **The based fibre**: the loops at an object in the first direction. -/
abbrev loopFibre : Local.Diagram n :=
  (loopSub X x).toDiagram

/-- The based fibre is the fibre of the two ends. -/
theorem isPullback_loopFibre :
    IsPullback (loopSub X x).ι
      ({ app := fun _ ↦ SSet.stdSimplex.isTerminalObj₀.from _
         naturality := fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ } :
        loopFibre X x ⟶ (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0])
      (endsMap X) (endsPoint X x) := by
  refine IsPullback.of_forall_isPullback_app fun K ↦
    IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext z
    exact z.2.trans (congrArg _ (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))
  · intro z z' e
    exact Subtype.ext e.1
  · intro z t e
    refine ⟨⟨z, e.trans (congrArg _ ?_)⟩, rfl, ?_⟩
    · exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    · exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- **The based fibre of an injectively fibrant diagram is injectively fibrant.** -/
theorem isInjectivelyFibrant_loopFibre (hX : Canon.IsInjectivelyFibrant X) :
    Canon.IsInjectivelyFibrant (loopFibre X x) := by
  refine (Canon.IsInjectiveFibration.of_isPullback (isPullback_loopFibre X x)
    (isInjectiveFibration_endsMap hX)).isInjectivelyFibrant fun A B i _ _ _ ↦ ?_
  exact ⟨{ app := fun _ ↦ SSet.stdSimplex.isTerminalObj₀.from _
           naturality := fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ },
    NatTrans.ext (funext fun _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- The degenerate loop at the object. -/
def loopPoint : NUpleSimplicialSpace.Obj (loopFibre X x) :=
  ⟨(X.map (toZero ((consIndex ⦋1⦌ n).obj (zeroIndex n))).op).app (op ⦋0⦌) x, by
    have key : ∀ v, ((endMap X v).app (op (zeroIndex n))).app (op ⦋0⦌)
        ((X.map (toZero ((consIndex ⦋1⦌ n).obj (zeroIndex n))).op).app (op ⦋0⦌) x) =
        (X.map (toZero ((consIndex ⦋0⦌ n).obj (zeroIndex n))).op).app (op ⦋0⦌) x := fun v ↦ by
      rw [← NatTrans.comp_app_apply, Functor.whiskerRight_app, ← X.map_comp]
      exact congrArg (fun t ↦ (X.map t).app (op ⦋0⦌) x)
        (Quiver.Hom.unop_inj (funext fun _ ↦ Subsingleton.elim _ _))
    have hc : ∀ (Y : SSet.{0}) (y : Y _⦋0⦌) (t : (Δ[0] : SSet.{0}) _⦋0⦌),
        (SSet.const y : Δ[0] ⟶ Y).app (op ⦋0⦌) t = y := fun Y y t ↦ by
      obtain rfl : t = SSet.stdSimplex.objEquiv.symm (𝟙 _) :=
        SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
      exact SSet.yonedaEquiv_const y
    exact Prod.ext ((key 0).trans (hc _ _ _).symm) ((key 1).trans (hc _ _ _).symm)⟩

/-- **The based plane**: the loops at an object over the earlier directions, in the last two. -/
def basedPlane : (j : ℕ) → (X : Local.Diagram (j + 2)) → NUpleSimplicialSpace.Obj X →
    Local.Diagram 2
  | 0 => fun X _ ↦ X
  | j + 1 => fun X x ↦ basedPlane j (loopFibre X x) (loopPoint X x)

/-- The base object of the based plane. -/
def basedPoint : (j : ℕ) → (X : Local.Diagram (j + 2)) → (x : NUpleSimplicialSpace.Obj X) →
    (NUpleSimplicialSpace.Obj (basedPlane j X x))
  | 0 => fun _ x ↦ x
  | j + 1 => fun X x ↦ basedPoint j (loopFibre X x) (loopPoint X x)

end TangleGeneral.Values
