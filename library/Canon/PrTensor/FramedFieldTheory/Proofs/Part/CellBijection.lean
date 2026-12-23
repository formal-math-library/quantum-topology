/-
Maps of pinned spaces which are bijective on cells.
-/
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedFaithful

/-!
# Bijectivity on cells from the first two levels

Cells between 1-morphisms with equal marks only see the levels `(0, b)` and `(1, b)`: a map which
is a weak equivalence there is bijective on them, and a family of maps into which these levels
are the product is jointly bijective on them. This is what transports markings along weak
equivalences and splits them over products.

## Main results

* `BraidedDualizability.FramedPart.bijective_pinnedCell_of_isWeakEquivalence`
* `BraidedDualizability.FramedPart.bijective_pinnedCell_family`
* `BraidedDualizability.FramedPart.bijective_cell_pinnedMarkMap`,
  `bijective_cell_pinnedMarkMap_family`: the same between marks.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory Limits
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FramedPart

variable {Y Y₁ Y₂ : SimplicialObject (SimplicialObject SSet.{u})}

/-- A map which is a weak equivalence at the levels `(0, b)` and `(1, b)` is cartesian over the
vertices at level `(1, b)`. -/
theorem isHomotopyPullback_vertexLeg_of_isWeakEquivalence {ψ : Y ⟶ Y₁}
    (hY : ∀ a, IsSegalSpace (Y.obj a)) (hY₁ : ∀ a, IsSegalSpace (Y₁.obj a)) (b : SimplexCategoryᵒᵖ)
    (h₀ : IsWeakEquivalence ((ψ.app (op ⦋0⦌)).app b))
    (h₁ : IsWeakEquivalence ((ψ.app (op ⦋1⦌)).app b)) :
    IsHomotopyPullback ((ψ.app (op ⦋1⦌)).app b) (((vertexLeg Y).app (op ⦋1⦌)).app b)
      (((vertexLeg Y₁).app (op ⦋1⦌)).app b)
      (((vertexRowsMap (ψ.app (op ⦋0⦌))).app (op ⦋1⦌)).app b) := by
  have := (hY (op ⦋0⦌)).kanComplex_obj b
  have := (hY₁ (op ⦋0⦌)).kanComplex_obj b
  have := (hY₁ (op ⦋1⦌)).kanComplex_obj b
  have : SSet.KanComplex (((vertexRows (Y₁ _⦋0⦌)).obj (op ⦋1⦌)).obj b) :=
    kanComplex_vertexPower (op ⦋1⦌) ((Y₁ _⦋0⦌).obj b)
  have e := congrArg (fun t => (t.app (op ⦋1⦌)).app b) (vertexLeg_naturality ψ)
  exact (isHomotopyPullback_iff_of_isWeakEquivalence h₁ (isWeakEquivalence_id _)
    (h₀.vertexPower_map (op ⦋1⦌)) (isWeakEquivalence_id _)
    rfl e ((Category.comp_id _).trans (Category.id_comp _).symm) rfl e.symm
    ((Category.id_comp _).trans (Category.comp_id _).symm)).2
      (isHomotopyPullback_id_left (((vertexLeg Y₁).app (op ⦋1⦌)).app b))

/-- The map on classes of cells between two points of level `1`. -/
noncomputable abbrev pinnedCellMap (φ : Y ⟶ Y₁) (hY : ∀ a, IsSegalSpace (Y.obj a))
    (hY₁ : ∀ a, IsSegalSpace (Y₁.obj a)) :
    HoPoint (isSegalSpace_pinned_row hY (op ⦋1⦌)) ⥤
      HoPoint (isSegalSpace_pinned_row hY₁ (op ⦋1⦌)) :=
  HoPoint.map ((pinnedMap φ).app (op ⦋1⦌))

/-- **A weak equivalence at the levels `(0, b)`, `(1, b)` is bijective on cells.** -/
theorem bijective_pinnedCell_of_isWeakEquivalence {φ : Y ⟶ Y₁}
    (hY : ∀ a, IsSegalSpace (Y.obj a)) (hY₁ : ∀ a, IsSegalSpace (Y₁.obj a))
    (h₀ : ∀ b, IsWeakEquivalence ((φ.app (op ⦋0⦌)).app b))
    (h₁ : ∀ b, IsWeakEquivalence ((φ.app (op ⦋1⦌)).app b))
    (x y : levelPoint (pinned Y) 1) (hxy : marksOf x = marksOf y) :
    Function.Bijective fun c : (⟨x⟩ : HoPoint (isSegalSpace_pinned_row hY (op ⦋1⦌))) ⟶ ⟨y⟩ =>
      (pinnedCellMap φ hY hY₁).map c :=
  bijectiveOnCells_of_isHomotopyPullback hY₁ hY
    (fun b => isHomotopyPullback_vertexLeg_of_isWeakEquivalence hY hY₁ b (h₀ b) (h₁ b)) x y hxy

/-- Two maps which are jointly a weak equivalence at the levels `(0, b)`, `(1, b)` are jointly
bijective on cells. -/
theorem bijective_pinnedCell_two (p : Y ⟶ Y₁) (q : Y ⟶ Y₂) (hY : ∀ a, IsSegalSpace (Y.obj a))
    (hY₁ : ∀ a, IsSegalSpace (Y₁.obj a)) (hY₂ : ∀ a, IsSegalSpace (Y₂.obj a))
    (h₀ : ∀ b, IsWeakEquivalence (lift ((p.app (op ⦋0⦌)).app b) ((q.app (op ⦋0⦌)).app b)))
    (h₁ : ∀ b, IsWeakEquivalence (lift ((p.app (op ⦋1⦌)).app b) ((q.app (op ⦋1⦌)).app b)))
    (x y : levelPoint (pinned Y) 1) (hxy : marksOf x = marksOf y) :
    Function.Bijective fun c : (⟨x⟩ : HoPoint (isSegalSpace_pinned_row hY (op ⦋1⦌))) ⟶ ⟨y⟩ =>
      ((pinnedCellMap p hY hY₁).map c, (pinnedCellMap q hY hY₂).map c) := by
  have hP : ∀ a, IsSegalSpace ((Y₁ ⊗ Y₂).obj a) := fun a => isSegalSpace_tensor (hY₁ a) (hY₂ a)
  have hL := bijective_pinnedCell_of_isWeakEquivalence (φ := lift p q) hY hP h₀ h₁ x y hxy
  have : ∀ b, IsIso ((lift ((pinnedMap (fst Y₁ Y₂)).app (op ⦋1⦌))
      ((pinnedMap (snd Y₁ Y₂)).app (op ⦋1⦌))).app b) := fun b =>
    isIso_lift_pinnedMap_fst_snd Y₁ Y₂ (op ⦋1⦌) b
  have := NatIso.isIso_of_isIso_app (lift ((pinnedMap (fst Y₁ Y₂)).app (op ⦋1⦌))
      ((pinnedMap (snd Y₁ Y₂)).app (op ⦋1⦌)))
  have h := (bijective_map_pair_of_isIso ((pinnedMap (fst Y₁ Y₂)).app (op ⦋1⦌))
    ((pinnedMap (snd Y₁ Y₂)).app (op ⦋1⦌)) (isSegalSpace_pinned_row hP _)
    (isSegalSpace_pinned_row hY₁ _) (isSegalSpace_pinned_row hY₂ _)
    ((pinnedCellMap (lift p q) hY hP).obj ⟨x⟩)
    ((pinnedCellMap (lift p q) hY hP).obj ⟨y⟩)).comp hL
  unfold pinnedCellMap at h ⊢
  rw [← lift_fst p q, ← lift_snd p q, ← Bridge.pinnedMap_comp, ← Bridge.pinnedMap_comp,
    NatTrans.comp_app, NatTrans.comp_app, HoPoint.map_comp, HoPoint.map_comp]
  exact h

/-- A product over `Fin (m + 1)` is that of the first factor and the product of the others. -/
theorem isIso_piLift_cases {m : ℕ} (F : Fin (m + 1) → SSet.{u}) {B : SSet.{u}}
    (π : ∀ i : Fin m, B ⟶ F i.succ) (h : IsIso (Limits.Pi.lift π)) :
    IsIso (Limits.Pi.lift (Fin.cases (motive := fun i => F 0 ⊗ B ⟶ F i) (fst (F 0) B)
      fun i => snd (F 0) B ≫ π i)) := by
  have hs : ∀ i, inv (Limits.Pi.lift π) ≫ π i = Limits.Pi.π _ i := fun i => by
    rw [IsIso.inv_comp_eq, Limits.Pi.lift_π]
  refine ⟨lift (Limits.Pi.π F 0) (Limits.Pi.lift (fun i : Fin m => Limits.Pi.π F i.succ) ≫
    inv (Limits.Pi.lift π)), ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ((cancel_mono (Limits.Pi.lift π)).1 ?_)
    · simp
    · refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp
  · refine Limits.Pi.hom_ext _ _ fun i => ?_
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp [hs]

/-- A finite family of bisimplicial spaces has a product with levelwise products. -/
theorem exists_levelwise_product : ∀ (m : ℕ)
    (Z : Fin m → SimplicialObject (SimplicialObject SSet.{u})),
    (∀ i a, IsSegalSpace ((Z i).obj a)) →
    ∃ (R : SimplicialObject (SimplicialObject SSet.{u})) (π : ∀ i, R ⟶ Z i),
      (∀ a, IsSegalSpace (R.obj a)) ∧
        ∀ a b, IsIso (Limits.Pi.lift fun i => ((π i).app a).app b) := by
  intro m
  induction m with
  | zero =>
    intro Z _
    have := kanComplex_stdSimplex_zero.{u}
    refine ⟨(Functor.const _).obj ((Functor.const _).obj (Δ[0] : SSet.{u})), fun i => i.elim0,
      fun _ => isSegalSpace_const _, fun a b => ?_⟩
    exact ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      Limits.Pi.hom_ext _ _ fun i => i.elim0⟩
  | succ m ih =>
    intro Z hZ
    obtain ⟨R, π, hR, hπ⟩ := ih (fun i => Z i.succ) fun i => hZ _
    refine ⟨Z 0 ⊗ R, Fin.cases (fst _ _) fun i => snd _ _ ≫ π i,
      fun a => isSegalSpace_tensor (hZ 0 a) (hR a), fun a b => ?_⟩
    refine (congrArg (fun t => IsIso (Limits.Pi.lift t)) (funext fun i => ?_)).mp
      (isIso_piLift_cases (fun i => ((Z i).obj a).obj b) _ (hπ a b))
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl

/-- Joint bijectivity on arrows passes along a map which is bijective with another one. -/
theorem bijective_map_family_cons {W W' : SimplicialObject SSet.{u}} {hW : IsSegalSpace W}
    {hW' : IsSegalSpace W'} {ι : Type} {V : ι → SimplicialObject SSet.{u}}
    {hV : ∀ i, IsSegalSpace (V i)} (α : W ⟶ W') (β : ∀ i, W' ⟶ V i) (ψ : ∀ i, W ⟶ V i)
    (e : ψ = fun i => α ≫ β i) {x y : HoPoint hW}
    (hβ : Function.Bijective fun (c : (HoPoint.map (hZ' := hW') α).obj x ⟶
      (HoPoint.map (hZ' := hW') α).obj y) i => (HoPoint.map (hZ' := hV i) (β i)).map c) :
    (∀ c c' : x ⟶ y, (∀ i, (HoPoint.map (hZ' := hV i) (ψ i)).map c =
        (HoPoint.map (hZ' := hV i) (ψ i)).map c') →
      (HoPoint.map (hZ' := hW') α).map c = (HoPoint.map (hZ' := hW') α).map c') ∧
    ∀ f : ∀ i, (HoPoint.map (hZ' := hV i) (ψ i)).obj x ⟶ (HoPoint.map (hZ' := hV i) (ψ i)).obj y,
      ∃ d, ∀ c : x ⟶ y, (HoPoint.map (hZ' := hW') α).map c = d →
        ∀ i, (HoPoint.map (hZ' := hV i) (ψ i)).map c = f i := by
  subst e
  have key : ∀ i (c : x ⟶ y), HoPoint.arrow ((HoPoint.map (hZ' := hV i) (α ≫ β i)).map c) =
      HoPoint.arrow ((HoPoint.map (hZ' := hV i) (β i)).map
        ((HoPoint.map (hZ' := hW') α).map c)) := fun i c => by
    simp only [HoPoint.arrow_map, HoArrow.map_map]
  refine ⟨fun c c' h => hβ.1 (funext fun i => HoPoint.arrow_injective ?_), fun f => ?_⟩
  · exact (key i c).symm.trans ((congrArg (fun t => HoPoint.arrow t) (h i)).trans (key i c'))
  · choose g hg using fun i => HoPoint.exists_arrow_eq (hZ := hV i) (HoPoint.arrow (f i))
      (p := (HoPoint.map (hZ' := hV i) (β i)).obj ((HoPoint.map (hZ' := hW') α).obj x))
      (q := (HoPoint.map (hZ' := hV i) (β i)).obj ((HoPoint.map (hZ' := hW') α).obj y)) rfl rfl
    obtain ⟨d, hd⟩ := hβ.2 g
    refine ⟨d, fun c hc i => HoPoint.arrow_injective ((key i c).trans ?_)⟩
    rw [hc]
    exact (congrArg (fun t => HoPoint.arrow t) (congrFun hd i)).trans (hg i)

/-- The form of `bijective_map_family_cons` for maps of bisimplicial spaces. -/
theorem bijective_pinnedCell_cons {ι : Type} {R : SimplicialObject (SimplicialObject SSet.{u})}
    {Z : ι → SimplicialObject (SimplicialObject SSet.{u})} (hY : ∀ a, IsSegalSpace (Y.obj a))
    (hR : ∀ a, IsSegalSpace (R.obj a)) (hZ : ∀ i a, IsSegalSpace ((Z i).obj a)) (q : Y ⟶ R)
    (π : ∀ i, R ⟶ Z i) (φ : ∀ i, Y ⟶ Z i) (hq : ∀ i, q ≫ π i = φ i)
    (x y : levelPoint (pinned Y) 1)
    (hπ : Function.Bijective fun (c : (pinnedCellMap q hY hR).obj ⟨x⟩ ⟶
      (pinnedCellMap q hY hR).obj ⟨y⟩) i => (pinnedCellMap (π i) hR (hZ i)).map c) :
    (∀ c c' : (⟨x⟩ : HoPoint (isSegalSpace_pinned_row hY (op ⦋1⦌))) ⟶ ⟨y⟩,
      (∀ i, (pinnedCellMap (φ i) hY (hZ i)).map c = (pinnedCellMap (φ i) hY (hZ i)).map c') →
      (pinnedCellMap q hY hR).map c = (pinnedCellMap q hY hR).map c') ∧
    ∀ f : ∀ i, (pinnedCellMap (φ i) hY (hZ i)).obj ⟨x⟩ ⟶ (pinnedCellMap (φ i) hY (hZ i)).obj ⟨y⟩,
      ∃ d, ∀ c : (⟨x⟩ : HoPoint (isSegalSpace_pinned_row hY (op ⦋1⦌))) ⟶ ⟨y⟩,
        (pinnedCellMap q hY hR).map c = d →
          ∀ i, (pinnedCellMap (φ i) hY (hZ i)).map c = f i := by
  obtain rfl : (fun i => q ≫ π i) = φ := funext hq
  exact bijective_map_family_cons (hV := fun i => isSegalSpace_pinned_row (hZ i) (op ⦋1⦌))
    ((pinnedMap q).app (op ⦋1⦌)) (fun i => (pinnedMap (π i)).app (op ⦋1⦌))
    (fun i => (pinnedMap (q ≫ π i)).app (op ⦋1⦌))
    (funext fun i => congrArg (fun t => NatTrans.app t (op ⦋1⦌))
      (Bridge.pinnedMap_comp q (π i)).symm) hπ

/-- A vertex of the simplex of dimension zero is unique. -/
theorem subsingleton_stdSimplex_zero (l : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{u}).obj l) := by
  induction l using Opposite.rec with | _ l
  induction l using SimplexCategory.rec with | _ m
  exact ⟨fun a b => SSet.yonedaEquiv.symm.injective
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- **Joint bijectivity.** A finite family of maps into which the levels `(0, b)`, `(1, b)` are
the product is jointly bijective on cells. -/
theorem bijective_pinnedCell_family : ∀ (m : ℕ) {Y : SimplicialObject (SimplicialObject SSet.{u})}
    {Z : Fin m → SimplicialObject (SimplicialObject SSet.{u})} (φ : ∀ i, Y ⟶ Z i)
    (hY : ∀ a, IsSegalSpace (Y.obj a)) (hZ : ∀ i a, IsSegalSpace ((Z i).obj a)),
    (∀ b, IsWeakEquivalence (Limits.Pi.lift fun i => ((φ i).app (op ⦋0⦌)).app b)) →
    (∀ b, IsWeakEquivalence (Limits.Pi.lift fun i => ((φ i).app (op ⦋1⦌)).app b)) →
    ∀ x y : levelPoint (pinned Y) 1, marksOf x = marksOf y →
      Function.Bijective fun (c : (⟨x⟩ : HoPoint (isSegalSpace_pinned_row hY (op ⦋1⦌))) ⟶ ⟨y⟩)
        i => (pinnedCellMap (φ i) hY (hZ i)).map c := by
  intro m
  induction m with
  | zero =>
    intro Y Z φ hY hZ h₀ h₁ x y hxy
    -- the terminal space has one cell between any two points
    let T : SimplicialObject (SimplicialObject SSet.{u}) :=
      (Functor.const _).obj ((Functor.const _).obj (Δ[0] : SSet.{u}))
    have := kanComplex_stdSimplex_zero.{u}
    have hT : ∀ a, IsSegalSpace (T.obj a) := fun _ => isSegalSpace_const _
    let t : Y ⟶ T :=
      { app := fun a => { app := fun b => SSet.stdSimplex.isTerminalObj₀.from _
                          naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
        naturality := fun _ _ _ => NatTrans.ext (funext fun _ =>
          SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) }
    have hw : ∀ a b, IsWeakEquivalence (Limits.Pi.lift fun i => ((φ i).app a).app b) →
        IsWeakEquivalence ((t.app a).app b) := fun a b h => by
      let e : (∏ᶜ fun i => ((Z i).obj a).obj b) ⟶ (Δ[0] : SSet.{u}) :=
        SSet.stdSimplex.isTerminalObj₀.from _
      have : IsIso e := ⟨Limits.Pi.lift fun i => i.elim0, Limits.Pi.hom_ext _ _ fun i => i.elim0,
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      rw [show (t.app a).app b = Limits.Pi.lift (fun i => ((φ i).app a).app b) ≫ e from
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact h.comp (isWeakEquivalence_of_isIso e)
    have hone := bijective_pinnedCell_of_isWeakEquivalence (φ := t) hY hT
      (fun b => hw _ b (h₀ b)) (fun b => hw _ b (h₁ b)) x y hxy
    have hdiag : ∀ b a, IsWeakEquivalence ((t.app a).app b) →
        IsWeakEquivalence (lift ((t.app a).app b) ((t.app a).app b)) := fun b a h => by
      have : IsIso (lift (𝟙 ((T.obj a).obj b)) (𝟙 ((T.obj a).obj b))) :=
        ⟨fst _ _, lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
      rw [show lift ((t.app a).app b) ((t.app a).app b) = (t.app a).app b ≫
        lift (𝟙 ((T.obj a).obj b)) (𝟙 _) by rw [comp_lift, Category.comp_id]]
      exact h.comp (isWeakEquivalence_of_isIso _)
    have htwo := bijective_pinnedCell_two t t hY hT hT (fun b => hdiag b _ (hw _ b (h₀ b)))
      (fun b => hdiag b _ (hw _ b (h₁ b))) x y hxy
    have hsub : ∀ u v, (u : (pinnedCellMap t hY hT).obj ⟨x⟩ ⟶
        (pinnedCellMap t hY hT).obj ⟨y⟩) = v := fun u v => by
      obtain ⟨c, hc⟩ := htwo.2 (u, v)
      exact (congrArg Prod.fst hc).symm.trans (congrArg Prod.snd hc)
    refine ⟨fun c c' _ => hone.1 (hsub _ _), fun f => ?_⟩
    have hpt : ∀ p q : levelPoint (pinned T) 1, p = q := fun p q => by
      apply SSet.yonedaEquiv.symm.injective
      refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
      · exact NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun _ =>
          funext fun _ => (subsingleton_stdSimplex_zero _).elim _ _)
      · exact MonoidalClosed.uncurry_injective (NatTrans.ext (funext fun l =>
          ConcreteCategory.hom_ext _ _ fun _ => funext fun _ =>
            (subsingleton_stdSimplex_zero _).elim _ _))
    obtain ⟨c, -⟩ := hone.2 (eqToHom (congrArg HoPoint.mk (hpt _ _)))
    exact ⟨c, funext fun i => i.elim0⟩
  | succ m ih =>
    intro Y Z φ hY hZ h₀ h₁ x y hxy
    obtain ⟨R, π, hR, hπ⟩ := exists_levelwise_product m (fun i => Z i.succ) fun i => hZ _
    let r : ∀ a b, (Y.obj a).obj b ⟶ (R.obj a).obj b := fun a b =>
      have := hπ a b
      Limits.Pi.lift (fun i => ((φ i.succ).app a).app b) ≫
        inv (Limits.Pi.lift fun i => ((π i).app a).app b)
    have hr : ∀ a b i, r a b ≫ ((π i).app a).app b = ((φ i.succ).app a).app b := fun a b i => by
      have := hπ a b
      simp only [r, Category.assoc]
      rw [show inv (Limits.Pi.lift fun i => ((π i).app a).app b) ≫ ((π i).app a).app b =
        Limits.Pi.π _ i by rw [IsIso.inv_comp_eq, Limits.Pi.lift_π], Limits.Pi.lift_π]
    have hext : ∀ {K : SSet.{u}} {a b} (u v : K ⟶ (R.obj a).obj b),
        (∀ i, u ≫ ((π i).app a).app b = v ≫ ((π i).app a).app b) → u = v := fun {K a b} u v h => by
      have := hπ a b
      rw [← cancel_mono (Limits.Pi.lift fun i => ((π i).app a).app b)]
      exact Limits.Pi.hom_ext _ _ fun i => by simpa using h i
    let q : Y ⟶ R :=
      { app := fun a =>
          { app := r a
            naturality := fun b b' ψ => hext _ _ fun i => by
              rw [Category.assoc, hr, Category.assoc, ((π i).app a).naturality ψ,
                reassoc_of% hr]
              exact ((φ i.succ).app a).naturality ψ }
        naturality := fun a a' ψ => NatTrans.ext (funext fun b => hext _ _ fun i => by
          have e := congrArg (fun t => t.app b) ((π i).naturality ψ)
          simp only [NatTrans.comp_app] at e ⊢
          rw [Category.assoc, hr, Category.assoc, e, reassoc_of% hr]
          exact congrArg (fun t => t.app b) ((φ i.succ).naturality ψ)) }
    have hq : ∀ i, q ≫ π i = φ i.succ := fun i =>
      NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => hr a b i))
    have hw : ∀ a b, IsWeakEquivalence (Limits.Pi.lift fun i => ((φ i).app a).app b) →
        IsWeakEquivalence (lift (((φ 0).app a).app b) ((q.app a).app b)) := fun a b h => by
      have := isIso_piLift_cases (fun i => ((Z i).obj a).obj b) _ (hπ a b)
      refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso (Limits.Pi.lift
        (Fin.cases (motive := fun i => ((Z 0).obj a).obj b ⊗ (R.obj a).obj b ⟶
          ((Z i).obj a).obj b) (fst _ _) fun i => snd _ _ ≫ ((π i).app a).app b))) ?_
      refine (congrArg IsWeakEquivalence (Limits.Pi.hom_ext _ _ fun i => ?_)).mp h
      rw [Category.assoc, Limits.Pi.lift_π, Limits.Pi.lift_π]
      induction i using Fin.cases with
      | zero => exact (lift_fst _ _).symm
      | succ i =>
        refine (hr a b i).symm.trans ?_
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_snd _ _))).symm
    have hwπ : ∀ a b, IsWeakEquivalence (Limits.Pi.lift fun i => ((π i).app a).app b) := fun a b =>
      have := hπ a b
      isWeakEquivalence_of_isIso _
    have htwo := bijective_pinnedCell_two (φ 0) q hY (hZ 0) hR (fun b => hw _ b (h₀ b))
      (fun b => hw _ b (h₁ b)) x y hxy
    have hih := ih π hR (fun i => hZ i.succ) (hwπ _) (hwπ _)
      (mapPoint (pinnedMap q) x) (mapPoint (pinnedMap q) y)
      (funext fun v => (marksOf_mapPoint x v).trans
        ((congrArg (mapPoint q) (congrFun hxy v)).trans (marksOf_mapPoint y v).symm))
    have hc := bijective_pinnedCell_cons (Z := fun i : Fin m => Z i.succ) hY hR
      (fun i => hZ i.succ) q π (fun i => φ i.succ) hq x y hih
    refine ⟨fun c c' e => htwo.1 (Prod.ext (congrFun e 0) (hc.1 c c' fun i => congrFun e i.succ)),
      fun f => ?_⟩
    obtain ⟨d, hd⟩ := hc.2 fun i => f i.succ
    obtain ⟨c, hcd⟩ := htwo.2 (f 0, d)
    refine ⟨c, funext fun i => ?_⟩
    induction i using Fin.cases with
    | zero => exact congrArg Prod.fst hcd
    | succ i => exact hd c (congrArg Prod.snd hcd) i


variable {hY : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- A weak equivalence at the levels `(0, b)`, `(1, b)` is bijective on cells between marks. -/
theorem bijective_cell_pinnedMarkMap (φ : Y ⟶ Y₁) (hY₁ : ∀ a, IsSegalSpace (Y₁.obj a))
    (hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b))
    (h₀ : ∀ b, IsWeakEquivalence ((φ.app (op ⦋0⦌)).app b))
    (h₁ : ∀ b, IsWeakEquivalence ((φ.app (op ⦋1⦌)).app b))
    {a b : MarkedBicat (isMarked_pinned hY hc)} (f g : MarkedArr (isMarked_pinned hY hc) a b) :
    Function.Bijective fun α : f.point ⟶ g.point => (pinnedMarkMap φ hY hc hY₁ hc₁).cell α :=
  bijective_pinnedCell_of_isWeakEquivalence hY hY₁ h₀ h₁ f.edge g.edge
    ((marksOf_edge hY hc f).trans (marksOf_edge hY hc g).symm)

/-- A finite family of maps into which the levels `(0, b)`, `(1, b)` are the product is jointly
bijective on cells between marks. -/
theorem bijective_cell_pinnedMarkMap_family {m : ℕ}
    {Z : Fin m → SimplicialObject (SimplicialObject SSet.{u})} (φ : ∀ i, Y ⟶ Z i)
    (hZ : ∀ i a, IsSegalSpace ((Z i).obj a))
    (hcZ : ∀ i b, IsSegalSpace (Z i ⋙ (evaluation _ _).obj b))
    (h₀ : ∀ b, IsWeakEquivalence (Limits.Pi.lift fun i => ((φ i).app (op ⦋0⦌)).app b))
    (h₁ : ∀ b, IsWeakEquivalence (Limits.Pi.lift fun i => ((φ i).app (op ⦋1⦌)).app b))
    {a b : MarkedBicat (isMarked_pinned hY hc)} (f g : MarkedArr (isMarked_pinned hY hc) a b) :
    Function.Bijective fun (α : f.point ⟶ g.point) i =>
      (pinnedMarkMap (φ i) hY hc (hZ i) (hcZ i)).cell α :=
  bijective_pinnedCell_family m φ hY hZ h₀ h₁ f.edge g.edge
    ((marksOf_edge hY hc f).trans (marksOf_edge hY hc g).symm)

end BraidedDualizability.FramedPart
