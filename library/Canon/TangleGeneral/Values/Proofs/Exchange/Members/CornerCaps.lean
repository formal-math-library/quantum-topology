import Canon.TangleGeneral.Values.Proofs.Exchange.MemberCaps
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CornerPoint
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CutMembers
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.ExchangePath
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.FirstMember
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.SecondMember

/-!
# The cap at the second handle of the exchange

The member at `-1` with its rows cut gives a corner in the edge plane of a solid: its square is
the second handle, its triangle that on the target of the handle.  In a solid with adjoints this
corner is a universal cap as soon as the values of the members before their handles are universal
caps of the bottom plane and those at the first handle a counit.

## Main definitions

* `TangleGeneral.Values.exchangeCorner τ`: the corner at the second handle.

## Main results

* `TangleGeneral.Values.exchangeCorner_comp`: it is natural in the target.
* `TangleGeneral.Values.IsSolid.mk_mem_capClasses_exchangeCorner`: **it is a universal cap.**
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (imageAt)
open CobordismGeneral.Generation CobordismGeneral.Exchange
open CobordismGeneral.Values (IsCounitSquare consIndex)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : E → ℝ} {Z Z' : Local.Diagram 3}
  {τ : ModelTheory Z}

/-- Where the rows are those of the exchange the admissible parts are the same. -/
theorem isPiece_cutLayout_of_exchange (hσ : ContDiff ℝ ∞ σ) (hσ₁ : ∀ p, |σ p| ≤ 1) {a b e : ℕ}
    {f : ⦋a⦌ ⟶ ⦋3⦌} {g g' : ⦋b⦌ ⟶ ⦋3⦌} {k : ⦋e⦌ ⟶ ⦋1⦌}
    (h : (exchangeLayout σ hσ hσ₁).IsPiece τ f g' k)
    (hg : ∀ w, cutRows.lo (g.toOrderHom w) = exchangeRows.lo (g'.toOrderHom w) ∧
      cutRows.hi (g.toOrderHom w) = exchangeRows.hi (g'.toOrderHom w)) :
    (cutLayout σ hσ hσ₁).IsPiece τ f g k := by
  have key : ∀ {K : Fin 3 → SimplexCategory} {G G' : SolidGrid E K},
      G.lo = G'.lo → G.hi = G'.hi → G = G' := fun {K G G'} hl hh ↦ by
    cases G
    cases G'
    subst hl hh
    rfl
  have hrow : ∀ y p, ((exchangeSolid σ hσ hσ₁ (tripleVec ⦋3⦌ ⦋3⦌ ⦋1⦌)).lo 1 y p =
        exchangeRows.lo y) ∧
      ((exchangeSolid σ hσ hσ₁ (tripleVec ⦋3⦌ ⦋3⦌ ⦋1⦌)).hi 1 y p = exchangeRows.hi y) :=
    fun y p ↦ by
      constructor <;> simp [exchangeSolid, directionStrips] <;> ring
  have e : ∀ {a' : ℕ} (f' : ⦋a'⦌ ⟶ ⦋3⦌),
      (cutLayout σ hσ hσ₁).part f' g k = (exchangeLayout σ hσ hσ₁).part f' g' k := by
    intro a' f'
    refine key (funext fun r ↦ funext fun y ↦ funext fun p ↦ ?_)
      (funext fun r ↦ funext fun y ↦ funext fun p ↦ ?_)
    · fin_cases r
      exacts [rfl, (hg y).1.trans (hrow _ p).1.symm, rfl]
    · fin_cases r
      exacts [rfl, (hg y).2.trans (hrow _ p).2.symm, rfl]
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [e]; exact h.isModel
  · rw [e]; exact h.allowed
  · rw [e]; exact h.slidable i

variable (hτ : τ.AllowsSheared)

include hτ

/-- The square of the corner is admissible. -/
theorem isPiece_exchangeCorner_box :
    (cutLayout (fun _ : ℝ ↦ (-1 : ℝ)) contDiff_const fun _ ↦ by simp).IsPiece τ
      (between (m := 3) 1 3) (between (m := 3) 1 3) (𝟙 ⦋1⦌) := by
  refine isPiece_cutLayout_of_exchange _ _ (g' := between (m := 3) 1 2) ?_ fun w ↦ by
    fin_cases w <;> constructor <;> norm_num [exchangeRows, cutRows, Strips.four] <;> rfl
  exact Sheet.isPiece_of_comp (memberSheet τ (-1) (by simp))
    (isPiece_memberSheet_middle_neg_one hτ (by simp)).1 (between (m := 2) 1 2) (𝟙 _) (𝟙 _)
    (by decide) (Category.id_comp _) (Category.id_comp _)

/-- The triangle of the corner is admissible. -/
theorem isPiece_exchangeCorner_top :
    (cutLayout (fun _ : ℝ ↦ (-1 : ℝ)) contDiff_const fun _ ↦ by simp).IsPiece τ
      (between (m := 3) 1 3)
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)) (vertexInto 1 1) :=
  isPiece_cut_neg_one hτ (fun _ ↦ rfl) fun i ↦ by
    fin_cases i
    exacts [Or.inr (Or.inr ⟨rfl, le_rfl⟩), Or.inr (Or.inl rfl)]

/-- **The corner at the second handle of the exchange.** -/
def exchangeCorner : (shape CobordismLow.Local.pairCorner).toDiagram ⟶ edgePlane Z :=
  IsShapeModel.memberMap (MemberLayout.isShapeModel_pairCorner (isPiece_exchangeCorner_box hτ)
    (isPiece_exchangeCorner_top hτ)) (0 : ℝ)

/-- The corner is natural in the target. -/
theorem exchangeCorner_comp (φ : Z ⟶ Z') (hτ' : (τ.comp φ).AllowsSheared) :
    exchangeCorner hτ ≫ Functor.whiskerLeft (consIndex (.mk 1) 2).op φ = exchangeCorner hτ' :=
  rfl

variable (hε : |(1 : ℝ)| ≤ 1) (hε' : |(-1 : ℝ)| ≤ 1)

/-- **The corner at the second handle is a universal cap**: the values before the two handles
are universal caps, those at the first handle a counit. -/
theorem IsSolid.mk_mem_capClasses_exchangeCorner (hZ : IsSolid Z) (hA₁ : AdmitsAdjoints 1 Z)
    (hA₂ : AdmitsAdjoints 2 Z)
    -- the caps before the handles
    (hb : (memberSheet τ 1 hε).IsPiece (between (m := 3) 1 3) (between (m := 3) 0 1)
      (vertexInto 1 0))
    (hbt : (memberSheet τ 1 hε).IsPiece (SimplexCategory.δ (0 : Fin 4)) (vertexInto 3 1)
      (vertexInto 1 0))
    {q : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (bottomPlane Z)) _⦋0⦌}
    (hq : SSet.π₀.mk q ∈ capClasses hZ.isPlane_bottomPlane)
    (hqbox : imageAt (bottomCells Z).inv (SSet.yonedaEquiv ((memberSheet τ 1 hε).value hb)) =
      capBox q)
    (hqtop : mapPoint (bottomCells Z).inv (SSet.yonedaEquiv ((memberSheet τ 1 hε).value hbt)) =
      capTop q)
    (hb' : (memberSheet τ (-1) hε').IsPiece (between (m := 3) 0 2) (between (m := 3) 0 1)
      (vertexInto 1 0))
    (hbt' : (memberSheet τ (-1) hε').IsPiece (SimplexCategory.δ (3 : Fin 4)) (vertexInto 3 1)
      (vertexInto 1 0))
    {q' : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (bottomPlane Z)) _⦋0⦌}
    (hq' : SSet.π₀.mk q' ∈ capClasses hZ.isPlane_bottomPlane)
    (hqbox' : imageAt (bottomCells Z).inv (SSet.yonedaEquiv ((memberSheet τ (-1) hε').value hb')) =
      capBox q')
    (hqtop' : mapPoint (bottomCells Z).inv
      (SSet.yonedaEquiv ((memberSheet τ (-1) hε').value hbt')) = capTop q')
    -- the counit at the first handle
    (hh₁ : (memberSheet τ 1 hε).IsPiece (between (m := 3) 0 2) (between (m := 3) 1 2) (𝟙 ⦋1⦌))
    (hht : (cutSheet τ 1 hε).IsPiece (between (m := 3) 0 2)
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)) (vertexInto 1 0))
    (hcounit : IsCounitSquare hZ.isPlane_edgePlane.isSegalSpace_row
      hZ.isPlane_edgePlane.isSegalSpace_column
      (imageAt (tripleSlice Z).hom (SSet.yonedaEquiv ((memberSheet τ 1 hε).value hh₁)))
      (mapPoint (tripleSlice Z).hom (SSet.yonedaEquiv ((cutSheet τ 1 hε).value hht)))) :
    SSet.π₀.mk (mapSpace.ofHom (exchangeCorner hτ)) ∈ capClasses hZ.isPlane_edgePlane := by
  have hbox := isPiece_exchangeCorner_box hτ
  have htop := isPiece_exchangeCorner_top hτ
  have hh₂ : (memberSheet τ (-1) hε').IsPiece (between (m := 3) 1 3) (between (m := 3) 1 2)
      (𝟙 ⦋1⦌) :=
    Sheet.isPiece_of_comp _ (isPiece_memberSheet_middle_neg_one hτ hε').1
      (between (m := 2) 1 2) (𝟙 _) (𝟙 _) (by decide) (Category.id_comp _) (Category.id_comp _)
  refine hZ.mk_mem_capClasses_of_sheets hA₁ hA₂ (isFirstMember_memberSheet hτ hε)
    (isSecondMember_memberSheet hτ (isFirstMember_memberSheet hτ hε))
    (isFirstCut_cutSheet hτ hε) (isSecondCut_cutSheet hτ hε hε')
    (hasMemberPath_memberSheet hτ hZ.isTripleSegal hε hε') hb hbt hq hqbox hqtop hb' hbt' hq'
    hqbox' hqtop' hh₁ hht hcounit hh₂ htop (c := mapSpace.ofHom (exchangeCorner hτ)) ?_ ?_ rfl
  · refine Eq.trans ?_ (MemberLayout.capBox_memberMap (0 : ℝ) hbox
      (MemberLayout.isShapeModel_pairCorner hbox htop)).symm
    refine congrArg (fun v ↦ imageAt _ (SSet.yonedaEquiv v))
      (MemberLayout.value_eq_of_agree hh₂ hbox (fun r y ↦ ?_) (fun r y ↦ ?_) fun _ ↦ rfl)
    all_goals fin_cases r
    all_goals
      first
      | rfl
      | (fin_cases y <;> norm_num [cutLayout, exchangeLayout, SolidGrid.withRows, exchangeSolid,
          SolidGrid.reindex, directionStrips, exchangeRows, cutRows, Strips.four] <;> rfl)
  · exact (MemberLayout.capTop_memberMap (0 : ℝ) htop
      (MemberLayout.isShapeModel_pairCorner hbox htop)).symm

end TangleGeneral.Values
