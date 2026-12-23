import Canon.TangleGeneral.Values.Proofs.Exchange.Members.MemberPieces
import Canon.TangleGeneral.Values.Proofs.Exchange.Planes.BirthCorners
import Canon.TangleGeneral.Values.Proofs.Exchange.Planes.FadingCorner
import Canon.TangleGeneral.Values.Proofs.CapGood.Solid
import Canon.TangleGeneral.Values.Proofs.Classes

/-!
# The caps before the handles of the exchange

The rows of the two members of the exchange below the middle and beside their births give, read in
the bottom plane, maps out of the corner of a configuration: the ends of the fading of the row to
a parabola, and so in the component of the corner of the regular birth.  In a solid with adjoints
forcing by births makes them universal caps.

## Main definitions

* `TangleGeneral.Values.birthRowCorner`: the corner of the row of a birth.

## Main results

* `TangleGeneral.Values.IsSolid.mk_mem_capClasses_birthRowCorner`: **it is a universal cap.**
* `TangleGeneral.Values.pairValue_birthRowCorner`: its values.
* `TangleGeneral.Values.IsSolid.exists_birthCap_one`, `exists_birthCap_neg_one`: **the caps.**
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart (imageAt)
open CobordismGeneral.Generation (exchangeRows leftCuts rightCuts directionStrips)
open CobordismGeneral.Exchange
open CobordismGeneral.Values (IsBirthEnd shiftVertices isTransverse_sliding slidingGrid
  slidingProfile)
open CobordismLow.Local (pairIndex pairCorner)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} {ε : ℝ} {θ : pairIndex ⟶ pairIndex}
  (h : IsBirthEnd ε θ) (hτ : τ.AllowsRegular)

/-- **The corner of the row of a birth** of the exchange, read in the bottom plane. -/
def birthRowCorner : (shape pairCorner).toDiagram ⟶ bottomPlane Z :=
  IsShapeModel.memberMap (isShapeModel_fading h hτ) 0

include h hτ in
/-- The parabola over the strips of the plane gives models on the corner. -/
theorem isShapeModel_birthParabola :
    IsShapeModel τ (appendZeroFunctor 2 1) pairCorner
      (planeSolid (birthCornerGrid h.abs_eq.le θ) (birthCornerGrid h.abs_eq.le θ))
      (movingHeight ε fun x ↦ x.1 ^ 2 - ε * x.1) :=
  isShapeModel_plane (g := fun x ↦ x.1 ^ 2 - ε * x.1) (by fun_prop) h.abs_eq hτ fun f hf ↦
    isTransverse_congr (isTransverse_sliding h h.abs_eq.le (Local.vertexIndex 1 f.unop) hf
      (isSome_colour_vertexIndex f.unop)) (fun _ ↦ 0)
      (fun r y v ↦ by
        obtain ⟨e₁, e₂⟩ := planeMove_self (birthCornerGrid h.abs_eq.le θ) r
          ((f.unop r).toOrderHom y) v
        constructor
        · refine e₁.trans ?_
          simp [birthCornerGrid, slidingGrid, MovingGrid.comap, MovingGrid.mix, MovingGrid.reindex]
          rfl
        · refine e₂.trans ?_
          simp [birthCornerGrid, slidingGrid, MovingGrid.comap, MovingGrid.mix, MovingGrid.reindex]
          rfl)
      fun X v ↦ by simp [slidingProfile]

/-- The corner lies in the component of that of the regular birth. -/
theorem π₀_mk_birthRowCorner :
    SSet.π₀.mk (mapSpace.ofHom (birthRowCorner h hτ)) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom (planeBirth hτ h.abs_eq))) := by
  refine ((IsShapeModel.π₀_mk_memberMap (isShapeModel_fading h hτ) 0 1).trans
    (congrArg (fun w ↦ SSet.π₀.mk (mapSpace.ofHom w)) ?_)).trans
      (π₀_mk_slidingCorner h hτ (isShapeModel_birthParabola h hτ))
  exact IsShapeModel.memberMap_congr _ _ 1 0 (fun r y ↦ ((fading_one h).1 r y).1)
    (fun r y ↦ ((fading_one h).1 r y).2) (fading_one h).2

/-- **The corner of the row of a birth is a universal cap** in a solid with adjoints. -/
theorem IsSolid.mk_mem_capClasses_birthRowCorner (hZ : IsSolid Z) (hA : AdmitsAdjoints 1 Z) :
    SSet.π₀.mk (mapSpace.ofHom (birthRowCorner h hτ)) ∈ capClasses hZ.isPlane_bottomPlane := by
  rw [π₀_mk_birthRowCorner h hτ]
  have hb := (forced_of_births (𝟙 (bottomPlane Z)) hZ.isPlane_bottomPlane
    (fun q ↦ isAdjointable_of_admitsAdjoints (admitsAdjoints_truncation Nat.one_lt_two hA)
      hZ.isPlane_bottomPlane.complete q)
    (isBirth_planeBirth hτ h.abs_eq) (isMirroredBirth_planeMirror hτ h.abs_eq)
    (π₀_mk_shiftedCorner_planeMirror hτ h.abs_eq)).2
  rwa [Category.comp_id] at hb

/-- The cells of the bottom plane are read by changing the index. -/
theorem bottomCells_inv_app (a b : ℕ) :
    ((bottomCells Z).inv.app (op ⦋a⦌)).app (op ⦋b⦌) =
      Z.map (eqToHom (Functor.congr_obj bottomIndex (⦋a⦌, ⦋b⦌))).op := by
  refine (Category.id_comp _).trans (congrArg Z.map ?_)
  change ((eqToHom bottomIndex).app (⦋a⦌, ⦋b⦌)).op = _
  rw [eqToHom_app]

/-- **The values of the corner are those of the member.** -/
theorem pairValue_birthRowCorner {hε : |ε| ≤ 1} {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (hs : labelledFace (pairMap α β) ∈ pairCorner) {F : ⦋a⦌ ⟶ ⦋3⦌} {G : ⦋b⦌ ⟶ ⦋3⦌}
    {k : ⦋0⦌ ⟶ ⦋1⦌} (hp : (memberSheet τ ε hε).IsPiece F G k)
    (hF : ∀ v, ((θ 0).toOrderHom (α.toOrderHom v) : ℕ) = F.toOrderHom v)
    (hG : ∀ v, ((θ 1).toOrderHom (β.toOrderHom v) : ℕ) = G.toOrderHom v)
    (hk : (k.toOrderHom 0 : ℕ) = 0) :
    pairValue (mapSpace.ofHom (birthRowCorner h hτ)) α β hs =
      imageAt (bottomCells Z).inv (SSet.yonedaEquiv ((memberSheet τ ε hε).value hp)) := by
  have e : tripleVec ⦋a⦌ ⦋b⦌ ⦋0⦌ =
      (appendZeroFunctor 2 1).obj (CobordismLow.DimensionTwo.DualPart.cellIndex a b) :=
    (Functor.congr_obj bottomIndex (⦋a⦌, ⦋b⦌)).symm
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv ((congrArg (_ ≫ ·)
    ((bottomCells_inv_app a b).trans rfl)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (τ.value_map hp.isModel hp.allowed (eqToHom e.symm)))))).symm
  refine Eq.trans ?_ (yonedaEquiv_codiscSimplex_comp _ _).symm
  refine τ.value_app_eq (isShapeModel_fading h hτ (pairMap α β) hs).1
    (isShapeModel_fading h hτ (pairMap α β) hs).2 _ _ 0 0 (fun r y ↦ ?_) (fun r y ↦ ?_)
    fun z ↦ (fading_zero h).2 z
  all_goals
    have key : ∀ {n m : ℕ} (_ : n = m) (d d' : ℕ → ℝ), (1 - ε) / 2 * d n + (1 + ε) / 2 * d' n =
        (1 - ε) / 2 * d m + (1 + ε) / 2 * d' m := fun e d d' ↦ by rw [e]
    first
    | refine ((fading_zero h).1 r _).1.trans ?_
    | refine ((fading_zero h).1 r _).2.trans ?_
    have hv : ∀ {x y : Fin 3 → SimplexCategory} (e : x = y) (r : Fin 3) (u : Fin ((x r).len + 1)),
        ((((eqToHom e : x ⟶ y) r).toOrderHom u : Fin _) : ℕ) = u := fun {x y} e r u ↦ by
      subst e
      rfl
    simp only [birthStartGrid, exchangeLayout, MemberLayout.part, SolidGrid.reindex,
      exchangeSolid]
    refine key ?_ _ _
    fin_cases r
    · exact (hF _).trans (congrArg (fun w ↦ ((F.toOrderHom w : Fin _) : ℕ))
        (Fin.ext (hv e.symm 0 y).symm))
    · exact (hG _).trans (congrArg (fun w ↦ ((G.toOrderHom w : Fin _) : ℕ))
        (Fin.ext (hv e.symm 1 y).symm))
    · refine Eq.trans ?_ (hk.symm.trans (congrArg (fun w ↦ ((k.toOrderHom w : Fin _) : ℕ))
        (Subsingleton.elim (α := Fin 1) _ _)))
      exact Fin.val_eq_zero _

/-! ### The two ends -/

variable {hε : |(1 : ℝ)| ≤ 1} {hε' : |(-1 : ℝ)| ≤ 1}

/-- The row before the handle of the member at `1`, beside its birth. -/
theorem isPiece_memberSheet_birth_one (hs : τ.AllowsSheared) :
    (memberSheet τ 1 hε).IsPiece (between (m := 3) 1 3) (between (m := 3) 0 1) (vertexInto 1 0) ∧
      (memberSheet τ 1 hε).IsPiece (SimplexCategory.δ (0 : Fin 4)) (vertexInto 3 1)
        (vertexInto 1 0) := by
  refine ⟨isPiece_exchangeLayout hs _ _ _ _ _ (fun _ _ _ ↦ Or.inl rfl) fun v hv _ ↦
      isCutAt_tripleMap ?_,
    isPiece_exchangeLayout hs _ _ _ _ _ (fun _ _ _ ↦ Or.inl rfl) fun v hv _ ↦
      isCutAt_tripleMap ?_⟩ <;>
    rw [Set.mem_Icc] at hv <;> fin_cases v <;> first | (exact absurd hv (by decide)) | skip
  exacts [Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inl (by decide)⟩),
    Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inl (by decide)⟩),
    Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩)]

/-- The row before the handle of the member at `-1`, beside its birth. -/
theorem isPiece_memberSheet_birth_neg_one (hs : τ.AllowsSheared) :
    (memberSheet τ (-1) hε').IsPiece (between (m := 3) 0 2) (between (m := 3) 0 1)
        (vertexInto 1 0) ∧
      (memberSheet τ (-1) hε').IsPiece (SimplexCategory.δ (3 : Fin 4)) (vertexInto 3 1)
        (vertexInto 1 0) := by
  refine ⟨isPiece_exchangeLayout hs _ _ _ _ _ (fun _ _ _ ↦ Or.inr rfl) fun v hv _ ↦
      isCutAt_tripleMap ?_,
    isPiece_exchangeLayout hs _ _ _ _ _ (fun _ _ _ ↦ Or.inr rfl) fun v hv _ ↦
      isCutAt_tripleMap ?_⟩ <;>
    rw [Set.mem_Icc] at hv <;> fin_cases v <;> first | (exact absurd hv (by decide)) | skip
  exacts [Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl (by decide)⟩),
    Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩),
    Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl (by decide)⟩)]

include hτ in
/-- **The cap before the handle of the member at `1`.** -/
theorem IsSolid.exists_birthCap_one (hZ : IsSolid Z) (hA : AdmitsAdjoints 1 Z)
    (hb : (memberSheet τ 1 hε).IsPiece (between (m := 3) 1 3) (between (m := 3) 0 1)
      (vertexInto 1 0))
    (hbt : (memberSheet τ 1 hε).IsPiece (SimplexCategory.δ (0 : Fin 4)) (vertexInto 3 1)
      (vertexInto 1 0)) :
    ∃ q : (mapSpace (shape pairCorner).toDiagram (bottomPlane Z)) _⦋0⦌,
      SSet.π₀.mk q ∈ capClasses hZ.isPlane_bottomPlane ∧
      imageAt (bottomCells Z).inv (SSet.yonedaEquiv ((memberSheet τ 1 hε).value hb)) = capBox q ∧
      mapPoint (bottomCells Z).inv (SSet.yonedaEquiv ((memberSheet τ 1 hε).value hbt)) =
        capTop q :=
  have h : IsBirthEnd 1 (𝟙 pairIndex) := Or.inl ⟨rfl, rfl⟩
  ⟨_, hZ.mk_mem_capClasses_birthRowCorner h hτ hA,
    (pairValue_birthRowCorner h hτ _ hb (by decide) (by decide) rfl).symm,
    (pairValue_birthRowCorner h hτ _ hbt (by decide) (by decide) rfl).symm⟩

include hτ in
/-- **The cap before the handle of the member at `-1`.** -/
theorem IsSolid.exists_birthCap_neg_one (hZ : IsSolid Z) (hA : AdmitsAdjoints 1 Z)
    (hb : (memberSheet τ (-1) hε').IsPiece (between (m := 3) 0 2) (between (m := 3) 0 1)
      (vertexInto 1 0))
    (hbt : (memberSheet τ (-1) hε').IsPiece (SimplexCategory.δ (3 : Fin 4)) (vertexInto 3 1)
      (vertexInto 1 0)) :
    ∃ q : (mapSpace (shape pairCorner).toDiagram (bottomPlane Z)) _⦋0⦌,
      SSet.π₀.mk q ∈ capClasses hZ.isPlane_bottomPlane ∧
      imageAt (bottomCells Z).inv (SSet.yonedaEquiv ((memberSheet τ (-1) hε').value hb)) =
        capBox q ∧
      mapPoint (bottomCells Z).inv (SSet.yonedaEquiv ((memberSheet τ (-1) hε').value hbt)) =
        capTop q :=
  have h : IsBirthEnd (-1) shiftVertices := Or.inr ⟨rfl, rfl⟩
  ⟨_, hZ.mk_mem_capClasses_birthRowCorner h hτ hA,
    (pairValue_birthRowCorner h hτ _ hb (by decide) (by decide) rfl).symm,
    (pairValue_birthRowCorner h hτ _ hbt (by decide) (by decide) rfl).symm⟩

end TangleGeneral.Values

end
