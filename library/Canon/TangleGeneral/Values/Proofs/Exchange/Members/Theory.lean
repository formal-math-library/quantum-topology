import Canon.TangleGeneral.Higher.Proofs.Classes.AttachedPoint
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CriticalPoints
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.ExchangeLayout
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.SquareSaddle

/-!
# The values of the planar members on a class of marked tangles

A map out of a class of marked tangles gives natural values of the planar members which, with a
constant mark, lie in the class.  In every step of the filtration by the index these include the
members whose values avoid the window, their heights having no critical points.  With the
covectors of the exchange the sheared functions lie in the step two above the number of negative
squares.

## Main definitions

* `TangleGeneral.Values.exchangeMark ε`: the mark.
* `TangleGeneral.Values.ModelTheory.ofTang`: the values.

## Main results

* `TangleGeneral.Values.ModelTheory.allowsSheared_ofTang`
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherTangle CobordismGeneral
open CobordismGeneral.Sites.ExchangePlane (sheared)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub Diagram)
open TangleGeneral.Continuous (markedTangles markedSub constMark)
open TangleGeneral.Higher
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {j p : ℕ}

/-- The marked tangles over which the members are read. -/
abbrev memberTangles (j p : ℕ) : Diagram (j + 1 + (p + 2)) :=
  markedTangles (baseMap 0 (j + 1) (p + 2)) (Mark (j + 1) (p + 1))

/-- The step of the filtration by the index among them. -/
abbrev memberStep (j p i : ℕ) : Sub (memberTangles j p) :=
  markedSub (filtrationCondition (j + 1) (p + 1) i) (baseMap 0 (j + 1) (p + 2))

/-- **The mark of the exchange:** the covectors read on the horizontal axes, with the standard
inner product. -/
def exchangeMark (j : ℕ) (ε : Fin p → ℝ) : Mark (j + 1) (p + 1) :=
  (fun a ↦ graphPoint j (exchangeRow ε a) 0, standardProduct _, 0)

/-- Members of a marked family with one mark. -/
def markedMember (ε : Fin p → ℝ) (w : Mark (j + 1) (p + 1)) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Fin 3 → SimplexCategory} {G : SolidGrid E K}
    {q : (Fin 2 → ℝ) × E → ℝ} (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1) :
    SSet.codisc E ⟶ (memberTangles j p).obj (op ((solidLevel j p).obj K)) :=
  h.member ε hε ≫ (constMark (j + 1) (p + 2) w).app (op ((solidLevel j p).obj K))

variable (ε : Fin p → ℝ) (w : Mark (j + 1) (p + 1)) {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {K K' : Fin 3 → SimplexCategory} {G : SolidGrid E K}
  {q : (Fin 2 → ℝ) × E → ℝ}

/-- Selecting intervals of marked members. -/
theorem markedMember_map (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1) (θ : K' ⟶ K) :
    markedMember ε w h hε ≫ (memberTangles j p).map ((solidLevel j p).map θ).op =
      markedMember ε w (h.reindex θ) hε := by
  simp only [markedMember, Category.assoc]
  rw [← (constMark (j + 1) (p + 2) w).naturality, ← Category.assoc]
  exact congrArg (· ≫ _) (h.member_map ε hε θ)

/-- The spans of the last three directions of a member. -/
theorem axisSpan_levelIntervals {l : ℕ} (G : SolidGrid E K) (v : Fin (l + 1) → E)
    (i : Fin (j + 1 + (p + 2))) (r : Fin 3) (hi : (i : ℕ) = j + p + r) (s : ExtSimplex l) :
    axisSpan (IsSolidModel.levelIntervals G j p v) i s = G.span r (interpolate v s.1) := by
  obtain ⟨⟨h₁, h₂⟩, -⟩ := solidIntervals_last (p := p) (G.pull v) (j + p)
    (Fin.cast (solidLevel_count j p) i) r (by simpa using hi)
  exact congrArg₂ Ioo (congrFun h₁ s) (congrFun h₂ s)

/-- **A member with a mark lies in a step** when over its critical points the second and third
derivatives give allowed data. -/
theorem markedMember_mem (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1)
    (hw : w.2.1 = standardProduct _) {i : ℕ}
    (hQ : ∀ pt, ∀ x : Fin (p + 2) → ℝ, planeProj p x ∈ G.box pt →
      squaresHeight ε (fun z ↦ q (z, pt)) x ∈ G.span 2 pt →
      fderiv ℝ (squaresHeight ε fun z ↦ q (z, pt)) x = 0 → ∀ J : CriticalData (p + 2),
      (∀ a b, J.hessian a b =
        fderiv ℝ (fderiv ℝ (squaresHeight ε fun z ↦ q (z, pt))) x a b) →
      (∀ a b, J.label a b = w.1 a (horizontalAxis j b)) → J.IsRegular →
      (∀ u, fderiv ℝ (fderiv ℝ (squaresHeight ε fun z ↦ q (z, pt))) x u = 0 → J.cubic u =
        iteratedDeriv 3 (fun r : ℝ ↦ squaresHeight ε (fun z ↦ q (z, pt)) (x + r • u)) 0) →
      CriticalData.IsInFiltration i J)
    (L : SimplexCategoryᵒᵖ) (v : (SSet.codisc E).obj L) :
    (memberStep j p i).Mem ((markedMember ε w h hε).app L v) := by
  intro s e z hz
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (markedMember ε w h hε).app L v := ⟨_, rfl⟩
  rw [← hμ] at hz ⊢
  by_cases hmem : e ∈ (Continuous.simplexMembers μ s).base.union
  swap
  · rw [Continuous.label_simplexMembers_of_notMem _ hmem] at hz
    exact absurd hz (by simp)
  rw [Continuous.label_simplexMembers_of_mem _ hmem, Option.some.injEq] at hz
  have hzw : z.1.1.2 = w := by
    rw [← hz]
    subst hμ
    rfl
  rw [hzw]
  subst hμ
  let F : (Fin (p + 2) → ℝ) → ℝ :=
    squaresHeight ε fun z ↦ q (z, interpolate v s.1)
  have hgraph : ∀ y ∈ (Continuous.simplexMembers ((markedMember ε w h hε).app L v) s).base.union,
      y.1 = 0 ∧ (y.2, s) ∈ boxFamily (IsSolidModel.levelIntervals G j p v) ∧
        y.2 = graphPoint j (horizontal j (p + 2) y.2) (F (horizontal j (p + 2) y.2)) :=
      fun y hy ↦ by
    obtain ⟨hy0, hy'⟩ := Continuous.mem_union_stableTuple.1 hy
    exact ⟨hy0, Hypersurface.isZero_ofHeight_iff.1 hy'⟩
  obtain ⟨-, hbox, he⟩ := hgraph e hmem
  have hax : ∀ a : Fin (p + 2), horizontal j (p + 2) e.2 a ∈
      axisSpan (IsSolidModel.levelIntervals G j p v) (horizontalAxis j a) s := fun a ↦
    hbox (horizontalAxis j a)
  have hg : ContDiff ℝ ∞ fun z ↦ q (z, interpolate v s.1) :=
    h.smooth.comp (contDiff_id.prodMk contDiff_const)
  refine hasFrameData_of_graph (F := F) (fun y hy ↦ (hgraph y hy).2.2)
    (contDiff_squaresHeight ε hg) hw fun hd J hH hl hJ hC ↦
      hQ (interpolate v s.1) _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ?_ hd J hH hl hJ hC
  · exact (axisSpan_levelIntervals G v (horizontalAxis j (Fin.natAdd p 0)) 0
      (by simp [horizontalAxis]) s).le (hax _)
  · exact (axisSpan_levelIntervals G v (horizontalAxis j (Fin.natAdd p 1)) 1
      (by simp [horizontalAxis]; omega) s).le (hax _)
  · exact (axisSpan_levelIntervals G v (topAxis j (p + 2)) 2 (by simp [topAxis]; omega) s).le
      (by simpa [congrFun he (topAxis j (p + 2)), F] using hbox (topAxis j (p + 2)))

/-- **Members whose values avoid the window** lie in every step: their heights have no critical
points. -/
theorem markedMember_mem_of_avoids (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1)
    (hw : w.2.1 = standardProduct _)
    (hq : ∀ pt, ∀ z ∈ G.box pt, q (z, pt) ∉ G.span 2 pt) (i : ℕ) (L : SimplexCategoryᵒᵖ)
    (v : (SSet.codisc E).obj L) :
    (memberStep j p i).Mem ((markedMember ε w h hε).app L v) :=
  markedMember_mem ε w h hε hw (fun pt x hz hs hd ↦ by
    have hg : ContDiff ℝ ∞ fun z ↦ q (z, pt) := h.smooth.comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨hx, -⟩ := eq_zero_of_fderiv_squaresHeight hg
      (fun a e ↦ by simpa [e] using hε a) hd
    refine absurd ?_ (hq pt _ hz)
    simpa [squaresHeight, hx] using hs) L v

/-- **Sheared members lie in the step two above the negative squares.** -/
theorem markedMember_mem_sheared {σ : E → ℝ} (h : IsSolidModel G (exchangeHeight σ))
    (hε : ∀ a, |ε a| = 1) (hσ : ∀ pt, |σ pt| ≤ 1) (L : SimplexCategoryᵒᵖ)
    (v : (SSet.codisc E).obj L) :
    (memberStep j p (negativeCount ε + 2)).Mem
      ((markedMember ε (exchangeMark j ε) h hε).app L v) :=
  markedMember_mem ε _ h hε rfl (fun pt x _ _ hd J hH hl _ _ ↦
    (CriticalData.isInFiltration_succ J).2 (Or.inl ⟨negativeCount ε + 1, le_rfl,
      isMorse_exchange hε (hσ pt) hd hH (funext fun a ↦ funext fun b ↦ by
        simp [hl, exchangeMark])⟩)) L v

namespace ModelTheory

variable (S : Sub (memberTangles j p)) {C : Diagram (j + 1 + (p + 2))} (y : S.toDiagram ⟶ C)
  (hw : w.2.1 = standardProduct _) (hε : ∀ a, |ε a| = 1) (hS : memberStep j p 0 ≤ S)

/-- An allowed member as a map into the class. -/
def toSub (h : IsSolidModel G q) (ha : ∀ L v, S.Mem ((markedMember ε w h hε).app L v)) :
    SSet.codisc E ⟶ S.toDiagram.obj (op ((solidLevel j p).obj K)) :=
  SSet.Subcomplex.lift (markedMember ε w h hε) (by rintro L - ⟨v, rfl⟩; exact ha L v)

/-- **The values of the planar members on a class of marked tangles.** -/
def ofTang : ModelTheory ((solidLevel j p).op ⋙ C) where
  Allowed G q := ∃ h : IsSolidModel G q, ∀ L v, S.Mem ((markedMember ε w h hε).app L v)
  allowed_reindex := fun ⟨h, ha⟩ θ ↦ ⟨h.reindex θ, fun L v ↦ by
    rw [← markedMember_map ε w h hε θ]
    exact S.map_mem _ _ (ha L v)⟩
  allowed_of_avoids h hq :=
    ⟨h, fun L v ↦ hS _ (markedMember_mem_of_avoids ε w h hε hw hq 0 L v)⟩
  value h ha := toSub ε w S hε h ha.2 ≫ y.app _
  value_map {_ _ _ K K' G q} h ha θ := by
    let a := ((solidLevel j p).map θ).op
    show (toSub ε w S hε h ha.2 ≫ y.app _) ≫ C.map a = _
    rw [Category.assoc, ← y.naturality, ← Category.assoc]
    refine congrArg (· ≫ y.app _) ?_
    refine (cancel_mono (S.set _).ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (toSub ε w S hε h ha.2 ≫ ·) (S.ι.naturality a)).trans ?_))
    exact (Category.assoc _ _ _).symm.trans (markedMember_map ε w h hε θ)
  value_congr_along {_ _ P _ _ _ _ _ _ K G q G' q'} h ha h' ha' φ ψ hlo hhi hq {n} v := by
    have e : (h.member (j := j) ε hε).app (op ⦋n⦌) (φ ∘ v) =
        (h'.member ε hε).app (op ⦋n⦌) (ψ ∘ v) := by
      have e₁ : ∀ s : ExtSimplex n, interpolate ((φ ∘ v) ∘ id) s.1 = φ (interpolate v s.1) :=
        fun s ↦ (interpolate_comp φ v s).symm
      have e₂ : ∀ s : ExtSimplex n, interpolate (ψ ∘ v) s.1 = ψ (interpolate v s.1) :=
        fun s ↦ (interpolate_comp ψ v s).symm
      exact (TangSimplex.spatial_id _).symm.trans (IsSolidModel.spatial_tangle_congr ε h h' hε
        (φ ∘ v) (ψ ∘ v) id (fun r y s ↦ by rw [e₁, e₂]; exact hlo r y _)
        (fun r y s ↦ by rw [e₁, e₂]; exact hhi r y _) fun z s ↦ by rw [e₁, e₂]; exact hq z _)
    refine SSet.yonedaEquiv.injective ?_
    simp only [SSet.yonedaEquiv_comp, SSet.codiscSimplex, Equiv.apply_symm_apply]
    exact congrArg ((y.app _).app _) (Subtype.ext (congrArg ((constMark _ _ w).app _ |>.app _) e))

/-- **With the mark of the exchange the values allow the sheared functions** on the classes which
contain the step two above the negative squares. -/
theorem allowsSheared_ofTang (hS' : memberStep j p (negativeCount ε + 2) ≤ S) :
    (ofTang ε (exchangeMark j ε) S y rfl hε hS).AllowsSheared :=
  fun h hσ ↦ ⟨h, fun L v ↦ hS' _ (markedMember_mem_sheared ε h hε hσ L v)⟩

end ModelTheory

end TangleGeneral.Values
