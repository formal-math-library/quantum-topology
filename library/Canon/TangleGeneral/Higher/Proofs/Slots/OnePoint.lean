import Canon.TangleGeneral.Higher.Proofs.Slots.CentredStep
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Classes of families with one marked point in each member

Let a property of families with one marked point in each member be kept by pulling back, and by
selected intervals unless the point is lost.  Within any larger class the families which are
unmarked, or have one marked point in each member, continuously in the parameter, and the
property, form a centred step over the unmarked families.

## Main definitions

* `TangleGeneral.Higher.PointMarking.restrict`: fewer marked points.
* `TangleGeneral.Higher.PointMarking.HasCentre`: one marked point in each member, continuously.
* `TangleGeneral.Higher.PointMarking.IsCentreCondition`: the properties.
* `TangleGeneral.Higher.PointMarking.onePointSub`: the class of a property.

## Main results

* `TangleGeneral.Higher.PointMarking.isCentredStep_onePointSub`: it is a centred step.
-/

open CategoryTheory Simplicial Opposite HigherBord
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (slotAt mem_boxFamily_reindex_iff slotAt_eq_of_continuous)

noncomputable section

namespace TangleGeneral.Higher.PointMarking

variable {N : ℕ} {F : Diagram N} (M : PointMarking F)

/-- **The marked points with a further property**, which pulling back and selected intervals
reflect at marked points. -/
def restrict
    (p : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
      (F.obj K).obj L → (Fin N → ℝ) → ExtSimplex L.unop.len → Prop)
    (hmap : ∀ {K} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (F.obj K).obj L) (y s),
      M.IsPoint ((F.obj K).map f z) y s →
        (p ((F.obj K).map f z) y s ↔ p z y (ExtSimplex.map f.unop.toOrderHom s)))
    (happ : ∀ {K K'} (g : K ⟶ K') {L} (z : (F.obj K).obj L) (y s),
      M.IsPoint ((F.map g).app L z) y s → (p ((F.map g).app L z) y s ↔ p z y s)) :
    PointMarking F where
  intervals := M.intervals
  IsPoint z y s := M.IsPoint z y s ∧ p z y s
  mem_box h := M.mem_box h.1
  isBetween h := M.isBetween h.1
  intervals_map := M.intervals_map
  isPoint_map f z y s := ⟨fun h ↦ ⟨(M.isPoint_map f z y s).1 h.1, (hmap f z y s h.1).1 h.2⟩,
    fun h ↦ ⟨(M.isPoint_map f z y s).2 h.1, (hmap f z y s ((M.isPoint_map f z y s).2 h.1)).2 h.2⟩⟩
  intervals_app := M.intervals_app
  isPoint_app {_ _} g {_} z y s := ⟨fun h ↦ ⟨((M.isPoint_app g z y s).1 h.1).1,
      ((M.isPoint_app g z y s).1 h.1).2, (happ g z y s h.1).1 h.2⟩,
    fun ⟨hb, h, hp⟩ ↦ ⟨(M.isPoint_app g z y s).2 ⟨hb, h⟩,
      (happ g z y s ((M.isPoint_app g z y s).2 ⟨hb, h⟩)).2 hp⟩⟩

/-- Each member of the family has one marked point, continuously in the parameter. -/
def HasCentre {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (F.obj K).obj L) : Prop :=
  ∃ c : ExtSimplex L.unop.len → Fin N → ℝ, Continuous c ∧ ∀ y s, M.IsPoint z y s ↔ y = c s

variable {M}

/-- Centres pull back. -/
theorem HasCentre.map {K : (Fin N → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    {z : (F.obj K).obj L} (h : M.HasCentre z) : M.HasCentre ((F.obj K).map f z) :=
  let ⟨c, hc, hiff⟩ := h
  ⟨c ∘ ExtSimplex.map f.unop.toOrderHom, hc.comp (ExtSimplex.continuous_map _),
    fun y s ↦ (M.isPoint_map f z y s).trans (hiff y _)⟩

/-- In selected intervals a family with a centre is unmarked or has one. -/
theorem HasCentre.app {K K' : (Fin N → SimplexCategory)ᵒᵖ} (g : K ⟶ K') {L : SimplexCategoryᵒᵖ}
    {z : (F.obj K).obj L} (h : M.HasCentre z) :
    M.unmarked.Mem ((F.map g).app L z) ∨ M.HasCentre ((F.map g).app L z) := by
  obtain ⟨c, hc, hiff⟩ := h
  refine or_iff_not_imp_left.2 fun hold ↦ ?_
  obtain ⟨y₀, s₀, h₀⟩ := M.exists_isPoint hold
  obtain ⟨hb₀, hz₀⟩ := (M.isPoint_app g z y₀ s₀).1 h₀
  refine ⟨c, hc, fun y s ↦ ((M.isPoint_app g z y s).trans
    (and_iff_right_of_imp fun hy ↦ ?_)).trans (hiff y s)⟩
  refine (mem_boxFamily_reindex_iff (M.isBetween hy) g).2 ?_
  rw [(hiff y s).1 hy,
    slotAt_eq_of_continuous hc (fun t ↦ M.isBetween ((hiff (c t) t).2 rfl)) s s₀,
    ← (hiff y₀ s₀).1 hz₀]
  exact (mem_boxFamily_reindex_iff (M.isBetween hz₀) g).1 hb₀

variable (M) in
/-- A property of families which pulling back keeps, as do selected intervals which keep the
marked point. -/
structure IsCentreCondition
    (R : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}, (F.obj K).obj L → Prop) :
    Prop where
  /-- It is kept by pulling back. -/
  map : ∀ {K} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (F.obj K).obj L),
    M.HasCentre z → R z → R ((F.obj K).map f z)
  /-- It is kept by selected intervals which keep the marked point. -/
  app : ∀ {K K'} (g : K ⟶ K') {L} (z : (F.obj K).obj L),
    M.HasCentre z → R z → M.HasCentre ((F.map g).app L z) → R ((F.map g).app L z)

/-- The trivial property. -/
theorem isCentreCondition_true : M.IsCentreCondition fun _ ↦ True :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial⟩

variable (M) in
/-- **The families of a class which are unmarked or have one marked point in each member and the
property.** -/
def onePointSub (U : Sub F)
    {R : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}, (F.obj K).obj L → Prop}
    (hR : M.IsCentreCondition R) : Sub F :=
  Sub.ofMem (fun z ↦ U.Mem z ∧ (M.unmarked.Mem z ∨ M.HasCentre z ∧ R z))
    (fun f z h ↦ ⟨U.mem_map f h.1,
      h.2.imp (M.unmarked.mem_map f) fun h ↦ ⟨h.1.map f, hR.map f z h.1 h.2⟩⟩)
    fun g _ z h ↦ ⟨U.mem_app g h.1,
      h.2.elim (fun h ↦ Or.inl (M.unmarked.mem_app g h))
        fun h ↦ (h.1.app g).imp_right fun hc ↦ ⟨hc, hR.app g z h.1 h.2 hc⟩⟩

variable {U : Sub F}
  {R : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}, (F.obj K).obj L → Prop}
  (hR : M.IsCentreCondition R)

/-- The class lies in the larger one. -/
theorem onePointSub_le : M.onePointSub U hR ≤ U :=
  fun _ _ _ (h : U.Mem _ ∧ _) ↦ h.1

/-- **The class is a centred step over the unmarked families.** -/
theorem isCentredStep_onePointSub (hU : M.unmarked ≤ U) :
    IsCentredStep M (M.onePointSub U hR) where
  le _ _ z hz := show U.Mem z ∧ _ from ⟨hU z hz, Or.inl hz⟩
  exists_centre z y s hz hy :=
    ((show U.Mem z ∧ _ from hz).2.resolve_left fun h ↦ h y s hy).1

end TangleGeneral.Higher.PointMarking
