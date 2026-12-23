import Canon.TangleGeneral.Generation.Proofs.Exports
import Canon.TangleGeneral.Higher.Proofs.Pairs.Parts
import Canon.TangleGeneral.Higher.Proofs.Slots.CentredStep

/-!
# Steps of pairs over a centred step

The middle of a step is a centred step over the families without marked points, to which the
first cells are attached: it suffices that they lie in a smaller centred step, local in it, and are
read there by their slots.  When the long cells move to unmarked families
through families which, over neither end, are marked outside the middle, and at each index the
families at the births form a part whose old families include in it and whose new middle families
are read slot by slot, the configurations make a step of pairs.

## Main results

* `TangleGeneral.Higher.PointMarking.mem_unmarked_cell_iff`: a cell is marked exactly off its
  boundary where it is marked itself.
* `TangleGeneral.Higher.mem_app_of_mem_cell`: a map out of a cell is where its value at the cell
  is.
* `TangleGeneral.Higher.IsCentredStep.isAttached_of_subStep`: attaching through a local sub step.
* `TangleGeneral.Higher.IsCentredStep.isPairAttached`: **the step of pairs.**
* `TangleGeneral.Higher.IsCentredStep.isPairAttached_cube`: that of configurations over a cube.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherBord
open TangleGeneral.Local (Diagram Sub IsLocal IsPairAttached)
open TangleGeneral.Generation (IsBetween slotAt slotAt_cell mem_boxFamily_reindex_iff relBoundary
  pathEnds IsOnBoundary OffBoundary newPart slotPart partSlot attachingMap
  isWeakEquivalence_fromPreimage_of_slots IsAttached)
open CobordismGeneral.Generation (cubeIndex cubeOld cubeRegion cubeOld_le cubeOld_le_long
  cubeCell_le cubeLong_le)
open TangleGeneral.Values (shape shapeMap)

noncomputable section

namespace TangleGeneral.Higher

variable {N : ℕ} {F : Diagram N}

/-- **A cell is unmarked exactly along its boundary and where it is unmarked itself.** -/
theorem PointMarking.mem_unmarked_cell_iff (M : PointMarking F) {a : Fin N → SimplexCategory}
    (ha : HigherCat.cellIndex N N = a) {T : SSet.{0}}
    (φ : HigherCat.representable.{0} a ⋙ tensorRight T ⟶ F)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj L) :
    M.unmarked.Mem ((φ.app K).app L z) ↔
      IsOnBoundary a z.1.down ∨ M.unmarked.Mem ((φ.app (op a)).app L (ULift.up (𝟙 _), z.2)) := by
  subst ha
  rw [IsCentredStep.app_eq_map_id φ z]
  set σ := (φ.app (op (HigherCat.cellIndex N N))).app L (ULift.up (𝟙 _), z.2)
  set g : op _ ⟶ K := z.1.down.op
  have key : ∀ y s, M.IsPoint σ y s →
      ((y, s) ∈ boxFamily (fun i ↦ (M.intervals σ i).reindex (g.unop i).toOrderHom) ↔
        ¬ IsOnBoundary (HigherCat.cellIndex N N) z.1.down) := fun y s hp ↦ by
    rw [mem_boxFamily_reindex_iff (M.isBetween hp),
      slotAt_cell (M.isBetween hp) (M.mem_box hp), Category.comp_id]
    rfl
  refine ⟨fun hold ↦ or_iff_not_imp_left.2 fun hg y s hp ↦
    hold y s ((M.isPoint_app g σ y s).2 ⟨(key y s hp).2 hg, hp⟩), ?_⟩
  rintro (hg | h) y s hp
  · obtain ⟨hb, hσ⟩ := (M.isPoint_app g σ y s).1 hp
    exact (key y s hσ).1 hb hg
  · exact h y s ((M.isPoint_app g σ y s).1 hp).2

/-- A map out of a cell has its values in a subdiagram when the values at the cell are there. -/
theorem mem_app_of_mem_cell (W : Sub F)
    {a : Fin N → SimplexCategory} (ha : HigherCat.cellIndex N N = a) {T : SSet.{0}}
    (φ : HigherCat.representable.{0} a ⋙ tensorRight T ⟶ F)
    (h : ∀ (L : SimplexCategoryᵒᵖ) (u : T.obj L),
      W.Mem ((φ.app (op a)).app L (ULift.up (𝟙 _), u)))
    {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj L) :
    W.Mem ((φ.app K).app L z) := by
  subst ha
  rw [IsCentredStep.app_eq_map_id φ z]
  exact W.mem_app _ (h _ _)

variable {M : PointMarking F} {U W W' : Sub F}

/-- **Attaching through a local sub step.**  A cell in a centred step which includes locally in a
larger class attaches this class, when it and the families of each slot are read there by weak
equivalences. -/
theorem IsCentredStep.isAttached_of_subStep {U₀ : Sub F} (h₀ : IsCentredStep M U₀) (hU : U₀ ≤ U)
    (hl : IsLocal (Sub.homOfLE hU)) {a : Fin N → SimplexCategory}
    (ha : HigherCat.cellIndex N N = a) {S : SSet.{0}}
    (φ : HigherCat.representable.{0} a ⋙ tensorRight S ⟶ U.toDiagram)
    (hφ : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} a ⋙ tensorRight S).obj K).obj l),
        U₀.Mem (((φ ≫ U.ι).app K).app l z))
    (hupper : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l),
      ¬ M.unmarked.Mem (((φ ≫ U.ι).app (op a)).app l (ULift.up (𝟙 _), u)))
    {R : SSet.{0}} (ρ : S ⟶ R) (hρ : Canon.IsWeakEquivalence ρ)
    (r : ∀ K, (newPart h₀.mem_of_simplicial K : SSet.{0}) ⟶ R)
    (hr : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (t : OffBoundary (HigherCat.cellIndex N N) K),
      Canon.IsWeakEquivalence ((slotPart h₀.mem_of_simplicial h₀.slotMap t).ι ≫ r K))
    (hread : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
      (z : ((HigherCat.representable.{0} a ⋙ tensorRight S).obj K).obj l)
      (hz : ((φ ≫ U.ι).app K).app l z ∈ (newPart h₀.mem_of_simplicial K).obj l),
      (r K).app l ⟨_, hz⟩ = ρ.app l z.2) :
    ∃ w₀, IsAttached (Functor.whiskerRight (HigherCat.representableBoundaryι.{0} a) (tensorRight S))
      w₀ φ (Sub.homOfLE (h₀.le.trans hU)) := by
  subst ha
  rw [← Sub.homOfLE_comp h₀.le hU]
  exact ⟨_, (h₀.isAttached (φ ≫ U.ι) hφ hupper ρ hρ r hr hread).comp_isLocal hl⟩

/-- **A step of pairs over a centred step.**  The first cells attach the middle; the long cells
move to unmarked
families and are marked outside the middle over neither end; and the part at the births covers
the new class with the middle, its unmarked families include in it by a weak equivalence and its
families in the middle of each slot are read by weak equivalences, as are the starts. -/
theorem IsCentredStep.isPairAttached (h : IsCentredStep M U) {a : Fin N → SimplexCategory}
    (ha : HigherCat.cellIndex N N = a) {O Cl L B : Diagram N} {lu : O ⟶ Cl} {bu : Cl ⟶ B}
    {lo : O ⟶ L} {bo : L ⟶ B} [Mono bu] (hbu : IsLocal bu) (hlb : lo ≫ bo = lu ≫ bu)
    {wb wl : HigherCat.representableBoundary.{0} a ⟶ O}
    {cb : HigherCat.representable.{0} a ⟶ Cl} {cl : HigherCat.representable.{0} a ⟶ L}
    (hbox : IsPushout wb (HigherCat.representableBoundaryι.{0} a) lu cb)
    (hlong : IsPushout wl (HigherCat.representableBoundaryι.{0} a) lo cl)
    (hUW : U ≤ W) (hWW' : W ≤ W') (hloc : IsLocal (Sub.homOfLE hWW'))
    {M' : PointMarking F} (hUM : U ≤ M'.unmarked)
    {S : SSet.{0}} (C : B ⋙ tensorRight S ⟶ U.toDiagram)
    {w : O ⋙ tensorRight S ⟶ M.unmarked.toDiagram}
    (hC : Functor.whiskerRight (lu ≫ bu) (tensorRight S) ≫ C = w ≫ Sub.homOfLE h.le)
    (H : HigherCat.representable.{0} a ⋙ tensorRight (S ⊗ Δ[1]) ⟶ F)
    (hstart : cellPathEnd a SSet.ι₀ ≫ H =
      Functor.whiskerRight (cl ≫ bo) (tensorRight S) ≫ C ≫ U.ι)
    {w₀ : HigherCat.representableBoundary.{0} a ⋙ tensorRight S ⟶ M.unmarked.toDiagram}
    (hfirst : IsAttached
      (Functor.whiskerRight (HigherCat.representableBoundaryι.{0} a) (tensorRight S)) w₀
      (Functor.whiskerRight (cb ≫ bu) (tensorRight S) ≫ C) (Sub.homOfLE h.le))
    (hlower : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l), ¬ M.unmarked.Mem
      ((H.app (op a)).app l (ULift.up (𝟙 _), (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app l u)))
    (hfinish : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l), M.unmarked.Mem
      ((H.app (op a)).app l (ULift.up (𝟙 _), (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app l u)))
    (hmid : ∀ (l : SimplexCategoryᵒᵖ) (y : (S ⊗ Δ[1] : SSet.{0}).obj l),
      y ∉ (pathEnds S).obj l → ¬ M'.unmarked.Mem ((H.app (op a)).app l (ULift.up (𝟙 _), y)))
    (Z : ∀ K, (F.obj K).Subcomplex) (hcov : ∀ K, Z K ⊔ U.set K = W.set K)
    (hcell : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} a ⋙ tensorRight (S ⊗ Δ[1])).obj K).obj l),
      ¬ IsOnBoundary a z.1.down → (H.app K).app l z ∈ (Z K).obj l)
    {R : SSet.{0}}
    (r : ∀ K, ((Z K ⊓ newPart h.mem_of_simplicial K : (F.obj K).Subcomplex) : SSet.{0}) ⟶ R)
    (ρ' : S ⟶ R) (hρ' : Canon.IsWeakEquivalence ρ')
    (hreadStart : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
      (z : ((HigherCat.representable.{0} a ⋙ tensorRight S).obj K).obj l)
      (hz : ((cellPathEnd a SSet.ι₀ ≫ H).app K).app l z ∈
        (Z K ⊓ newPart h.mem_of_simplicial K).obj l), (r K).app l ⟨_, hz⟩ = ρ'.app l z.2)
    (hA : ∀ K, Canon.IsWeakEquivalence
      (SSet.Subcomplex.homOfLE (show Z K ⊓ M.unmarked.set K ≤ Z K from inf_le_left)))
    (hrZ : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (t : OffBoundary (HigherCat.cellIndex N N) K),
      Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
          (show Z K ⊓ newPart h.mem_of_simplicial K ≤ newPart h.mem_of_simplicial K from
            inf_le_right) ≫ h.slotMap K) t).ι ≫ r K)) :
    IsPairAttached w (Functor.whiskerRight lo (tensorRight S))
      (Functor.whiskerRight bo (tensorRight S)) (Sub.homOfLE ((h.le.trans hUW).trans hWW')) := by
  subst ha
  -- the moving cells
  have hold : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙
        tensorRight (S ⊗ Δ[1])).obj K).obj l),
      (relBoundary (HigherCat.cellIndex N N) (lastEnd S)).Mem z →
        M.unmarked.Mem ((H.app K).app l z) := fun z hz ↦
    (M.mem_unmarked_cell_iff rfl H z).2 (hz.imp id fun ⟨u, hu⟩ ↦ hu ▸ hfinish _ u)
  have hstart' : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S).obj K).obj l),
      U.Mem (((cellPathEnd (HigherCat.cellIndex N N) SSet.ι₀ ≫ H).app K).app l z) := fun z ↦ by
    rw [hstart]
    exact (((Functor.whiskerRight (cl ≫ bo) (tensorRight S) ≫ C).app _).app _ z).2
  have hends : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙
        tensorRight (S ⊗ Δ[1])).obj K).obj l),
      (relBoundary (HigherCat.cellIndex N N) (pathEnds S)).Mem z →
        U.Mem ((H.app K).app l z) := fun z hz ↦ by
    obtain ⟨v, y⟩ := z
    rcases hz with hb | ⟨u, rfl⟩ | hu
    · exact h.le _ (hold _ (Or.inl hb))
    · exact hstart' ((v, u) : _ × _)
    · exact h.le _ (hold _ (Or.inr hu))
  have hU : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙
        tensorRight (S ⊗ Δ[1])).obj K).obj l),
      U.Mem ((H.app K).app l z) → (relBoundary (HigherCat.cellIndex N N) (pathEnds S)).Mem z :=
    fun z hz ↦ ((M'.mem_unmarked_cell_iff rfl H z).1 (hUM _ hz)).imp_right fun hy ↦
      by_contra fun hne ↦ hmid _ _ hne hy
  have hnew : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (t : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S).obj K).obj l),
      M.unmarked.Mem (((cellPathEnd (HigherCat.cellIndex N N) SSet.ι₀ ≫ H).app K).app l t) →
        IsOnBoundary (HigherCat.cellIndex N N) t.1.down := fun t ht ↦
    ((M.mem_unmarked_cell_iff rfl (cellPathEnd _ SSet.ι₀ ≫ H) t).1 ht).resolve_right
      (hlower _ t.2)
  have hW : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙
        tensorRight (S ⊗ Δ[1])).obj K).obj l), W.Mem ((H.app K).app l z) := fun {K l} z ↦
    (em (IsOnBoundary _ z.1.down)).elim (fun hb ↦ hUW _ (hends z (Or.inl hb)))
      fun hb ↦ (hcov K).le _ (Or.inl (hcell K z hb))
  -- the starts read the middle families of the part at the births
  let E : ∀ K, (F.obj K).Subcomplex := fun K ↦ Z K ⊓ newPart h.mem_of_simplicial K
  have hE : ∀ K, Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage (E K)
      ((cellPathEnd (HigherCat.cellIndex N N) SSet.ι₀ ≫ H).app K)) := fun K ↦ by
    refine isWeakEquivalence_fromPreimage_of_slots _ (⊤ : S.Subcomplex)
      (SSet.Subcomplex.homOfLE (show E K ≤ newPart h.mem_of_simplicial K from inf_le_right) ≫
        h.slotMap K) (fun {l} z ↦ ⟨fun hz ↦ ⟨fun hb ↦ hz.2.2
          (hold _ (Or.inl hb)), trivial⟩, fun hz ↦ ⟨hcell K _ hz.1, hstart' z,
            fun hv ↦ hz.1 (hnew z hv)⟩⟩)
      (fun l z hz ↦ h.slotMap_app _ z hz.2) fun t ↦
        (Canon.IsWeakEquivalence.comp_iff_left (hrZ K t)).1 ?_
    convert (Canon.IsWeakEquivalence.of_isIso (SSet.Subcomplex.topIso S).hom).comp hρ' using 1
    exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun u ↦ hreadStart K l _ _
  have hmove := isAttached_of_twoEnds H h.le hUW hW hold hU hends hnew Z E hcov
    (fun K l z ↦ Iff.rfl) hcell hA hE
  exact (isPairAttached_of_cylinder h.le hUW H hW hold hends hmove hbu hlb hbox hlong C hC
    hfirst hstart).homOfLE_trans hloc

/-- The multi-index of the cell is that of the cube. -/
theorem cellIndex_eq_cubeIndex (N : ℕ) : HigherCat.cellIndex N N = cubeIndex N :=
  funext fun i ↦ if_pos i.isLt

/-- **A step of pairs of configurations over a cube, over a centred step.** -/
theorem IsCentredStep.isPairAttached_cube {j : ℕ} {F : Diagram (j + 2)} {M : PointMarking F}
    {U W W' : Sub F} (h : IsCentredStep M U) (hUW : U ≤ W) (hWW' : W ≤ W')
    (hloc : IsLocal (Sub.homOfLE hWW')) {M' : PointMarking F} (hUM : U ≤ M'.unmarked)
    {S : SSet.{0}} (C : (shape (cubeRegion j)).toDiagram ⋙ tensorRight S ⟶ U.toDiagram)
    {w : (shape (cubeOld j)).toDiagram ⋙ tensorRight S ⟶ M.unmarked.toDiagram}
    (hC : Functor.whiskerRight (shapeMap (cubeOld_le j) ≫ shapeMap (cubeCell_le j))
      (tensorRight S) ≫ C = w ≫ Sub.homOfLE h.le)
    (H : HigherCat.representable.{0} (cubeIndex (j + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶ F)
    (hstart : cellPathEnd (cubeIndex (j + 2)) SSet.ι₀ ≫ H =
      Functor.whiskerRight (longCell j ≫ shapeMap (cubeLong_le j)) (tensorRight S) ≫ C ≫ U.ι)
    {w₀ : HigherCat.representableBoundary.{0} (cubeIndex (j + 2)) ⋙ tensorRight S ⟶
      M.unmarked.toDiagram}
    (hfirst : IsAttached
      (Functor.whiskerRight (HigherCat.representableBoundaryι.{0} (cubeIndex (j + 2)))
        (tensorRight S)) w₀
      (Functor.whiskerRight (upperLeftCell j ≫ shapeMap (cubeCell_le j)) (tensorRight S) ≫ C)
      (Sub.homOfLE h.le))
    (hlower : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l), ¬ M.unmarked.Mem
      ((H.app (op (cubeIndex (j + 2)))).app l
        (ULift.up (𝟙 _), (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app l u)))
    (hfinish : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l), M.unmarked.Mem
      ((H.app (op (cubeIndex (j + 2)))).app l
        (ULift.up (𝟙 _), (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app l u)))
    (hmid : ∀ (l : SimplexCategoryᵒᵖ) (y : (S ⊗ Δ[1] : SSet.{0}).obj l),
      y ∉ (pathEnds S).obj l →
        ¬ M'.unmarked.Mem ((H.app (op (cubeIndex (j + 2)))).app l (ULift.up (𝟙 _), y)))
    (Z : ∀ K, (F.obj K).Subcomplex) (hcov : ∀ K, Z K ⊔ U.set K = W.set K)
    (hcell : ∀ (K : (Fin (j + 2) → SimplexCategory)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} (cubeIndex (j + 2)) ⋙
        tensorRight (S ⊗ Δ[1])).obj K).obj l),
      ¬ IsOnBoundary (cubeIndex (j + 2)) z.1.down → (H.app K).app l z ∈ (Z K).obj l)
    {R : SSet.{0}}
    (r : ∀ K, ((Z K ⊓ newPart h.mem_of_simplicial K : (F.obj K).Subcomplex) : SSet.{0}) ⟶ R)
    (ρ' : S ⟶ R) (hρ' : Canon.IsWeakEquivalence ρ')
    (hreadStart : ∀ (K : (Fin (j + 2) → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
      (z : ((HigherCat.representable.{0} (cubeIndex (j + 2)) ⋙ tensorRight S).obj K).obj l)
      (hz : ((cellPathEnd (cubeIndex (j + 2)) SSet.ι₀ ≫ H).app K).app l z ∈
        (Z K ⊓ newPart h.mem_of_simplicial K).obj l), (r K).app l ⟨_, hz⟩ = ρ'.app l z.2)
    (hA : ∀ K, Canon.IsWeakEquivalence
      (SSet.Subcomplex.homOfLE (show Z K ⊓ M.unmarked.set K ≤ Z K from inf_le_left)))
    (hrZ : ∀ (K : (Fin (j + 2) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (j + 2) (j + 2)) K),
      Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
          (show Z K ⊓ newPart h.mem_of_simplicial K ≤ newPart h.mem_of_simplicial K from
            inf_le_right) ≫ h.slotMap K) t).ι ≫ r K)) :
    IsPairAttached w (Functor.whiskerRight (shapeMap (cubeOld_le_long j)) (tensorRight S))
      (Functor.whiskerRight (shapeMap (cubeLong_le j)) (tensorRight S))
      (Sub.homOfLE ((h.le.trans hUW).trans hWW')) := by
  have hlb : shapeMap (cubeOld_le_long j) ≫ shapeMap (cubeLong_le j) =
      shapeMap (cubeOld_le j) ≫ shapeMap (cubeCell_le j) := by
    rw [Sub.homOfLE_comp, Sub.homOfLE_comp]
  have : Mono (shapeMap (cubeCell_le j)) := inferInstance
  exact h.isPairAttached (cellIndex_eq_cubeIndex (j + 2)) (isLocal_shapeMap_cubeCell j) hlb
    (isPushout_upperLeftCell j) (isPushout_longCell j) hUW hWW' hloc hUM C hC H hstart hfirst
    hlower hfinish hmid Z hcov hcell r ρ' hρ' hreadStart hA hrZ

end TangleGeneral.Higher
