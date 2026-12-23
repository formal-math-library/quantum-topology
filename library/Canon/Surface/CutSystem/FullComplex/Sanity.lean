/-
Tests for the complexes of all cut systems.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.FurtherNotions.CutComplex.Hexagon
import Canon.Lemmas.FurtherNotions.CutComplex.HoledTorus
import Canon.Lemmas.FurtherNotions.CutComplex.Homeomorph
import Canon.Lemmas.FurtherNotions.CutComplex.Planar
import Canon.Lemmas.FurtherNotions.CutComplex.RankedGraph
import Canon.Lemmas.FurtherNotions.CutComplex.SmallCircles
import Canon.Lemmas.FurtherNotions.CutComplex.TwoComplexes
import Canon.Surface.CutSystem.FullComplex
import Canon.Surface.CutSystem.MinimalGraph.Sanity
import Canon.Surface.ESurfaceCutSystem.Sanity
import Canon.Lemmas.FurtherNotions.CutComplex.Crossing

/-!
# Tests for the complexes of all cut systems

The complex `C(Σ)`:

* On a torus with `n` boundary circles it joins cuts that cross once exactly when `n` is one.  On a
  closed torus with small circles cut beside them, it joins them exactly when there is one circle.
* On tori with one and with two boundary circles it has the triangle and the octagon of the
  relations, and single cuts of other tori have neither.
* Moves commute only in different parts of the surface.
* In genus zero it is simply connected, and homeomorphisms preserve it.

The complex `C̃(Σ)`:

* Its edges remove or add a cut, or exchange a cut for a curve that crosses it once; between minimal
  cut systems they are the edges of `FurtherTheory.CutGraph.minimalGraph`.
* On connected surfaces each of its paths is homotopic to a path of `C(Σ)`.
* On the closed torus it contains the Farey graph, with contractible triangles.
* The cut that defines a generalised S̄-move encloses both curves.  On a closed torus with one small
  circle cut, a second circle beside it does not.
* In every genus the triangles, squares and hexagons of Harer's three relations are contractible.
  An exchange by way of a third curve is homotopic to an addition and a removal.
* In genus zero it is simply connected, and homeomorphisms preserve it.
-/

noncomputable section

open Set Function Topology Surface FurtherNotions.CutComplex Supplements Supplements.CutComplex
open FurtherTheory
open Surface.ESurface.CutSystem (mk)
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C D : Set (Set S)}

namespace FurtherNotions.CutComplexSanity

/-- Removing a removable cut leads from `s` to `t`. -/
def IsRemoval (s t : X.CutSystem) : Prop :=
  ∃ (C : Set (Set S)) (hC : X.IsCutSystem C) (c : Set S) (hc : X.IsRemovableCut C c),
    mk C hC = s ∧ mk (C \ {c}) hc.2 = t

theorem isRemoval_mk (hC : X.IsCutSystem C) (hD : X.IsCutSystem D) {c : Set S} (hc : c ∈ C)
    (h : D = C \ {c}) : IsRemoval (mk C hC) (mk D hD) := by
  subst h
  exact ⟨C, hC, c, ⟨hc, hD⟩, rfl, rfl⟩

/-- The number of cuts of a cut system. -/
def cutCount (s : X.CutSystem) : ℕ := (Quotient.out s).1.ncard

theorem cutCount_mk (hC : X.IsCutSystem C) : cutCount (mk C hC) = C.ncard :=
  ncard_eq_of_mk_eq (hD := hC) (Quotient.out_eq (mk C hC))

/-- A removal lowers the number of cuts by one. -/
theorem IsRemoval.cutCount_eq {s t : X.CutSystem} (h : IsRemoval s t) :
    cutCount s = cutCount t + 1 := by
  obtain ⟨C, hC, c, hc, rfl, rfl⟩ := h
  rw [cutCount_mk, cutCount_mk, ncard_sdiff_singleton_add_one hc.1 hC.finite]

theorem IsRemoval.ne {s t : X.CutSystem} (h : IsRemoval s t) : s ≠ t := by
  rintro rfl
  have := h.cutCount_eq
  omega

/-- Property. An S̄-move leads to a different cut system. -/
theorem isSBarMove_ne {s t : X.CutSystem} (h : CutGraph.IsSBarMove X s t) : s ≠ t := by
  obtain ⟨C, hC, c, c', hC', hc, hx, rfl, rfl⟩ := h
  exact mk_ne_of_crossOnce hC hC' hc (mem_insert _ _) hx

/-- A closed surface has no boundary. -/
theorem boundary_eq_empty (X : ESurface I S) {g : ℕ} (hS : IsOfType S g 0 0) :
    I.boundary S = ∅ := by
  have hE : Module.finrank ℝ E = 2 := X.finrank_eq_two
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  rw [boundary_eq_setOf_not_isPlanarAt I hE]
  exact eq_empty_of_forall_notMem fun x hx => hx (hS.isPlanarAt_of_closed x)

/-- The circles round disjoint discs of a torus cut out a torus with holes. -/
theorem isHoledTorus_rims (X : ESurface I S) {ι : Type*} [Finite ι]
    {δ : ι → EuclideanSpace ℝ (Fin 2) → S} (hS : IsOfType S 1 0 0) (hδ : ∀ i, IsOpenEmbedding (δ i))
    (hdisj : Pairwise fun i j => Disjoint (δ i '' Metric.closedBall 0 1)
      (δ j '' Metric.closedBall 0 1)) :
    IsHoledTorus I (range fun i => δ i '' Metric.sphere 0 1) (⋃ i, δ i '' Metric.closedBall 0 1)ᶜ
      (Nat.card ι) := by
  have h := isOfType_compl_closedDiscs hS hδ hdisj
  have := h.connectedSpace
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty ↥(⋃ i, δ i '' Metric.closedBall 0 1)ᶜ)
  have hx' : x ∈ (⋃ i, δ i '' Metric.sphere 0 1)ᶜ :=
    compl_subset_compl.2 (iUnion_mono fun i => image_mono Metric.sphere_subset_closedBall) hx
  have hb : I.boundary S ∪ ⋃₀ (range fun i => δ i '' Metric.sphere 0 1) =
      ⋃ i, δ i '' Metric.sphere 0 1 := by
    rw [boundary_eq_empty X hS, empty_union, sUnion_range]
  exact ⟨⟨x, hb ▸ hx', by rw [hb, connectedComponentIn_compl_rims hS hδ hdisj hx]⟩, h⟩

/-- The rim of a disc of a torus cuts off a torus with one hole. -/
theorem isHoledTorus_rim (X : ESurface I S) (hS : IsOfType S 1 0 0)
    {e : EuclideanSpace ℝ (Fin 2) → S} (he : IsOpenEmbedding e) :
    IsHoledTorus I {e '' Metric.sphere 0 1} (e '' Metric.closedBall 0 1)ᶜ 1 := by
  have h := isHoledTorus_rims X (ι := Unit) (δ := fun _ => e) hS (fun _ => he) Subsingleton.pairwise
  simpa [iInter_const] using h

/-- A small circle may be added to a cut of a torus. -/
theorem isCutSystem_pair (hS : IsOfType S 1 0 0) {e : EuclideanSpace ℝ (Fin 2) → S}
    (he : IsOpenEmbedding e) {a : Set S} (ha : X.IsCutSystem {a}) (hd : Disjoint a (range e)) :
    X.IsCutSystem {a, e '' Metric.sphere 0 1} := by
  refine ESurfaceCutSystemSanity.isCutSystem_of_subset ha (by simp) (toFinite _) ?_ ?_ ?_
  · rintro _ (rfl | rfl)
    exacts [ha.isSimpleClosedCurve _ rfl, isSimpleClosedCurve_rim he]
  · simp [boundary_eq_empty X hS]
  · have h := hd.mono_right (image_subset_range e (Metric.sphere 0 1))
    exact pairwise_pair.2 fun _ => ⟨h, h.symm⟩

/-- The interior of a torus with `n` boundary circles is a torus with `n` holes. -/
theorem isHoledTorus_interior (X : ESurface I S) {n : ℕ} (hS : IsOfType S 1 n 0) :
    IsHoledTorus I ∅ (I.interior S) n := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ X.finrank_eq_two
  have h := hS.interior I X.finrank_eq_two
  have := h.connectedSpace
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty (I.interior S))
  have hU : (I.boundary S ∪ ⋃₀ ∅)ᶜ = I.interior S := by
    rw [sUnion_empty, union_empty, ModelWithCorners.compl_boundary]
  refine ⟨⟨x, hU ▸ hx, ?_⟩, h⟩
  rw [hU, (isPreconnected_iff_preconnectedSpace.2 inferInstance).connectedComponentIn hx]

/-- Cuts lie in the interior. -/
theorem subset_interior (hC : X.IsCutSystem C) {c : Set S} (hc : c ∈ C) : c ⊆ I.interior S := by
  rw [← ModelWithCorners.compl_boundary, subset_compl_iff_disjoint_right]
  exact hC.disjoint_boundary c hc

end FurtherNotions.CutComplexSanity

namespace Supplements.CutComplexSanity

open FurtherNotions.CutComplexSanity

/-! ### The complex `C(Σ)` -/

/-- Removals are edges of `C(Σ)`. -/
theorem adj_of_isRemoval {s t : X.CutSystem} (h : IsRemoval s t) : (cutComplex X).Adj s t := by
  refine ⟨h.ne, Or.inl ?_⟩
  obtain ⟨C, hC, c, hc, hs, ht⟩ := h
  exact ⟨⟨C, hC⟩, ⟨_, hc.2⟩, ⟨C \ {c}, c,
    (sdiff_union_of_subset (singleton_subset_iff.2 hc.1)).symm, Or.inl rfl⟩, hs, ht⟩

/-- An edge of `C(Σ)` removes or adds a cut, or it is a generalised S̄-move. -/
theorem cases_of_adj {s t : X.CutSystem} (h : (cutComplex X).Adj s t) :
    IsRemoval s t ∨ IsRemoval t s ∨ CutGraph.IsSBarMove X s t := by
  have key : ∀ {s t : X.CutSystem}, s ≠ t → (∃ C C' : {C // X.IsCutSystem C},
      IsMove I C.1 C'.1 ∧ mk C.1 C.2 = s ∧ mk C'.1 C'.2 = t) →
        IsRemoval s t ∨ CutGraph.IsSBarMove X s t := by
    rintro _ _ hne ⟨⟨_, hC⟩, ⟨C', hC'⟩, ⟨D, c, rfl, rfl | ⟨U, c', -, -, hx, rfl⟩⟩, rfl, rfl⟩
    · refine Or.inl (isRemoval_mk _ _ (c := c) (by simp) ?_)
      have hc : c ∉ C' := fun hc => hne (congrArg (Quotient.mk _) (Subtype.ext (by simpa using hc)))
      simp [hc]
    · have hc : c ∉ D := notMem_of_crossOnce (d := c') (union_singleton ▸ hC') hx
      have e : insert c' ((D ∪ {c}) \ {c}) = D ∪ {c'} := by simp [hc]
      exact Or.inr ⟨_, hC, c, c', e ▸ hC', by simp, hx, rfl,
        congrArg (Quotient.mk _) (Subtype.ext e)⟩
  obtain ⟨hne, h | h⟩ := h
  · exact (key hne h).imp_right Or.inr
  · exact (key hne.symm h).elim (fun h => Or.inr (Or.inl h)) fun h =>
      Or.inr (Or.inr (CutGraphSanity.isSBarMove_symm h))

/-- Property. Where no cuts are a cut system, in genus zero, `C(Σ)` is simply connected. -/
theorem isSimplyConnectedWith_cutComplex (h0 : X.IsCutSystem ∅) :
    (cutComplex X).toSimpleGraph.IsSimplyConnectedWith (cutComplex X).cells := by
  have hsub : ∀ {C D : Set (Set S)}, X.IsCutSystem C → D ⊆ C → X.IsCutSystem D := fun hC h =>
    ESurfaceCutSystemSanity.isCutSystem_of_subset h0 (empty_subset _) (hC.finite.subset h)
      (fun d hd => hC.isSimpleClosedCurve d (h hd)) (fun d hd => hC.disjoint_boundary d (h hd))
      (hC.pairwise_disjoint.mono h)
  have hadj : ∀ {s t : X.CutSystem}, (cutComplex X).Adj s t → IsRemoval s t ∨ IsRemoval t s := by
    intro s t h
    rcases cases_of_adj h with h | h | ⟨C, hC, c, c', hC', hc, hx, -, -⟩
    exacts [Or.inl h, Or.inr h, (not_crossOnce h0 (hC.isSimpleClosedCurve c hc)
      (hC'.isSimpleClosedCurve c' (mem_insert _ _)) hx).elim]
  have hdown : ∀ {s t : X.CutSystem}, (cutComplex X).Adj s t → cutCount s = cutCount t + 1 →
      IsRemoval s t := fun h h1 => (hadj h).resolve_right fun h2 => by
    have := h2.cutCount_eq
    omega
  refine SimpleGraph.isSimplyConnectedWith_of_height cutCount (mk ∅ h0) (fun h => ?_) ?_ ?_
  · exact (hadj h).imp IsRemoval.cutCount_eq IsRemoval.cutCount_eq
  · intro s hs
    induction s using Quotient.inductionOn with
    | h C =>
      obtain ⟨C, hC⟩ := C
      rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
      · exact (hs rfl).elim
      · have h := isRemoval_mk hC (hsub hC sdiff_subset) hc rfl
        exact ⟨_, adj_of_isRemoval h, h.cutCount_eq⟩
  · intro s t t' h h' h1 h1' hne
    obtain ⟨C, hC, c, hc, rfl, rfl⟩ := hdown h h1
    obtain ⟨C', hC', c', hc', he, ht'⟩ := hdown h' h1'
    obtain ⟨k, hk, hkC⟩ := exists_homeomorph_of_mk_eq he
    set d := k '' c' with hd
    have hdC : d ∈ C := hkC ▸ mem_image_of_mem _ hc'.1
    have hkd : k '' ⋃₀ (C' \ {c'}) = ⋃₀ (C \ {d}) := by
      rw [← hkC, hd, ← image_singleton (f := fun c => k '' c),
        ← image_sdiff k.injective.image_injective, image_sUnion]
    obtain rfl : t' = mk (C \ {d}) (hsub hC sdiff_subset) := ht'.symm.trans <|
      Quotient.sound (show IsotopicWithCompactSupport _ _ from hkd ▸ hk _)
    have hcd : c ≠ d := fun h => hne (by subst h; rfl)
    obtain ⟨D, hcD, hdD, rfl⟩ : ∃ D, c ∉ D ∧ d ∉ D ∧ C = D ∪ {c, d} :=
      ⟨C \ {c, d}, by simp, by simp, by
        rw [sdiff_union_of_subset (insert_subset hc.1 (singleton_subset_iff.2 hdC))]⟩
    have hc1 : (D ∪ {c, d}) \ {c} = D ∪ {d} := by grind
    have hd1 : (D ∪ {c, d}) \ {d} = D ∪ {c} := by grind
    have hDc : (D ∪ {c}) \ {c} = D := by simp [hcD]
    have hDd : (D ∪ {d}) \ {d} = D := by simp [hdD]
    have hD := hsub hC (subset_union_left (s := D) (t := {c, d}))
    have a : IsRemoval (mk _ hc.2) (mk D hD) :=
      isRemoval_mk _ _ (c := d) (by rw [hc1]; simp) (by rw [hc1, hDd])
    have a' : IsRemoval (mk _ (hsub hC sdiff_subset)) (mk D hD) :=
      isRemoval_mk _ _ (c := c) (by rw [hd1]; simp) (by rw [hd1, hDc])
    refine ⟨_, adj_of_isRemoval a, (adj_of_isRemoval a').symm, a.cutCount_eq,
      [⟨_, hC⟩, ⟨_, hc.2⟩, ⟨D, hD⟩, ⟨_, hsub hC sdiff_subset⟩], ?_, rfl⟩
    refine Or.inl (Or.inl (Or.inl (Or.inl ⟨D, c, d, ?_⟩)))
    rw [← hc1, ← hd1]
    rfl

omit [IsManifold I ∞ S] in
/-- Further cuts elsewhere do not change a torus with holes. -/
theorem isHoledTorus_mono {U : Set S} {k : ℕ} (h : IsHoledTorus I C U k) (hCD : C ⊆ D)
    (hU : Disjoint U (⋃₀ D)) : IsHoledTorus I D U k := by
  obtain ⟨⟨x, hx, rfl⟩, hT⟩ := h
  have hsub : connectedComponentIn (I.boundary S ∪ ⋃₀ C)ᶜ x ⊆ (I.boundary S ∪ ⋃₀ D)ᶜ :=
    fun y hy h => h.elim (fun h => connectedComponentIn_subset _ _ hy (Or.inl h))
      (disjoint_left.1 hU hy)
  have hx' := hsub (mem_connectedComponentIn hx)
  exact ⟨⟨x, hx', (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx) hsub).antisymm (connectedComponentIn_mono x
      (compl_subset_compl.2 (union_subset_union_right _ (sUnion_mono hCD))))⟩, hT⟩

/-- Without cuts a torus has as many holes as boundary circles. -/
theorem holes_eq (X : ESurface I S) {n k : ℕ} (hS : IsOfType S 1 n 0) {U : Set S}
    (h : IsHoledTorus I ∅ U k) : n = k := by
  obtain ⟨⟨u, hu, rfl⟩, hU⟩ := h
  obtain ⟨⟨w, hw, hI⟩, h⟩ := isHoledTorus_interior X hS
  have hui : u ∈ connectedComponentIn (I.boundary S ∪ ⋃₀ ∅)ᶜ w := hI ▸ by
    simpa [← ModelWithCorners.compl_boundary] using hu
  rw [← connectedComponentIn_eq hui, ← hI] at hU
  exact (BordismPresentation.Markings.eq_of_isOfType h hU).2

/-- If a single cut lies in a torus with holes that the other cuts cut out, then the surface is this
torus. -/
theorem holes_eq_of_ncard {n k : ℕ} (hS : IsOfType S 1 n 0) {U c : Set S}
    (hC : X.IsCutSystem (D ∪ {c})) (h : (D ∪ {c}).ncard = 1) (hU : IsHoledTorus I D U k)
    (hc : c ⊆ U) : n = k := by
  obtain ⟨b, hb⟩ := ncard_eq_one.1 h
  obtain rfl : c = b := (hb ▸ Or.inr rfl : c ∈ ({b} : Set (Set S)))
  have hD : D = ∅ := eq_empty_of_forall_notMem fun v hv => by
    obtain rfl : v = c := (hb ▸ Or.inl hv : v ∈ ({c} : Set (Set S)))
    obtain ⟨w, hw⟩ := (hC.isSimpleClosedCurve v (Or.inl hv)).isConnected.nonempty
    obtain ⟨⟨u, -, rfl⟩, -⟩ := hU
    exact connectedComponentIn_subset _ _ (hc hw) (Or.inr ⟨v, hv, hw⟩)
  exact holes_eq X hS (hD ▸ hU)

/-- **On a torus with `n` boundary circles two single cuts that cross once are joined in `C(Σ)`
exactly when `n` is one.**  On the closed torus and on tori with more holes the exchange is a
composite of moves. -/
theorem adj_singleton_iff {n : ℕ} (hS : IsOfType S 1 n 0) {a b : Set S} (ha : X.IsCutSystem {a})
    (hb : X.IsCutSystem {b}) (hab : CrossOnce a b) :
    (cutComplex X).Adj (mk {a} ha) (mk {b} hb) ↔ n = 1 := by
  have hne := mk_ne_of_crossOnce ha hb rfl rfl hab
  constructor
  · have key : ∀ {a b : Set S} {ha : X.IsCutSystem {a}} {hb : X.IsCutSystem {b}},
        mk {a} ha ≠ mk {b} hb → (∃ C C' : {C // X.IsCutSystem C}, IsMove I C.1 C'.1 ∧
          mk C.1 C.2 = mk {a} ha ∧ mk C'.1 C'.2 = mk {b} hb) → n = 1 := by
      rintro a b ha hb hne ⟨⟨C, hC⟩, ⟨C', hC'⟩, ⟨D, c, rfl, rfl | ⟨U, c', hU, hs, hx, rfl⟩⟩, h, h'⟩
      · have h1 : (C' ∪ {c}).ncard = 1 := (ncard_eq_of_mk_eq h).trans (ncard_singleton a)
        have h2 : C'.ncard = 1 := (ncard_eq_of_mk_eq h').trans (ncard_singleton b)
        have h3 : C' = C' ∪ {c} := eq_of_subset_of_ncard_le subset_union_left (by omega) hC.finite
        exact (hne (h.symm.trans ((congrArg (Quotient.mk _) (Subtype.ext h3.symm)).trans h'))).elim
      · exact holes_eq_of_ncard hS hC ((ncard_eq_of_mk_eq h).trans (ncard_singleton a)) hU
          (subset_union_left.trans hs)
    rintro ⟨-, h | h⟩
    exacts [key hne h, key hne.symm h]
  · rintro rfl
    exact ⟨hne, Or.inl ⟨⟨_, ha⟩, ⟨_, hb⟩, ⟨∅, a, by simp, Or.inr ⟨_, b, isHoledTorus_interior X hS,
      union_subset (subset_interior ha rfl) (subset_interior hb rfl), hab, by simp⟩⟩, rfl, rfl⟩⟩

/-- Value. On a torus with one boundary circle the generalised S̄-moves of single cuts are edges of
`C(Σ)`, and there are no others. -/
theorem adj_singleton_iff_isSBarMove (hS : IsOfType S 1 1 0) {a b : Set S} (ha : X.IsCutSystem {a})
    (hb : X.IsCutSystem {b}) :
    (cutComplex X).Adj (mk {a} ha) (mk {b} hb) ↔ CutGraph.IsSBarMove X (mk {a} ha) (mk {b} hb) := by
  have h1 : ∀ {a : Set S} (ha : X.IsCutSystem {a}), cutCount (mk {a} ha) = 1 := fun {a} ha =>
    (cutCount_mk ha).trans (ncard_singleton a)
  constructor
  · intro h
    rcases cases_of_adj h with h | h | h
    · exact absurd h.cutCount_eq (by rw [h1, h1]; decide)
    · exact absurd h.cutCount_eq (by rw [h1, h1]; decide)
    · exact h
  · rintro ⟨C, hC, c, c', hC', hc, hx, h, h'⟩
    obtain ⟨d, rfl⟩ := ncard_eq_one.1 ((ncard_eq_of_mk_eq h).trans (ncard_singleton a))
    obtain rfl := mem_singleton_iff.1 hc
    have e : insert c' ({c} \ {c}) = ({c'} : Set (Set S)) := by simp
    rw [← h, ← h', show mk _ hC' = mk {c'} (e ▸ hC') from congrArg (Quotient.mk _) (Subtype.ext e)]
    exact (adj_singleton_iff hS _ _ hx).2 rfl

/-- Value. On a closed torus cuts that cross once are exchanged by an S̄-move of `C(Σ)` as soon as
a small circle beside them is cut. -/
theorem adj_beside_disc (hS : IsOfType S 1 0 0) {e : EuclideanSpace ℝ (Fin 2) → S}
    (he : IsOpenEmbedding e) {a b : Set S} (ha : X.IsCutSystem {a}) (hb : X.IsCutSystem {b})
    (had : Disjoint a (range e)) (hbd : Disjoint b (range e))
    (hab : CrossOnce a b) : (cutComplex X).Adj (mk _ (isCutSystem_pair hS he ha had))
      (mk _ (isCutSystem_pair hS he hb hbd)) := by
  have ha' := isCutSystem_pair hS he ha had
  have hb' := isCutSystem_pair hS he hb hbd
  refine ⟨mk_ne_of_crossOnce ha' hb' (Or.inl rfl) (Or.inl rfl) hab, Or.inl ⟨⟨_, ha'⟩, ⟨_, hb'⟩,
    ⟨{e '' Metric.sphere 0 1}, a, pair_comm _ _, Or.inr ⟨_, b, isHoledTorus_rim X hS he, ?_, hab,
      pair_comm _ _⟩⟩, rfl, rfl⟩⟩
  rw [subset_compl_iff_disjoint_right]
  exact (had.union_left hbd).mono_right (image_subset_range _ _)

omit [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The rim of a disc of a torus separates, so no curve crosses it once. -/
theorem not_crossOnce_rim (hS : IsOfType S 1 0 0) {e : EuclideanSpace ℝ (Fin 2) → S}
    (he : IsOpenEmbedding e) {c : Set S} (hc : IsSimpleClosedCurve c) :
    ¬ CrossOnce (e '' Metric.sphere 0 1) c := fun h => by
  have := hS.t2Space
  have := hS.connectedSpace
  have h1 := isPreconnected_compl_of_crossOnce (exists_complexChart hS) (isSimpleClosedCurve_rim he)
    hc h
  have h2 := (isOfType_compl_closedDiscs (ι := Unit) (D := fun _ => e) hS (fun _ => he)
    Subsingleton.pairwise).connectedSpace
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty ↥(⋃ _ : Unit, e '' Metric.closedBall 0 1)ᶜ)
  rw [iUnion_const] at hx
  obtain ⟨y, -, hy, hy'⟩ := h1 (e '' Metric.ball 0 1) (e '' Metric.closedBall 0 1)ᶜ
    (he.isOpenMap _ Metric.isOpen_ball)
    ((isCompact_closedBall 0 1).image he.continuous).isClosed.isOpen_compl
    (by rw [← Metric.closedBall_sdiff_ball, image_sdiff he.injective, Set.compl_sdiff])
    ⟨e 0, fun ⟨v, hv, h0⟩ => by simp [he.injective h0] at hv, mem_image_of_mem e (by simp)⟩
    ⟨x, fun h0 => hx (image_mono Metric.sphere_subset_closedBall h0), hx⟩
  exact hy' (image_mono Metric.ball_subset_closedBall hy)

/-- On a closed torus let small circles be cut beside the cut `a`.  If a cut of this system crosses
a curve once in a torus with holes that the other cuts cut out, then the torus has a hole for each
of the circles. -/
theorem holes_eq_card (hS : IsOfType S 1 0 0) {ι : Type*} [Finite ι]
    {δ : ι → EuclideanSpace ℝ (Fin 2) → S} (hδ : ∀ i, IsOpenEmbedding (δ i))
    (hdisj : Pairwise fun i j => Disjoint (δ i '' Metric.closedBall 0 1)
      (δ j '' Metric.closedBall 0 1)) {a : Set S}
    (had : ∀ i, Disjoint a (δ i '' Metric.closedBall 0 1))
    (ha : X.IsCutSystem (insert a (range fun i => δ i '' Metric.sphere 0 1)))
    {c c' U : Set S} {k : ℕ} (hC : X.IsCutSystem (D ∪ {c})) (h : mk _ hC = mk _ ha)
    (hU : IsHoledTorus I D U k) (hc : c ⊆ U) (hc' : IsSimpleClosedCurve c')
    (hx : CrossOnce c c') : k = Nat.card ι := by
  obtain ⟨f, -, hf⟩ := exists_homeomorph_of_mk_eq h
  have hcC : c ∈ D ∪ {c} := Or.inr rfl
  have hfc : f '' c = a := by
    have h1 : f '' c ∈ insert a (range fun i => δ i '' Metric.sphere 0 1) :=
      hf ▸ mem_image_of_mem _ hcC
    refine h1.resolve_right ?_
    rintro ⟨i, hi⟩
    refine not_crossOnce_rim hS (hδ i) (hc'.image f.isEmbedding) ?_
    rw [show δ i '' Metric.sphere 0 1 = f '' c from hi]
    exact (crossOnce_image_homeomorph f).2 hx
  obtain ⟨y, hy⟩ := (hC.isSimpleClosedCurve c hcC).isConnected.nonempty
  have hcD : c ∉ D := fun hcD => by
    obtain ⟨⟨u, -, rfl⟩, -⟩ := hU
    exact connectedComponentIn_subset _ _ (hc hy) (Or.inr ⟨c, hcD, hy⟩)
  have hya : f y ∈ a := hfc ▸ mem_image_of_mem f hy
  have haR : a ∉ range fun i => δ i '' Metric.sphere 0 1 := by
    rintro ⟨i, rfl⟩
    exact disjoint_left.1 (had i) hya (image_mono Metric.sphere_subset_closedBall hya)
  have hD : mapFamily f D = range fun i => δ i '' Metric.sphere 0 1 := by
    have h1 : insert a (mapFamily f D) = insert a (range fun i => δ i '' Metric.sphere 0 1) := by
      rw [← hf, ← hfc, ← mapFamily_insert, union_singleton]
      rfl
    have h2 : a ∉ mapFamily f D := by
      rw [← hfc]
      exact fun h => hcD (mem_mapFamily.1 h)
    rw [← insert_sdiff_self_of_notMem h2, h1, insert_sdiff_self_of_notMem haR]
  have hb : f '' I.boundary S = I.boundary S := by simp [boundary_eq_empty X hS]
  obtain ⟨⟨u, hu, hfu⟩, hT⟩ := hD ▸ hU.map hb
  obtain ⟨⟨w, hw, hfw⟩, hT'⟩ := isHoledTorus_rims X hS hδ hdisj
  have h1 : f y ∈ f '' U := mem_image_of_mem f (hc hy)
  have h2 : f y ∈ (⋃ i, δ i '' Metric.closedBall 0 1)ᶜ := fun h0 => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h0
    exact disjoint_left.1 (had i) hya hi
  have h3 : f '' U = (⋃ i, δ i '' Metric.closedBall 0 1)ᶜ := by
    rw [hfu] at h1 ⊢
    rw [hfw] at h2 ⊢
    rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]
  rw [h3] at hT
  exact (BordismPresentation.Markings.eq_of_isOfType hT hT').2

/-- Value. On a closed torus with small circles cut, cuts that cross once are exchanged by an
S̄-move of `C(Σ)` exactly when there is one circle. -/
theorem adj_beside_discs_iff (hS : IsOfType S 1 0 0) {ι : Type*} [Finite ι]
    {δ : ι → EuclideanSpace ℝ (Fin 2) → S} (hδ : ∀ i, IsOpenEmbedding (δ i))
    (hdisj : Pairwise fun i j => Disjoint (δ i '' Metric.closedBall 0 1)
      (δ j '' Metric.closedBall 0 1)) {a b : Set S}
    (had : ∀ i, Disjoint a (δ i '' Metric.closedBall 0 1))
    (hbd : ∀ i, Disjoint b (δ i '' Metric.closedBall 0 1))
    (ha : X.IsCutSystem (insert a (range fun i => δ i '' Metric.sphere 0 1)))
    (hb : X.IsCutSystem (insert b (range fun i => δ i '' Metric.sphere 0 1)))
    (hab : CrossOnce a b) : (cutComplex X).Adj (mk _ ha) (mk _ hb) ↔ Nat.card ι = 1 := by
  have hne := mk_ne_of_crossOnce ha hb (mem_insert _ _) (mem_insert _ _) hab
  constructor
  · have key : ∀ {a b : Set S} (had : ∀ i, Disjoint a (δ i '' Metric.closedBall 0 1))
        {ha : X.IsCutSystem (insert a (range fun i => δ i '' Metric.sphere 0 1))}
        {hb : X.IsCutSystem (insert b (range fun i => δ i '' Metric.sphere 0 1))},
        mk _ ha ≠ mk _ hb → (insert a (range fun i => δ i '' Metric.sphere 0 1)).ncard =
          (insert b (range fun i => δ i '' Metric.sphere 0 1)).ncard →
        (∃ C C' : {C // X.IsCutSystem C}, IsMove I C.1 C'.1 ∧
          mk C.1 C.2 = mk _ ha ∧ mk C'.1 C'.2 = mk _ hb) → Nat.card ι = 1 := by
      rintro a b had ha hb hne hn
        ⟨⟨C, hC⟩, ⟨C', hC'⟩, ⟨D, c, rfl, rfl | ⟨U, c', hU, hs, hx, rfl⟩⟩, h, h'⟩
      · have h3 : C' = C' ∪ {c} := eq_of_subset_of_ncard_le subset_union_left
          (((ncard_eq_of_mk_eq h).trans hn).trans (ncard_eq_of_mk_eq h').symm).le hC.finite
        exact (hne (h.symm.trans ((congrArg (Quotient.mk _) (Subtype.ext h3.symm)).trans h'))).elim
      · exact (holes_eq_card hS hδ hdisj had ha hC h hU (subset_union_left.trans hs)
          (hC'.isSimpleClosedCurve c' (Or.inr rfl)) hx).symm
    have hR : ∀ {a : Set S}, (∀ i, Disjoint a (δ i '' Metric.closedBall 0 1)) →
        IsSimpleClosedCurve a → a ∉ range fun i => δ i '' Metric.sphere 0 1 := by
      rintro _ h hc ⟨i, rfl⟩
      obtain ⟨y, hy⟩ := hc.isConnected.nonempty
      exact disjoint_left.1 (h i) hy (image_mono Metric.sphere_subset_closedBall hy)
    have hn : (insert a (range fun i => δ i '' Metric.sphere 0 1)).ncard =
        (insert b (range fun i => δ i '' Metric.sphere 0 1)).ncard := by
      rw [ncard_insert_of_notMem (hR had (ha.isSimpleClosedCurve a (mem_insert _ _))),
        ncard_insert_of_notMem (hR hbd (hb.isSimpleClosedCurve b (mem_insert _ _)))]
    rintro ⟨-, h | h⟩
    exacts [key had hne hn h, key hbd hne.symm hn.symm h]
  · intro h1
    refine ⟨hne, Or.inl ⟨⟨_, ha⟩, ⟨_, hb⟩, ⟨_, a, union_singleton.symm, Or.inr ⟨_, b,
      h1 ▸ isHoledTorus_rims X hS hδ hdisj, ?_, hab, union_singleton.symm⟩⟩, rfl, rfl⟩⟩
    rw [subset_compl_iff_disjoint_right, disjoint_iUnion_right]
    exact fun i => (had i).union_left (hbd i)

theorem pair_eq_sdiff {α : Type*} {a b c : α} (h : a ≠ c) (h' : b ≠ c) :
    ({a, b} : Set α) = {a, b, c} \ {c} := by
  grind

/-- Example, commutativity. On the torus a small circle inside another one may be removed before or
after the exchange of cuts outside. -/
theorem torus_nested_mem_cells (hS : IsOfType S 1 0 0) {a b : Set S} (ha : X.IsCutSystem {a})
    (hb : X.IsCutSystem {b}) (hab : CrossOnce a b) :
    ∃ (d e : Set S) (h₁ : X.IsCutSystem {a, d, e}) (h₂ : X.IsCutSystem {b, d, e})
      (h₃ : X.IsCutSystem {b, d}) (h₄ : X.IsCutSystem {a, d})
      (p : (cutComplex X).Walk (mk _ h₁) (mk _ h₁)),
      p.support = [mk _ h₁, mk _ h₂, mk _ h₃, mk _ h₄, mk _ h₁] ∧ p ∈ (cutComplex X).cells _ := by
  have := X.t2Space
  obtain ⟨f, hf, hoff⟩ := exists_disc_off_curves hS (c := ![a, b]) (by
    intro i
    fin_cases i
    exacts [ha.isSimpleClosedCurve a rfl, hb.isSimpleClosedCurve b rfl])
  have hf' : IsOpenEmbedding fun v => f ((2⁻¹ : ℝ) • v) :=
    hf.comp (Homeomorph.smulOfNeZero (2⁻¹ : ℝ) (by norm_num)).isOpenEmbedding
  set d := f '' Metric.sphere 0 1 with hd
  set e := (fun v => f ((2⁻¹ : ℝ) • v)) '' Metric.sphere 0 1 with he
  have hdr : d ⊆ range f := image_subset_range _ _
  have heb : e ⊆ f '' Metric.ball 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 hv]
    norm_num
  have hde : Disjoint d e := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨w, hw, h⟩ := heb hx'
    rw [hf.injective h] at hw
    exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hv)
  have had : Disjoint a (range f) := hoff 0
  have hbd : Disjoint b (range f) := hoff 1
  have hsys : ∀ {x : Set S}, X.IsCutSystem {x} → Disjoint x (range f) →
      X.IsCutSystem {x, d, e} := fun {x} hx h => by
    refine ESurfaceCutSystemSanity.isCutSystem_of_subset hx (by simp) (toFinite _) ?_
      (by simp [boundary_eq_empty X hS]) ?_
    · rintro _ (rfl | rfl | rfl)
      exacts [hx.isSimpleClosedCurve _ rfl, isSimpleClosedCurve_rim hf, isSimpleClosedCurve_rim hf']
    · have h1 := h.mono_right hdr
      have h2 := h.mono_right (heb.trans (image_subset_range _ _))
      rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) hxy
      exacts [(hxy rfl).elim, h1, h2, h1.symm, (hxy rfl).elim, hde, h2.symm, hde.symm,
        (hxy rfl).elim]
  have h₁ := hsys ha had
  have h₂ := hsys hb hbd
  have h₃ := isCutSystem_pair hS hf hb hbd
  have h₄ := isCutSystem_pair hS hf ha had
  -- the smaller circle is none of the other cuts
  have hne : ∀ {x : Set S}, Disjoint x e → x ≠ e := by
    rintro _ h rfl
    exact (isSimpleClosedCurve_rim hf').isConnected.nonempty.ne_empty (disjoint_self.1 h)
  have hadd : ∀ {x : Set S} (hx : X.IsCutSystem {x}) (h : Disjoint x (range f)),
      (cutComplex X).Adj (mk _ (hsys hx h)) (mk _ (isCutSystem_pair hS hf hx h)) := fun hx h =>
    adj_of_isRemoval (isRemoval_mk _ _ (c := e) (by simp) (pair_eq_sdiff
      (hne (h.mono_right (heb.trans (image_subset_range _ _)))) (hne hde)))
  -- the part outside the discs
  have hT : IsHoledTorus I {d, e} (f '' Metric.closedBall 0 1)ᶜ 1 :=
    isHoledTorus_mono (isHoledTorus_rim X hS hf) (singleton_subset_iff.2 (Or.inl rfl)) (by
      rw [sUnion_pair, disjoint_compl_left_iff_subset]
      exact union_subset (image_mono Metric.sphere_subset_closedBall)
        (heb.trans (image_mono Metric.ball_subset_closedBall)))
  have hout : a ∪ b ⊆ (f '' Metric.closedBall 0 1)ᶜ := by
    rw [subset_compl_iff_disjoint_right]
    exact (had.union_left hbd).mono_right (image_subset_range _ _)
  have m : IsMove I {a, d, e} {b, d, e} := ⟨{d, e}, a, union_singleton.symm, Or.inr ⟨_, b, hT, hout,
    hab, union_singleton.symm⟩⟩
  refine ⟨d, e, h₁, h₂, h₃, h₄, .cons ⟨mk_ne_of_crossOnce h₁ h₂ (Or.inl rfl) (Or.inl rfl) hab,
    Or.inl ⟨⟨_, h₁⟩, ⟨_, h₂⟩, m, rfl, rfl⟩⟩ (.cons (hadd hb hbd)
    (.cons (adj_beside_disc hS hf hb ha hbd had hab.symm) (.cons (hadd ha had).symm .nil))),
    rfl, [⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩], ?_, rfl⟩
  have h3 : ∀ x : Set S, ({x, d, e} : Set (Set S)) = {d} ∪ {x} ∪ {e} := fun x => by grind
  refine Or.inr ⟨{d}, {a}, {b}, {e}, ∅, ?_, ?_, ⟨(f '' Metric.closedBall 0 1)ᶜ,
    f '' Metric.ball 0 1, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rwa [← h3, ← h3]
  · exact ⟨{d} ∪ {a}, e, rfl, Or.inl (union_empty _)⟩
  · exact ((isCompact_closedBall _ _).image hf.continuous).isClosed.isOpen_compl
  · exact hf.isOpenMap _ Metric.isOpen_ball
  · exact disjoint_compl_left.mono_right (image_mono Metric.ball_subset_closedBall)
  · rw [sUnion_singleton, hd, ← Metric.closedBall_sdiff_ball, image_sdiff hf.injective,
      Set.compl_sdiff, union_comm]
  · rwa [sUnion_union, sUnion_singleton, sUnion_singleton]
  · simpa using heb
  · rw [union_empty, union_empty, ← h3, ← h3, union_comm, union_comm {d}]
    rfl

/-- Value. On a torus with one boundary circle three cuts that cross each other once bound a
triangle of `C(Σ)`. -/
theorem oneHole_triangle_mem_cells (hS : IsOfType S 1 1 0) {a b c : Set S} (ha : X.IsCutSystem {a})
    (hb : X.IsCutSystem {b}) (hc : X.IsCutSystem {c}) (hab : CrossOnce a b) (hbc : CrossOnce b c)
    (hca : CrossOnce c a) :
    ∃ p : (cutComplex X).Walk (mk {a} ha) (mk {a} ha),
      p.support = [mk {a} ha, mk {b} hb, mk {c} hc, mk {a} ha] ∧ p ∈ (cutComplex X).cells _ := by
  refine ⟨.cons ((adj_singleton_iff hS ha hb hab).2 rfl) (.cons ((adj_singleton_iff hS hb hc hbc).2
    rfl) (.cons ((adj_singleton_iff hS hc ha hca).2 rfl) .nil)), rfl, [⟨_, ha⟩, ⟨_, hb⟩, ⟨_, hc⟩],
    Or.inl (Or.inr ⟨∅, I.interior S, a, b, c, isHoledTorus_interior X hS, ?_, hab, hbc, hca,
      by simp⟩), rfl⟩
  exact union_subset (union_subset (subset_interior ha rfl) (subset_interior hb rfl))
    (subset_interior hc rfl)

/-- Value, the relation between S̄ and F̄. On a torus with two boundary circles let a cut `e` cross
two disjoint cuts `c` and `d` once.  A two-cell of `C(Σ)` with eight sides leads from `c` to `d` by
an addition and a removal, and back by way of `e`. -/
theorem twoHoles_octagon_mem_cells (hS : IsOfType S 1 2 0) {c d e : Set S} (hc : X.IsCutSystem {c})
    (hd : X.IsCutSystem {d}) (he : X.IsCutSystem {e}) (hcd : Disjoint c d) (hce : CrossOnce c e)
    (hde : CrossOnce d e) :
    ∃ (h : X.IsCutSystem {c, d}) (u v : Fin 2 → X.CutSystem)
      (p : (cutComplex X).Walk (mk {c} hc) (mk {c} hc)),
      p.support = [mk {c} hc, mk {c, d} h, mk {d} hd, u 0, u 1, mk {e} he, v 0, v 1, mk {c} hc] ∧
        p ∈ (cutComplex X).cells _ := by
  have hne : c ≠ d := fun h =>
    (hc.isSimpleClosedCurve c rfl).isConnected.nonempty.ne_empty (disjoint_self.1 (h ▸ hcd))
  have h : X.IsCutSystem {c, d} := isCutSystem_insert hd (hc.isSimpleClosedCurve c rfl)
    (hc.disjoint_boundary c rfl) (by simpa using hcd)
  have hi : ∀ {a : Set S}, X.IsCutSystem {a} → X.IsCutSystem (insert a ∅) := fun h => by
    simpa using h
  obtain ⟨x, hx, hx'⟩ := exists_isEnclosedBy hS hce (hi hc) (hi he)
  obtain ⟨y, hy, hy'⟩ := exists_isEnclosedBy hS hde (hi hd) (hi he)
  simp only [insert_empty_eq] at hx' hy'
  obtain ⟨n₀, k₀⟩ := hx' c (by simp)
  obtain ⟨n₁, k₁⟩ := hx' e (by simp)
  obtain ⟨n₂, k₂⟩ := hy' d (by simp)
  obtain ⟨n₃, k₃⟩ := hy' e (by simp)
  obtain ⟨-, U, hU, -, hcU⟩ := id hx
  obtain ⟨-, V, hV, -, hdV⟩ := id hy
  rw [empty_union] at hU hV
  have add : ∀ {C : Set (Set S)} {a : Set S} (hC : X.IsCutSystem C)
      (h : X.IsCutSystem (insert a C)), a ∉ C → (cutComplex X).Adj (mk C hC) (mk _ h) :=
    fun hC h ha => (adj_of_isRemoval
      (isRemoval_mk h hC (mem_insert _ _) (insert_sdiff_self_of_notMem ha).symm)).symm
  have m₀ := adj_of_isMove (mk_ne_of_crossOnce k₀ k₁ (Or.inr rfl) (Or.inr rfl) hce)
    (isMove_exchange hU hcU hce (pair_comm ..) (pair_comm ..))
  have m₁ := adj_of_isMove (mk_ne_of_crossOnce k₂ k₃ (Or.inr rfl) (Or.inr rfl) hde)
    (isMove_exchange hV hdV hde (pair_comm ..) (pair_comm ..))
  refine ⟨h, ![mk _ k₂, mk _ k₃], ![mk _ k₁, mk _ k₀],
    .cons (adj_of_isRemoval (isRemoval_mk h hc (c := d) (by simp) (by grind))).symm
    (.cons (add hd h (by simpa)).symm (.cons (add hd k₂ n₂) (.cons m₁ (.cons (add he k₃ n₃).symm
    (.cons (add he k₁ n₁) (.cons m₀.symm (.cons (add hc k₀ n₀).symm .nil))))))), rfl,
    [⟨_, hc⟩, ⟨_, h⟩, ⟨_, hd⟩, ⟨_, k₂⟩, ⟨_, k₃⟩, ⟨_, he⟩, ⟨_, k₁⟩, ⟨_, k₀⟩], ?_, rfl⟩
  refine Or.inl (Or.inl (Or.inr ⟨∅, I.interior S, c, d, e, x, y, isHoledTorus_interior X hS, ?_,
    hcd, hx, hy, by simp [pair_comm]⟩))
  exact union_subset (union_subset (subset_interior hc rfl) (subset_interior hd rfl))
    (subset_interior he rfl)

/-- Property. A two-cell of `C(Σ)` that begins at a single cut of a torus with `n` boundary circles
has four sides, or it has two or three sides and `n` is one, or it has eight sides and `n` is
two. -/
theorem length_eq_of_mem_cells {n : ℕ} (hS : IsOfType S 1 n 0) {a : Set S} (ha : X.IsCutSystem {a})
    {p : (cutComplex X).Walk (mk {a} ha) (mk {a} ha)} (hp : p ∈ (cutComplex X).cells _) :
    p.length = 4 ∨ n = 1 ∧ (p.length = 2 ∨ p.length = 3) ∨ n = 2 ∧ p.length = 8 := by
  obtain ⟨l, hl, hs⟩ := hp
  have h1 : p.length = (l.map Subtype.val).length := by
    have := p.length_support.symm.trans (congrArg List.length hs)
    simpa using this
  -- the first family has one cut
  have h2 : ∀ {C : Set (Set S)} {l'}, l.map Subtype.val = C :: l' →
      X.IsCutSystem C ∧ C.ncard = 1 := fun {C l'} e => by
    obtain ⟨C, l, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 e
    have h := p.cons_tail_support.trans hs
    exact ⟨C.2, (ncard_eq_of_mk_eq (List.cons.inj h).1).symm.trans (ncard_singleton a)⟩
  rw [h1]
  rcases hl with (((⟨D, c, d, e⟩ | ⟨D, U, c, d, hU, hs, -, e⟩) |
    ⟨D, U, c, d, f, x, y, hU, hs, -, -, -, e⟩) | ⟨D, U, c, d, f, hU, hs, -, -, -, e⟩) |
    ⟨D, A, A', B, B', -, -, -, e⟩
  · simp [e]
  · have := holes_eq_of_ncard hS (h2 e).1 (h2 e).2 hU (subset_union_left.trans hs)
    simp [e, this]
  · have := holes_eq_of_ncard hS (h2 e).1 (h2 e).2 hU
      ((subset_union_left.trans subset_union_left).trans hs)
    simp [e, this]
  · have := holes_eq_of_ncard hS (h2 e).1 (h2 e).2 hU
      ((subset_union_left.trans subset_union_left).trans hs)
    simp [e, this]
  · simp [e]

/-- Non-example. On a connected surface no two-cell of `C(Σ)` with four sides begins with the
exchange of one of two cuts: moves commute only in different parts of the surface, and with both
cuts moved nothing is left that could divide it. -/
theorem exchange_notMem_cells [PreconnectedSpace S] {a b c : Set S} (ha : X.IsCutSystem {a, c})
    (hb : X.IsCutSystem {b, c}) (hab : CrossOnce a b) {s t : X.CutSystem}
    {p : (cutComplex X).Walk (mk _ ha) (mk _ ha)}
    (hp : p.support = [mk _ ha, mk _ hb, s, t, mk _ ha]) : p ∉ (cutComplex X).cells _ := by
  rintro ⟨l, hl, hs⟩
  have hadj := hp ▸ p.isChain_adj_support
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hadj
  obtain ⟨h12, h23, -, h41⟩ := hadj
  replace hs := hp.symm.trans hs
  rcases l with - | ⟨C₁, - | ⟨C₂, - | ⟨C₃, - | ⟨C₄, - | ⟨_, _⟩⟩⟩⟩⟩ <;>
    simp only [List.map_nil, List.map_cons, List.cons_append, List.nil_append, List.cons.injEq,
      reduceCtorEq, and_false, and_true, List.nil_eq, List.append_eq_nil_iff] at hs
  obtain ⟨h₁, h₂, rfl, rfl⟩ := hs
  have n : ∀ {C C' : {C // X.IsCutSystem C}}, mk C.1 C.2 ≠ mk C'.1 C'.2 → C.1 ≠ C'.1 :=
    fun h e => h (congrArg (fun C : {C // X.IsCutSystem C} => mk C.1 C.2) (Subtype.ext e))
  have n12 := n (h₁ ▸ h₂ ▸ h12.ne)
  have n23 := n (h₂ ▸ h23.ne)
  have n41 := n (h₁ ▸ h41.ne)
  have c1 := (ncard_eq_of_mk_eq h₁).symm.trans (ncard_pair (notMem_of_crossOnce (D := {c}) hb hab))
  have c2 := (ncard_eq_of_mk_eq h₂).symm.trans
    (ncard_pair (notMem_of_crossOnce (D := {c}) ha hab.symm))
  -- only one cut stays
  have hle : ∀ {D : Set (Set S)}, D ⊆ C₁.1 → D ⊆ C₂.1 → D.ncard < 2 := fun h h' => by
    by_contra hD
    exact n12 ((eq_of_subset_of_ncard_le h (by omega) C₁.2.finite).symm.trans
      (eq_of_subset_of_ncard_le h' (by omega) C₂.2.finite))
  rcases hl with (((⟨D, c, d, e⟩ | ⟨D, U, c, d, -, -, -, e⟩) |
    ⟨D, U, c, d, f, x, y, -, -, -, -, -, e⟩) | ⟨D, U, c, d, f, -, -, -, -, -, e⟩) |
    ⟨D, A, A', B, B', -, hB, ⟨U, V, hU, hV, hUV, huv, hA, hB'⟩, e⟩ <;>
    simp only [List.map_nil, List.map_cons, List.cons.injEq, reduceCtorEq, and_false, and_true] at e
  · have h := hle (D := C₂.1) (by rw [e.1, e.2.1]; gcongr; simp) subset_rfl
    omega
  obtain ⟨e₁, e₂, e₃, e₄⟩ := e
  rcases D.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
  · -- nothing divides the surface, so one of the two moves does nothing
    have hz : ∀ {C : {C // X.IsCutSystem C}} {Z : Set (Set S)}, Z ⊆ C.1 → ⋃₀ Z ⊆ ∅ → Z = ∅ :=
      fun {C Z} h h0 => eq_empty_of_forall_notMem fun z hz =>
        (C.2.isSimpleClosedCurve z (h hz)).isConnected.nonempty.ne_empty
          (subset_empty_iff.1 ((subset_sUnion_of_mem hz).trans h0))
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [sUnion_union, union_subset_iff] at hA
      refine n12 ?_
      rw [e₁, e₂, hz (C := C₁) (Z := A) (by rw [e₁]; grind) hA.1,
        hz (C := C₂) (Z := A') (by rw [e₂]; grind) hA.2]
    · have hV0 : V = ∅ := subset_empty_iff.1 (hUV.le_bot.trans' (subset_inter
        ((isPreconnected_univ.subset_left_of_subset_union hU hV hUV (by simp [huv])
          ⟨x, mem_univ x, hx⟩).trans' (subset_univ V)) subset_rfl))
      rw [hV0, sUnion_union, union_subset_iff] at hB'
      refine n23 ?_
      rw [e₂, e₃, hz (C := C₂) (Z := B) (by rw [e₂]; grind) hB'.1,
        hz (C := C₃) (Z := B') (by rw [e₃]; grind) hB'.2]
  · have hBd : B ⊆ D := fun b hb => by
      have h := hle (D := D ∪ B) (by rw [e₁]; grind) (by rw [e₂]; grind)
      have := (ncard_le_one (C₁.2.finite.subset (by rw [e₁]; grind))).1 (Nat.le_of_lt_succ h) b
        (Or.inr hb) d (Or.inl hd)
      exact this ▸ hd
    have hsub : C₁.1 ⊆ C₄.1 := by rw [e₁, e₄]; grind
    rw [← e₁, ← e₄] at hB
    obtain ⟨F, f, h, h' | ⟨-, f', -, -, hx, h'⟩⟩ := hB
    · exact n41 (Subset.antisymm (h' ▸ h ▸ subset_union_left) hsub)
    · have hf : f ∈ F ∪ {f'} := h' ▸ hsub (h ▸ Or.inr rfl)
      have hff : f = f' := hf.resolve_left (notMem_of_crossOnce (union_singleton ▸ h' ▸ C₄.2) hx)
      exact not_crossOnce_self f (hff ▸ hx)

/-- Property. The complexes are topological: a homeomorphism between the surfaces of two e-surfaces
maps `C(Σ)` to `C(Σ')`, whatever their smooth structures, orientations and marked points. -/
theorem exists_hom_cutCells {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S']
    [ChartedSpace H' S'] [IsManifold I' ∞ S'] (X' : ESurface I' S') (f : S ≃ₜ S') :
    ∃ F : (cutComplex X).toSimpleGraph →g (cutComplex X').toSimpleGraph,
      (∀ {C} (hC : X.IsCutSystem C), ∃ hC', F (mk C hC) = mk ((fun c => f '' c) '' C) hC') ∧
        ∀ {s} {p : (cutComplex X).Walk s s}, p ∈ (cutComplex X).cells s →
          p.map F ∈ (cutComplex X').cells (F s) :=
  ⟨mapCutHom f X X', fun hC => ⟨isCutSystem_map X' hC, rfl⟩, map_mem_cutCells X X'⟩

/-- Property. Every path of `C̃(Σ)` is homotopic to a path of `C(Σ)`. -/
theorem exists_homotopic_mapLe {g n : ℕ} (hS : IsOfType S g n 0) {s t : X.CutSystem}
    (p : (fullComplex X).Walk s t) : ∃ q : (cutComplex X).Walk s t,
      SimpleGraph.WalkHomotopic (fullComplex X).cells p (q.mapLe (cutComplex_le X)) :=
  Supplements.CutComplex.exists_homotopic_mapLe hS p

end Supplements.CutComplexSanity

namespace FurtherNotions.CutComplexSanity

open Supplements.CutComplexSanity

/-! ### The complex `C̃(Σ)` -/

/-- Characterisation. An edge of `C̃(Σ)` removes or adds a removable cut, or it is a generalised
S̄-move. -/
theorem adj_iff {s t : X.CutSystem} : (fullComplex X).Adj s t ↔
    IsRemoval s t ∨ IsRemoval t s ∨ CutGraph.IsSBarMove X s t := by
  have key : ∀ {s t : X.CutSystem}, (∃ (D : Set (Set S)) (c d : Set S) (h : X.IsCutSystem (D ∪ {c}))
      (h' : X.IsCutSystem (D ∪ {d})), CrossOnce c d ∧ mk _ h = s ∧ mk _ h' = t) →
        CutGraph.IsSBarMove X s t := by
    rintro _ _ ⟨D, c, d, h, h', hx, rfl, rfl⟩
    have hc : c ∉ D := notMem_of_crossOnce (d := d) (union_singleton ▸ h') hx
    have e : insert d ((D ∪ {c}) \ {c}) = D ∪ {d} := by simp [hc]
    exact ⟨_, h, c, d, e ▸ h', by simp, hx, rfl, congrArg (Quotient.mk _) (Subtype.ext e)⟩
  constructor
  · rintro (h | ⟨-, h | h⟩)
    exacts [cases_of_adj h, Or.inr (Or.inr (key h)),
      Or.inr (Or.inr (CutGraphSanity.isSBarMove_symm (key h)))]
  · rintro (h | h | h)
    · exact Or.inl (adj_of_isRemoval h)
    · exact Or.inl (adj_of_isRemoval h).symm
    · obtain ⟨C, hC, c, c', hC', hc, hx, rfl, rfl⟩ := h
      exact adj_exchange hC hC' hx (insert_sdiff_self_of_mem hc).symm rfl

/-- Value. On the minimal cut systems the edges are those of the graph of minimal cut systems. -/
theorem comap_minimal : (fullComplex X).toSimpleGraph.comap
    (Subtype.val : {s : X.CutSystem // s.IsMinimal} → X.CutSystem) = CutGraph.minimalGraph X := by
  have key : ∀ {s t : X.CutSystem}, s.IsMinimal → ¬ IsRemoval s t := by
    rintro s t hs ⟨C, hC, c, hc, rfl, -⟩
    exact (ESurfaceCutSystemSanity.isMinimal_mk_iff hC).1 hs c hc
  ext s t
  rw [SimpleGraph.comap_adj, adj_iff, CutGraphSanity.minimalGraph_adj_iff, ← Subtype.coe_ne_coe]
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr h.2)⟩
  have h1 := (h.resolve_left (key s.2)).resolve_left (key t.2)
  exact ⟨isSBarMove_ne h1, h1⟩

/-- Property. Where no cuts are a cut system, in genus zero, `C̃(Σ)` is simply connected. -/
theorem isSimplyConnectedWith_of_planar (h0 : X.IsCutSystem ∅) :
    (fullComplex X).toSimpleGraph.IsSimplyConnectedWith (fullComplex X).cells := by
  refine (isSimplyConnectedWith_cutComplex h0).of_iso
    (φ := ⟨Equiv.refl _, fun {s t} => ⟨fun h => ?_, Or.inl⟩⟩) fun s p hp => Or.inl ⟨p, hp, rfl⟩
  rcases adj_iff.1 h with h | h | ⟨C, hC, c, c', hC', hc, hx, -, -⟩
  exacts [adj_of_isRemoval h, (adj_of_isRemoval h).symm, (not_crossOnce h0
    (hC.isSimpleClosedCurve c hc) (hC'.isSimpleClosedCurve c' (mem_insert _ _)) hx).elim]

/-- Single cuts that cross once are joined in `C̃(Σ)`. -/
theorem adj_singleton {a b : Set S} (ha : X.IsCutSystem {a}) (hb : X.IsCutSystem {b})
    (hab : CrossOnce a b) : (fullComplex X).Adj (mk {a} ha) (mk {b} hb) :=
  adj_exchange ha hb hab (insert_empty_eq a).symm (insert_empty_eq b).symm

/-- Property, the generalised S̄-move. To exchange one cut of a torus for another, add a small
circle, exchange the cuts beside it, and remove it. -/
theorem exchange_homotopic (hS : IsOfType S 1 0 0) {e : EuclideanSpace ℝ (Fin 2) → S}
    (he : IsOpenEmbedding e) {a b : Set S} (ha : X.IsCutSystem {a}) (hb : X.IsCutSystem {b})
    (had : Disjoint a (range e)) (hbd : Disjoint b (range e))
    (hab : CrossOnce a b) :
    ∃ (f : (fullComplex X).Adj (mk {a} ha) (mk {b} hb))
      (i : (fullComplex X).Adj (mk {a} ha) (mk _ (isCutSystem_pair hS he ha had)))
      (f' : (fullComplex X).Adj (mk _ (isCutSystem_pair hS he ha had))
        (mk _ (isCutSystem_pair hS he hb hbd)))
      (j : (fullComplex X).Adj (mk _ (isCutSystem_pair hS he hb hbd)) (mk {b} hb)),
      SimpleGraph.WalkHomotopic (fullComplex X).cells (.cons f .nil)
        (.cons i (.cons f' (.cons j .nil))) := by
  have ha' := isCutSystem_pair hS he ha had
  have hb' := isCutSystem_pair hS he hb hbd
  have hne : ∀ {x : Set S}, X.IsCutSystem {x} → Disjoint x (range e) →
      x ≠ e '' Metric.sphere 0 1 := fun hx hd h => by
    obtain ⟨γ, hγ, hr⟩ := hx.isSimpleClosedCurve _ rfl
    have h1 : γ 1 ∈ e '' Metric.sphere 0 1 := h ▸ hr ▸ mem_range_self 1
    exact disjoint_left.1 hd (hr ▸ mem_range_self 1) (image_subset_range _ _ h1)
  have hrem : ∀ {x : Set S} (hx : X.IsCutSystem {x}) (hd : Disjoint x (range e)),
      IsRemoval (mk _ (isCutSystem_pair hS he hx hd)) (mk {x} hx) := fun hx hd =>
    isRemoval_mk _ _ (c := e '' Metric.sphere 0 1) (by simp) (by
      rw [pair_comm, insert_sdiff_of_mem _ (mem_singleton _),
        sdiff_singleton_eq_self (by simpa using (hne hx hd).symm)])
  refine ⟨adj_singleton ha hb hab, Or.inl (adj_of_isRemoval (hrem ha had)).symm,
    Or.inl (adj_beside_disc hS he ha hb had hbd hab), Or.inl (adj_of_isRemoval (hrem hb hbd)), ?_⟩
  refine (SimpleGraph.WalkHomotopic.of_append_reverse_nil (.of_mem ?_)).symm
  refine Or.inr ⟨∅, a, b, e '' Metric.sphere 0 1, [⟨_, ha⟩, ⟨_, ha'⟩, ⟨_, hb'⟩, ⟨_, hb⟩],
    ⟨hab, (e '' Metric.closedBall 0 1)ᶜ, by simpa using isHoledTorus_rim X hS he,
      image_sphere_subset_closure he, ?_⟩, by simp, rfl⟩
  rw [subset_compl_iff_disjoint_right]
  exact (had.union_left hbd).mono_right (image_subset_range _ _)

/-- Value, the Farey graph. On the torus three curves that cross each other once make a closed path
of cut systems, and this is contractible: a small circle beside them cuts off a torus with one hole,
where the triangle relation holds. -/
theorem torus_triangle_contractible (hS : IsOfType S 1 0 0) {a b c : Set S} (ha : X.IsCutSystem {a})
    (hb : X.IsCutSystem {b}) (hc : X.IsCutSystem {c}) (hab : CrossOnce a b) (hbc : CrossOnce b c)
    (hca : CrossOnce c a) :
    ∃ p : (fullComplex X).Walk (mk {a} ha) (mk {a} ha),
      p.support = [mk {a} ha, mk {b} hb, mk {c} hc, mk {a} ha] ∧
        SimpleGraph.WalkHomotopic (fullComplex X).cells p .nil := by
  obtain ⟨e, he, hoff⟩ := exists_disc_off_curves hS (c := ![a, b, c]) (by
    intro i
    fin_cases i
    exacts [ha.isSimpleClosedCurve a rfl, hb.isSimpleClosedCurve b rfl,
      hc.isSimpleClosedCurve c rfl])
  obtain ⟨had, hbd, hcd⟩ : Disjoint a (range e) ∧ Disjoint b (range e) ∧ Disjoint c (range e) :=
    ⟨hoff 0, hoff 1, hoff 2⟩
  obtain ⟨f₁, i₁, g₁, j₁, h₁⟩ := exchange_homotopic hS he ha hb had hbd hab
  obtain ⟨f₂, i₂, g₂, j₂, h₂⟩ := exchange_homotopic hS he hb hc hbd hcd hbc
  obtain ⟨f₃, i₃, g₃, j₃, h₃⟩ := exchange_homotopic hS he hc ha hcd had hca
  refine ⟨.cons f₁ (.cons f₂ (.cons f₃ .nil)), rfl, ?_⟩
  have ht : SimpleGraph.WalkHomotopic (fullComplex X).cells
      (.cons g₁ (.cons g₂ (.cons g₃ .nil))) .nil := by
    refine .of_mem (Or.inl ⟨.cons (adj_beside_disc hS he ha hb had hbd hab)
      (.cons (adj_beside_disc hS he hb hc hbd hcd hbc)
        (.cons (adj_beside_disc hS he hc ha hcd had hca) .nil)),
      ⟨[⟨_, isCutSystem_pair hS he ha had⟩, ⟨_, isCutSystem_pair hS he hb hbd⟩,
        ⟨_, isCutSystem_pair hS he hc hcd⟩], Or.inl (Or.inr ⟨{e '' Metric.sphere 0 1},
          (e '' Metric.closedBall 0 1)ᶜ, a, b, c, isHoledTorus_rim X hS he, ?_, hab, hbc, hca,
            by simp [pair_comm]⟩), rfl⟩, rfl⟩)
    rw [subset_compl_iff_disjoint_right]
    exact ((had.union_left hbd).union_left hcd).mono_right (image_subset_range _ _)
  refine (h₁.append (h₂.append h₃)).trans ?_
  refine (SimpleGraph.WalkHomotopic.backtrack (.cons i₁ (.cons g₁ .nil)) j₁ _).trans ?_
  refine (SimpleGraph.WalkHomotopic.backtrack (.cons i₁ (.cons g₁ (.cons g₂ .nil))) j₂ _).trans ?_
  exact ((ht.append_right (.cons j₃ .nil)).cons i₁).trans (.step_back i₁)

/-- Non-example. Unless a torus has one boundary circle, no two-cell goes round three single cuts: a
triangle needs a torus with one hole. -/
theorem triangle_notMem_cells {n : ℕ} (hS : IsOfType S 1 n 0) (hn : n ≠ 1) {a b c : Set S}
    (ha : X.IsCutSystem {a}) (hb : X.IsCutSystem {b}) (hc : X.IsCutSystem {c})
    {p : (fullComplex X).Walk (mk {a} ha) (mk {a} ha)}
    (hp : p.support = [mk {a} ha, mk {b} hb, mk {c} hc, mk {a} ha]) :
    p ∉ (fullComplex X).cells _ := by
  have h3 : p.length = 3 := by simpa [hp] using p.length_support.symm
  rintro (⟨q, hq, rfl⟩ | ⟨D, c, d, e, l, -, hl, hs⟩)
  · replace h3 : q.length = 3 := (SimpleGraph.Walk.length_mapLe _ q).symm.trans h3
    rcases length_eq_of_mem_cells hS ha hq with h | ⟨h, -⟩ | ⟨-, h⟩ <;> omega
  · have h1 := hp.symm.trans hs
    have h2 := congrArg List.length hl
    simp only [List.length_map] at h2
    have h4 := congrArg List.length h1
    simp [h2] at h4

/-- Non-example. Only a cut that encloses the two curves defines a generalised S̄-move.  On a closed
torus with a small circle cut, no two-cell of `C̃(Σ)` adds a circle beside it, exchanges the other
cut and removes the circle: the curves lie in a torus with two holes there. -/
theorem besideCircle_notMem_cells (hS : IsOfType S 1 0 0) {δ : Fin 2 → EuclideanSpace ℝ (Fin 2) → S}
    (hδ : ∀ i, IsOpenEmbedding (δ i))
    (hdisj : Disjoint (δ 0 '' Metric.closedBall 0 1) (δ 1 '' Metric.closedBall 0 1)) {a b : Set S}
    (had : ∀ i, Disjoint a (δ i '' Metric.closedBall 0 1))
    (hbd : ∀ i, Disjoint b (δ i '' Metric.closedBall 0 1)) (hab : CrossOnce a b)
    (h₁ : X.IsCutSystem {a, δ 0 '' Metric.sphere 0 1})
    (h₂ : X.IsCutSystem {a, δ 0 '' Metric.sphere 0 1, δ 1 '' Metric.sphere 0 1})
    (h₃ : X.IsCutSystem {b, δ 0 '' Metric.sphere 0 1, δ 1 '' Metric.sphere 0 1})
    (h₄ : X.IsCutSystem {b, δ 0 '' Metric.sphere 0 1})
    {p : (fullComplex X).Walk (mk _ h₁) (mk _ h₁)}
    (hp : p.support = [mk _ h₁, mk _ h₂, mk _ h₃, mk _ h₄, mk _ h₁]) :
    p ∉ (fullComplex X).cells _ := by
  have hR : ∀ a : Set S, ({a, δ 0 '' Metric.sphere 0 1, δ 1 '' Metric.sphere 0 1} : Set (Set S)) =
      insert a (range fun i => δ i '' Metric.sphere 0 1) := fun a => by
    congr 1
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  have hd : Pairwise fun i j => Disjoint (δ i '' Metric.closedBall 0 1)
      (δ j '' Metric.closedBall 0 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, hdisj, hdisj.symm, (hij rfl).elim]
  have e : ∀ {a : Set S}
      (h : X.IsCutSystem {a, δ 0 '' Metric.sphere 0 1, δ 1 '' Metric.sphere 0 1}),
      mk _ h = mk _ (hR a ▸ h) := fun h => congrArg (Quotient.mk _) (Subtype.ext (hR _))
  rintro (⟨q, -, rfl⟩ | ⟨D, c, c', f, l, ⟨hx, U, hU, -, hs⟩, hl, hs'⟩)
  · have h := ((SimpleGraph.Walk.support_mapLe_eq_support _ q).symm.trans hp) ▸
      q.isChain_adj_support
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at h
    have h1 := h.2.1
    rw [e h₂, e h₃] at h1
    have := (adj_beside_discs_iff hS hδ hd had hbd _ _ hab).1 h1
    simp at this
  · rcases l with - | ⟨C₁, - | ⟨⟨C₂, k₂⟩, - | ⟨⟨C₃, k₃⟩, l⟩⟩⟩ <;>
      simp only [List.map_nil, List.map_cons, List.cons.injEq, reduceCtorEq, and_false] at hl
    obtain ⟨-, rfl, rfl, -⟩ := hl
    have h := hp.symm.trans hs'
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    have hf : ∀ c : Set S, D ∪ {c, f} = D ∪ {f} ∪ {c} := fun c => by grind
    have h1 := holes_eq_card hS hδ hd had (hR a ▸ h₂) (hf c ▸ k₂) (D := D ∪ {f}) (c := c) (c' := c')
      (((congrArg (Quotient.mk _) (Subtype.ext (hf c))).symm.trans h.2.1.symm).trans (e h₂)) hU
      (subset_union_left.trans hs) (k₃.isSimpleClosedCurve c' (by simp)) hx
    simp at h1

/-- Property. A two-cell has two, three, four or eight sides. -/
theorem length_mem {s : X.CutSystem} {p : (fullComplex X).Walk s s}
    (hp : p ∈ (fullComplex X).cells s) : p.length ∈ ({2, 3, 4, 8} : Set ℕ) := by
  obtain ⟨l, hs, hl⟩ : ∃ l : List {C // X.IsCutSystem C},
      p.support = l.map (fun C => mk C.1 C.2) ++ [s] ∧ (l.map Subtype.val ∈ relations I S ∨
        ∃ D c d e, l.map Subtype.val = [D ∪ {c}, D ∪ {c, e}, D ∪ {d, e}, D ∪ {d}]) := by
    rcases hp with ⟨q, ⟨l, hl, hs⟩, rfl⟩ | ⟨D, c, d, e, l, -, hl, hs⟩
    · exact ⟨l, (SimpleGraph.Walk.support_mapLe_eq_support _ q).trans hs, Or.inl hl⟩
    · exact ⟨l, hs, Or.inr ⟨D, c, d, e, hl⟩⟩
  have h1 : p.length = (l.map Subtype.val).length := by
    have := p.length_support.symm.trans (congrArg List.length hs)
    simpa using this
  rw [h1]
  rcases hl with ((((⟨D, c, d, e⟩ | ⟨D, U, c, d, -, -, -, e⟩) |
    ⟨D, U, c, d, f, x, y, -, -, -, -, -, e⟩) | ⟨D, U, c, d, f, -, -, -, -, -, e⟩) |
    ⟨D, A, A', B, B', -, -, -, e⟩) | ⟨D, c, d, f, e⟩
  all_goals simp [e]

/-- Property. In the same way it maps `C̃(Σ)` to `C̃(Σ')`. -/
theorem exists_hom_cells {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S']
    [ChartedSpace H' S'] [IsManifold I' ∞ S'] (X' : ESurface I' S') (f : S ≃ₜ S') :
    ∃ F : (fullComplex X).toSimpleGraph →g (fullComplex X').toSimpleGraph,
      (∀ {C} (hC : X.IsCutSystem C), ∃ hC', F (mk C hC) = mk ((fun c => f '' c) '' C) hC') ∧
        ∀ {s} {p : (fullComplex X).Walk s s}, p ∈ (fullComplex X).cells s →
          p.map F ∈ (fullComplex X').cells (F s) :=
  ⟨mapHom f X X', fun hC => ⟨isCutSystem_map X' hC, rfl⟩, map_mem_cells X X'⟩

/-! ### Connected surfaces, closed or with boundary -/

section Connected

variable {g n : ℕ} {a b c : Set S}

/-- Value, Harer's first relation. Three cuts in a torus with one hole that cross each other once,
beside other cuts, make a contractible path. -/
theorem triangle_contractible (hS : IsOfType S g n 0) (ha : X.IsCutSystem (insert a D))
    (hb : X.IsCutSystem (insert b D)) (hc : X.IsCutSystem (insert c D)) (hab : CrossOnce a b)
    (hbc : CrossOnce b c) (hca : CrossOnce c a) {U : Set S} (hU : IsOpen U) (hT : IsOfType U 1 0 1)
    (hf : IsSimpleClosedCurve (frontier U)) (hsub : a ∪ b ∪ c ⊆ U)
    (hD : Disjoint (closure U) (I.boundary S ∪ ⋃₀ D)) :
    ∃ p : (fullComplex X).Walk (mk _ ha) (mk _ ha),
      p.support = [mk _ ha, mk _ hb, mk _ hc, mk _ ha] ∧
        SimpleGraph.WalkHomotopic (fullComplex X).cells p .nil := by
  have n₀ := adj_exchange ha hb hab rfl rfl
  have n₁ := adj_exchange hb hc hbc rfl rfl
  have n₂ := adj_exchange hc ha hca rfl rfl
  exact ⟨.cons n₀ (.cons n₁ (.cons n₂ .nil)), rfl,
    ((exchange_triangle (D := D) hS hU hT hf rfl hD hsub hab hbc hca rfl rfl rfl n₀ n₁
      n₂.symm).append_right (.cons n₂ .nil)).trans (.step_back n₂.symm)⟩

/-- Value, Harer's second relation. Two exchanges of cuts that do not meet may be made in either
order. -/
theorem square_contractible (hS : IsOfType S g n 0) {a' b' : Set S}
    (h₀ : X.IsCutSystem (insert a (insert b D))) (h₁ : X.IsCutSystem (insert a' (insert b D)))
    (h₂ : X.IsCutSystem (insert a' (insert b' D))) (h₃ : X.IsCutSystem (insert a (insert b' D)))
    (ha : CrossOnce a a') (hb : CrossOnce b b') :
    ∃ p : (fullComplex X).Walk (mk _ h₀) (mk _ h₀),
      p.support = [mk _ h₀, mk _ h₁, mk _ h₂, mk _ h₃, mk _ h₀] ∧
        SimpleGraph.WalkHomotopic (fullComplex X).cells p .nil := by
  have n₀ := adj_exchange h₀ h₁ ha rfl rfl
  have n₁ := adj_exchange h₁ h₂ hb (insert_comm ..) (insert_comm ..)
  have n₂ := adj_exchange h₀ h₃ hb (insert_comm ..) (insert_comm ..)
  have n₃ := adj_exchange h₃ h₂ ha rfl rfl
  exact ⟨.cons n₀ (.cons n₁ (.cons n₃.symm (.cons n₂.symm .nil))), rfl,
    ((exchange_exchange (D := D) hS ha hb rfl rfl rfl rfl n₀ n₁ n₂ n₃).append_right
      (.cons n₃.symm (.cons n₂.symm .nil))).trans (.append_reverse_nil (.cons n₂ (.cons n₃ .nil)))⟩

/-- Value, Harer's third relation. Six exchanges lead through three disjoint cuts `a 0`, `a 1`,
`a 2`, two at a time, by way of curves `a' i` that cross two of them once.  Their closed path is
contractible. -/
theorem hexagon_contractible (hS : IsOfType S g n 0) {a a' : Fin 3 → Set S}
    (h : ∀ i, X.IsCutSystem (insert (a i) (insert (a (i + 1)) D)))
    (h' : ∀ i, X.IsCutSystem (insert (a' i) (insert (a i) D)))
    (hx : ∀ i j, i ≠ j → CrossOnce (a' i) (a j)) :
    ∃ p : (fullComplex X).Walk (mk _ (h 0)) (mk _ (h 0)),
      p.support = [mk _ (h 0), mk _ (h' 1), mk _ (h 1), mk _ (h' 2), mk _ (h 2), mk _ (h' 0),
        mk _ (h 0)] ∧ SimpleGraph.WalkHomotopic (fullComplex X).cells p .nil := by
  have n : ∀ i, (fullComplex X).Adj (mk _ (h i)) (mk _ (h' (i + 1))) := fun i =>
    adj_exchange _ _ (hx (i + 1) i (by simp)).symm rfl rfl
  have m : ∀ i, (fullComplex X).Adj (mk _ (h' i)) (mk _ (h i)) := fun i =>
    adj_exchange _ _ (hx i (i + 1) (by simp)) rfl (insert_comm ..)
  refine ⟨.cons (n 0) (.cons (m 1) (.cons (n 1) (.cons (m 2) (.cons (n 2) (.cons (m 0) .nil))))),
    rfl, ?_⟩
  exact exchange_hexagon (D := D) (a := a 1) (b := a 0) (c := a 2) hS (hx 1 0 (by decide)).symm
    (hx 1 2 (by decide)).symm (hx 0 1 (by decide)).symm (hx 0 2 (by decide)).symm
    (hx 2 1 (by decide)).symm (hx 2 0 (by decide)).symm (insert_comm ..) rfl rfl rfl
    (insert_comm ..) rfl ..

/-- Value. A cut `a` may be exchanged for a disjoint one `b` by way of a curve `c` that crosses both
once, or by adding `b` and removing `a`, and these two ways are homotopic. -/
theorem exchange_through_homotopic (hS : IsOfType S g n 0) (ha : X.IsCutSystem (insert a D))
    (hb : X.IsCutSystem (insert b D)) (hc : X.IsCutSystem (insert c D)) (hab : Disjoint a b)
    (hac : CrossOnce a c) (hbc : CrossOnce b c) :
    ∃ (h : X.IsCutSystem (insert a (insert b D))) (p q : (fullComplex X).Walk (mk _ ha) (mk _ hb)),
      p.support = [mk _ ha, mk _ hc, mk _ hb] ∧ q.support = [mk _ ha, mk _ h, mk _ hb] ∧
        SimpleGraph.WalkHomotopic (fullComplex X).cells p q := by
  have na := notMem_of_crossOnce hc hac
  have nb := notMem_of_crossOnce hc hbc
  have hm : ∀ x ∈ insert b D, Disjoint a x := forall_mem_insert.2 ⟨hab, fun x hx =>
    ha.pairwise_disjoint (mem_insert a D) (mem_insert_of_mem a hx) fun e => na (e ▸ hx)⟩
  have sa := ha.isSimpleClosedCurve a (mem_insert a D)
  have h := isCutSystem_insert hb sa (ha.disjoint_boundary a (mem_insert a D)) hm
  have n := notMem_of_disjoint sa hm
  exact ⟨h, _, _, rfl, rfl, exchange_through (D := D) hS hab hac hbc rfl rfl rfl rfl
    (adj_exchange ha hc hac rfl rfl) (adj_exchange hc hb hbc.symm rfl rfl)
    (adj_insert ha h (c := b) (by grind) (insert_comm ..)) (adj_insert hb h n rfl).symm⟩

end Connected

end FurtherNotions.CutComplexSanity

end General

/-! ### Examples -/

namespace Supplements.CutComplexSanity

open FurtherNotions.CutComplexSanity

/-- Example. A torus with one boundary circle has a triangle of `C(Σ)`, of three slopes. -/
theorem exists_triangle : ∃ (F : Type) (_ : TopologicalSpace F)
    (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F) (X : ESurface (𝓡∂ 2) F)
    (s t u : X.CutSystem) (p : (cutComplex X).Walk s s), IsOfType F 1 1 0 ∧
      p.support = [s, t, u, s] ∧ p ∈ (cutComplex X).cells s := by
  obtain ⟨F, _, _, _, X, a, b, c, hF, ha, hb, hc, hab, hbc, hca⟩ := exists_triple 1
  obtain ⟨p, hp, h⟩ := oneHole_triangle_mem_cells hF ha hb hc hab hbc hca
  exact ⟨F, _, _, _, X, _, _, _, p, hF, hp, h⟩

/-- Example. A torus with two boundary circles has a two-cell of `C(Σ)` with eight sides. -/
theorem exists_octagon : ∃ (F : Type) (_ : TopologicalSpace F)
    (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F) (X : ESurface (𝓡∂ 2) F)
    (s : X.CutSystem) (p : (cutComplex X).Walk s s), IsOfType F 1 2 0 ∧ p.length = 8 ∧
      p ∈ (cutComplex X).cells s := by
  obtain ⟨F, _, _, _, X, c, d, e, hF, hc, hd, he, hcd, hce, hde⟩ := exists_parallel 2
  obtain ⟨_, u, v, p, hp, h⟩ := twoHoles_octagon_mem_cells hF hc hd he hcd hce hde
  exact ⟨F, _, _, _, X, _, p, hF, by simpa [hp] using p.length_support.symm, h⟩

end Supplements.CutComplexSanity

namespace FurtherNotions.CutComplexSanity

open Supplements.CutComplexSanity

/-- Non-example. On a torus with two boundary circles three slopes make a closed path of `C̃(Σ)`
too, but it bounds no two-cell, and its edges are none of `C(Σ)`. -/
theorem exists_triangle_notMem : ∃ (F : Type) (_ : TopologicalSpace F)
    (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F) (X : ESurface (𝓡∂ 2) F)
    (s t u : X.CutSystem) (p : (fullComplex X).Walk s s), IsOfType F 1 2 0 ∧
      p.support = [s, t, u, s] ∧ p ∉ (fullComplex X).cells s ∧ ¬ (cutComplex X).Adj s t := by
  obtain ⟨F, _, _, _, X, a, b, c, hF, ha, hb, hc, hab, hbc, hca⟩ := exists_triple 2
  exact ⟨F, _, _, _, X, _, _, _, .cons (adj_singleton ha hb hab) (.cons (adj_singleton hb hc hbc)
    (.cons (adj_singleton hc ha hca) .nil)), hF, rfl,
    triangle_notMem_cells hF (by decide) ha hb hc rfl,
    fun h => absurd ((adj_singleton_iff hF ha hb hab).1 h) (by decide)⟩

end FurtherNotions.CutComplexSanity

end
