import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.StrandDirections
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Value

/-!
# The state sum obeys the resolution of a crossing and is an isotopy invariant

The state sum is defined through one chosen resolution at each step. When crossings have windows
and resolutions that are unique up to isotopy and move along with families, and the value of a
diagram without crossings is invariant, then every resolution of a crossing splits the state sum,
and diagrams with equal points, or isotopic ones, have equal state sums.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace CurveDiagram

variable {D D' DA DB : CurveDiagram S} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}

/-- The diagram at the time `s` of a family. -/
abbrev IsFamilyFrom.stage {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier} (h : D.IsFamilyFrom Φ)
    (s : ℝ) : CurveDiagram S :=
  ⟨D.numCurves, D.isArc, fun i => Φ i s, h.2.1 s⟩

lemma IsFamilyFrom.image_stage_zero {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier}
    (h : D.IsFamilyFrom Φ) : (h.stage 0).image = D.image :=
  iUnion_congr fun i => (h.2.2 i).image_eq

/-- The square of a window is in a compact part of its range. -/
lemma modelSquare_subset_closedBall : modelSquare ⊆ closedBall 0 2 := fun p hp => by
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
    Fin.sum_univ_two]
  have := sq_lt_one_iff_abs_lt_one (p 0) |>.2 (hp 0)
  have := sq_lt_one_iff_abs_lt_one (p 1) |>.2 (hp 1)
  simp only [Real.norm_eq_abs, sq_abs]
  linarith

namespace IsResolution

variable (h : IsResolution φ D DA DB)
include h

/-- The points of the first resolution. -/
lemma image_left :
    DA.image = D.image \ φ '' modelSquare ∪ φ '' (smoothingShapeA ∩ modelSquare) := by
  rw [← h.2.2.2.2.1, ← h.2.2.1, sdiff_union_inter]

/-- The points of the second resolution. -/
lemma image_right :
    DB.image = D.image \ φ '' modelSquare ∪ φ '' (smoothingShapeB ∩ modelSquare) := by
  rw [← h.2.2.2.2.2, ← h.2.2.2.1, sdiff_union_inter]

lemma image_left_inter {V : Set S.carrier} (hV : Disjoint V (φ '' modelSquare)) :
    DA.image ∩ V = D.image ∩ V := by
  rw [← sdiff_union_inter DA.image (φ '' modelSquare),
    ← sdiff_union_inter D.image (φ '' modelSquare),
    h.2.2.2.2.1, union_inter_distrib_right, union_inter_distrib_right]
  have hd : ∀ X : Set S.carrier, X ∩ φ '' modelSquare ∩ V = ∅ := fun X =>
    eq_empty_iff_forall_notMem.2 fun x hx => disjoint_left.1 hV hx.2 hx.1.2
  rw [hd, hd]

lemma image_right_inter {V : Set S.carrier} (hV : Disjoint V (φ '' modelSquare)) :
    DB.image ∩ V = D.image ∩ V := by
  rw [← sdiff_union_inter DB.image (φ '' modelSquare),
    ← sdiff_union_inter D.image (φ '' modelSquare),
    h.2.2.2.2.2, union_inter_distrib_right, union_inter_distrib_right]
  have hd : ∀ X : Set S.carrier, X ∩ φ '' modelSquare ∩ V = ∅ := fun X =>
    eq_empty_iff_forall_notMem.2 fun x hx => disjoint_left.1 hV hx.2 hx.1.2
  rw [hd, hd]

/-- A resolution depends on the points of the diagram only. -/
lemma congr_image (e : D.image = D'.image) : IsResolution φ D' DA DB := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, e ▸ h2, h3, h4, e ▸ h5, e ▸ h6⟩

end IsResolution

lemma IsCrossingWindow.congr (h : D.IsCrossingWindow φ)
    (e : D'.image ∩ φ '' modelSquare = D.image ∩ φ '' modelSquare) : D'.IsCrossingWindow φ :=
  ⟨h.1, e.trans h.2⟩

end CurveDiagram

open CurveDiagram

/-- The local facts about crossings on which the state sum rests: windows, resolutions and their
uniqueness up to isotopy, their persistence along families, the constancy of the crossing number
along families, and the invariance of the value of a diagram without crossings. -/
structure CrossingCalculus (S : MarkedSurface) : Prop where
  /-- Crossings have small windows. -/
  exists_window : ∀ {D : CurveDiagram S} {x : S.carrier}, x ∈ D.crossingPoints → ∀ U ∈ 𝓝 x,
    ∃ φ, D.IsCrossingWindow φ ∧ φ 0 = x ∧ range φ ⊆ U
  /-- Windows give resolutions. -/
  exists_resolution : ∀ {D : CurveDiagram S} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier},
    D.IsCrossingWindow φ → ∃ DA DB, IsResolution φ D DA DB
  /-- A resolution removes its crossing and nothing else. -/
  crossingPoints_resolution : ∀ {D DA DB : CurveDiagram S}
    {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}, IsResolution φ D DA DB → φ 0 ∈ D.crossingPoints →
    DA.crossingPoints = D.crossingPoints \ {φ 0} ∧ DB.crossingPoints = D.crossingPoints \ {φ 0}
  /-- Two resolutions of one crossing are isotopic, possibly swapped. -/
  resolution_unique : ∀ {D DA DB EA EB : CurveDiagram S}
    {φ ψ : EuclideanSpace ℝ (Fin 2) → S.carrier}, IsResolution φ D DA DB →
    IsResolution ψ D EA EB → φ 0 ∈ D.crossingPoints → φ 0 = ψ 0 →
    DA.IsIsotopic EA ∧ DB.IsIsotopic EB ∨ DA.IsIsotopic EB ∧ DB.IsIsotopic EA
  /-- Near each time a crossing of a family has resolutions that are isotopic to its own. -/
  eventually_resolution : ∀ {D : CurveDiagram S} {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier}
    (h : D.IsFamilyFrom Φ) (s₀ : ℝ) {x : S.carrier}, x ∈ (h.stage s₀).crossingPoints →
    ∀ᶠ s in 𝓝 s₀, ∃ φ EA EB ψ FA FB, IsResolution φ (h.stage s₀) EA EB ∧ φ 0 = x ∧
      IsResolution ψ (h.stage s) FA FB ∧ ψ 0 ∈ (h.stage s).crossingPoints ∧
      EA.IsIsotopic FA ∧ EB.IsIsotopic FB
  /-- The number of crossings is constant along a family. -/
  ncard_crossingPoints : ∀ {D : CurveDiagram S} {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier}
    (h : D.IsFamilyFrom Φ) (s : ℝ), (h.stage s).crossingPoints.ncard = D.crossingPoints.ncard
  /-- The value of a diagram without crossings is an isotopy invariant. -/
  crossinglessValue_eq : ∀ {D D' : CurveDiagram S}, D.IsIsotopic D' → D.IsCrossingless →
    D'.IsCrossingless ∧ D.crossinglessValue = D'.crossinglessValue

namespace CrossingCalculus

variable (hS : CrossingCalculus S) {D D' DA DB : CurveDiagram S}
  {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}

include hS

lemma exists_resolution_at {x : S.carrier} (hx : x ∈ D.crossingPoints) {U : Set S.carrier}
    (hU : U ∈ 𝓝 x) :
    ∃ φ DA DB, IsResolution φ D DA DB ∧ φ 0 = x ∧ range φ ⊆ U := by
  obtain ⟨φ, hφ, h0, hr⟩ := hS.exists_window hx U hU
  obtain ⟨DA, DB, h⟩ := hS.exists_resolution hφ
  exact ⟨φ, DA, DB, h, h0, hr⟩

/-- A resolution has one crossing less. -/
lemma ncard_resolution (h : IsResolution φ D DA DB) (h0 : φ 0 ∈ D.crossingPoints) :
    DA.crossingPoints.ncard + 1 = D.crossingPoints.ncard ∧
      DB.crossingPoints.ncard + 1 = D.crossingPoints.ncard := by
  obtain ⟨hA, hB⟩ := hS.crossingPoints_resolution h h0
  rw [hA, hB, ncard_sdiff_singleton_add_one h0 D.finite_crossingPoints]
  exact ⟨rfl, rfl⟩

/-- Isotopic diagrams have equally many crossings. -/
lemma ncard_eq_of_isIsotopic (h : D.IsIsotopic D') :
    D.crossingPoints.ncard = D'.crossingPoints.ncard := by
  induction h with
  | rel a b hab =>
    obtain ⟨Φ, hΦ, himg⟩ := hab
    rw [← hS.ncard_crossingPoints hΦ 1,
      crossingPoints_eq_of_image_eq (D := hΦ.stage 1) (D' := b) himg]
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A diagram with crossings has a resolution that splits its value, namely the chosen one. -/
private lemma exists_value_eq_add (hD : D.crossingPoints.Nonempty) :
    ∃ φ DA DB, IsResolution φ D DA DB ∧ φ 0 ∈ D.crossingPoints ∧
      D.value = DA.value + DB.value := by
  obtain ⟨x, hx⟩ := hD
  have hex : ∃ φ DA DB, IsResolution φ D DA DB ∧ φ 0 ∈ D.crossingPoints := by
    obtain ⟨φ, DA, DB, h, h0, -⟩ := hS.exists_resolution_at hx univ_mem
    exact ⟨φ, DA, DB, h, h0 ▸ hx⟩
  obtain ⟨hE, hE0⟩ := hex.choose_spec.choose_spec.choose_spec
  refine ⟨_, _, _, hE, hE0, ?_⟩
  obtain ⟨hA, hB⟩ := hS.ncard_resolution hE hE0
  rw [value, ← hA, valueAux, dif_pos hex]
  exact congrArg₂ (· + ·) rfl (congrArg (valueAux · _) (Nat.succ.inj (hA.trans hB.symm)))

/-- When fewer crossings give invariant values, all resolutions of the crossings of one diagram
have equal sums of values. -/
private lemma add_eq_add_of_resolution {m : ℕ}
    (hiso : ∀ {X Y : CurveDiagram S}, X.crossingPoints.ncard ≤ m → X.IsIsotopic Y →
      X.value = Y.value)
    (hadd : ∀ {X A B : CurveDiagram S} {χ : EuclideanSpace ℝ (Fin 2) → S.carrier},
      X.crossingPoints.ncard = m → IsResolution χ X A B → χ 0 ∈ X.crossingPoints →
      X.value = A.value + B.value)
    (hn : D.crossingPoints.ncard = m + 1) {EA EB : CurveDiagram S}
    {ψ : EuclideanSpace ℝ (Fin 2) → S.carrier} (h : IsResolution φ D DA DB)
    (h0 : φ 0 ∈ D.crossingPoints) (hE : IsResolution ψ D EA EB)
    (hE0 : ψ 0 ∈ D.crossingPoints) : DA.value + DB.value = EA.value + EB.value := by
  -- resolutions at one crossing have the same sum
  have hsum : ∀ {χ χ' : EuclideanSpace ℝ (Fin 2) → S.carrier} {P Q P' Q' : CurveDiagram S},
      IsResolution χ D P Q → IsResolution χ' D P' Q' → χ 0 ∈ D.crossingPoints → χ 0 = χ' 0 →
      P.value + Q.value = P'.value + Q'.value := fun {χ χ' P Q P' Q'} hP hP' hP0 he => by
    obtain ⟨hn₁, hn₂⟩ := hS.ncard_resolution hP hP0
    have h₁ : P.crossingPoints.ncard ≤ m := by omega
    have h₂ : Q.crossingPoints.ncard ≤ m := by omega
    rcases hS.resolution_unique hP hP' hP0 he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [hiso h₁ e₁, hiso h₂ e₂]
    · rw [hiso h₁ e₁, hiso h₂ e₂, add_comm]
  by_cases hsame : φ 0 = ψ 0
  · exact hsum h hE h0 hsame
  -- small disjoint windows at the two crossings
  obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hsame
  obtain ⟨φ', XA, XB, hX, hX0, hXr⟩ := hS.exists_resolution_at h0 (hU.mem_nhds hxU)
  obtain ⟨ψ', YA, YB, hY, hY0, hYr⟩ := hS.exists_resolution_at hE0 (hV.mem_nhds hxV)
  have hdis : Disjoint (φ' '' modelSquare) (ψ' '' modelSquare) :=
    hUV.mono ((image_subset_range _ _).trans hXr) ((image_subset_range _ _).trans hYr)
  rw [← hX0] at h0 hsame
  rw [← hY0] at hE0 hsame
  rw [hsum h hX (hX0 ▸ h0) hX0.symm, hsum hE hY (hY0 ▸ hE0) hY0.symm]
  -- each resolution has the crossing of the other window
  have hres : ∀ {χ χ' : EuclideanSpace ℝ (Fin 2) → S.carrier} {A B A' B' Z : CurveDiagram S},
      IsResolution χ D A B → χ 0 ∈ D.crossingPoints → IsResolution χ' D A' B' →
      χ' 0 ∈ D.crossingPoints → χ' 0 ≠ χ 0 → Z = A ∨ Z = B →
      Disjoint (χ' '' modelSquare) (χ '' modelSquare) →
      ∃ ZA ZB, IsResolution χ' Z ZA ZB ∧ χ' 0 ∈ Z.crossingPoints ∧
        Z.value = ZA.value + ZB.value ∧ ZA.crossingPoints.ncard ≤ m ∧
        ZB.crossingPoints.ncard ≤ m := by
    intro χ χ' A B A' B' Z hA hA0 hA' hA0' hne hZ hd
    have hZi : Z.image ∩ χ' '' modelSquare = D.image ∩ χ' '' modelSquare ∧
        Z.crossingPoints = D.crossingPoints \ {χ 0} := by
      rcases hZ with rfl | rfl
      · exact ⟨hA.image_left_inter hd, (hS.crossingPoints_resolution hA hA0).1⟩
      · exact ⟨hA.image_right_inter hd, (hS.crossingPoints_resolution hA hA0).2⟩
    obtain ⟨ZA, ZB, hres⟩ := hS.exists_resolution
      (IsCrossingWindow.congr (D := D) ⟨hA'.1, hA'.2.1⟩ hZi.1)
    have hmem : χ' 0 ∈ Z.crossingPoints := hZi.2 ▸ ⟨hA0', hne⟩
    have hcard : Z.crossingPoints.ncard = m := by
      have := ncard_sdiff_singleton_add_one hA0 D.finite_crossingPoints
      rw [hZi.2]
      omega
    obtain ⟨hn₁, hn₂⟩ := hS.ncard_resolution hres hmem
    exact ⟨ZA, ZB, hres, hmem, hadd hcard hres hmem, by omega, by omega⟩
  obtain ⟨AA, AB, hAA, -, eA, nAA, nAB⟩ := hres hX h0 hY hE0 (Ne.symm hsame) (.inl rfl) hdis.symm
  obtain ⟨BA, BB, hBA, -, eB, nBA, nBB⟩ := hres hX h0 hY hE0 (Ne.symm hsame) (.inr rfl) hdis.symm
  obtain ⟨AA', BA', hAA', -, eA', -⟩ := hres hY hE0 hX h0 hsame (.inl rfl) hdis
  obtain ⟨AB', BB', hAB', -, eB', -⟩ := hres hY hE0 hX h0 hsame (.inr rfl) hdis
  -- the four diagrams do not depend on the order
  have hcomm : ∀ P Q : Set (EuclideanSpace ℝ (Fin 2)),
      (D.image \ φ' '' modelSquare ∪ φ' '' (P ∩ modelSquare)) \ ψ' '' modelSquare ∪
          ψ' '' (Q ∩ modelSquare) =
        (D.image \ ψ' '' modelSquare ∪ ψ' '' (Q ∩ modelSquare)) \ φ' '' modelSquare ∪
          φ' '' (P ∩ modelSquare) := fun P Q => by
    rw [union_sdiff_distrib, union_sdiff_distrib, _root_.sdiff_sdiff_comm,
      (hdis.mono_left (image_mono inter_subset_right)).sdiff_eq_left,
      (hdis.symm.mono_left (image_mono inter_subset_right)).sdiff_eq_left, union_right_comm]
  rw [eA, eB, eA', eB',
    hiso nAA (IsIsotopic.of_image_eq (D' := AA')
      (by rw [hAA.image_left, hAA'.image_left, hX.image_left, hY.image_left, hcomm])),
    hiso nAB (IsIsotopic.of_image_eq (D' := AB')
      (by rw [hAA.image_right, hAB'.image_left, hX.image_left, hY.image_right, hcomm])),
    hiso nBA (IsIsotopic.of_image_eq (D' := BA')
      (by rw [hBA.image_left, hAA'.image_right, hX.image_right, hY.image_left, hcomm])),
    hiso nBB (IsIsotopic.of_image_eq (D' := BB')
      (by rw [hBA.image_right, hAB'.image_right, hX.image_right, hY.image_right, hcomm])),
    add_add_add_comm]

/-- The two statements proved together by induction on the number of crossings. -/
private lemma value_aux : ∀ (n : ℕ) (D : CurveDiagram S), D.crossingPoints.ncard = n →
    (∀ φ DA DB, IsResolution φ D DA DB → φ 0 ∈ D.crossingPoints → D.value = DA.value + DB.value) ∧
      ∀ D', D.IsIsotopic D' → D.value = D'.value := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  -- a resolution splits the value
  have hres : ∀ D : CurveDiagram S, D.crossingPoints.ncard = n → ∀ φ DA DB,
      IsResolution φ D DA DB → φ 0 ∈ D.crossingPoints → D.value = DA.value + DB.value := by
    intro D hn φ DA DB h h0
    obtain ⟨hA, -⟩ := hS.ncard_resolution h h0
    obtain ⟨ψ, EA, EB, hE, hE0, e⟩ := hS.exists_value_eq_add ⟨_, h0⟩
    rw [e, add_eq_add_of_resolution hS (m := DA.crossingPoints.ncard)
      (fun {X Y} hX hXY => (ih _ (by omega) X rfl).2 Y hXY)
      (fun {X A B χ} hX hχ hχ0 => (ih _ (by omega) X rfl).1 χ A B hχ hχ0) (by omega) h h0 hE hE0]
  -- equal points give equal values
  have himg : ∀ D D' : CurveDiagram S, D.crossingPoints.ncard = n → D.image = D'.image →
      D.value = D'.value := by
    intro D D' hn e
    have hc := crossingPoints_eq_of_image_eq e
    rcases D.crossingPoints.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · have hD := crossingPoints_eq_empty_iff.1 h
      rw [value_of_isCrossingless hD,
        value_of_isCrossingless ((isCrossingless_iff_of_image_eq e).1 hD),
        hD.crossinglessValue_eq e]
    · obtain ⟨φ, DA, DB, h, h0, -⟩ := hS.exists_resolution_at hx univ_mem
      rw [hres D hn φ DA DB h (h0 ▸ hx),
        hres D' (hc ▸ hn) φ DA DB (h.congr_image e) (hc ▸ h0 ▸ hx)]
  refine fun D hn => ⟨hres D hn, fun D' h => ?_⟩
  induction h with
  | refl => rfl
  | symm a b hab ih' => exact (ih' ((hS.ncard_eq_of_isIsotopic hab).trans hn)).symm
  | trans a b c hab _ ih₁ ih₂ =>
    exact (ih₁ hn).trans (ih₂ ((hS.ncard_eq_of_isIsotopic hab).symm.trans hn))
  | rel a b hab =>
    obtain ⟨Φ, hΦ, hend⟩ := hab
    have hcard : ∀ s, (hΦ.stage s).crossingPoints.ncard = n := fun s =>
      (hS.ncard_crossingPoints hΦ s).trans hn
    rw [← himg _ a (hcard 0) hΦ.image_stage_zero]
    refine Eq.trans ?_ (himg (hΦ.stage 1) b (hcard 1) hend)
    rcases n.eq_zero_or_pos with rfl | hpos
    · have h0 : ∀ s, (hΦ.stage s).IsCrossingless := fun s =>
        crossingPoints_eq_empty_iff.1
          ((ncard_eq_zero (finite_crossingPoints _)).1 (hcard s))
      rw [value_of_isCrossingless (h0 0), value_of_isCrossingless (h0 1)]
      refine (hS.crossinglessValue_eq (IsIsotopic.of_image_eq hΦ.image_stage_zero) (h0 0)).2.trans
        (hS.crossinglessValue_eq ?_ (crossingPoints_eq_empty_iff.1
          ((ncard_eq_zero (finite_crossingPoints _)).1 hn))).2
      exact .rel _ _ ⟨Φ, hΦ, rfl⟩
    refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun s => (hΦ.stage s).value)
      (IsLocallyConstant.iff_eventually_eq _ |>.2 fun s₀ => ?_) 0 1
    obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (s := (hΦ.stage s₀).crossingPoints)
      (by rw [hcard]; omega)
    filter_upwards [hS.eventually_resolution hΦ s₀ hx] with s
      ⟨φ, EA, EB, ψ, FA, FB, hφ, hφ0, hψ, hψ0, hA, hB⟩
    obtain ⟨hnA, hnB⟩ := hS.ncard_resolution hφ (hφ0 ▸ hx)
    have := hcard s₀
    rw [hres _ (hcard s) ψ FA FB hψ hψ0, hres _ (hcard s₀) φ EA EB hφ (hφ0 ▸ hx),
      (ih _ (by omega) EA rfl).2 FA hA, (ih _ (by omega) EB rfl).2 FB hB]

/-- **A resolution of a crossing splits the state sum.** -/
theorem value_eq_add (h : IsResolution φ D DA DB) (h0 : φ 0 ∈ D.crossingPoints) :
    D.value = DA.value + DB.value :=
  (value_aux hS _ D rfl).1 φ DA DB h h0

/-- **The state sum is an isotopy invariant.** -/
theorem value_eq_of_isIsotopic (h : D.IsIsotopic D') : D.value = D'.value :=
  (value_aux hS _ D rfl).2 D' h

/-- The state sum depends on the points only. -/
theorem value_eq_of_image_eq (h : D.image = D'.image) : D.value = D'.value :=
  hS.value_eq_of_isIsotopic (IsIsotopic.of_image_eq h)

/-- A crossing has a resolution away from each compact set that does not hold it. -/
lemma exists_resolution_off {C : Set S.carrier} (hC : IsCompact C) {x : S.carrier}
    (hx : x ∈ D.crossingPoints) (hxC : x ∉ C) :
    ∃ φ DA DB, IsResolution φ D DA DB ∧ φ 0 = x ∧ IsCompact (φ '' closedBall 0 2) ∧
      φ '' modelSquare ⊆ φ '' closedBall 0 2 ∧ Disjoint (φ '' closedBall 0 2) C := by
  obtain ⟨φ, DA, DB, h, h0, hr⟩ :=
    hS.exists_resolution_at hx (hC.isClosed.isOpen_compl.mem_nhds hxC)
  exact ⟨φ, DA, DB, h, h0, (isCompact_closedBall _ _).image h.1.1.continuous,
    image_mono modelSquare_subset_closedBall,
    disjoint_compl_left.mono_left ((image_subset_range _ _).trans hr)⟩

end CrossingCalculus

end Canon.MarkedSurface

end
