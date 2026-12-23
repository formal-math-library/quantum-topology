/-
The flips of configurations in convex position.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Covering
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Walls
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Flips in convex position

When no point is in the hull of the others, a circuit has at least two points on each side.  So at
a wall in a plane one quadrilateral exchanges its diagonal, and at one in space either five points
exchange two tetrahedra for three, or four coplanar points exchange the diagonal below one apex,
with all points on its side, or below two apexes on opposite sides.
-/

noncomputable section

open Finset
open scoped Classical

namespace SpineCalculus.Regular

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Finset E} {h γ : E → ℝ}

/-- No point of `A` is in the hull of the others. -/
def IsConvexPosition (A : Finset E) : Prop :=
  ∀ p ∈ A, p ∉ convexHull ℝ ((A : Set E) \ {p})

/-- A bipyramid with apexes `a`, `b` over the triangle `c₀ c₁ c₂`: two tetrahedra against the three
round the segment `ab`, which crosses the triangle inside. -/
def IsTwoThreeFlip (R R' : Finset (Finset E)) : Prop :=
  ∃ (a b c₀ c₁ c₂ : E) (w : E → ℝ) (S : Finset (Finset E)),
    List.Nodup [a, b, c₀, c₁, c₂] ∧ IsDependence {a, b, c₀, c₁, c₂} w ∧
      0 < w a ∧ 0 < w b ∧ w c₀ < 0 ∧ w c₁ < 0 ∧ w c₂ < 0 ∧
      R = S ∪ {{a, c₀, c₁, c₂}, {b, c₀, c₁, c₂}} ∧
      R' = S ∪ {{a, b, c₁, c₂}, {a, b, c₀, c₂}, {a, b, c₀, c₁}} ∧
      Disjoint S {{a, c₀, c₁, c₂}, {b, c₀, c₁, c₂}} ∧
      Disjoint S {{a, b, c₁, c₂}, {a, b, c₀, c₂}, {a, b, c₀, c₁}}

/-- Four coplanar points, the segment `ac` crossing `bd`, under one apex with all of `A` on its
side, or two apexes on opposite sides: the cut along `ac` against the one along `bd`. -/
def IsTwoTwoFlip (A : Finset E) (R R' : Finset (Finset E)) : Prop :=
  ∃ (a b c d : E) (w : E → ℝ) (g : E →ᵃ[ℝ] ℝ) (Q : Finset E) (S : Finset (Finset E)),
    List.Nodup [a, b, c, d] ∧ IsDependence {a, b, c, d} w ∧
      0 < w a ∧ w b < 0 ∧ 0 < w c ∧ w d < 0 ∧
      g a = 0 ∧ g b = 0 ∧ g c = 0 ∧ g d = 0 ∧ Q ⊆ A ∧
      ((∃ q, Q = {q} ∧ 0 < g q ∧ ∀ p ∈ A, 0 ≤ g p) ∨
        ∃ q q', Q = {q, q'} ∧ 0 < g q ∧ g q' < 0) ∧
      R = S ∪ Q.biUnion (fun q => {{a, b, c, q}, {a, c, d, q}}) ∧
      R' = S ∪ Q.biUnion (fun q => {{b, c, d, q}, {a, b, d, q}}) ∧
      Disjoint S (Q.biUnion fun q => {{a, b, c, q}, {a, c, d, q}}) ∧
      Disjoint S (Q.biUnion fun q => {{b, c, d, q}, {a, b, d, q}})

/-- The exchange of the diagonal `ac` of a quadrilateral for `bd`. -/
def IsDiagonalFlip (R R' : Finset (Finset E)) : Prop :=
  ∃ (a b c d : E) (w : E → ℝ) (S : Finset (Finset E)),
    List.Nodup [a, b, c, d] ∧ IsDependence {a, b, c, d} w ∧
      0 < w a ∧ w b < 0 ∧ 0 < w c ∧ w d < 0 ∧
      R = S ∪ {{a, b, c}, {a, c, d}} ∧ R' = S ∪ {{b, c, d}, {a, b, d}} ∧
      Disjoint S {{a, b, c}, {a, c, d}} ∧ Disjoint S {{b, c, d}, {a, b, d}}

/-- A dependence on a set in convex position is non-zero on at least two points of each sign. -/
theorem IsConvexPosition.two_le_card_pos (hA : IsConvexPosition A) (hγ : IsDependence A γ)
    (hne : γ ≠ 0) : 2 ≤ #(A.filter fun p => 0 < γ p) := by
  have hex : ∃ p ∈ A, 0 < γ p := by
    by_contra hle
    push Not at hle
    refine hne (funext fun p => ?_)
    by_cases hp : p ∈ A
    · exact (sum_eq_zero_iff_of_nonpos hle).1 hγ.2.1 p hp
    · exact hγ.1 p hp
  by_contra hcard
  obtain ⟨z, hz, hzpos⟩ := hex
  have huniq : ∀ q ∈ A, q ≠ z → γ q ≤ 0 := fun q hq hqz => by
    by_contra hpos
    exact hqz (card_le_one.1 (show #(A.filter fun p => 0 < γ p) ≤ 1 by omega) q
      (mem_filter.2 ⟨hq, not_le.1 hpos⟩) z (mem_filter.2 ⟨hz, hzpos⟩))
  have h1 := hγ.2.1
  have h2 := hγ.2.2
  rw [← add_sum_erase _ _ hz] at h1 h2
  refine hA z hz ?_
  rw [← coe_erase, Finset.mem_convexHull']
  refine ⟨fun q => -(γ z)⁻¹ * γ q, fun q hq => mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.2 (inv_nonneg.2 hzpos.le))
    (huniq q (mem_of_mem_erase hq) (ne_of_mem_erase hq)), ?_, ?_⟩
  · rw [← mul_sum, eq_neg_of_add_eq_zero_right h1]
    field_simp
  · simp only [mul_smul]
    rw [← smul_sum, eq_neg_of_add_eq_zero_right h2, smul_neg, smul_smul]
    simp [hzpos.ne']

/-- The negative of a dependence is a dependence. -/
theorem IsDependence.neg {s : Finset E} {w : E → ℝ} (hw : IsDependence s w) :
    IsDependence s (-w) := by
  simpa using hw.smul_sub_smul hw (-1) 0

/-- A wall is a wall for the negative dependence. -/
theorem IsWall.neg (hw : IsWall A h γ) : IsWall A h (-γ) := by
  refine ⟨neg_ne_zero.2 hw.ne_zero, hw.dependence.neg, ?_, fun C hC hd => ?_⟩
  · simpa [pairing] using hw.pairing_eq
  · exact ⟨(hw.cell C hC hd).1.neg, fun z hz =>
      (hw.cell C hC hd).2 z (by simpa using hz)⟩

/-- The facets that are no simplices. -/
def cells (A : Finset E) (h : E → ℝ) : Finset (Finset E) :=
  A.powerset.filter fun C => IsFacet A h C ∧ ¬AffineIndependent ℝ ((↑) : C → E)

/-- The facets that are no simplices. -/
theorem mem_cells {C : Finset E} :
    C ∈ cells A h ↔ IsFacet A h C ∧ ¬AffineIndependent ℝ ((↑) : C → E) := by
  simpa [cells] using fun hC _ => hC.subset

/-- A side of a wall: the old simplices and the cells without one positive point. -/
theorem wallSide_eq (hw : IsWall A h γ) : wallSide A h γ = simplices A h ∪
    (cells A h).biUnion fun C => (C.filter fun z => 0 < γ z).image fun z => C.erase z := by
  ext G
  simp only [mem_wallSide, mem_union, mem_biUnion, mem_cells, mem_image, mem_filter]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨C, z, hC, hd, hz, rfl⟩
    refine ⟨C, ⟨hC, hd⟩, z, ⟨?_, hz⟩, rfl⟩
    by_contra hzC
    exact hz.ne' ((hw.cell C hC hd).1.1 z hzC)
  · rintro ⟨C, ⟨hC, hd⟩, z, ⟨-, hz⟩, rfl⟩
    exact ⟨C, z, hC, hd, hz, rfl⟩

/-- No set of the exchanged ones is a simplex of the wall. -/
theorem IsWall.disjoint_simplices (hw : IsWall A h γ) (p : E → Prop) [DecidablePred p]
    (hp : ∀ z, p z → γ z ≠ 0) : Disjoint (simplices A h)
      ((cells A h).biUnion fun C => (C.filter p).image fun z => C.erase z) := by
  refine disjoint_right.2 fun G hG hS => ?_
  simp only [mem_biUnion, mem_image, mem_filter] at hG
  obtain ⟨C, hC, z, ⟨hzC, hz⟩, rfl⟩ := hG
  rw [mem_cells] at hC
  obtain ⟨hF, -⟩ := mem_simplices.1 hS
  have e := hF.eq_of_span hC.1 Subset.rfl (erase_subset _ _)
    ((hw.cell C hC.1 hC.2).2 z (hp z hz)).span
  exact notMem_erase z C (by rw [e]; exact hzC)

/-- The support of a wall's dependence lies in every cell, which has one point more than a
basis. -/
theorem IsWall.cell_spec (hw : IsWall A h γ) {n : ℕ} (hn : ∀ G, IsBasisIn A G → G.card = n)
    {C : Finset E} (hC : C ∈ cells A h) :
    (A.filter fun p => 0 < γ p) ∪ (A.filter fun p => γ p < 0) ⊆ C ∧ C.card = n + 1 := by
  rw [mem_cells] at hC
  obtain ⟨hdep, hbase⟩ := hw.cell C hC.1 hC.2
  have hmem : ∀ z, γ z ≠ 0 → z ∈ C := fun z hz => by
    by_contra hzC
    exact hz (hdep.1 z hzC)
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hw.ne_zero
  refine ⟨fun p hp => ?_, ?_⟩
  · rcases mem_union.1 hp with hp | hp
    · exact hmem p (mem_filter.1 hp).2.ne'
    · exact hmem p (mem_filter.1 hp).2.ne
  · have := hn _ (hbase z hz)
    have := card_erase_add_one (hmem z hz)
    omega

/-- The exchanged sets at a wall with a single cell. -/
theorem wallSide_eq_of_cells_eq (hw : IsWall A h γ) {C P : Finset E} (hC : cells A h = {C})
    (hP : (C.filter fun z => 0 < γ z) = P) :
    wallSide A h γ = simplices A h ∪ P.image (fun z => C.erase z) ∧
      Disjoint (simplices A h) (P.image fun z => C.erase z) := by
  have h1 := wallSide_eq hw
  have h2 := hw.disjoint_simplices (fun z => 0 < γ z) fun z hz => hz.ne'
  rw [hC, singleton_biUnion, hP] at h1 h2
  exact ⟨h1, h2⟩

/-- A wall without cells has equal sides. -/
theorem IsWall.eq_of_cells_eq_empty (hw : IsWall A h γ) (hC : cells A h = ∅) :
    wallSide A h γ = wallSide A h (-γ) := by
  simp [wallSide_eq hw, wallSide_eq hw.neg, hC]

/-- **A step in a plane is a diagonal flip.** -/
theorem IsRegularStep.eq_or_diagonalFlip (hA : IsConvexPosition A)
    (hn : ∀ G, IsBasisIn A G → G.card = 3) {R R' : Finset (Finset E)} (hs : IsRegularStep A R R') :
    R = R' ∨ IsDiagonalFlip R R' := by
  obtain ⟨⟨h, γ, hw, rfl, rfl⟩, -, -⟩ := hs
  rcases (cells A h).eq_empty_or_nonempty with hK | ⟨C, hC⟩
  · exact Or.inl (hw.eq_of_cells_eq_empty hK)
  have hP2 := hA.two_le_card_pos hw.dependence hw.ne_zero
  have hN2 := hA.two_le_card_pos hw.dependence.neg (neg_ne_zero.2 hw.ne_zero)
  simp only [Pi.neg_apply, neg_pos] at hN2
  set P := A.filter fun p => 0 < γ p with hPdef
  set N := A.filter fun p => γ p < 0 with hNdef
  have hdisj : Disjoint P N := disjoint_filter.2 fun p _ h1 => h1.le.not_gt
  obtain ⟨hsub, hcard⟩ := hw.cell_spec hn hC
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at hle
  have hCeq : C = P ∪ N :=
    (eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdisj]; omega)).symm
  have hK : cells A h = {C} := eq_singleton_iff_unique_mem.2 ⟨hC, fun D hD => by
    obtain ⟨hsubD, hcardD⟩ := hw.cell_spec hn hD
    exact hCeq ▸ (eq_of_subset_of_card_le hsubD
      (by rw [card_union_of_disjoint hdisj]; omega)).symm⟩
  have hCA : C ⊆ A := (mem_cells.1 hC).1.subset
  have hfilt : ∀ (p : E → Prop) [DecidablePred p], (∀ z, p z → z ∈ A → z ∈ C) →
      C.filter p = A.filter p := fun p _ hp => by
    ext z
    simp only [mem_filter]
    exact ⟨fun h => ⟨hCA h.1, h.2⟩, fun h => ⟨hp z h.2 h.1, h.2⟩⟩
  obtain ⟨e₁, d₁⟩ := wallSide_eq_of_cells_eq hw hK
    (hfilt (fun z => 0 < γ z) fun z hz hzA => hsub (mem_union_left _ (mem_filter.2 ⟨hzA, hz⟩)))
  obtain ⟨e₂, d₂⟩ := wallSide_eq_of_cells_eq hw.neg hK
    (hfilt (fun z => 0 < (-γ) z) fun z hz hzA =>
      hsub (mem_union_right _ (mem_filter.2 ⟨hzA, neg_pos.1 hz⟩)))
  simp only [Pi.neg_apply, neg_pos, ← hNdef, ← hPdef] at e₁ d₁ e₂ d₂
  obtain ⟨b, d, hbd, hPeq⟩ := card_eq_two.1 (show P.card = 2 by omega)
  obtain ⟨a, c, hac, hNeq⟩ := card_eq_two.1 (show N.card = 2 by omega)
  have hb : 0 < γ b ∧ 0 < γ d := ⟨(mem_filter.1 (show b ∈ P by simp [hPeq])).2,
    (mem_filter.1 (show d ∈ P by simp [hPeq])).2⟩
  have ha : γ a < 0 ∧ γ c < 0 := ⟨(mem_filter.1 (show a ∈ N by simp [hNeq])).2,
    (mem_filter.1 (show c ∈ N by simp [hNeq])).2⟩
  have hab : a ≠ b := fun e => by rw [e] at ha; linarith
  have had : a ≠ d := fun e => by rw [e] at ha; linarith
  have hcb : c ≠ b := fun e => by rw [e] at ha; linarith
  have hcd : c ≠ d := fun e => by rw [e] at ha; linarith
  have hC4 : C = {a, b, c, d} := by
    rw [hCeq, hPeq, hNeq]; ext; simp; tauto
  rw [hPeq, image_insert, image_singleton, hC4] at e₁ d₁
  rw [hNeq, image_insert, image_singleton, hC4] at e₂ d₂
  have x₁ : ({a, b, c, d} : Finset E).erase b = {a, c, d} := by ext; simp; grind
  have x₂ : ({a, b, c, d} : Finset E).erase d = {a, b, c} := by ext; simp; grind
  have x₃ : ({a, b, c, d} : Finset E).erase a = {b, c, d} := by ext; simp; grind
  have x₄ : ({a, b, c, d} : Finset E).erase c = {a, b, d} := by ext; simp; grind
  rw [x₁, x₂, pair_comm] at e₁ d₁
  rw [x₃, x₄] at e₂ d₂
  refine Or.inr ⟨a, b, c, d, -γ, simplices A h, by simp [hab, hac, had, hcb.symm, hbd, hcd],
    hC4 ▸ (hw.cell C (mem_cells.1 hC).1 (mem_cells.1 hC).2).1.neg,
    neg_pos.2 ha.1, neg_neg_iff_pos.2 hb.1, neg_pos.2 ha.2, neg_neg_iff_pos.2 hb.2,
    e₁, e₂, d₁, d₂⟩

/-- At a wall with two positive and three negative points, two tetrahedra are exchanged for
three. -/
theorem IsWall.isTwoThreeFlip (hw : IsWall A h γ) (hn : ∀ G, IsBasisIn A G → G.card = 4)
    {C : Finset E} (hC : C ∈ cells A h) (h2 : #(A.filter fun p => 0 < γ p) = 2)
    (h3 : #(A.filter fun p => γ p < 0) = 3) :
    IsTwoThreeFlip (wallSide A h γ) (wallSide A h (-γ)) := by
  set P := A.filter fun p => 0 < γ p with hPdef
  set N := A.filter fun p => γ p < 0 with hNdef
  have hdisj : Disjoint P N := disjoint_filter.2 fun p _ h1 => h1.le.not_gt
  have hall : ∀ D ∈ cells A h, D = P ∪ N := fun D hD => by
    obtain ⟨hsubD, hcardD⟩ := hw.cell_spec hn hD
    exact (eq_of_subset_of_card_le hsubD
      (by rw [card_union_of_disjoint hdisj]; omega)).symm
  have hK : cells A h = {C} :=
    eq_singleton_iff_unique_mem.2 ⟨hC, fun D hD => (hall D hD).trans (hall C hC).symm⟩
  have hCeq := hall C hC
  obtain ⟨e₁, d₁⟩ := wallSide_eq_of_cells_eq hw hK (P := P) (by
    rw [hCeq]; ext z; simp [hPdef, hNdef]; grind)
  obtain ⟨e₂, d₂⟩ := wallSide_eq_of_cells_eq hw.neg hK (P := N) (by
    rw [hCeq]; ext z; simp [hPdef, hNdef]; grind)
  obtain ⟨b, a, hba, hPeq⟩ := card_eq_two.1 h2
  obtain ⟨c₀, c₁, c₂, h01, h02, h12, hNeq⟩ := card_eq_three.1 h3
  have hpos : ∀ p ∈ P, 0 < γ p := fun p hp => (mem_filter.1 hp).2
  have hneg : ∀ p ∈ N, γ p < 0 := fun p hp => (mem_filter.1 hp).2
  simp only [hPeq, hNeq, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hpos hneg
  have hC5 : C = {a, b, c₀, c₁, c₂} := by rw [hCeq, hPeq, hNeq]; ext; simp; tauto
  have hnd : List.Nodup [a, b, c₀, c₁, c₂] := by
    have := hdisj
    rw [hPeq, hNeq] at this
    simp [hba.symm, h01, h02, h12] at this ⊢
    grind
  have hne := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
  have x₁ : ({a, b, c₀, c₁, c₂} : Finset E).erase b = {a, c₀, c₁, c₂} := by ext; simp; grind
  have x₂ : ({a, b, c₀, c₁, c₂} : Finset E).erase a = {b, c₀, c₁, c₂} := by ext; simp; grind
  have y₀ : ({a, b, c₀, c₁, c₂} : Finset E).erase c₀ = {a, b, c₁, c₂} := by ext; simp; grind
  have y₁ : ({a, b, c₀, c₁, c₂} : Finset E).erase c₁ = {a, b, c₀, c₂} := by ext; simp; grind
  have y₂ : ({a, b, c₀, c₁, c₂} : Finset E).erase c₂ = {a, b, c₀, c₁} := by ext; simp; grind
  rw [hPeq, hC5, image_insert, image_singleton, x₁, x₂] at e₁ d₁
  rw [hNeq, hC5, image_insert, image_insert, image_singleton, y₀, y₁, y₂] at e₂ d₂
  exact ⟨a, b, c₀, c₁, c₂, γ, simplices A h, hnd,
    hC5 ▸ (hw.cell C (mem_cells.1 hC).1 (mem_cells.1 hC).2).1,
    hpos.2, hpos.1, hneg.1, hneg.2.1, hneg.2.2, e₁, e₂, d₁, d₂⟩

/-- The non-simplices at a wall on four points are those points with apexes off their plane: one
apex with all points on its side, or one on each side. -/
theorem IsWall.exists_apexes (hw : IsWall A h γ) (hn : ∀ G, IsBasisIn A G → G.card = 4)
    {C : Finset E} (hC : C ∈ cells A h) {a b c d : E}
    (hPeq : (A.filter fun p => 0 < γ p) = {b, d}) (hbd : b ≠ d)
    (hNeq : (A.filter fun p => γ p < 0) = {a, c}) (hac : a ≠ c) :
    ∃ (g : E →ᵃ[ℝ] ℝ) (Q : Finset E), (∀ p ∈ ({a, b, c, d} : Finset E), g p = 0) ∧ Q ⊆ A ∧
      (∀ q ∈ Q, q ∉ ({a, b, c, d} : Finset E)) ∧
      cells A h = Q.image (fun q => insert q {a, b, c, d}) ∧
      ((∃ q, Q = {q} ∧ 0 < g q ∧ ∀ p ∈ A, 0 ≤ g p) ∨
        ∃ q q', Q = {q, q'} ∧ 0 < g q ∧ g q' < 0) := by
  have hb : 0 < γ b ∧ 0 < γ d :=
    ⟨(mem_filter.1 (show b ∈ A.filter fun p => 0 < γ p by simp [hPeq])).2,
      (mem_filter.1 (show d ∈ A.filter fun p => 0 < γ p by simp [hPeq])).2⟩
  have ha : γ a < 0 ∧ γ c < 0 :=
    ⟨(mem_filter.1 (show a ∈ A.filter fun p => γ p < 0 by simp [hNeq])).2,
      (mem_filter.1 (show c ∈ A.filter fun p => γ p < 0 by simp [hNeq])).2⟩
  set P := A.filter fun p => 0 < γ p with hPdef
  set N := A.filter fun p => γ p < 0 with hNdef
  have hab : a ≠ b := fun e => by rw [e] at ha; linarith
  have had : a ≠ d := fun e => by rw [e] at ha; linarith
  have hcb : c ≠ b := fun e => by rw [e] at ha; linarith
  have hcd : c ≠ d := fun e => by rw [e] at ha; linarith
  have hsupp : ∀ z, γ z ≠ 0 → z ∈ ({a, b, c, d} : Finset E) := fun z hz => by
    have hzA : z ∈ A := by by_contra hzA; exact hz (hw.dependence.1 z hzA)
    rcases hz.lt_or_gt with h' | h'
    · have : z ∈ N := mem_filter.2 ⟨hzA, h'⟩
      simp [hNeq] at this; simp; tauto
    · have : z ∈ P := mem_filter.2 ⟨hzA, h'⟩
      simp [hPeq] at this; simp; tauto
  have hZA : ({a, b, c, d} : Finset E) ⊆ A := fun z hz => by
    simp only [mem_insert, mem_singleton] at hz
    by_contra hzA
    have := hw.dependence.1 z hzA
    rcases hz with rfl | rfl | rfl | rfl <;> linarith
  have hdep : IsDependence {a, b, c, d} γ :=
    hw.dependence.restrict hZA fun z _ hzZ => not_not.1 fun hz => hzZ (hsupp z hz)
  have hZcard : #({a, b, c, d} : Finset E) = 4 := by
    simp [hab, hac, had, hcb.symm, hbd, hcd]
  have hZsub : ∀ D ∈ cells A h, ({a, b, c, d} : Finset E) ⊆ D ∧ D.card = 5 := fun D hD => by
    obtain ⟨h1, h2⟩ := hw.cell_spec hn hD
    refine ⟨fun z hz => h1 ?_, h2⟩
    simp only [← hPdef, ← hNdef, hPeq, hNeq, mem_union, mem_insert, mem_singleton] at hz ⊢
    tauto
  obtain ⟨hZC, hC5⟩ := hZsub C hC
  obtain ⟨q₀, hq₀C, hq₀Z⟩ : ∃ q ∈ C, q ∉ ({a, b, c, d} : Finset E) := by
    by_contra hne
    push Not at hne
    have := card_le_card hne
    omega
  have hG₀ := (hw.cell C (mem_cells.1 hC).1 (mem_cells.1 hC).2).2 a ha.1.ne
  set g := coord (C.erase a) q₀ with hgdef
  have hg : ∀ {p}, p ∈ C.erase a → coord (C.erase a) q₀ p = if p = q₀ then 1 else 0 :=
    fun hp => coord_apply hG₀.indep hp
  have hgZ : ∀ p ∈ ({a, b, c, d} : Finset E), g p = 0 := fun p hp => by
    have hoff : ∀ r ∈ ({a, b, c, d} : Finset E), r ≠ a → g r = 0 := fun r hr hra => by
      rw [hgdef, hg (mem_erase.2 ⟨hra, hZC hr⟩), if_neg (ne_of_mem_of_not_mem hr hq₀Z)]
    by_cases hpa : p = a
    · subst hpa
      have e := hdep.sum_mul_affine g
      rw [sum_eq_single p (fun r hr hrp => by rw [hoff r hr hrp, mul_zero]) (by simp)] at e
      exact (mul_eq_zero.1 e).resolve_left ha.1.ne
    · exact hoff p hp hpa
  have hq₀a : q₀ ≠ a := fun e => hq₀Z (by simp [e])
  have hgq₀ : g q₀ = 1 := by rw [hgdef, hg (mem_erase.2 ⟨hq₀a, hq₀C⟩), if_pos rfl]
  have hCZ : C = insert q₀ {a, b, c, d} :=
    (eq_of_subset_of_card_le (insert_subset hq₀C hZC)
      (by rw [card_insert_of_notMem hq₀Z]; omega)).symm
  have hspan : ∀ q ∈ A, g q ≠ 0 → affineSpan ℝ ((insert q {a, b, c, d} : Finset E) : Set E) =
      affineSpan ℝ (A : Set E) := by
    intro q hq hgq
    refine le_antisymm (affineSpan_mono ℝ (coe_subset.2 (insert_subset hq hZA)))
      (hG₀.span.ge.trans (affineSpan_le.2 fun r hr => ?_))
    have hr' := mem_of_mem_erase (mem_coe.1 hr)
    rw [hCZ, mem_insert] at hr'
    rcases hr' with rfl | hrZ
    · by_cases hqr : q = r
      · subst hqr; exact subset_affineSpan ℝ _ (by simp)
      have hqG : q ∉ C.erase a := fun hqG => hgq (by rw [hgdef, hg hqG, if_neg hqr])
      obtain ⟨hv, hvq⟩ := hG₀.basisDependence_spec hq hqG
      have e := hv.sum_mul_affine g
      rw [sum_insert hqG, hvq, one_mul, sum_eq_single r ?_ (fun hn => absurd (mem_coe.1 hr) hn),
        hgq₀, mul_one] at e
      · have hvr : basisDependence (C.erase a) q r ≠ 0 := fun e' => hgq (by
          rw [e', add_zero] at e; exact e)
        refine affineSpan_mono ℝ (coe_subset.2 fun s hs => ?_) (hv.mem_affineSpan_erase hvr)
        simp only [mem_erase, mem_insert, hCZ] at hs ⊢
        tauto
      · intro s hs hsr
        have hs' := mem_of_mem_erase hs
        rw [hCZ, mem_insert] at hs'
        rw [hgZ s (hs'.resolve_left hsr), mul_zero]
    · exact subset_affineSpan ℝ _ (mem_coe.2 (mem_insert_of_mem hrZ))
  set Q := A.filter fun q => q ∉ ({a, b, c, d} : Finset E) ∧ insert q {a, b, c, d} ∈ cells A h
    with hQdef
  have hcellsQ : cells A h = Q.image fun q => insert q {a, b, c, d} := by
    ext D
    simp only [hQdef, mem_image, mem_filter]
    refine ⟨fun hD => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hZsub D hD
      obtain ⟨q, hqD, hqZ⟩ : ∃ q ∈ D, q ∉ ({a, b, c, d} : Finset E) := by
        by_contra hne
        push Not at hne
        have := card_le_card hne
        omega
      have he : insert q {a, b, c, d} = D := eq_of_subset_of_card_le (insert_subset hqD h1)
        (by rw [card_insert_of_notMem hqZ]; omega)
      exact ⟨q, ⟨(mem_cells.1 hD).1.subset hqD, hqZ, he.symm ▸ hD⟩, he⟩
    · rintro ⟨q, ⟨-, -, hq⟩, rfl⟩
      exact hq
  have hq₀Q : q₀ ∈ Q := mem_filter.2 ⟨(mem_cells.1 hC).1.subset hq₀C, hq₀Z, hCZ ▸ hC⟩
  have hgQ : ∀ q ∈ Q, g q ≠ 0 := fun q hq hgq => by
    obtain ⟨hqA, -, hqK⟩ := mem_filter.1 hq
    have hmem : q₀ ∈ affineSpan ℝ ((insert q {a, b, c, d} : Finset E) : Set E) :=
      (mem_cells.1 hqK).1.span.symm ▸
        subset_affineSpan ℝ _ (mem_coe.2 ((mem_cells.1 hC).1.subset hq₀C))
    have := eqOn_affineSpan (g := AffineMap.const ℝ E (0 : ℝ)) (f := g) (fun r hr => ?_) hmem
    · simp [hgq₀] at this
    · rcases mem_insert.1 (mem_coe.1 hr) with rfl | hr
      · simpa using hgq
      · simpa using hgZ r hr
  have huniq : ∀ g' : E →ᵃ[ℝ] ℝ, (∀ r ∈ ({a, b, c, d} : Finset E), g' r = 0) →
      (∀ r ∈ A, g' r ≠ 0 → affineSpan ℝ ((insert r {a, b, c, d} : Finset E) : Set E) =
        affineSpan ℝ (A : Set E)) →
      ∀ q ∈ Q, ∀ q' ∈ Q, g' q < 0 → g' q' < 0 → q = q' := by
    intro g' hg' hs' q hq q' hq' h1 h2
    have e := (mem_cells.1 (mem_filter.1 hq).2.2).1.eq_of_same_side
      (mem_cells.1 (mem_filter.1 hq').2.2).1 (subset_insert _ _) (subset_insert _ _) hg' hs'
      (mem_insert_self _ _) (mem_insert_self _ _) h1 h2
    exact ((mem_insert.1 (e ▸ mem_insert_self q _)).resolve_right (mem_filter.1 hq).2.1)
  have hnegside : ∀ q ∈ Q, ∀ q' ∈ Q, g q < 0 → g q' < 0 → q = q' := huniq g hgZ hspan
  have hposside : ∀ q ∈ Q, ∀ q' ∈ Q, 0 < g q → 0 < g q' → q = q' := fun q hq q' hq' h1 h2 =>
    huniq (-g) (fun r hr => by simp [hgZ r hr]) (fun r hr h => hspan r hr (by simpa using h))
      q hq q' hq' (by simpa using h1) (by simpa using h2)
  have hcaseQ : (∃ q, Q = {q} ∧ 0 < g q ∧ ∀ p ∈ A, 0 ≤ g p) ∨
      ∃ q q', Q = {q, q'} ∧ 0 < g q ∧ g q' < 0 := by
    have hg1 : 0 < g q₀ := by simp [hgq₀]
    by_cases hneg : ∃ p ∈ A, g p < 0
    · obtain ⟨D, hD, hZD, q', hq'D, hgq'⟩ :=
        (mem_cells.1 hC).1.exists_neighbour hZC hgZ hspan hneg
      have hDc : D ∈ cells A h := mem_cells.2 ⟨hD, fun hi => hw.ne_zero
        (affineIndependent_iff_dependence.1 hi γ (hdep.mono hZD))⟩
      rw [hcellsQ, mem_image] at hDc
      obtain ⟨r, hr, rfl⟩ := hDc
      obtain rfl : q' = r := (mem_insert.1 hq'D).resolve_right fun h' =>
        hgq'.ne (hgZ q' h')
      refine Or.inr ⟨q₀, q', ?_, hg1, hgq'⟩
      refine subset_antisymm (fun s hs => ?_) (by simp [insert_subset_iff, hq₀Q, hr])
      rcases (hgQ s hs).lt_or_gt with h' | h'
      · simp [hnegside s hs q' hr h' hgq']
      · simp [hposside s hs q₀ hq₀Q h' hg1]
    · push Not at hneg
      refine Or.inl ⟨q₀, eq_singleton_iff_unique_mem.2 ⟨hq₀Q, fun s hs => ?_⟩, hg1, hneg⟩
      exact hposside s hs q₀ hq₀Q
        (lt_of_le_of_ne (hneg s (mem_filter.1 hs).1) (hgQ s hs).symm) hg1
  exact ⟨g, Q, hgZ, filter_subset _ _, fun q hq => (mem_filter.1 hq).2.1, hcellsQ, hcaseQ⟩

/-- At a wall with two positive points `b`, `d` and two negative points `a`, `c`, the diagonals
of a plane quadrilateral are exchanged below one or two apexes. -/
theorem IsWall.isTwoTwoFlip (hw : IsWall A h γ) (hn : ∀ G, IsBasisIn A G → G.card = 4)
    {C : Finset E} (hC : C ∈ cells A h) {a b c d : E}
    (hPeq : (A.filter fun p => 0 < γ p) = {b, d}) (hbd : b ≠ d)
    (hNeq : (A.filter fun p => γ p < 0) = {a, c}) (hac : a ≠ c) :
    IsTwoTwoFlip A (wallSide A h γ) (wallSide A h (-γ)) := by
  have hb : 0 < γ b ∧ 0 < γ d :=
    ⟨(mem_filter.1 (show b ∈ A.filter fun p => 0 < γ p by simp [hPeq])).2,
      (mem_filter.1 (show d ∈ A.filter fun p => 0 < γ p by simp [hPeq])).2⟩
  have ha : γ a < 0 ∧ γ c < 0 :=
    ⟨(mem_filter.1 (show a ∈ A.filter fun p => γ p < 0 by simp [hNeq])).2,
      (mem_filter.1 (show c ∈ A.filter fun p => γ p < 0 by simp [hNeq])).2⟩
  have hab : a ≠ b := fun e => by rw [e] at ha; linarith
  have had : a ≠ d := fun e => by rw [e] at ha; linarith
  have hcb : c ≠ b := fun e => by rw [e] at ha; linarith
  have hcd : c ≠ d := fun e => by rw [e] at ha; linarith
  obtain ⟨g, Q, hgZ, hQA, hQZ, hcellsQ, hcaseQ⟩ := hw.exists_apexes hn hC hPeq hbd hNeq hac
  have hcA : ∀ q ∈ Q, insert q {a, b, c, d} ⊆ A := fun q hq =>
    (mem_cells.1 (hcellsQ.symm ▸ mem_image_of_mem _ hq)).1.subset
  have hside : ∀ q ∈ Q, ((insert q {a, b, c, d} : Finset E).filter fun z => 0 < γ z) = {b, d} ∧
      ((insert q {a, b, c, d} : Finset E).filter fun z => 0 < (-γ) z) = {a, c} := fun q hq => by
    constructor <;> refine subset_antisymm (fun z hz => ?_) ?_
    · rw [← hPeq]
      exact mem_filter.2 ⟨hcA q hq (mem_filter.1 hz).1, (mem_filter.1 hz).2⟩
    · simp [insert_subset_iff, hb.1, hb.2]
    · rw [← hNeq]
      exact mem_filter.2 ⟨hcA q hq (mem_filter.1 hz).1, neg_pos.1 (mem_filter.1 hz).2⟩
    · simp [insert_subset_iff, ha.1, ha.2]
  have hsuppdep : IsDependence {a, b, c, d} γ := by
    refine hw.dependence.restrict (fun z hz => ?_) fun z hzA hz => ?_
    · simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;>
        exact not_not.1 fun hzA => by linarith [hw.dependence.1 _ hzA]
    · rcases lt_trichotomy (γ z) 0 with h' | h' | h'
      · have : z ∈ A.filter fun p => γ p < 0 := mem_filter.2 ⟨hzA, h'⟩
        rw [hNeq] at this
        simp only [mem_insert, mem_singleton] at this hz
        tauto
      · exact h'
      · have : z ∈ A.filter fun p => 0 < γ p := mem_filter.2 ⟨hzA, h'⟩
        rw [hPeq] at this
        simp only [mem_insert, mem_singleton] at this hz
        tauto
  have e₁ := wallSide_eq hw
  have d₁ := hw.disjoint_simplices (fun z => 0 < γ z) fun z hz => hz.ne'
  have e₂ := wallSide_eq hw.neg
  have d₂ := hw.neg.disjoint_simplices (fun z => 0 < (-γ) z) fun z hz => hz.ne'
  rw [hcellsQ, image_biUnion] at e₁ d₁ e₂ d₂
  have z₁ : (Q.biUnion fun q => ((insert q {a, b, c, d} : Finset E).filter fun z => 0 < γ z).image
      fun z => (insert q {a, b, c, d} : Finset E).erase z) =
      Q.biUnion fun q => {{a, b, c, q}, {a, c, d, q}} := by
    refine biUnion_congr rfl fun q hq => ?_
    rw [(hside q hq).1, image_insert, image_singleton, pair_comm]
    have hqZ := hQZ q hq
    simp only [mem_insert, mem_singleton, not_or] at hqZ
    congr 1
    · ext; simp; grind
    · congr 1; ext; simp; grind
  have z₂ : (Q.biUnion fun q =>
      ((insert q {a, b, c, d} : Finset E).filter fun z => 0 < (-γ) z).image
        fun z => (insert q {a, b, c, d} : Finset E).erase z) =
      Q.biUnion fun q => {{b, c, d, q}, {a, b, d, q}} := by
    refine biUnion_congr rfl fun q hq => ?_
    rw [(hside q hq).2, image_insert, image_singleton]
    have hqZ := hQZ q hq
    simp only [mem_insert, mem_singleton, not_or] at hqZ
    congr 1
    · ext; simp; grind
    · congr 1; ext; simp; grind
  rw [z₁] at e₁ d₁
  rw [z₂] at e₂ d₂
  exact ⟨a, b, c, d, -γ, g, Q, simplices A h,
    by simp [hab, hac, had, hcb.symm, hbd, hcd], hsuppdep.neg,
    neg_pos.2 ha.1, neg_neg_iff_pos.2 hb.1, neg_pos.2 ha.2, neg_neg_iff_pos.2 hb.2,
    hgZ a (by simp), hgZ b (by simp), hgZ c (by simp), hgZ d (by simp),
    hQA, hcaseQ, e₁, e₂, d₁, d₂⟩

/-- **A step in space is a flip between two and three tetrahedra or a flip of two
diagonals.** -/
theorem IsRegularStep.eq_or_flip (hA : IsConvexPosition A)
    (hn : ∀ G, IsBasisIn A G → G.card = 4) {R R' : Finset (Finset E)} (hs : IsRegularStep A R R') :
    R = R' ∨ IsTwoThreeFlip R R' ∨ IsTwoThreeFlip R' R ∨ IsTwoTwoFlip A R R' := by
  obtain ⟨⟨h, γ, hw, rfl, rfl⟩, -, -⟩ := hs
  rcases (cells A h).eq_empty_or_nonempty with hK | ⟨C, hC⟩
  · exact Or.inl (hw.eq_of_cells_eq_empty hK)
  have hP2 := hA.two_le_card_pos hw.dependence hw.ne_zero
  have hN2 := hA.two_le_card_pos hw.dependence.neg (neg_ne_zero.2 hw.ne_zero)
  simp only [Pi.neg_apply, neg_pos] at hN2
  set P := A.filter fun p => 0 < γ p with hPdef
  set N := A.filter fun p => γ p < 0 with hNdef
  have hdisj : Disjoint P N := disjoint_filter.2 fun p _ h1 => h1.le.not_gt
  obtain ⟨hsub, hcard⟩ := hw.cell_spec hn hC
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at hle
  by_cases h23 : P.card = 2 ∧ N.card = 3
  · exact Or.inr (Or.inl (hw.isTwoThreeFlip hn hC h23.1 h23.2))
  by_cases h32 : N.card = 2 ∧ P.card = 3
  · refine Or.inr (Or.inr (Or.inl ?_))
    simpa using hw.neg.isTwoThreeFlip hn hC (by simpa [hNdef] using h32.1)
      (by simpa [hPdef] using h32.2)
  obtain ⟨b, d, hbd, hPeq⟩ := card_eq_two.1 (show P.card = 2 by omega)
  obtain ⟨a, c, hac, hNeq⟩ := card_eq_two.1 (show N.card = 2 by omega)
  exact Or.inr (Or.inr (Or.inr (hw.isTwoTwoFlip hn hC hPeq hbd hNeq hac)))

end SpineCalculus.Regular

end
