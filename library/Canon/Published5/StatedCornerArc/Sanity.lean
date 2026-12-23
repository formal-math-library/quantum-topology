import Canon.Published5.StatedCornerArc
import Canon.Skein.ReducedStated.Sanity
import Canon.Lemmas.Skein.BadArcEmbedding
import Canon.Lemmas.Skein.ThreeEdgesCorner

namespace Published5.StatedCornerArcSanity

open Skein Set PuncturedHalfPlane
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {i j : ℤˣ}

/-- The bad arcs are the stated corner arcs with the states `-` and `+`. -/
theorem isBadArc_iff (T : StatedSurfaceTangle I S) :
    T.IsBadArc o ↔ IsStatedCornerArc o (-1) 1 T :=
  Iff.rfl

/-- A corner arc in standard position is a stated corner arc, with the same states. -/
theorem isStatedCornerArc_of_isCornerArc {T : StatedSurfaceTangle I S} (h : T.IsCornerArc o i j) :
    IsStatedCornerArc o i j T :=
  ⟨T, h, rfl⟩

/-- A stated tangle that is isotopic to a stated corner arc is a stated corner arc with the same
states. -/
theorem isStatedCornerArc_of_isotopic {T T' : StatedSurfaceTangle I S} (hT : T.IsotopicB T')
    (h : IsStatedCornerArc o i j T) : IsStatedCornerArc o i j T' := by
  obtain ⟨T₀, h₀, hq⟩ := h
  exact ⟨T₀, h₀, hq.trans (Quot.sound hT)⟩

/-- A surface without boundary has no boundary puncture and no stated corner arc. -/
theorem not_isStatedCornerArc_of_boundary_eq_empty (hS : I.boundary S = ∅)
    (T : StatedSurfaceTangle I S) : ¬IsStatedCornerArc o i j T := by
  rintro ⟨-, ⟨ψ, -, hψ, -⟩, -⟩
  have h := (hψ.2.2.2.1 (bd 1) (bd_ne_zero one_ne_zero)).2
    (by rw [bd]; exact pt_val_zero 0 1 le_rfl)
  rw [hS] at h
  exact h

/-- An orientation-preserving diffeomorphism carries a stated corner arc to a stated corner arc
with the same states. -/
theorem isStatedCornerArc_mapEmbedding [FiniteDimensional ℝ E] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S']
    [ChartedSpace H' S'] [IsManifold I' ∞ S'] {o' : Manifold.Orientation I' S'}
    (φ : Diffeomorph I I' S S' ∞)
    (h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') φ)
    (h' : IsMarkedEmbedding o' o (I'.boundary S') (I.boundary S) φ.symm)
    {T : StatedSurfaceTangle I S} (hT : IsStatedCornerArc o i j T) :
    IsStatedCornerArc o' i j (T.mapEmbedding h) := by
  obtain ⟨T₀, h₀, hq⟩ := hT
  exact ⟨T₀.mapEmbedding h, h₀.mapEmbedding h h' φ.symm_apply_apply φ.apply_symm_apply,
    congrArg (Quot.map (StatedTangle.mapEmbedding h) fun _ _ hT => hT.mapEmbedding h) hq⟩

end General

section Bigon

/-- Example: in the half-plane without the origin, which is a bigon, the arc around the origin with
the state `i` on its end on the edge that leaves the origin and the state `j` on its other end is
a stated corner arc. -/
theorem isStatedCornerArc_cornerTangle (i j : ℤˣ) :
    IsStatedCornerArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) i j
      (cornerTangle i j) :=
  isStatedCornerArc_of_isCornerArc (ReducedStatedSanity.isCornerArc_cornerTangle i j)

end Bigon

section StateSum

open Classical in
/-- The sum of the states of a corner arc over a set `C` that contains at most one of the two
points over which its ends lie. -/
theorem stateSum_eq_of_ends {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
    {T : StatedTangle I (I.boundary S) ℤˣ} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {i j : ℤˣ}
    (hf : Continuous f)
    (he : T.1.2 = addEnds (fun _ => ∅) (Prod.map ψ f '' cornerStart) (Prod.map ψ f '' cornerEnd)
      i j) {C : Set S} (hC : ¬(ψ (bd (-1)) ∈ C ∧ ψ (bd 1) ∈ C)) :
    T.stateSum C = (if ψ (bd (-1)) ∈ C then (i : ℤ) else 0) +
      if ψ (bd 1) ∈ C then (j : ℤ) else 0 := by
  have hU := natCard_connectedComponents_image_segment ψ hf (-1) 0 C
  have hV := natCard_connectedComponents_image_segment ψ hf 1 1 C
  have h0 : {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2 - 0| ≤ 1 / 4} =
      cornerStart := by simp only [sub_zero]
  have hemp : Nat.card (ConnectedComponents ↥(∅ : Set (S × ℝ))) = 0 := by
    have : IsEmpty (ConnectedComponents ↥(∅ : Set (S × ℝ))) :=
      ⟨fun z => (ConnectedComponents.surjective_coe z).choose.2⟩
    exact Nat.card_of_isEmpty
  have hmiss : ∀ b c, ψ (bd b) ∉ C → Prod.map ψ f '' {p : EuclideanHalfSpace 2 × ℝ |
      p.1.1 0 = 0 ∧ p.1.1 1 = b ∧ |p.2 - c| ≤ 1 / 4} ∩ Prod.fst ⁻¹' C = ∅ := by
    intro b c h
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨p, ⟨h0, h1, -⟩, rfl⟩, hp⟩
    exact h ((ext_val (by rw [bd, pt_val_zero, h0]) (by rw [bd, pt_val_one, h1]) :
      bd b = p.1) ▸ hp)
  have hUC := hmiss (-1) 0
  have hVC := hmiss 1 1
  rw [h0] at hU hUC
  change Nat.card (ConnectedComponents ↥(Prod.map ψ f '' cornerEnd ∩ Prod.fst ⁻¹' C)) = _ at hV
  change _ → Prod.map ψ f '' cornerEnd ∩ Prod.fst ⁻¹' C = ∅ at hVC
  rw [← T.card_sub_card_eq_stateSum C, he]
  generalize Prod.map ψ f '' cornerStart = U at *
  generalize Prod.map ψ f '' cornerEnd = V at *
  have hN : ∀ l : ℤˣ, Nat.card (ConnectedComponents
      ↥(addEnds (fun _ => ∅) U V i j l ∩ Prod.fst ⁻¹' C)) =
      (if i = l then (if ψ (bd (-1)) ∈ C then 1 else 0) else 0) +
        if j = l then (if ψ (bd 1) ∈ C then 1 else 0) else 0 := by
    intro l
    have hl : addEnds (fun _ => ∅) U V i j l ∩ Prod.fst ⁻¹' C =
        {p | p ∈ U ∩ Prod.fst ⁻¹' C ∧ i = l} ∪ {p | p ∈ V ∩ Prod.fst ⁻¹' C ∧ j = l} := by
      ext p
      simp only [addEnds, mem_inter_iff, mem_union, mem_ofPred_eq, mem_empty_iff_false, false_or]
      tauto
    by_cases ha : ψ (bd (-1)) ∈ C
    · have hb : ψ (bd 1) ∉ C := fun hb => hC ⟨ha, hb⟩
      by_cases hi : i = l
      · have e : {p | p ∈ U ∩ Prod.fst ⁻¹' C ∧ i = l} ∪ {p | p ∈ V ∩ Prod.fst ⁻¹' C ∧ j = l} =
            U ∩ Prod.fst ⁻¹' C := by
          simp [hVC hb, hi]
          rfl
        rw [hl, e, hU]
        simp [hi, hb]
      · have e : {p | p ∈ U ∩ Prod.fst ⁻¹' C ∧ i = l} ∪ {p | p ∈ V ∩ Prod.fst ⁻¹' C ∧ j = l} =
            ∅ := by simp [hVC hb, hi]
        rw [hl, e, hemp]
        simp [hi, hb]
    · by_cases hj : j = l
      · have e : {p | p ∈ U ∩ Prod.fst ⁻¹' C ∧ i = l} ∪ {p | p ∈ V ∩ Prod.fst ⁻¹' C ∧ j = l} =
            V ∩ Prod.fst ⁻¹' C := by
          simp [hUC ha, hj]
          rfl
        rw [hl, e, hV]
        simp [hj, ha]
      · have e : {p | p ∈ U ∩ Prod.fst ⁻¹' C ∧ i = l} ∪ {p | p ∈ V ∩ Prod.fst ⁻¹' C ∧ j = l} =
            ∅ := by simp [hUC ha, hj]
        rw [hl, e, hemp]
        simp [hj, ha]
  rw [hN, hN]
  rcases Int.units_eq_one_or i with rfl | rfl <;> rcases Int.units_eq_one_or j with rfl | rfl <;>
    by_cases ha : ψ (bd (-1)) ∈ C <;> by_cases hb : ψ (bd 1) ∈ C <;>
    simp [ha, hb, show ¬(-1 : ℤˣ) = 1 by decide, show ¬(1 : ℤˣ) = -1 by decide]

/-- Stated tangles of the same isotopy class have the same sum of states over every union of
boundary edges. -/
theorem stateSum_eq_of_mk_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S] {C : Set S}
    (hC : ∀ x ∈ I.boundary S, x ∈ C → connectedComponentIn (I.boundary S) x ⊆ C)
    {T T' : StatedTangle I (I.boundary S) ℤˣ}
    (hq : (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ) = Quot.mk _ T') :
    T.stateSum C = T'.stateSum C := by
  have h := Quot.eqvGen_exact hq
  induction h with
  | rel a b h => exact h.stateSum_eq hC
  | refl a => rfl
  | symm a b _ ih => exact (ih (Quot.eqvGen_sound ‹_›)).symm
  | trans a b c _ _ ih₁ ih₂ =>
    exact (ih₁ (Quot.eqvGen_sound ‹_›)).trans (ih₂ (Quot.eqvGen_sound ‹_›))

end StateSum

section Triangle

open ThreeEdges

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The sums of the states of the arc around the puncture `(0, 0)` of the triangle over the edges
`x₁ < 0` and `0 < x₁ < 3` are its two states, and so are those of every stated tangle of the same
isotopy class. -/
theorem stateSum_of_mk_eq_mk_originArc {T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary surface) ℤˣ}
    {μ ν : ℤˣ} (hq : (Quot.mk _ T : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary surface) ℤˣ) =
      Quot.mk _ (originArc μ ν)) :
    T.stateSum {y | (y : EuclideanHalfSpace 2).val 1 < 0} = μ ∧
      T.stateSum {y | 0 < (y : EuclideanHalfSpace 2).val 1 ∧
        (y : EuclideanHalfSpace 2).val 1 < 3} = ν := by
  classical
  have hinv : ∀ C : Set surface, (∀ x ∈ (𝓡∂ 2).boundary surface, x ∈ C →
      connectedComponentIn ((𝓡∂ 2).boundary surface) x ⊆ C) →
      T.stateSum C = (originArc μ ν).stateSum C := fun C hC =>
    stateSum_eq_of_mk_eq hC hq
  have hlow : (cornerChart (bd (-1)) : EuclideanHalfSpace 2).val 1 < 0 := by
    rw [cornerChart_bd_val_one (by norm_num), Real.arctan_neg]
    linarith [TwoPunctures.arctan_one_pos]
  have hhigh : 0 < (cornerChart (bd 1) : EuclideanHalfSpace 2).val 1 := by
    rw [cornerChart_bd_val_one one_ne_zero]
    exact TwoPunctures.arctan_one_pos
  have hhigh' : (cornerChart (bd 1) : EuclideanHalfSpace 2).val 1 < 3 := by
    rw [cornerChart_bd_val_one one_ne_zero]
    exact arctan_one_lt_three
  have h1 := hinv {y | (y : EuclideanHalfSpace 2).val 1 < 0} (by
    intro x hx hx1 y hy
    have hyb := connectedComponentIn_subset _ _ hy
    obtain ⟨e0, -⟩ := (ThreeEdges.connectedComponentIn_eq_iff hx hyb).1 (connectedComponentIn_eq hy)
    exact lt_of_le_of_ne (not_lt.1 fun h => absurd (e0.2 h) (not_lt.2 (le_of_lt hx1)))
      (val_one_ne_zero hyb))
  have h2 := hinv {y | 0 < (y : EuclideanHalfSpace 2).val 1 ∧
      (y : EuclideanHalfSpace 2).val 1 < 3} (by
    intro x hx hx1 y hy
    have hyb := connectedComponentIn_subset _ _ hy
    obtain ⟨e0, e3⟩ :=
      (ThreeEdges.connectedComponentIn_eq_iff hx hyb).1 (connectedComponentIn_eq hy)
    exact ⟨e0.1 hx1.1, lt_of_le_of_ne (not_lt.1 fun h => absurd (e3.2 h) (not_lt.2 hx1.2.le))
      (val_one_ne_three hyb)⟩)
  rw [h1, h2, stateSum_originArc, stateSum_originArc]
  simp only [mem_ofPred_eq]
  rw [if_pos hlow, if_neg (not_lt.2 hhigh.le), add_zero,
    if_neg (fun h => absurd h.1 (not_lt.2 hlow.le)), if_pos ⟨hhigh, hhigh'⟩, zero_add]
  exact ⟨rfl, rfl⟩

/-- Example: a triangle.  The half-plane without its boundary points `(0, 0)` and `(0, 3)` is a
disc without three points of its boundary circle, with the boundary edges `x₁ < 0`, `0 < x₁ < 3`
and `3 < x₁`.  At the puncture `(0, 0)` the edge `x₁ < 0` leaves and the edge `0 < x₁ < 3` arrives.
The arc around this puncture with the state `μ` on its end on the leaving edge and the state `ν` on
its end on the arriving edge is a stated corner arc with the states `μ` and `ν`, and with no other
states: it matters which end has which state. -/
theorem isStatedCornerArc_originArc_iff (i j μ ν : ℤˣ) :
    IsStatedCornerArc (halfPlaneOrientation.restrictOpens surface) i j (originArc μ ν) ↔
      i = μ ∧ j = ν := by
  classical
  constructor
  · rintro ⟨T, ⟨ψ, f, hψ, hf, -, he⟩, hq⟩
    obtain ⟨k1, k2⟩ := stateSum_of_mk_eq_mk_originArc hq
    have hne : ∀ u : ℤˣ, (0 : ℤ) ≠ u := fun u => u.ne_zero.symm
    have s1 := stateSum_eq_of_ends hf.1.continuous he
      (C := {y | (y : EuclideanHalfSpace 2).val 1 < 0})
    have s2 := stateSum_eq_of_ends hf.1.continuous he
      (C := {y | 0 < (y : EuclideanHalfSpace 2).val 1 ∧ (y : EuclideanHalfSpace 2).val 1 < 3})
    rw [k1] at s1
    rw [k2] at s2
    simp only [mem_ofPred_eq] at s1 s2
    by_cases ha : (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 < 0
    · have ha2 : ¬(0 < (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 ∧
          (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 < 3) := fun h => absurd h.1 ha.not_gt
      have s2' := s2 fun h => ha2 h.1
      rw [if_neg ha2, zero_add] at s2'
      have hb : 0 < (ψ (bd 1) : EuclideanHalfSpace 2).val 1 ∧
          (ψ (bd 1) : EuclideanHalfSpace 2).val 1 < 3 := by
        by_contra hb
        rw [if_neg hb] at s2'
        exact hne ν s2'.symm
      rw [if_pos hb] at s2'
      have hb1 : ¬(ψ (bd 1) : EuclideanHalfSpace 2).val 1 < 0 := hb.1.not_gt
      have s1' := s1 fun h => hb1 h.2
      rw [if_pos ha, if_neg hb1, add_zero] at s1'
      exact ⟨(Units.ext s1').symm, (Units.ext s2').symm⟩
    · have s1' := s1 fun h => ha h.1
      rw [if_neg ha, zero_add] at s1'
      have hb : (ψ (bd 1) : EuclideanHalfSpace 2).val 1 < 0 := by
        by_contra hb
        rw [if_neg hb] at s1'
        exact hne μ s1'.symm
      have hb2 : ¬(0 < (ψ (bd 1) : EuclideanHalfSpace 2).val 1 ∧
          (ψ (bd 1) : EuclideanHalfSpace 2).val 1 < 3) := fun h => absurd h.1 hb.not_gt
      have s2' := s2 fun h => hb2 h.2
      rw [if_neg hb2, add_zero] at s2'
      have ha2 : 0 < (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 ∧
          (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 < 3 := by
        by_contra ha2
        rw [if_neg ha2] at s2'
        exact hne ν s2'.symm
      exact (not_isOrientedCorner_of_val_one hψ hb ha2.1 ha2.2).elim
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, isCornerArc_originArc i j, rfl⟩

end Triangle

end Published5.StatedCornerArcSanity
