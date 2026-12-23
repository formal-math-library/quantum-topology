/-
Tests for the pictures of the stated skein relations.
-/
import Canon.Published2.StatedSkein.Pictures
import Canon.Skein.Stated.Sanity

/-!
# Tests for the pictures of the stated skein relations

The pictures are first compared with the relations that they define: in the stated skein module a
trivial loop has the value `-(q² + q⁻²)`, a trivial arc the value `q^(-1/2)` or `0`, and an
exchange of states gives the relation with three terms.  Then follow examples in the half-plane,
and tangles that look like the pictures and are not: the empty tangle, an unknotted ribbon with a
full turn, a trivial arc whose heights are reversed, an arc with a foreign end between its two
ends, an arc with a loop around it, and an exchange of states across a foreign end.  Last, the
two states of a trivial arc are determined by the tangle.
-/

namespace Published2.StatedSkein.PicturesSanity

open Skein Skein.StatedSanity Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-! ### The relations of the stated skein module -/

/-- The pictures are those of the relators of the stated skein module. -/
theorem statedSkeinRelators_eq (R : Type*) [CommRing R] (r : Rˣ) :
    statedSkeinRelators o R r = tangleSkeinRelators o (I.boundary S) ℤˣ R (r ^ 2) ∪
      {x | ∃ T T' : StatedSurfaceTangle I S, IsTrivialArcUnion o 1 (-1) T T' ∧
        x = Finsupp.single (Quot.mk _ T') 1 - ((r⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ T) 1} ∪
      {x | ∃ T T' : StatedSurfaceTangle I S,
        (IsTrivialArcUnion o 1 1 T T' ∨ IsTrivialArcUnion o (-1) (-1) T T') ∧
        x = Finsupp.single (Quot.mk _ T') 1} ∪
      {x | ∃ T₁ T₂ T₃ : StatedSurfaceTangle I S, IsStateExchange o (-1) 1 T₁ T₂ T₃ ∧
        x = Finsupp.single (Quot.mk _ T₁) 1 -
          ((r ^ 4 : Rˣ) : R) • Finsupp.single (Quot.mk _ T₂) 1 -
          ((r⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ T₃) 1} :=
  rfl

/-- A trivial loop beside a stated tangle has the value `-(q² + q⁻²)`, for `q = r²`. -/
theorem mk_isTrivialLoopUnion (R : Type*) [CommRing R] (r : Rˣ) {T T' : StatedSurfaceTangle I S}
    (h : IsTrivialLoopUnion o T T') :
    StatedSkein.mk o R r T' =
      -((((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) • StatedSkein.mk o R r T) :=
  mk_trivialLoop o R r h

/-- A trivial arc with the state `+` on its higher and the state `-` on its lower end has the
value `q^(-1/2) = r⁻¹`, and a trivial arc with two equal states has the value `0`. -/
theorem mk_isTrivialArcUnion (R : Type*) [CommRing R] (r : Rˣ) {T T' : StatedSurfaceTangle I S} :
    (IsTrivialArcUnion o 1 (-1) T T' →
      StatedSkein.mk o R r T' = ((r⁻¹ : Rˣ) : R) • StatedSkein.mk o R r T) ∧
    ∀ μ, IsTrivialArcUnion o μ μ T T' → StatedSkein.mk o R r T' = 0 := by
  refine ⟨fun h => mk_trivialArc_pos_neg o R r h, fun μ h => ?_⟩
  rcases Int.units_eq_one_or μ with rfl | rfl
  · exact mk_trivialArc_pos_pos o R r h
  · exact mk_trivialArc_neg_neg o R r h

/-- An exchange of the states `-`, `+` gives the relation `T₁ = q² T₂ + q^(-1/2) T₃`. -/
theorem mk_isStateExchange (R : Type*) [CommRing R] (r : Rˣ) {T₁ T₂ T₃ : StatedSurfaceTangle I S}
    (h : IsStateExchange o (-1) 1 T₁ T₂ T₃) :
    StatedSkein.mk o R r T₁ = ((r ^ 4 : Rˣ) : R) • StatedSkein.mk o R r T₂ +
      ((r⁻¹ : Rˣ) : R) • StatedSkein.mk o R r T₃ :=
  mk_stateExchange o R r h

/-! ### Ends and bands -/

/-- A trivial loop adds points to the bands and no end. -/
theorem isTrivialLoopUnion_bands {T T' : StatedSurfaceTangle I S} (h : IsTrivialLoopUnion o T T') :
    T.1.1 ⊂ T'.1.1 ∧ T'.1.2 = T.1.2 := by
  obtain ⟨φ, -, hd, hB, hE⟩ := h
  have hx : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardAnnulus := by
    refine ⟨?_, ?_, ?_⟩ <;> simp
  have hx' : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    intro k
    fin_cases k <;> norm_num
  refine ⟨⟨hB ▸ subset_union_left, fun h => ?_⟩, hE⟩
  exact disjoint_left.1 hd (mem_image_of_mem φ hx') (h (hB ▸ Or.inr (mem_image_of_mem φ hx)))

/-- The empty tangle is not a trivial loop, and a trivial loop has no ends. -/
theorem isTrivialLoop_ends {T : StatedSurfaceTangle I S} (h : IsTrivialLoop o T) :
    T.1.1.Nonempty ∧ ∀ l, T.1.2 l = ∅ := by
  obtain ⟨h1, h2⟩ := isTrivialLoopUnion_bands h
  exact ⟨nonempty_of_ssubset' h1, fun l => congrFun h2 l⟩

omit [FiniteDimensional ℝ E] in
/-- The ends of a trivial arc are two sets, one with the state `μ` and one with the state `ν`, and
each point of the first lies above each point of the second. -/
theorem exists_ends_of_isTrivialArc {μ ν : ℤˣ} {T : StatedSurfaceTangle I S}
    (h : IsTrivialArc o μ ν T) :
    ∃ U V : Set (S × ℝ), U.Nonempty ∧ V.Nonempty ∧ (∀ p ∈ U, ∀ q ∈ V, q.2 < p.2) ∧
      ∀ l p, p ∈ T.1.2 l ↔ p ∈ U ∧ μ = l ∨ p ∈ V ∧ ν = l := by
  obtain ⟨ψ, f, -, hf, -, -, -, hE⟩ := h
  refine ⟨Prod.map ψ f '' upperEnd, Prod.map ψ f '' lowerEnd,
    ⟨_, mem_image_of_mem _ middle_mem_upperEnd⟩, ⟨_, mem_image_of_mem _ middle_mem_lowerEnd⟩, ?_,
    fun l p => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact IsHeightChange.strictMono hf (lowerEnd_below_upperEnd x y hx hy)
  · rw [hE]
    simp [addEnds, StatedTangle.empty]

omit [FiniteDimensional ℝ E] in
/-- **The states of a trivial arc are determined by the tangle.**  A stated tangle is a trivial
arc for at most one pair of states on its higher and its lower end. -/
theorem isTrivialArc_states {μ ν μ' ν' : ℤˣ} {T : StatedSurfaceTangle I S}
    (h : IsTrivialArc o μ ν T) (h' : IsTrivialArc o μ' ν' T) : μ = μ' ∧ ν = ν' := by
  obtain ⟨U, V, ⟨p, hp⟩, ⟨q, hq⟩, hlt, hT⟩ := exists_ends_of_isTrivialArc h
  obtain ⟨U', V', ⟨p', hp'⟩, ⟨q', hq'⟩, hlt', hT'⟩ := exists_ends_of_isTrivialArc h'
  constructor
  · by_contra hne
    have h1 : p ∈ V' := by
      rcases (hT' μ p).1 ((hT μ p).2 (Or.inl ⟨hp, rfl⟩)) with h | h
      · exact absurd h.2.symm hne
      · exact h.1
    have h2 : p' ∈ V := by
      rcases (hT μ' p').1 ((hT' μ' p').2 (Or.inl ⟨hp', rfl⟩)) with h | h
      · exact absurd h.2 hne
      · exact h.1
    exact lt_asymm (hlt p hp p' h2) (hlt' p' hp' p h1)
  · by_contra hne
    have h1 : q ∈ U' := by
      rcases (hT' ν q).1 ((hT ν q).2 (Or.inr ⟨hq, rfl⟩)) with h | h
      · exact h.1
      · exact absurd h.2.symm hne
    have h2 : q' ∈ U := by
      rcases (hT ν' q').1 ((hT' ν' q').2 (Or.inr ⟨hq', rfl⟩)) with h | h
      · exact h.1
      · exact absurd h.2 hne
    exact lt_asymm (hlt q' h2 q hq) (hlt' q h1 q' hq')

end General

/-! ### Examples in the half-plane -/

section HalfPlane

/-- The flat loop of the half-plane is a trivial loop. -/
theorem isTrivialLoop_flatLoop : IsTrivialLoop halfPlaneOrientation (flatLoop ℤˣ) :=
  StatedSanity.isTrivialLoopUnion_flatLoop

/-- The standard arc of the half-plane, with the states `μ` and `ν` on its higher and its lower
end, is a trivial arc for these states and for no others. -/
theorem isTrivialArc_returnTangle_iff (μ ν μ' ν' : ℤˣ) :
    IsTrivialArc halfPlaneOrientation μ' ν' (returnTangle μ ν) ↔ μ' = μ ∧ ν' = ν := by
  have h : IsTrivialArc halfPlaneOrientation μ ν (returnTangle μ ν) :=
    StatedSanity.isTrivialArcUnion_returnTangle μ ν
  refine ⟨fun h' => isTrivialArc_states h' h, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact h

/-- In the half-plane, an arc with two strands that end on the boundary, the same arc with the
two states exchanged, and the loop that arises from a cap are related by an exchange of states. -/
theorem isStateExchange_exchangeArc (μ ν : ℤˣ) :
    IsStateExchange halfPlaneOrientation μ ν (exchangeArc μ ν) (exchangeArc ν μ)
      (exchangeLoop ℤˣ) :=
  StatedSanity.isStateExchange_exchangeArc μ ν

/-! ### Tangles that look like the pictures -/

/-- A trivial arc of the half-plane has an end with the state `μ` and, below it and earlier in the
direction of the boundary, which is that of decreasing `x₁`, an end with the state `ν`. -/
theorem exists_lt_of_isTrivialArc {μ ν : ℤˣ}
    {T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)}
    (h : IsTrivialArc halfPlaneOrientation μ ν T) :
    ∃ p ∈ T.1.2 μ, ∃ q ∈ T.1.2 ν, p.1.1 1 < q.1.1 1 ∧ q.2 < p.2 := by
  obtain ⟨ψ, f, hψ, hf, -, -, -, hE⟩ := h
  rw [hE]
  refine ⟨_, Or.inl (Or.inr ⟨mem_image_of_mem _ middle_mem_upperEnd, rfl⟩),
    _, Or.inr ⟨mem_image_of_mem _ middle_mem_lowerEnd, rfl⟩, ?_,
    IsHeightChange.strictMono hf (by norm_num)⟩
  exact HalfPlaneBoundary.snd_lt_snd_of_isOrientedHalfDisc hψ (by simp) (by simp) (by simp)

/-- **The order of the heights.**  The standard arc of the half-plane with its heights reversed,
so that the higher end comes first in the direction of the boundary, is not a trivial arc. -/
theorem not_isTrivialArc_reflectedReturnTangle (μ ν μ' ν' : ℤˣ) :
    ¬IsTrivialArc halfPlaneOrientation μ ν (reflectedReturnTangle μ' ν') := by
  intro h
  obtain ⟨p, hp, q, hq, hlt, hlt'⟩ := exists_lt_of_isTrivialArc h
  have key : ∀ l, ∀ x ∈ (reflectedReturnTangle μ' ν').1.2 l,
      x.1.1 1 = -1 ∧ x.2 ≤ 1 / 4 ∨ x.1.1 1 = 1 ∧ 3 / 4 ≤ x.2 := by
    intro l x hx
    rw [reflectedReturnTangle_ends] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [mem_returnTangle_ends] at hy
    rcases hy with ⟨⟨-, h1, h2⟩, -⟩ | ⟨⟨-, h1, h2⟩, -⟩
    · rw [abs_le] at h2
      exact Or.inl ⟨h1, by simp only [Prod.map_snd]; linarith [h2.1]⟩
    · rw [abs_le] at h2
      exact Or.inr ⟨h1, by simp only [Prod.map_snd]; linarith [h2.2]⟩
  rcases key _ p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases key _ q hq with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    linarith

/-- **The two ends are consecutive.**  The standard arc of the half-plane beside an arc that has
an end between its two ends is not the union of that arc with a trivial arc. -/
theorem not_isTrivialArcUnion_interleavedTangle :
    ¬IsTrivialArcUnion halfPlaneOrientation 1 (-1) (farReturnTangle (1 : ℤˣ) (-1))
      (interleavedTangle (1 : ℤˣ) (-1) 1 (-1)) :=
  StatedSanity.not_isTrivialArcUnion_interleavedTangle

/-- **The arc is not linked with the tangle.**  The standard arc of the half-plane together with a
loop around it is not the union of the loop with a trivial arc. -/
theorem not_isTrivialArcUnion_meridianArcTangle :
    ¬IsTrivialArcUnion halfPlaneOrientation 1 (-1) (meridianLoop ℤˣ) (meridianArcTangle 1 (-1)) :=
  StatedSanity.not_isTrivialArcUnion_meridianLoop.2.1

/-- **The two exchanged ends are consecutive.**  Beside an arc that has an end between the two
ends of the standard strands the exchange of their states is not an exchange of states. -/
theorem not_isStateExchange_exchangeFarTangle :
    ¬IsStateExchange halfPlaneOrientation (-1) 1 (exchangeFarTangle (-1 : ℤˣ) 1 1 (-1))
      (exchangeFarTangle (1 : ℤˣ) (-1) 1 (-1)) (loopFarTangle (1 : ℤˣ) (-1)) :=
  StatedSanity.not_isStateExchange_exchangeFarTangle.1

/-- **Nothing else changes.**  If the loop of an exchange of states is accompanied by a further
loop, the three tangles are not related by an exchange of states. -/
theorem not_isStateExchange_loopWithHighLoop :
    ¬IsStateExchange halfPlaneOrientation (-1) 1 (exchangeArc (-1) 1) (exchangeArc 1 (-1))
      (loopWithHighLoop ℤˣ) :=
  StatedSanity.not_isStateExchange_extraLoop.1

end HalfPlane

/-! ### An unknotted ribbon with a full turn -/

section Plane

/-- In the plane the flat ring between the circles of radii `1` and `2` is a trivial loop. -/
theorem isTrivialLoop_ring {T : StatedSurfaceTangle (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
    (hT : T.1.1 = {p | p.2 = 0 ∧ 1 ≤ p.1 0 * p.1 0 + p.1 1 * p.1 1 ∧
      p.1 0 * p.1 0 + p.1 1 * p.1 1 ≤ 4}) (hE : ∀ l, T.1.2 l = ∅) :
    IsTrivialLoop (Manifold.Orientation.euclidean 2) T := by
  refine ⟨_, isOrientedBall_surfaceChart contMDiff_id (Manifold.Orientation.Preserves.id _)
    Function.injective_id.injOn, disjoint_empty _, ?_, funext hE⟩
  have h : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, p ∈ T.1.1 ↔
      p ∈ (fun p : EuclideanSpace ℝ (Fin 3) => (id !₂[p 0, p 1], p 2)) '' standardAnnulus := by
    intro p
    rw [hT]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨!₂[p.1 0, p.1 1, 0], ⟨by simp, by simpa using h1, by simpa using h2⟩,
        Prod.ext ?_ (by simp [h0])⟩
      ext j
      fin_cases j <;> simp
    · rintro ⟨x, ⟨h0, h1, h2⟩, rfl⟩
      exact ⟨h0, by simpa using h1, by simpa using h2⟩
  exact (ext h).trans (empty_union _).symm

/-- **The framing.**  The ribbon of the thickened plane along the circle of radius `2` that makes
one full turn about the circle is no trivial loop, however narrow it is, although its middle line
is a round circle: its value in the stated skein module is that of a trivial loop times `-q³`. -/
theorem not_isTrivialLoop_twistedRibbon :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∃ K : StatedSurfaceTangle (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
        K.1.1 = {p | ∃ θ a : ℝ, |a| ≤ w ∧
          p = (!₂[(2 - a * Real.cos θ) * Real.cos θ, (2 - a * Real.cos θ) * Real.sin θ],
            a * Real.sin θ)} ∧
        (∀ l, K.1.2 l = ∅) ∧ ¬IsTrivialLoop (Manifold.Orientation.euclidean 2) K := by
  obtain ⟨ε, hε, H⟩ := mk_twistedRibbon
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  obtain ⟨K, O, hK, hO, hKe, hOe, hrel⟩ := H w hw hwε
  refine ⟨K, hK, hKe, fun hKt => ?_⟩
  obtain ⟨F, hF⟩ := exists_linearMap_of_embedding (Manifold.Orientation.euclidean 2)
    halfPlaneOrientation ℚ (Units.mk0 2 two_ne_zero) HalfPlaneBand.contMDiff_halfPlaneChart
    HalfPlaneBand.injective_halfPlaneChart HalfPlaneBand.preserves_halfPlaneChart
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  obtain ⟨T, hb, he, hT⟩ := hF (StatedTangle.empty _ _ ℤˣ)
  have e : T = emptyHalfPlaneTangle ℤˣ :=
    Subtype.ext (Prod.ext (hb.trans (image_empty _)) (funext fun l => (he l).trans (image_empty _)))
  have h1 := mk_isTrivialLoopUnion ℚ (Units.mk0 2 two_ne_zero) hKt
  rw [hrel ℚ (Units.mk0 2 two_ne_zero), mk_isTrivialLoopUnion ℚ (Units.mk0 2 two_ne_zero)
    (isTrivialLoop_ring hO hOe)] at h1
  have h2 := congrArg F h1
  rw [← neg_smul, ← neg_smul, smul_smul, map_smul, map_smul, hT, e, ← sub_eq_zero,
    ← sub_smul, smul_mk_empty_halfPlane_eq_zero_iff] at h2
  norm_num at h2

end Plane

end Published2.StatedSkein.PicturesSanity
