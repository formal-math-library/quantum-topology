/-
Tests for the elementary pieces of movies.
-/
import Canon.Diagram.MoveInDisc.Sanity
import Canon.Lemmas.Knot.Cobordism.BigonRegular
import Canon.Lemmas.Knot.Cobordism.KinkRegular
import Canon.Lemmas.Knot.Cobordism.SaddleStep
import Canon.Lemmas.Knot.Cobordism.TriangleRegular
import Canon.Lemmas.Links3.Knot.FlatFrame
import Canon.Lemmas.Links3.Knot.WholeCap
import Canon.Published3.LinkCobordism.ElementaryPiece
import Canon.Published3.LinkCobordism.HandlePieces.Sanity
import Canon.Published3.LinkCobordism.IsotopyPieces.Sanity
import Canon.Published3.LinkCobordism.RegularSlice.Sanity

/-!
# Tests for elementary pieces

* The surfaces swept out by the three Reidemeister moves are Reidemeister pieces.  A kink that is
  almost made, or that is made, undone and made again, is none.
* Each of the five kinds has an example, and no piece has two kinds.
* An isotopy of the plane and a Reidemeister move have no critical point of the time.  A birth, a
  saddle and a death have one, of index 0, 1 and 2.
* A birth followed by a death is no elementary piece.
-/

namespace Published3.LinkCobordism.Sanity

open scoped Manifold ContDiff Topology
open Knot Diagram Diagram.Witness Set

noncomputable section

variable {n₀ n₁ n : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {S : LinkCobordism L₀ L₁} {a b t : ℝ} {k : MoveKind} {Δ : Set (EuclideanSpace ℝ (Fin 2))}
  {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}

/-! ### Reidemeister pieces -/

/-- A slice has a link diagram exactly if it has a regular projection. -/
theorem exists_isProjectionOf_iff (h : IsSliceAt S t L) :
    (∃ D : PlaneDiagram n, D.IsProjectionOf L) ↔ HasRegularProjectionOver S t univ := by
  have hS : ∀ x ∈ L.carrier, ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0 := by
    intro x hx
    obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hx
    obtain ⟨V, φ, hφ, q, hq, hqp, -, hy⟩ := h.2 i s
    refine ⟨fderiv ℝ φ q (0, 1), ?_, hy.ne'⟩
    rw [← hqp, tangentConeAt_eq_range_fderiv hφ hq]
    exact ⟨_, rfl⟩
  rw [hasRegularProjectionOver_univ_iff (Set.ext h.1) hS,
    LinkProjection.isRegular_iff_exists_isProjectionOf]

/-- Law. In a Reidemeister piece all slices but one have a regular projection. -/
theorem existsUnique_not_hasRegularProjectionOver (h : IsReidemeisterPiece S a b Δ) :
    ∃! t, t ∈ Icc a b ∧ ¬ HasRegularProjectionOver S t univ := by
  obtain ⟨n, Φ, -, -, hΦ, -, -, -, t, ⟨ht, h1⟩, h2⟩ := h
  have key : ∀ t ∈ Icc a b, (¬ HasRegularProjectionOver S t univ ↔
      ∀ E : PlaneDiagram n, ¬ E.IsProjectionOf (Φ t)) := fun t ht => by
    rw [← exists_isProjectionOf_iff (hΦ.1.2.2 t ht), not_exists]
  exact ⟨t, ⟨ht, (key t ht).2 h1⟩, fun t' ht' => h2 t' ⟨ht'.1, (key t' ht'.1).1 ht'.2⟩⟩

/-- The surface swept out by a moving link that changes its diagram by one Reidemeister move. -/
theorem isReidemeisterPiece_of_levels
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier)
    (h0 : ∀ t < 0, ∀ i, ∃ j, ∀ s, Φ t i s = L₀ j s)
    (hΔ : ∀ t i s, (vertProj (Φ 0 i s) ∉ Δ → Φ t i s = Φ 0 i s) ∧
      (vertProj (Φ 0 i s) ∈ Δ → vertProj (Φ t i s) ∈ Δ))
    {D D' : PlaneDiagram n} (hD : D.IsProjectionOf (Φ 0)) (hD' : D'.IsProjectionOf (Φ 1))
    (hmove : D.IsReidemeisterMoveIn D' Δ) {t₀ : ℝ} (h0t : 0 ≤ t₀) (ht1 : t₀ ≤ 1)
    (hreg : ∀ t, (∃ E : PlaneDiagram n, E.IsProjectionOf (Φ t)) ↔ t ≠ t₀) :
    IsReidemeisterPiece S 0 1 Δ := by
  have hmem : ∀ t x, x ∉ vertCylinder Δ → (x ∈ (Φ t).carrier ↔ x ∈ (Φ 0).carrier) := by
    intro t x hx
    simp only [Link.mem_carrier]
    constructor
    · rintro ⟨i, s, rfl⟩
      exact ⟨i, s, ((hΔ t i s).1 fun h => hx ((hΔ t i s).2 h)).symm⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨i, s, (hΔ t i s).1 hx⟩
  refine ⟨n, Φ, D, D', ⟨S.isIsotopyPiece_of_levels hΦ hS h0 zero_le_one, fun t _ x hx => ?_⟩,
    hD, hD', hmove, t₀, ⟨⟨h0t, ht1⟩, fun E hE => (hreg t₀).1 ⟨E, hE⟩ rfl⟩, fun t ht => ?_⟩
  · rw [hS, hS, hmem t x hx]
  · by_contra hne
    obtain ⟨E, hE⟩ := (hreg t).2 hne
    exact ht.2 E hE

/-- Value. The first Reidemeister move: a circle gets a kink. -/
theorem isReidemeisterPiece_kinkTrace :
    IsReidemeisterPiece kinkTrace 0 1 (Metric.closedBall kinkCentre (197 / 100)) := by
  have e0 : kinkFamily 0 = kinkLink 0 := kinkFamily_of_le (by norm_num)
  refine isReidemeisterPiece_of_levels (t₀ := 1 / 2) contDiff_kinkFamily (fun _ _ => Iff.rfl)
    (fun t ht i => ⟨i, fun s => by rw [e0, kinkFamily_of_le (by linarith)]⟩) (fun t i s => ?_)
    (e0 ▸ isProjectionOf_kinkLink false kinkMix_zero) ?_
    (PlaneDiagram.isReidemeisterMoveIn_kinkDiagram true true) (by norm_num) (by norm_num)
    exists_isProjectionOf_kinkFamily_iff
  · rw [e0]
    exact kinkLink_disc (smoothStep_nonneg _ _ t) (smoothStep_le_one _ _ t) i s
  · rw [kinkFamily_of_ge (by norm_num)]
    exact isProjectionOf_kinkLink true kinkMix_one

/-- Value. The second Reidemeister move: a strand is pushed over another one. -/
theorem isReidemeisterPiece_bigonTrace :
    IsReidemeisterPiece bigonTrace 0 1 (Metric.closedBall bigonCentre (5 / 3)) := by
  obtain ⟨t₀, ht₀, ht₁, hreg⟩ := exists_isProjectionOf_bigonFamily_iff
  have e0 : bigonFamily 0 = bigonLink 0 le_rfl := bigonFamily_of_le (by norm_num)
  refine isReidemeisterPiece_of_levels contDiff_bigonFamily (fun _ _ => Iff.rfl)
    (fun t ht i => ⟨i, fun s => by rw [e0, bigonFamily_of_le (by linarith)]⟩) (fun t i s => ?_)
    (e0 ▸ isProjectionOf_bigonLink false le_rfl bigonMix_zero) ?_
    (PlaneDiagram.isReidemeisterMoveIn_bigonDiagram true true) ht₀.le ht₁.le hreg
  · rw [e0]
    exact bigonLink_disc (smoothStep_nonneg _ _ t) (smoothStep_le_one _ _ t) i s
  · rw [bigonFamily_of_ge (by norm_num)]
    exact isProjectionOf_bigonLink true zero_le_one bigonMix_one

/-- Value. The third Reidemeister move: a strand is moved across a crossing. -/
theorem isReidemeisterPiece_triTrace :
    IsReidemeisterPiece triTrace 0 1 (Metric.closedBall triCentre √(2 / 5)) := by
  obtain ⟨t₀, ht₀, ht₁, hreg⟩ := exists_isProjectionOf_triFamily_iff
  have e0 : triFamily 0 = triLink 0 := triFamily_of_le (by norm_num)
  refine isReidemeisterPiece_of_levels contDiff_triFamily (fun _ _ => Iff.rfl)
    (fun t ht i => ⟨i, fun s => by rw [e0, triFamily_of_le (by linarith)]⟩) (fun t i s => ?_)
    (e0 ▸ isProjectionOf_triLink false triMixY_zero) ?_
    PlaneDiagram.isReidemeisterMoveIn_triDiagram ht₀.le ht₁.le hreg
  · rw [e0]
    exact triLink_disc (smoothStep_nonneg _ _ t) (smoothStep_le_one _ _ t) i s
  · rw [triFamily_of_ge (by norm_num)]
    exact isProjectionOf_triLink true triMixY_one

/-- A Reidemeister move needs a crossing, before it or after it. -/
theorem nonempty_crossings_of_isReidemeisterMoveIn {D D' : PlaneDiagram n}
    (h : D.IsReidemeisterMoveIn D' Δ) : (D.crossings ∪ D'.crossings).Nonempty := by
  -- where two diagrams without crossings pass twice through a point, they do so for one parameter
  rw [nonempty_iff_ne_empty]
  intro h0
  obtain ⟨hD, hD'⟩ := union_empty_iff.1 h0
  have key : ∀ {E : PlaneDiagram n}, E.crossings = ∅ → ∀ {i j s t}, E i s = E j t →
      SameParam i j s t := fun {E} hE {i j s t} h => by
    by_contra hne
    exact (hE ▸ notMem_empty (E i s) : E i s ∉ E.crossings) ⟨i, j, s, t, rfl, h.symm, hne⟩
  have key2 : ∀ {E : PlaneDiagram n} {i j s t}, SameParam i j s t → E i s = E j t :=
    fun {E i j s t} h => by
      obtain ⟨rfl, k, hk⟩ := h
      rw [show s = t + k * (2 * Real.pi) by linarith]
      exact (E.periodic i).int_mul k t
  have kink : ∀ {E E' : PlaneDiagram n} {i a b s t}, E'.crossings = ∅ →
      ¬ PlaneDiagram.AddsKinkIn E E' Δ i a b s t := fun {E E' i a b s t} hE' h => by
    have h1 : (s, t) ∈ E'.arcSelfMeet i a b := h.2.2 ▸ rfl
    exact (h.2.1 ▸ notMem_empty (s, t) : (s, t) ∉ E.arcSelfMeet i a b)
      ⟨h1.1, h1.2.1, h1.2.2.1, key2 (key hE' h1.2.2.2)⟩
  have bigon : ∀ {E E' : PlaneDiagram n} {i j a b a' b' p q}, E'.crossings = ∅ →
      ¬ PlaneDiagram.AddsBigonIn E E' Δ i j a b a' b' p q := by
    intro E E' i j a b a' b' p q hE' h
    have h1 : p ∈ E'.arcMeet i a b j a' b' := h.2.2.2.2.2.2.1 ▸ mem_insert p _
    exact (h.2.2.2.1 ▸ notMem_empty p : p ∉ E.arcMeet i a b j a' b')
      ⟨h1.1, h1.2.1, key2 (key hE' h1.2.2)⟩
  rcases h.2 with ⟨i, a, b, s, t, h | h⟩ | ⟨i, j, a, b, a', b', p, q, h | h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', -, h, h', h1, -⟩
  · exact kink hD' h
  · exact kink hD h
  · exact bigon hD' h
  · exact bigon hD h
  · have hx : x ∈ D.arcMeet i a b j a' b' := h.2.2.2.2.1 ▸ rfl
    have hy : y ∈ D.arcMeet i a b k a'' b'' := h.2.2.2.2.2.1 ▸ rfl
    have hx' : x ∈ D'.arcMeet i a b j a' b' := ⟨hx.1, hx.2.1, key2 (key hD hx.2.2)⟩
    have hy' : y ∈ D'.arcMeet i a b k a'' b'' := ⟨hy.1, hy.2.1, key2 (key hD hy.2.2)⟩
    rw [h'.2.2.2.2.1, mem_singleton_iff] at hx'
    rw [h'.2.2.2.2.2.1, mem_singleton_iff] at hy'
    rw [← hx', ← hy', PlaneDiagram.OppositeOrder] at h1
    nlinarith [mul_self_nonneg (x.1 - y.1)]

/-- Non-example. A kink that is almost made and disappears again is no Reidemeister move: the last
diagram is the first one, without crossings. -/
theorem not_isReidemeisterPiece_kinkTouchTrace : ¬ IsReidemeisterPiece kinkTouchTrace 0 1 Δ := by
  rintro ⟨n, Φ, D, D', hΦ, hD, hD', hmove, -⟩
  have key : ∀ t ∈ Icc (0 : ℝ) 1, kinkTouch t = 0 → ∀ E : PlaneDiagram n, E.IsProjectionOf (Φ t) →
      E.crossings = ∅ := by
    intro t ht h0 E hE
    have hmem : ∀ i s, Φ t i s ∈ (kinkLink 0).carrier := fun i s => by
      have := ((hΦ.1.2.2 t ht).1 _).2 ((Φ t).apply_mem_carrier i s)
      rwa [← h0]
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨i, j, s, u, rfl, h, hne⟩
    rw [hE.1, hE.1] at h
    obtain ⟨i', s', hs⟩ := Link.mem_carrier.1 (hmem i s)
    obtain ⟨j', u', hu⟩ := Link.mem_carrier.1 (hmem j u)
    refine hne ((Φ t).injective (eq_of_vertProj_eq_of_apply_two_eq h.symm ?_))
    have h1 := congrFun (congrArg WithLp.ofLp h) 0
    rw [← hs, ← hu, kinkLink_zero_apply, kinkLink_zero_apply] at h1 ⊢
    exact h1.symm
  obtain ⟨p, hp | hp⟩ := nonempty_crossings_of_isReidemeisterMoveIn hmove
  · rw [key 0 ⟨le_rfl, zero_le_one⟩ (kinkTouch_of_le (by norm_num)) D hD] at hp
    exact hp
  · rw [key 1 ⟨zero_le_one, le_rfl⟩ (kinkTouch_of_ge (by norm_num)) D' hD'] at hp
    exact hp

/-- Non-example. A kink that is made, undone and made again is more than one Reidemeister move. -/
theorem not_isReidemeisterPiece_kinkWiggleTrace : ¬ IsReidemeisterPiece kinkWiggleTrace 0 1 Δ := by
  rintro ⟨n, Φ, -, -, hΦ, -, -, -, t, -, ht⟩
  have key : ∀ t ∈ Icc (0 : ℝ) 1, kinkWiggle t = 1 / 2 → ∀ E : PlaneDiagram n,
      ¬ E.IsProjectionOf (Φ t) := fun t ht h E =>
    not_isProjectionOf_of_carrier_eq_kinkLink_half (Φ t)
      (Set.ext fun x => ((hΦ.1.2.2 t ht).1 x).symm.trans (h ▸ Iff.rfl)) E
  have h1 := ht (1 / 5) ⟨⟨by norm_num, by norm_num⟩, key _ ⟨by norm_num, by norm_num⟩
    kinkWiggle_fifth⟩
  have h2 := ht (1 / 2) ⟨⟨by norm_num, by norm_num⟩, key _ ⟨by norm_num, by norm_num⟩
    kinkWiggle_half⟩
  norm_num [← h2] at h1

/-- Non-example. Where nothing moves there is no Reidemeister move. -/
theorem not_isReidemeisterPiece_cylinder
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ¬ IsReidemeisterPiece (LinkCobordism.cylinder L) a b Δ := by
  intro h
  obtain ⟨t, ⟨-, h1⟩, -⟩ := existsUnique_not_hasRegularProjectionOver h
  obtain ⟨n, Φ, D, -, hΦ, hD, -⟩ := h
  have h2 := (exists_isProjectionOf_iff (hΦ.1.2.2 a ⟨le_rfl, hΦ.1.1⟩)).1 ⟨D, hD⟩
  rw [hasRegularProjectionOver_cylinder_iff] at h1 h2
  exact h1 h2

/-! ### Critical points and kinds -/

/-- In a handle piece the critical points of the time between its two times lie over the disc. -/
theorem mem_partOver_of_isCriticalPoint {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {m : ℕ}
    (h : IsHandlePiece S a b c r m) {x : EuclideanSpace ℝ (Fin 3)} (hp : IsCriticalPoint S (x, t))
    (ht : t ∈ Ioo a b) : (x, t) ∈ partOver S a b c r := by
  have hS := mem_carrier_of_isCriticalPoint hp
  refine ⟨hS, Ioo_subset_Icc_self ht, ?_⟩
  by_contra hx
  -- elsewhere the surface contains a vertical segment
  have hx' : vertProj x ∉ Metric.ball c r := fun h => by
    have h' : vertProj x ∈ Metric.closedBall c r := Metric.ball_subset_closedBall h
    exact hx h'
  have hseg : segment ℝ (x, t) (x, b) ⊆ S.carrier := by
    rw [← Prod.image_mk_segment_right]
    rintro _ ⟨s, hs, rfl⟩
    rw [segment_eq_Icc ht.2.le] at hs
    exact (h.2.1 s ⟨ht.1.le.trans hs.1, hs.2⟩ x hx').2
      ((h.2.1 t (Ioo_subset_Icc_self ht) x hx').1 hS)
  have hT := mem_tangentConeAt_of_segment_subset hseg
  obtain ⟨V, φ, hφ, q, hq, hqp⟩ := S.exists_chart' _ hS
  rw [← hqp, tangentConeAt_eq_range_fderiv hφ hq] at hT
  obtain ⟨v, hv⟩ := hT
  rw [← hqp, isCriticalPoint_iff hφ hq] at hp
  have h1 : (fderiv ℝ φ q v).2 = 0 := by
    rw [fderiv.snd (hφ.differentiableAt hq)] at hp
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A v) hp
  have h2 := congrArg Prod.snd hv
  rw [hqp] at h2
  have h3 : (fderiv ℝ φ q v).2 = b - t := h2
  linarith [ht.2]

/-- The index of the handle that an elementary cobordism of the given kind adds, if it adds one. -/
def handleIndex : MoveKind → Option ℕ
  | .isotopy | .reidemeister => none
  | .birth => some 0
  | .saddle => some 1
  | .death => some 2

/-- An elementary cobordism that adds a handle is a handle piece. -/
theorem exists_isHandlePiece {m : ℕ} (h : IsElementaryPiece S a b k F G)
    (hk : handleIndex k = some m) : ∃ c r, IsHandlePiece S a b c r m := by
  obtain ⟨-, -, h⟩ := h
  cases k <;> simp only [handleIndex, reduceCtorEq, Option.some.injEq] at hk <;> subst hk
  · obtain ⟨c, r, -, h⟩ := h
    exact ⟨c, r, h⟩
  · obtain ⟨c, r, -, h⟩ := h
    exact ⟨c, r, h⟩
  · exact h

/-- In an elementary cobordism that adds no handle the slices move by an isotopy. -/
theorem exists_isIsotopyPiece (h : IsElementaryPiece S a b k F G) (hk : handleIndex k = none) :
    ∃ (n : ℕ) (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      IsIsotopyPiece S a b Φ := by
  obtain ⟨-, -, h⟩ := h
  cases k <;> simp only [handleIndex, reduceCtorEq] at hk
  · obtain ⟨d, l, Φ, e, hΦ, -⟩ := h
    exact ⟨_, Φ, hΦ⟩
  · obtain ⟨Δ, n, Φ, D, D', hΦ, -⟩ := h
    exact ⟨n, Φ, hΦ.1⟩

/-- The critical points of an elementary piece lie strictly between its two times. -/
theorem mem_Ioo_of_isCriticalPoint (h : IsElementaryPiece S a b k F G)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : IsCriticalPoint S p) (ht : p.2 ∈ Icc a b) :
    p.2 ∈ Ioo a b := by
  refine ⟨ht.1.lt_of_ne fun h0 => ?_, ht.2.lt_of_ne fun h0 => ?_⟩
  · exact not_isCriticalPoint_of_isSliceAt h.1 p.1 (h0 ▸ hp)
  · exact not_isCriticalPoint_of_isSliceAt h.2.1 p.1 (h0 ▸ hp)

/-- Law. There is at most one critical point of the time on an elementary piece. -/
theorem eq_of_isCriticalPoint (h : IsElementaryPiece S a b k F G)
    {p p' : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : IsCriticalPoint S p) (ht : p.2 ∈ Icc a b)
    (hp' : IsCriticalPoint S p') (ht' : p'.2 ∈ Icc a b) : p = p' := by
  rcases hk : handleIndex k with _ | m
  · obtain ⟨n, Φ, hΦ⟩ := exists_isIsotopyPiece h hk
    exact (not_isCriticalPoint_of_isSliceAt (hΦ.2.2 _ ht) p.1 hp).elim
  · obtain ⟨c, r, h1⟩ := exists_isHandlePiece h hk
    have h2 := mem_partOver_of_isCriticalPoint h1 hp (mem_Ioo_of_isCriticalPoint h hp ht)
    have h3 := mem_partOver_of_isCriticalPoint h1 hp' (mem_Ioo_of_isCriticalPoint h hp' ht')
    obtain ⟨-, -, -, -, q, -, -, -, -, hq⟩ := h1
    exact (hq p h2 hp).trans (hq p' h3 hp').symm

/-- Law. An isotopy of the plane and a Reidemeister move have no critical point, a birth has a
minimum, a saddle a saddle point, and a death a maximum. -/
theorem exists_hasMorseIndex_iff (h : IsElementaryPiece S a b k F G) (m : ℕ) :
    (∃ p, p.2 ∈ Icc a b ∧ HasMorseIndex S p m) ↔ handleIndex k = some m := by
  constructor
  · rintro ⟨p, ht, hp⟩
    rcases hk : handleIndex k with _ | m'
    · obtain ⟨n, Φ, hΦ⟩ := exists_isIsotopyPiece h hk
      exact (not_isCriticalPoint_of_isSliceAt (hΦ.2.2 _ ht) p.1
        (isCriticalPoint_of_hasMorseIndex hp)).elim
    · obtain ⟨c, r, h1⟩ := exists_isHandlePiece h hk
      obtain ⟨-, -, -, -, q, hq, -, -, hqm, -⟩ := h1
      obtain rfl := eq_of_isCriticalPoint h (isCriticalPoint_of_hasMorseIndex hp) ht
        (isCriticalPoint_of_hasMorseIndex hqm) hq.2.1
      rw [eq_of_hasMorseIndex hqm hp]
  · intro hk
    obtain ⟨c, r, h1⟩ := exists_isHandlePiece h hk
    obtain ⟨-, -, -, -, q, hq, -, -, hqm, -⟩ := h1
    exact ⟨q, hq.2.1, hqm⟩

/-- In an isotopy of the plane all slices have a regular projection, in a Reidemeister move one has
none. -/
theorem forall_hasRegularProjectionOver_iff (h : IsElementaryPiece S a b k F G)
    (hk : handleIndex k = none) :
    (∀ t ∈ Icc a b, HasRegularProjectionOver S t univ) ↔ k = .isotopy := by
  obtain ⟨-, -, h⟩ := h
  cases k <;> simp only [handleIndex, reduceCtorEq] at hk
  · obtain ⟨d, l, Φ, e, hΦ, -, -, hD, -⟩ := h
    exact iff_of_true (fun t ht => (exists_isProjectionOf_iff (hΦ.2.2 t ht)).1 (hD t ht)) rfl
  · obtain ⟨Δ, h⟩ := h
    obtain ⟨t, ⟨ht, h1⟩, -⟩ := existsUnique_not_hasRegularProjectionOver h
    exact iff_of_false (fun h2 => h1 (h2 t ht)) (by simp)

/-- Law. The kind of an elementary piece is unique. -/
theorem kind_unique {X' Y' : Σ P : PD, P.Orientation} {F' : Frame X'} {G' : Frame Y'}
    {k' : MoveKind} (h : IsElementaryPiece S a b k F G) (h' : IsElementaryPiece S a b k' F' G') :
    k = k' := by
  have h1 : handleIndex k = handleIndex k' := Option.ext fun m =>
    (exists_hasMorseIndex_iff h m).symm.trans (exists_hasMorseIndex_iff h' m)
  rcases hk : handleIndex k with _ | m
  · have h2 := forall_hasRegularProjectionOver_iff h hk
    have h3 := forall_hasRegularProjectionOver_iff h' (h1 ▸ hk)
    have h4 := h2.symm.trans h3
    revert h4 hk h1
    cases k <;> cases k' <;> simp [handleIndex]
  · revert hk h1
    cases k <;> cases k' <;> simp [handleIndex]

/-! ### Examples of the five kinds -/

/-- Value. Between any two times the cylinder over a frame is an isotopy of the plane. -/
theorem isElementaryPiece_cylinder (F : Frame X) (hab : a ≤ b) :
    IsElementaryPiece (LinkCobordism.cylinder F.link) a b .isotopy F F :=
  ⟨isSliceAt_cylinder _ _, isSliceAt_cylinder _ _, _, _, isPlanarIsotopyPiece_cylinder F hab⟩

/-- Value. The planar isotopies between the frames of a movie are elementary pieces. -/
theorem isElementaryPiece_of_isPlanarIsotopy {F G : Frame X} {I : LinkCobordism F.link G.link}
    (h : IsPlanarIsotopy F G I) : IsElementaryPiece I 0 1 .isotopy F G :=
  ⟨isSliceAt_zero I, isSliceAt_one I, _, _, isPlanarIsotopyPiece_of_isPlanarIsotopy h⟩

/-- Value. A circle that gets a kink is a Reidemeister move, from a frame without crossings to a
frame with a crossing. -/
theorem exists_isElementaryPiece_kinkTrace :
    ∃ (Y : Σ P : PD, P.Orientation) (F : Frame (loopsCode 1)) (G : Frame Y),
      G.diagram.crossings.Nonempty ∧ IsElementaryPiece kinkTrace 0 1 .reidemeister F G := by
  have h0 : (kinkDiagram false false true true).IsProjectionOf (kinkFamily 0) := by
    rw [kinkFamily_of_le (by norm_num)]
    exact isProjectionOf_kinkLink false kinkMix_zero
  have h1 : (kinkDiagram true false true true).IsProjectionOf (kinkFamily 1) := by
    rw [kinkFamily_of_ge (by norm_num)]
    exact isProjectionOf_kinkLink true kinkMix_one
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_presents (kinkDiagram true false true true)
  refine ⟨⟨P, o⟩, loopsFrame _ _ h0 crossings_kinkDiagram_false,
    ⟨1, kinkFamily 1, _, h1, comp, par, hm,
      (finCongr hm.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩, ?_, isSliceAt_zero kinkTrace,
    isSliceAt_one kinkTrace, _, isReidemeisterPiece_kinkTrace⟩
  have h2 := nonempty_crossings_of_isReidemeisterMoveIn
    (PlaneDiagram.isReidemeisterMoveIn_kinkDiagram true true)
  rwa [crossings_kinkDiagram_false, empty_union] at h2

/-- Value. The cap is the birth of a circle. -/
theorem isElementaryPiece_capCobordism :
    IsElementaryPiece capCobordism 0 1 .birth (flatFrame (unlink 0) (unlink_apply_two 0))
      (flatFrame unknot unknot_apply_two) :=
  ⟨isSliceAt_zero _, isSliceAt_one _, 0, 2, isCirclePiece_wholeCap⟩

/-- Non-example. The frames of a piece show the slices at its two times: those of the cap are
different. -/
theorem not_isElementaryPiece_capCobordism_self : ¬ IsElementaryPiece capCobordism 0 1 k F F := by
  rintro ⟨h0, h1, -⟩
  have h2 : (!₂[1, 0, 0], (1 : ℝ)) ∈ capCobordism.carrier := ⟨rfl, by
    rw [capProfile_of_ge (by norm_num)]
    show (1 : ℝ) ^ 2 + 0 ^ 2 = 1
    norm_num⟩
  have h3 := ((h0.1 _).2 ((h1.1 _).1 h2)).2
  have h4 : (1 : ℝ) ^ 2 + 0 ^ 2 = capProfile 0 := h3
  linarith [capProfile_neg (t := 0) (by norm_num)]

/-- The whole cup is a handle piece of index `2`. -/
theorem isHandlePiece_wholeCup : IsHandlePiece cupCobordism 0 1 0 2 2 := by
  have hp : ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈ partOver cupCobordism 0 1 0 2 :=
    ⟨mem_cupCobordism, ⟨by norm_num, by norm_num⟩, zero_mem_vertCylinder two_pos.le⟩
  refine ⟨two_pos, fun t ht x hx => ?_, nonempty_homeomorph_wholeCup,
    ⟨fun _ => 0, contDiff_const, fun p hp => ((mem_image_capFlip_iff p.1 p.2).1 hp.1).1⟩, _, hp,
    by norm_num, by norm_num, hasMorseIndex_cupCobordism,
    fun p' _ h => isCriticalPoint_cupCobordism_iff.1 h⟩
  have hx' : 2 ≤ ‖vertProj x‖ := not_lt.1 fun h => hx (mem_ball_zero_iff.2 h)
  have key : ∀ t ≥ (0 : ℝ), (x, t) ∉ cupCobordism.carrier := fun t ht h => by
    have h1 := ((mem_image_capFlip_iff x t).1 h).2
    nlinarith [norm_vertProj_sq x, capProfile_le_two (show 1 - t ≤ 1 by linarith)]
  exact iff_of_false (key t ht.1) (key 0 le_rfl)

/-- Value. The cup is the death of a circle. -/
theorem isElementaryPiece_cupCobordism :
    IsElementaryPiece cupCobordism 0 1 .death (flatFrame unknot unknot_apply_two)
      (flatFrame (unlink 0) (unlink_apply_two 0)) := by
  refine ⟨isSliceAt_zero _, isSliceAt_one _, 0, 2, Or.inr ⟨isHandlePiece_wholeCup, fun x _ h => ?_⟩,
    isHandlePiece_wholeCup⟩
  have h1 := ((mem_image_capFlip_iff x 1).1 h).2
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), capProfile_neg (t := 1 - 1) (by norm_num)]

/-- Value. The saddle splits an ellipse into two ovals. -/
theorem isElementaryPiece_saddleCobordism :
    IsElementaryPiece saddleCobordism 0 1 .saddle (flatFrame saddleBottom saddleBottom_apply_two)
      (flatFrame saddleTop saddleTop_apply_two) := by
  have hp : ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈
      partOver saddleCobordism 0 1 0 (√199 / 16) :=
    ⟨mem_saddleCobordism, ⟨by norm_num, by norm_num⟩, zero_mem_vertCylinder (by positivity)⟩
  obtain ⟨h0, h1, -⟩ := isSaddlePiece_saddleCobordism
  refine ⟨isSliceAt_zero _, isSliceAt_one _, 0, √199 / 16, h0, fun t _ x hx => ?_,
    nonempty_homeomorph_wholeSaddle, ⟨fun _ => 0, contDiff_const, fun p hp => hp.1.1⟩, _, hp,
    by norm_num, by norm_num, hasMorseIndex_saddleCobordism,
    fun p' _ h => isCriticalPoint_saddleCobordism_iff.1 h⟩
  have h1 : √199 / 16 ≤ ‖vertProj x‖ := not_lt.1 fun h => hx (mem_ball_zero_iff.2 h)
  have h2 : 199 / 256 ≤ ‖vertProj x‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at this
    linarith
  exact (mem_saddleCarrier_iff_of_le_norm h2 t).trans (mem_saddleCarrier_iff_of_le_norm h2 _).symm

/-! ### Several events -/

/-- Non-example. A kink that is made, undone and made again is no elementary piece. -/
theorem not_isElementaryPiece_kinkWiggleTrace :
    ¬ IsElementaryPiece kinkWiggleTrace 0 1 k F G := by
  intro h
  have hΦ : IsIsotopyPiece kinkWiggleTrace 0 1 fun t => kinkLink (kinkWiggle t) :=
    kinkWiggleTrace.isIsotopyPiece_of_levels
      (fun _ => contDiff_kinkSpaceCurve_comp (contDiff_kinkWiggle.comp contDiff_fst) contDiff_snd)
      (fun _ _ => Iff.rfl)
      (fun t ht i => ⟨i, fun s => by
        rw [kinkWiggle_of_le (by linarith), kinkWiggle_of_le (by norm_num)]⟩) zero_le_one
  have hk : handleIndex k = none := by
    rcases hk : handleIndex k with _ | m
    · rfl
    · obtain ⟨p, ht, hp⟩ := (exists_hasMorseIndex_iff h m).2 hk
      exact (not_isCriticalPoint_of_isSliceAt (hΦ.2.2 _ ht) p.1
        (isCriticalPoint_of_hasMorseIndex hp)).elim
  obtain ⟨-, -, h⟩ := h
  cases k <;> simp only [handleIndex, reduceCtorEq] at hk
  · obtain ⟨d, l, h⟩ := h
    refine not_isPlanarIsotopyPiece_of_cusp (t := 1 / 5) ⟨by norm_num, by norm_num⟩ (fun x => ?_) h
    rw [← kinkWiggle_fifth]
    exact Iff.rfl
  · obtain ⟨Δ, h⟩ := h
    exact not_isReidemeisterPiece_kinkWiggleTrace h

/-- Non-example. The birth of a circle followed by its death, a sphere, is no elementary piece. -/
theorem not_isElementaryPiece_sphere :
    ¬ IsElementaryPiece (capCobordism.stack cupCobordism) 0 1 k F G := by
  intro h
  have hmem : ∀ x t, (x, t) ∈ (capCobordism.stack cupCobordism).carrier ↔
      (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ capCarrier) ∨ (1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ cupCobordism.carrier) :=
    fun x t => Iff.rfl
  have hcap : ∀ x t, (x, t) ∈ capCarrier → 1 / 2 ≤ t := fun x t h => by
    have h1 : x 0 ^ 2 + x 1 ^ 2 = capProfile t := h.2
    by_contra! h2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), capProfile_neg h2]
  have hcup : ∀ x t, (x, t) ∈ cupCobordism.carrier → t ≤ 1 / 2 := fun x t h => by
    have h1 := ((mem_image_capFlip_iff x t).1 h).2
    by_contra! h2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), capProfile_neg (t := 1 - t) (by linarith)]
  -- the lowest and the highest point of the sphere
  have h1 : IsCriticalPoint (capCobordism.stack cupCobordism) (0, 1 / 4) := by
    obtain ⟨V, φ, hφ, q, hq, hqp⟩ := (capCobordism.stack cupCobordism).exists_chart' (0, 1 / 4)
      ((hmem _ _).2 (Or.inl ⟨by norm_num, by
        norm_num
        exact (mem_capCobordism_half_iff 0).2 rfl⟩))
    rw [← hqp, isCriticalPoint_iff hφ hq]
    refine IsLocalMin.fderiv_eq_zero ?_
    filter_upwards [hφ.isOpen.mem_nhds hq] with r hr
    rw [hqp]
    rcases (hmem _ _).1 (hφ.mapsTo hr) with h | h
    · linarith [hcap _ _ h.2]
    · linarith [h.1]
  have h2 : IsCriticalPoint (capCobordism.stack cupCobordism) (0, 3 / 4) := by
    obtain ⟨V, φ, hφ, q, hq, hqp⟩ := (capCobordism.stack cupCobordism).exists_chart' (0, 3 / 4)
      ((hmem _ _).2 (Or.inr ⟨by norm_num, by
        norm_num
        exact mem_cupCobordism⟩))
    rw [← hqp, isCriticalPoint_iff hφ hq]
    refine IsLocalMax.fderiv_eq_zero ?_
    filter_upwards [hφ.isOpen.mem_nhds hq] with r hr
    rw [hqp]
    rcases (hmem _ _).1 (hφ.mapsTo hr) with h | h
    · linarith [h.1]
    · linarith [hcup _ _ h.2]
  have h3 := congrArg Prod.snd (eq_of_isCriticalPoint h h1 ⟨by norm_num, by norm_num⟩ h2
    ⟨by norm_num, by norm_num⟩)
  norm_num at h3

end

end Published3.LinkCobordism.Sanity
