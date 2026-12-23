/-
Tests for the solid torus over the trivial tangle.
-/
import Canon.Lemmas.Links3.BranchedCover.SolidTorusMap
import Canon.Manifold3.BranchedCover.Sanity
import Canon.Published3.BranchedCover.TrivialTangle

/-!
# Tests for the solid torus over the trivial tangle

* The involution of the solid torus is an involution, fixes two arcs, and is the inversion on the
  boundary torus.
* There is a pillowcase map to the 2-sphere; it is unique up to homeomorphism, has four corners and
  is a two-sheeted covering away from them.
* The map `(u, w) ↦ (a, c √(1 + b²), b s) / √(1 + c²)`, `u = a + ib`, `w = c + is`, is the double
  covering of the ball branched along two parallel chords.  The tangle is determined by the
  covering.
-/

namespace Published3.TrivialTangleSanity

open Metric Set Topology

/-! ### The involution of the solid torus -/

theorem involutive_solidTorusInvolution : Function.Involutive solidTorusInvolution := fun x => by
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact Complex.conj_conj _
  · exact inv_inv _

/-- The involution is complex conjugation in both factors. -/
theorem solidTorusInvolution_coe (x : closedBall (0 : ℂ) 1 × Circle) :
    ((solidTorusInvolution x).1 : ℂ) = starRingEnd ℂ x.1 ∧
      ((solidTorusInvolution x).2 : ℂ) = starRingEnd ℂ x.2 :=
  ⟨rfl, Circle.coe_inv_eq_conj _⟩

/-- The fixed points are those with two real coordinates. -/
theorem solidTorusInvolution_eq_self_iff_im (x : closedBall (0 : ℂ) 1 × Circle) :
    solidTorusInvolution x = x ↔ (x.1 : ℂ).im = 0 ∧ (x.2 : ℂ).im = 0 := by
  rw [Prod.ext_iff, Subtype.ext_iff, ← Circle.coe_inj, (solidTorusInvolution_coe x).1,
    (solidTorusInvolution_coe x).2, Complex.conj_eq_iff_im, Complex.conj_eq_iff_im]

/-- The fixed points form two arcs: the points `(u, 1)` and `(u, -1)` with `u` real. -/
theorem solidTorusInvolution_eq_self_iff (x : closedBall (0 : ℂ) 1 × Circle) :
    solidTorusInvolution x = x ↔ (x.1 : ℂ).im = 0 ∧ ((x.2 : ℂ) = 1 ∨ (x.2 : ℂ) = -1) := by
  have h3 := BranchedCover.re_sq_add_im_sq x.2
  rw [solidTorusInvolution_eq_self_iff_im]
  refine and_congr_right fun _ => ⟨fun h2 => ?_, ?_⟩
  · rw [h2, zero_pow two_ne_zero, add_zero] at h3
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h3) with h | h
    · exact Or.inl (Complex.ext h h2)
    · exact Or.inr (Complex.ext h (h2.trans (by simp)))
  · rintro (h2 | h2) <;> simp [h2]

/-! ### The pillowcase map -/

/-- There is a pillowcase map of the torus to the 2-sphere. -/
theorem isPillowcaseMap_pillowcaseMap : IsPillowcaseMap BranchedCover.pillowcaseMap :=
  ⟨BranchedCover.isQuotientMap_pillowcaseMap, BranchedCover.pillowcaseMap_eq_iff⟩

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {p : Circle × Circle → S}
  {p' : Circle × Circle → S'}

/-- The pillowcase is unique up to a homeomorphism that respects the maps of the torus. -/
theorem exists_homeomorph_of_isPillowcaseMap (h : IsPillowcaseMap p) (h' : IsPillowcaseMap p') :
    ∃ e : S ≃ₜ S', ∀ x, e (p x) = p' x := by
  have hker (x y) : p x = p y ↔ p' x = p' y := (h.2 x y).trans (h'.2 x y).symm
  let f : C(Circle × Circle, S) := ⟨p, h.1.continuous⟩
  let f' : C(Circle × Circle, S') := ⟨p', h'.1.continuous⟩
  let g : C(S, S') := IsQuotientMap.lift (f := f) h.1 f' fun x y => (hker x y).1
  let g' : C(S', S) := IsQuotientMap.lift (f := f') h'.1 f fun x y => (hker x y).2
  have hg (x) : g (p x) = p' x :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := f) h.1 f' fun x y => (hker x y).1) x
  have hg' (x) : g' (p' x) = p x :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := f') h'.1 f fun x y => (hker x y).2) x
  refine ⟨⟨⟨g, g', fun y => ?_, fun y => ?_⟩, g.continuous, g'.continuous⟩, hg⟩
  · obtain ⟨x, rfl⟩ := h.1.surjective y
    rw [hg, hg']
  · obtain ⟨x, rfl⟩ := h'.1.surjective y
    rw [hg', hg]

/-- The pillowcase is a 2-sphere. -/
theorem nonempty_homeomorph_sphere (h : IsPillowcaseMap p) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  let ⟨e, _⟩ := exists_homeomorph_of_isPillowcaseMap h isPillowcaseMap_pillowcaseMap
  ⟨e⟩

theorem one_ne_neg_one : (1 : Circle) ≠ -1 := by
  rw [Ne, ← Circle.coe_inj]
  norm_num

/-- The pillowcase has four corners, the points with only one preimage. -/
theorem ncard_corners (h : IsPillowcaseMap p) : {y | ∃! x, p x = y}.ncard = 4 := by
  have hinv (x : Circle) : x⁻¹ = x ↔ x = 1 ∨ x = -1 := by
    rw [inv_eq_iff_mul_eq_one, ← Circle.coe_inj, ← Circle.coe_inj, ← Circle.coe_inj]
    exact mul_self_eq_one_iff
  have hset : {y | ∃! x, p x = y} = p '' (({1, -1} : Set Circle) ×ˢ {1, -1}) := by
    ext y
    constructor
    · rintro ⟨x, rfl, hx⟩
      have h1 : x⁻¹ = x := hx _ ((h.2 _ _).2 (Or.inr (inv_inv x).symm))
      exact ⟨x, ⟨(hinv _).1 (congrArg Prod.fst h1), (hinv _).1 (congrArg Prod.snd h1)⟩, rfl⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      have h3 : x⁻¹ = x := Prod.ext ((hinv _).2 h1) ((hinv _).2 h2)
      refine ⟨x, rfl, fun y hy => ?_⟩
      rcases (h.2 x y).1 hy.symm with h4 | h4
      · exact h4
      · exact h4.trans h3
  rw [hset, InjOn.ncard_image, ncard_prod, ncard_pair one_ne_neg_one]
  rintro x ⟨h1, h2⟩ y - hxy
  rcases (h.2 x y).1 hxy with h3 | h3
  · exact h3.symm
  · rw [h3]
    exact (Prod.ext ((hinv _).2 h1) ((hinv _).2 h2)).symm

/-- Every other point has two preimages. -/
theorem isEvenlyCovered_of_ne (h : IsPillowcaseMap p) {x : Circle × Circle} (hx : x⁻¹ ≠ x) :
    IsEvenlyCovered p (p x) (Fin 2) :=
  isEvenlyCovered_fin_two_of_involution h.1 continuous_inv inv_inv h.2 hx

/-- The first projection is not a pillowcase map. -/
theorem not_isPillowcaseMap_fst : ¬ IsPillowcaseMap (Prod.fst : Circle × Circle → Circle) := by
  intro h
  rcases (h.2 (1, 1) (1, -1)).1 rfl with h1 | h1
  · exact one_ne_neg_one (congrArg Prod.snd h1).symm
  · exact one_ne_neg_one ((congrArg Prod.snd h1).trans inv_one).symm

/-! ### The solid torus over the ball -/

/-- The map `(u, w) ↦ (a, c √(1 + b²), b s) / √(1 + c²)` is the quotient map of the solid torus by
the involution. -/
theorem torusMap_eq_iff (x y : closedBall (0 : ℂ) 1 × Circle) :
    BranchedCover.torusMap x = BranchedCover.torusMap y ↔ y = x ∨ y = solidTorusInvolution x :=
  BranchedCover.torusMap_eq_iff x y

/-- **The solid torus is the double covering of the ball branched along two parallel chords.** -/
theorem isSolidTorusCover_torusMap : IsSolidTorusCover BranchedCover.chordPair
    BranchedCover.pillowcaseMap ⟨BranchedCover.torusMap, BranchedCover.continuous_torusMap⟩ :=
  ⟨isPillowcaseMap_pillowcaseMap, fun _ _ => rfl,
    fun x => (BranchedCover.torusMap_mem_openBall_iff x).2,
    BranchedCover.isDoubleBranchedCover_torusMap⟩

/-- The solid torus is the double covering of the ball branched along a trivial tangle of two
strings. -/
theorem exists_isSolidTorusCover_isTrivial :
    ∃ T p P, T.IsTrivial ∧ T.arcs = 2 ∧ IsSolidTorusCover T p P :=
  ⟨_, _, _, BranchedCover.isTrivial_chordPair, rfl, isSolidTorusCover_torusMap⟩

variable {T : Knot.BallTangle 0 1} {q : Circle × Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {P : C(closedBall (0 : ℂ) 1 × Circle, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)}

/-- In the open ball the tangle consists of the points with only one preimage. -/
theorem mem_carrier_iff (h : IsSolidTorusCover T q P)
    {y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} (hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ < 1) :
    (y : EuclideanSpace ℝ (Fin 3)) ∈ T.carrier ↔ ∃! x, P x = y := by
  obtain ⟨τ, -, hτ, hfix, hfib⟩ := h.isDoubleBranchedCover.exists_involution
  obtain ⟨x, hx⟩ := h.isDoubleBranchedCover.surjective ⟨y, hy⟩
  have hx' : P x = y := congrArg Subtype.val hx
  have hT : (y : EuclideanSpace ℝ (Fin 3)) ∈ T.carrier ↔ τ x = x := by rw [hfix, hx]; rfl
  rw [hT]
  constructor
  · refine fun h1 => ⟨x, hx', fun x' hx'' => ?_⟩
    have h2 : P x' ∈ {y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | ‖y.1‖ < 1} := by
      rw [hx'']
      exact hy
    have h3 := (hfib x ⟨x', h2⟩).1 (Subtype.ext (hx''.trans hx'.symm))
    rw [h1, or_self] at h3
    exact congrArg Subtype.val h3
  · rintro ⟨z, -, hz⟩
    exact Subtype.ext ((hz _ ((congrArg Subtype.val (hτ x)).trans hx')).trans (hz _ hx').symm)

/-- A point of the boundary sphere has preimages in the boundary torus only. -/
theorem norm_fst_eq_one (h : IsSolidTorusCover T q P) {x : closedBall (0 : ℂ) 1 × Circle}
    (hx : ¬ ‖(P x : EuclideanSpace ℝ (Fin 3))‖ < 1) : ‖(x.1 : ℂ)‖ = 1 :=
  le_antisymm (mem_closedBall_zero_iff.1 x.1.2) (not_lt.1 fun h1 => hx (h.norm_lt_one x h1))

/-- Two points of the boundary torus with the same image are exchanged by the involution. -/
theorem eq_or_eq_of_norm_eq_one (h : IsSolidTorusCover T q P)
    {x y : closedBall (0 : ℂ) 1 × Circle} (hx : ‖(x.1 : ℂ)‖ = 1) (hy : ‖(y.1 : ℂ)‖ = 1)
    (hxy : P x = P y) : y = x ∨ y = solidTorusInvolution x := by
  have h1 := h.apply_boundary ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩ x.2
  have h2 := h.apply_boundary ⟨y.1, mem_sphere_zero_iff_norm.2 hy⟩ y.2
  rcases (h.isPillowcaseMap.2 _ _).1 (Subtype.ext (h1.symm.trans
    ((congrArg Subtype.val hxy).trans h2))) with h3 | h3
  · have h4 : y.2 = x.2 := (Prod.ext_iff.1 h3).2
    exact Or.inl (Prod.ext (Subtype.ext (congrArg (fun z : Circle × Circle => (z.1 : ℂ)) h3)) h4)
  · have h4 : y.2 = x.2⁻¹ := (Prod.ext_iff.1 h3).2
    refine Or.inr (Prod.ext (Subtype.ext ?_) h4)
    exact (congrArg (fun z : Circle × Circle => (z.1 : ℂ)) h3).trans (Circle.coe_inv_eq_conj _)

/-- No fibre has more than two points. -/
theorem eq_or_eq_or_eq_of_apply_eq (h : IsSolidTorusCover T q P)
    {a b c : closedBall (0 : ℂ) 1 × Circle} (hab : P a = P b) (hac : P a = P c) :
    b = a ∨ c = a ∨ b = c := by
  by_cases hlt : ‖(P a : EuclideanSpace ℝ (Fin 3))‖ < 1
  · obtain ⟨τ, -, -, -, hfib⟩ := h.isDoubleBranchedCover.exists_involution
    rcases (hfib ⟨a, hlt⟩ ⟨b, by rwa [hab] at hlt⟩).1 (Subtype.ext hab.symm) with h1 | h1
    · exact Or.inl (congrArg Subtype.val h1)
    · rcases (hfib ⟨a, hlt⟩ ⟨c, by rwa [hac] at hlt⟩).1 (Subtype.ext hac.symm) with h2 | h2
      · exact Or.inr (Or.inl (congrArg Subtype.val h2))
      · exact Or.inr (Or.inr (congrArg Subtype.val (h1.trans h2.symm)))
  · have ha := norm_fst_eq_one h hlt
    rcases eq_or_eq_of_norm_eq_one h ha (norm_fst_eq_one h (by rwa [← hab])) hab with h1 | h1
    · exact Or.inl h1
    · rcases eq_or_eq_of_norm_eq_one h ha (norm_fst_eq_one h (by rwa [← hac])) hac with h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (h1.trans h2.symm))

/-- The points `(±1, ±1)` of the boundary torus are the only ones in their fibres. -/
theorem existsUnique_corner (h : IsSolidTorusCover T q P) {x : closedBall (0 : ℂ) 1 × Circle}
    (h1 : ‖(x.1 : ℂ)‖ = 1) (h2 : solidTorusInvolution x = x) : ∃! x', P x' = P x := by
  refine ⟨x, rfl, fun y hy => ?_⟩
  have h3 : ‖(y.1 : ℂ)‖ = 1 := norm_fst_eq_one h <| by
    rw [hy, h.apply_boundary ⟨x.1, mem_sphere_zero_iff_norm.2 h1⟩ x.2, mem_sphere_zero_iff_norm.1
      (q _).2]
    exact lt_irrefl 1
  rcases eq_or_eq_of_norm_eq_one h h1 h3 hy.symm with h4 | h4
  · exact h4
  · exact h4.trans h2

/-- The covering of the ball branched along two parallel chords is not branched along a tangle that
misses the middle of one of the chords. -/
theorem not_isSolidTorusCover_of_notMem (hT : (√2)⁻¹ • Knot.BallCurve.vec 0 1 0 ∉ T.carrier) :
    ¬ IsSolidTorusCover T q ⟨BranchedCover.torusMap, BranchedCover.continuous_torusMap⟩ :=
  fun h => hT <| by
    have h1 : solidTorusInvolution (⟨0, by simp⟩, 1) = (⟨0, by simp⟩, 1) :=
      (solidTorusInvolution_eq_self_iff_im _).2 ⟨rfl, Complex.one_im⟩
    have h2 : (BranchedCover.torusMap (⟨0, by simp⟩, 1) : EuclideanSpace ℝ (Fin 3)) ∈ T.carrier :=
      (mem_carrier_iff h (h.norm_lt_one (⟨0, by simp⟩, 1) (by simp))).2 ⟨_, rfl, fun x hx => by
        rcases (torusMap_eq_iff _ _).1 hx.symm with h3 | h3
        · exact h3
        · exact h3.trans h1⟩
    simpa [BranchedCover.torusMap, BranchedCover.torusVec, one_add_one_eq_two] using h2

end Published3.TrivialTangleSanity
