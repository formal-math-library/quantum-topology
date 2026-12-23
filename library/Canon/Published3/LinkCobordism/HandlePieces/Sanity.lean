/-
Tests for the births, deaths and saddles of movies.
-/
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Links3.Knot.HandleParts
import Canon.Published3.LinkCobordism.CriticalPoint.Sanity
import Canon.Published3.LinkCobordism.HandlePieces

/-!
# Tests for handle pieces

* Near their critical points the cap is a birth, the cup a death and the saddle a saddle piece, and
  no piece is two of these.
* The disc has to contain the circle that is born, and may contain no other part of the link.
* No crossing lies over the disc; the cylinder over a link has no handle piece.
-/

namespace Published3.LinkCobordism.Sanity

open scoped Manifold ContDiff Topology
open Knot Diagram Set

noncomputable section

variable {n₀ n₁ n : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {S : LinkCobordism L₀ L₁} {a b r : ℝ} {c : EuclideanSpace ℝ (Fin 2)} {k : ℕ}

/-- The origin of `ℝ³` lies over every disc around the origin of the plane. -/
theorem zero_mem_vertCylinder (hr : 0 ≤ r) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ vertCylinder (Metric.closedBall 0 r) := by
  show vertProj (0 : EuclideanSpace ℝ (Fin 3)) ∈ Metric.closedBall 0 r
  rw [← vertProjL_apply, map_zero]
  exact Metric.mem_closedBall_self hr

/-- Near its critical point the cap adds a handle of index `0`. -/
theorem isHandlePiece_capCobordism : IsHandlePiece capCobordism (2 / 5) (27 / 50) 0 (1 / 2) 0 := by
  have hp : ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈
      partOver capCobordism (2 / 5) (27 / 50) 0 (1 / 2) :=
    ⟨(mem_capCobordism_half_iff 0).2 rfl, ⟨by norm_num, by norm_num⟩,
      zero_mem_vertCylinder (by norm_num)⟩
  refine ⟨by norm_num, fun t ht x hx => ?_, nonempty_homeomorph_capPart,
    ⟨fun _ => 0, contDiff_const, fun p hp => hp.1.1⟩, _, hp, by norm_num, by norm_num,
    hasMorseIndex_capCobordism, fun p' _ h => isCriticalPoint_capCobordism_iff.1 h⟩
  have hn := norm_vertProj_sq x
  have hx' : 1 / 2 ≤ ‖vertProj x‖ := not_lt.1 fun h => hx (mem_ball_zero_iff.2 h)
  refine iff_of_false (fun h => ?_) fun h => ?_
  · have := ((mem_capCarrier_iff_of_le (by linarith [ht.2])).1 h).2
    nlinarith [ht.2]
  · have := ((mem_capCarrier_iff_of_le (by norm_num)).1 h).2
    nlinarith

/-- Near its critical point the cup adds a handle of index `2`. -/
theorem isHandlePiece_cupCobordism : IsHandlePiece cupCobordism (23 / 50) (3 / 5) 0 (1 / 2) 2 := by
  have hp : ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈
      partOver cupCobordism (23 / 50) (3 / 5) 0 (1 / 2) :=
    ⟨mem_cupCobordism, ⟨by norm_num, by norm_num⟩, zero_mem_vertCylinder (by norm_num)⟩
  refine ⟨by norm_num, fun t ht x hx => ?_, nonempty_homeomorph_cupPart,
    ⟨fun _ => 0, contDiff_const, fun p hp => ((mem_image_capFlip_iff p.1 p.2).1 hp.1).1⟩, _, hp,
    by norm_num, by norm_num, hasMorseIndex_cupCobordism,
    fun p' _ h => isCriticalPoint_cupCobordism_iff.1 h⟩
  have hn := norm_vertProj_sq x
  have hx' : 1 / 2 ≤ ‖vertProj x‖ := not_lt.1 fun h => hx (mem_ball_zero_iff.2 h)
  refine iff_of_false (fun h => ?_) fun h => ?_
  · have := ((mem_cupCobordism_iff_of_ge (by linarith [ht.1])).1 h).2
    nlinarith [ht.1]
  · have := ((mem_cupCobordism_iff_of_ge (by norm_num)).1 h).2
    nlinarith

/-- The cap is the birth of a circle. -/
theorem isCirclePiece_capCobordism : IsCirclePiece capCobordism (2 / 5) (27 / 50) 0 (1 / 2) := by
  refine Or.inl ⟨isHandlePiece_capCobordism, fun x _ h => ?_⟩
  have := ((mem_capCarrier_iff_of_le (by norm_num)).1 h).2
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- The cup is the death of a circle. -/
theorem isCirclePiece_cupCobordism : IsCirclePiece cupCobordism (23 / 50) (3 / 5) 0 (1 / 2) := by
  refine Or.inr ⟨isHandlePiece_cupCobordism, fun x _ h => ?_⟩
  have := ((mem_cupCobordism_iff_of_ge (by norm_num)).1 h).2
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Near its critical point the saddle is a saddle piece. -/
theorem isSaddlePiece_saddleCobordism :
    IsSaddlePiece saddleCobordism (7 / 16) (9 / 16) 0 (√199 / 16) := by
  have hp : ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈
      partOver saddleCobordism (7 / 16) (9 / 16) 0 (√199 / 16) :=
    ⟨mem_saddleCobordism, ⟨by norm_num, by norm_num⟩, zero_mem_vertCylinder (by positivity)⟩
  refine ⟨by positivity, fun t _ x hx => ?_, nonempty_homeomorph_saddlePart_disc,
    ⟨fun _ => 0, contDiff_const, fun p hp => hp.1.1⟩, _, hp, by norm_num, by norm_num,
    hasMorseIndex_saddleCobordism, fun p' _ h => isCriticalPoint_saddleCobordism_iff.1 h⟩
  have h1 : √199 / 16 ≤ ‖vertProj x‖ := not_lt.1 fun h => hx (mem_ball_zero_iff.2 h)
  have h2 : 199 / 256 ≤ ‖vertProj x‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at this
    linarith
  exact (mem_saddleCarrier_iff_of_le_norm h2 t).trans (mem_saddleCarrier_iff_of_le_norm h2 _).symm

/-- The index of a handle piece is unique. -/
theorem index_unique {k' : ℕ} (h : IsHandlePiece S a b c r k) (h' : IsHandlePiece S a b c r k') :
    k = k' := by
  obtain ⟨-, -, -, -, p, hp, -, -, hk, h1⟩ := h
  obtain ⟨-, -, -, -, p', hp', -, -, hk', -⟩ := h'
  obtain rfl := h1 p' hp' (isCriticalPoint_of_hasMorseIndex hk')
  exact eq_of_hasMorseIndex hk hk'

/-- A saddle is neither a birth nor a death. -/
theorem not_isSaddlePiece_of_isCirclePiece (h : IsCirclePiece S a b c r) :
    ¬ IsSaddlePiece S a b c r := fun h' => by
  rcases h with h | h
  · exact absurd (index_unique h.1 h') (by norm_num)
  · exact absurd (index_unique h.1 h') (by norm_num)

/-- The cylinder over a link has no handle piece. -/
theorem not_isHandlePiece_cylinder
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ¬ IsHandlePiece (LinkCobordism.cylinder L) a b c r k := fun ⟨_, _, _, _, _, _, _, _, h, _⟩ =>
  not_isCriticalPoint_cylinder L (isCriticalPoint_of_hasMorseIndex h)

/-- Points of one slice over the disc that lie over one point of the plane are equal: no crossing
lies over the disc. -/
theorem eq_of_vertProj_eq (h : IsHandlePiece S a b c r k) {x y : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : (x, t) ∈ partOver S a b c r) (hy : (y, t) ∈ partOver S a b c r)
    (hxy : vertProj x = vertProj y) : x = y := by
  obtain ⟨-, -, -, ⟨f, -, hf⟩, -⟩ := h
  have h2 : x 2 = y 2 := by rw [hf _ hx, hf _ hy]; simp only [hxy]
  have h0 := congrFun (congrArg WithLp.ofLp hxy) 0
  have h1 := congrFun (congrArg WithLp.ofLp hxy) 1
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The disc has to contain the circle that is born: over a smaller disc it is not at rest
outside. -/
theorem not_isHandlePiece_small : ¬ IsHandlePiece capCobordism (2 / 5) (27 / 50) 0 (1 / 5) 0 := by
  rintro ⟨-, h, -⟩
  have hx : (!₂[2 / 5, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉
      vertCylinder (Metric.ball 0 (1 / 5)) := by
    intro hx
    have h1 := mem_ball_zero_iff.1 (show vertProj !₂[2 / 5, 0, 0] ∈ _ from hx)
    have h2 := norm_vertProj_sq !₂[2 / 5, 0, 0]
    have h3 := norm_nonneg (vertProj !₂[2 / 5, 0, 0])
    norm_num at h2
    nlinarith
  have h1 := (h (27 / 50) ⟨by norm_num, le_rfl⟩ _ hx).1
    ((mem_capCarrier_iff_of_le (by norm_num)).2 ⟨rfl, by norm_num⟩)
  have h2 := ((mem_capCarrier_iff_of_le (by norm_num)).1 h1).2
  norm_num at h2

/-- The disc may contain no other part of the link: the cap with the cylinder over a circle beside
it has no handle piece over a disc that contains both. -/
theorem not_isHandlePiece_beside
    (hS : S.carrier = capCarrier ∪ {p | p.1 ∈ (unknot.translate !₂[4, 0, 0]).carrier}) :
    ¬ IsHandlePiece S (2 / 5) (27 / 50) 0 6 k := by
  rintro ⟨-, -, ⟨e⟩, -⟩
  have hconn : IsPreconnected (partOver S (2 / 5) (27 / 50) 0 6) := by
    have : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    exact isPreconnected_iff_preconnectedSpace.2
      (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)
  have h0 : ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈ partOver S (2 / 5) (27 / 50) 0 6 :=
    ⟨hS ▸ Or.inl ((mem_capCobordism_half_iff 0).2 rfl), ⟨by norm_num, by norm_num⟩,
      zero_mem_vertCylinder (by norm_num)⟩
  have hK0 : ∀ θ, (unknot.translate !₂[4, 0, 0] 0 θ) 0 = Real.cos θ + 4 := fun _ => rfl
  have hK1 : ∀ θ, (unknot.translate !₂[4, 0, 0] 0 θ) 1 = Real.sin θ + 0 := fun _ => rfl
  have h1 : (unknot.translate !₂[4, 0, 0] 0 0, (1 / 2 : ℝ)) ∈ partOver S (2 / 5) (27 / 50) 0 6 := by
    refine ⟨hS ▸ Or.inr (Link.mem_carrier.2 ⟨0, 0, rfl⟩), ⟨by norm_num, by norm_num⟩,
      mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (by norm_num)).2⟩
    rw [norm_vertProj_sq, hK0, hK1, Real.cos_zero, Real.sin_zero]
    norm_num
  obtain ⟨⟨x, t⟩, hp, hx⟩ := hconn.intermediate_value h0 h1
    (f := fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 0) (by fun_prop)
    (show (2 : ℝ) ∈ Icc _ _ from ⟨by norm_num, by rw [hK0, Real.cos_zero]; norm_num⟩)
  simp only at hx
  rcases hS ▸ hp.1 with h | h
  · have h2 := ((mem_capCarrier_iff_of_le (by linarith [hp.2.1.2])).1 h).2
    rw [hx] at h2
    nlinarith [sq_nonneg (x 1), hp.2.1.2]
  · obtain ⟨i, θ, h2⟩ := Link.mem_carrier.1 h
    rw [Subsingleton.elim i 0] at h2
    have h3 := hK0 θ
    rw [h2, hx] at h3
    linarith [Real.neg_one_le_cos θ]

end

end Published3.LinkCobordism.Sanity
