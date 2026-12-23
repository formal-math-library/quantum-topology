import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnEvent
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnTurns
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PolygonPieces

/-!
# Layouts near fine polygons in drawn families

The layouts near an inscribed polygon with many pieces are framed to the left if the curves are,
order their nodes as the curves do, and have their lines next to the curves. If admissible and
regular, they have no horizontal piece.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.eventually_isFramedLeft`
* `Canon.Skein.RibbonLevel.Strands.Family.eventually_keepsOrder`
* `Canon.Skein.RibbonLevel.Strands.Family.eventually_dist_path_le`
* `Canon.Skein.RibbonLevel.Strands.hasSlopes_of_isRegular`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace Layout

variable {S : Shape κ Coupon} {L : Layout S}

/-- A regular admissible layout has no horizontal segment with an event at one end. -/
theorem IsAdmissible.dir_one_ne_zero (hL : L.IsAdmissible) (hreg : L.IsRegular)
    {k : Fin S.numSegments} {b : Bool} {a : S.EventNode} (h : S.node k b = Shape.eventNode a) :
    L.dir k 1 ≠ 0 := fun e => by
  have he : L.pos (S.node k (!b)) 1 = L.height a := by
    rw [L.height_eq, ← h]
    simp only [dir, PiLp.sub_apply, sub_eq_zero] at e
    cases b <;> simp [e]
  have hn := node_eq_of_height hL hreg he
  refine (hL.independent k 0 (left_mem_Icc.2 zero_le_one)).ne_zero 0 ?_
  have : S.node k true = S.node k false := by cases b <;> simp_all
  simp [dir, this]

/-- What holds at all layouts near a layout holds at every small distance from it. -/
theorem eventually_of_nearby {Q : Layout S → Prop} (h : ∀ᶠ L' in L.nearby, Q L') :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ L', L.IsNear L' η → Q L' := by
  obtain ⟨η₀, h₀, hQ⟩ := L.exists_isNear_of_eventually h
  filter_upwards [Ioc_mem_nhdsGT h₀] with η hη L' hL'
  exact hQ L' (hL'.mono hη.2)

end Layout

namespace Strands

variable {K : Strands κ Coupon} {N : ℕ}

/-- With two or more pieces in each curve, a piece has an end that is a vertex. -/
theorem exists_node_eventNode (hN : 0 < N) (k : Fin (K.shape N).numSegments) :
    ∃ b a, (K.shape N).node k b = Shape.eventNode a := by
  obtain ⟨e, j, rfl⟩ := K.exists_segment_eq N k
  rcases e with i | i
  · exact ⟨false, .inl (K.vertexOf N (.inl (i, j))), by
      simp [node_segment_tail, pieceTail, Shape.eventNode]⟩
  · induction j using Fin.cases with
    | zero =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      refine ⟨true, .inl (K.vertexOf _ (.inr (i, 0))), ?_⟩
      rw [node_segment_head, show (0 : Fin (n + 1 + 1)) = (0 : Fin (n + 1)).castSucc from rfl]
      simp only [pieceHead, Equiv.coe_fn_mk, Sum.elim_inr, Fin.lastCases_castSucc]
      rfl
    | succ j =>
      exact ⟨false, .inl (K.vertexOf N (.inr (i, j))), by
        simp [node_segment_tail, pieceTail, Shape.eventNode]⟩

/-- A regular admissible layout with two or more pieces in each curve has no horizontal piece. -/
theorem hasSlopes_of_isRegular (hN : 0 < N) {L : Layout (K.shape N)} (hL : L.IsAdmissible)
    (hreg : L.IsRegular) : L.HasSlopes := fun k =>
  (exists_node_eventNode hN k).elim fun _ ⟨_, h⟩ => hL.dir_one_ne_zero hreg h

/-- The nodes of the grid are nodes of the shape. -/
theorem exists_pos_eq_grid (e : K.Curve) (l : ℤ) :
    ∃ n, ∀ L : Layout (K.shape N), (K.grid N L e l).1 = L.pos n := by
  rcases e with i | i
  · exact ⟨.inl _, fun L => rfl⟩
  · simp only [grid]
    split_ifs
    exacts [⟨_, fun L => rfl⟩, ⟨.inl _, fun L => rfl⟩, ⟨_, fun L => rfl⟩]

namespace Family

variable {F : K.Family} {s : ℝ}

/-- The grid of an inscribed polygon lies on the curves. -/
theorem grid_polygon (hR : F.IsRibbon s) (e : K.Curve) {l : ℤ}
    (hl : e.isRight → l ∈ Icc 0 ((N : ℤ) + 1)) :
    K.grid N (F.polygon N s) e l = F.curve e s (l / (N + 1 : ℝ)) := by
  rcases e with i | i
  exacts [grid_polygon_loop N s i l, grid_polygon_edge hR N i (hl rfl).1 (hl rfl).2]

/-- The layouts near fine polygons in curves framed to the left are framed to the left. -/
theorem eventually_isFramedLeft (hR : F.IsRibbon s)
    (hleft : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < F.velocity q s t 0 * (F.curve q s t).2 1 - F.velocity q s t 1 * (F.curve q s t).2 0) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ L, (F.polygon N s).IsNear L η →
      L.IsFramedLeft := by
  filter_upwards [eventually_frame_det_pos hR hleft] with N hN
  refine Layout.eventually_of_nearby ?_
  simp only [Layout.IsFramedLeft, eventually_all]
  intro k b
  have hc : Continuous fun x : Point × Point => x.1 0 * x.2 1 - x.1 1 * x.2 0 := by fun_prop
  exact ((hc.tendsto _).comp (((F.polygon N s).tendsto_dir k).prodMk_nhds
    ((F.polygon N s).tendsto_frame k b))).eventually_const_lt (hN k b)

/-- The layouts near an inscribed polygon keep the order of the curves. -/
theorem eventually_keepsOrder (hR : F.IsRibbon s) (N : ℕ) {φ : Point → ℝ} (hφ : Continuous φ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ L, (F.polygon N s).IsNear L η → F.KeepsOrder s L φ := by
  set P := F.polygon N s
  have key : ∀ᶠ L in P.nearby, ∀ n n', φ (P.pos n) < φ (P.pos n') →
      φ (L.pos n) < φ (L.pos n') :=
    eventually_all.2 fun n => eventually_all.2 fun n' => eventually_imp_distrib_left.2 fun h =>
      ((hφ.tendsto _).comp (P.tendsto_pos n)).eventually_lt
        ((hφ.tendsto _).comp (P.tendsto_pos n')) h
  refine Layout.eventually_of_nearby (key.mono fun L hL e l l' hl hlt => ?_)
  obtain ⟨n, hn⟩ := exists_pos_eq_grid (K := K) (N := N) e l
  obtain ⟨n', hn'⟩ := exists_pos_eq_grid (K := K) (N := N) e l'
  rw [← grid_polygon hR e fun he => (hl he).1, ← grid_polygon hR e fun he => (hl he).2, hn,
    hn'] at hlt
  rw [hn, hn']
  exact hL n n' hlt

variable (F s) in
/-- Points of a curve at parameters a few pieces apart are near, with many pieces. -/
theorem eventually_dist_curve_le {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ N : ℕ in atTop, ∀ (e : K.Curve) u t,
    (e.isRight → u ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1) → |u - t| * (N + 1) ≤ 3 →
    dist (F.curve e s u).1 (F.curve e s t).1 ≤ ρ := by
  refine eventually_all.2 fun e => ?_
  have hc : ContinuousOn (fun t => (F.curve e s t).1) (K.window e) :=
    ((F.continuousOn_curve e).comp (by fun_prop : ContinuousOn (fun t : ℝ => (s, t)) _)
      fun t ht => ⟨trivial, ht⟩).fst
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_window (K := K) e).1.uniformContinuousOn_of_continuous hc) ρ hρ
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (3 / δ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 3] with N hN hN' u t hut habs
  rw [div_le_iff₀ hδ] at hN
  have hclose : |u - t| ≤ δ ∧ |u - t| ≤ 1 := by constructor <;> nlinarith [abs_nonneg (u - t)]
  rcases e with i | i
  · have hm : ∀ x, F.curve (.inl i) s x = F.curve (.inl i) s (x + (-⌊u⌋ : ℤ)) := fun x =>
      (F.curve_add_intCast (e := .inl i) (by simp) s x).symm
    rw [hm u, hm t]
    obtain ⟨h₁, h₂⟩ := abs_le.1 hclose.2
    have hu₀ := Int.floor_le u
    have hu₁ := Int.lt_floor_add_one u
    refine hu _ ?_ _ ?_ (by rw [Real.dist_eq, add_sub_add_right_eq_sub]; exact hclose.1) <;>
      simp only [window, Sum.elim_inl, mem_Icc] <;> push_cast <;> constructor <;> linarith
  · exact hu u (hut rfl).1 t (hut rfl).2 (by rw [Real.dist_eq]; exact hclose.1)

/-- The lines of layouts near fine polygons are near the curves at nearby parameters. -/
theorem eventually_dist_path_le (hR : F.IsRibbon s) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ L, (F.polygon N s).IsNear L η →
      ∀ (e : K.Curve) (u t : ℝ), (e.isRight → u ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1) →
        |u - t| * (N + 1) ≤ 2 → dist (path L e u).1 (F.curve e s t).1 ≤ ρ := by
  filter_upwards [eventually_dist_curve_le F s (half_pos hρ)] with N hN
  filter_upwards [Ioc_mem_nhdsGT (half_pos hρ)] with η hη L hL e u t hut habs
  have hM : (0 : ℝ) < N + 1 := by positivity
  have ball : ∀ l : ℤ, (e.isRight → l ∈ Icc 0 ((N : ℤ) + 1)) → |(l : ℝ) - u * (N + 1)| ≤ 1 →
      K.grid N L e l ∈ (LinearMap.fst ℝ Point Point) ⁻¹' Metric.closedBall (F.curve e s t).1 ρ := by
    intro l hl hlu
    have h₀ := (le_max_left _ _).trans (K.dist_grid_le (F.polygon N s) hη.1 hL e l)
    rw [grid_polygon hR e hl] at h₀
    refine (dist_triangle _ (F.curve e s (l / (N + 1 : ℝ))).1 _).trans
      ((add_le_add h₀ (hN e _ t (fun he => ⟨?_, (hut he).2⟩) ?_)).trans
        (by linarith [hη.2]))
    · obtain ⟨h₁, h₂⟩ := hl he
      rw [mem_Icc, le_div_iff₀ hM, div_le_one hM, zero_mul]
      exact_mod_cast And.intro h₁ h₂
    · rw [show |(l : ℝ) / (N + 1) - t| * (N + 1) = |(l - u * (N + 1)) + (u - t) * (N + 1)| by
        rw [← abs_of_pos hM, ← abs_mul, abs_of_pos hM, sub_mul, div_mul_cancel₀ _ hM.ne']; ring_nf]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hM]
      linarith
  have hrange : ∀ l : ℤ, e.isRight → (l : ℝ) - 1 < u * (N + 1) ∧ u * (N + 1) < l + 1 →
      l ∈ Icc 0 ((N : ℤ) + 1) := fun l he ⟨h₁, h₂⟩ => by
    obtain ⟨h₃, h₄⟩ := (hut he).1
    have h₅ : ((-1 : ℤ) : ℝ) < l := by push_cast; nlinarith
    have h₆ : (l : ℝ) < (((N : ℤ) + 2 : ℤ) : ℝ) := by push_cast; nlinarith
    rw [mem_Icc]
    have := Int.cast_lt.1 h₅
    have := Int.cast_lt.1 h₆
    omega
  have hl := ball ⌊u * (N + 1 : ℝ)⌋
    (fun he => hrange _ he ⟨by linarith [Int.floor_le (u * (N + 1 : ℝ))],
      Int.lt_floor_add_one _⟩)
    (by rw [abs_le]; constructor <;>
      linarith [Int.floor_le (u * (N + 1 : ℝ)), Int.lt_floor_add_one (u * (N + 1 : ℝ))])
  obtain h0 | h0 := (Int.fract_nonneg (u * (N + 1 : ℝ))).eq_or_lt
  · have : path L e u = K.grid N L e ⌊u * (N + 1 : ℝ)⌋ := by
      rw [path, polyLine, ← h0]
      simp
    rw [this]
    exact hl
  · have hl' := ball (⌊u * (N + 1 : ℝ)⌋ + 1)
      (fun he => hrange _ he ⟨by
        push_cast
        have := Int.floor_add_fract (u * (N + 1 : ℝ))
        linarith, by push_cast; linarith [Int.lt_floor_add_one (u * (N + 1 : ℝ))]⟩)
      (by rw [abs_le]; push_cast; constructor <;>
        linarith [Int.floor_le (u * (N + 1 : ℝ)), Int.lt_floor_add_one (u * (N + 1 : ℝ))])
    have := polyLine_mem _ ((convex_closedBall _ _).linear_preimage _) _
      ⟨Int.fract_nonneg _, (Int.fract_lt_one (u * (N + 1 : ℝ))).le⟩ hl hl'
    rwa [Int.floor_add_fract] at this

end Family

end Strands

end Canon.Skein.RibbonLevel

end
