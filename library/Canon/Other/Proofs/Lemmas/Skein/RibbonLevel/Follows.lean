import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CurveBounds
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PolyLine
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Subdivision

/-!
# Layouts that follow a system of curves

A layout of the shape of an inscribed polygon runs along polygonal lines, one for each curve.
Layouts near a polygon with short pieces follow the curves: their lines are near the curves and
their chords near the tangents, both uniformly in the time.

## Main definitions

* `Canon.Skein.RibbonLevel.Strands.path`: the framed polygonal line of a layout along a curve.
* `Canon.Skein.RibbonLevel.Strands.Family.Follows`: layouts that follow the curves of a time.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace Strands

/-- The number of a piece lies in range: on an arc from `0` to `N`. -/
def InRange {K : Strands κ Coupon} (N : ℕ) (e : K.Curve) (l : ℤ) : Prop :=
  e.isRight → 0 ≤ l ∧ l ≤ N

variable {K : Strands κ Coupon} {N : ℕ}

/-- A stop is not a vertex. -/
lemma stopNode_ne_inl (a : Stop K.label K.numBottom K.numTop) (v : Fin (K.shape N).numVertices) :
    (K.shape N).stopNode a ≠ .inl v := by
  rcases a with p | a <;> exact fun h => Sum.inr_ne_inl h

/-- The segment with a number in range along a curve. -/
abbrev pieceAt (K : Strands κ Coupon) (N : ℕ) (e : K.Curve) (l : ℤ) :
    Fin (K.shape N).numSegments :=
  K.segment N e (wrap N l)

/-- The number of a piece is that piece. -/
lemma wrap_natCast (j : Fin (N + 1)) : wrap N (j : ℕ) = j :=
  Fin.ext (by simp only [wrap]; rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp)

/-- A number in range on an arc is the number of its piece. -/
lemma natCast_wrap {l : ℤ} (h₀ : 0 ≤ l) (h₁ : l ≤ N) : ((wrap N l : ℕ) : ℤ) = l := by
  simp only [wrap]
  rw [Int.emod_eq_of_lt h₀ (by omega)]
  omega

/-- The next number gives the next node. -/
lemma wrap_add_one (l : ℤ) : wrap N (l + 1) = wrap N l + 1 := by
  have h2 := Int.emod_lt_of_pos l (b := (N + 1 : ℤ)) (by omega)
  have h1 := Int.emod_nonneg l (b := (N + 1 : ℤ)) (by omega)
  refine Fin.ext ?_
  have e : ((((l % (N + 1 : ℤ)).toNat + 1) % (N + 1) : ℕ) : ℤ) = (l + 1) % (N + 1 : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg h1, Int.emod_add_emod]
  simp only [wrap, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  omega

/-- A whole round along a circle leads to the same node. -/
lemma wrap_add_mul (l m : ℤ) : wrap N (l + m * (N + 1)) = wrap N l := by
  simp [wrap]

/-- The node where a piece begins and where it finishes, as nodes of the grid. -/
lemma grid_pieceAt (L : Layout (K.shape N)) {e : K.Curve} {l : ℤ} (h : InRange N e l)
    (b : Bool) : K.grid N L e (l + if b then 1 else 0) =
      (L.pos ((K.shape N).node (K.pieceAt N e l) b), L.frame (K.pieceAt N e l) b) := by
  have hw : ∀ d : ℤ, K.grid N L e (l + d) = K.grid N L e (((wrap N l : ℕ) : ℤ) + d) := by
    intro d
    rcases e with i | i
    · have e1 : ((wrap N l : ℕ) : ℤ) + d = l + d + -(l / (N + 1 : ℤ)) * (N + 1) := by
        simp only [wrap]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg l (by omega)), Int.emod_def]
        ring
      simp only [grid, e1, wrap_add_mul]
    · obtain ⟨h₀, h₁⟩ := h rfl
      rw [natCast_wrap h₀ h₁]
  cases b
  · simpa using (hw 0).trans (by simpa using grid_tail L e (wrap N l))
  · simpa using (hw 1).trans (grid_head L e (wrap N l))

/-- Consecutive pieces share a node. -/
lemma node_pieceAt_succ {e : K.Curve} {l : ℤ} (h : InRange N e l) (h' : InRange N e (l + 1)) :
    (K.shape N).node (K.pieceAt N e l) true = (K.shape N).node (K.pieceAt N e (l + 1)) false := by
  rw [node_segment_head, node_segment_tail]
  rcases e with i | i
  · simp [pieceHead, pieceTail, wrap_add_one]
  · obtain ⟨h₀, -⟩ := h rfl
    obtain ⟨-, h₁⟩ := h' rfl
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h₀
    have hn : n < N := by omega
    have e1 : wrap N (n : ℤ) = (⟨n, hn⟩ : Fin N).castSucc :=
      wrap_natCast (⟨n, by omega⟩ : Fin (N + 1))
    have e2 : wrap N ((n : ℤ) + 1) = (⟨n, hn⟩ : Fin N).succ := by
      simpa using wrap_natCast (⟨n + 1, by omega⟩ : Fin (N + 1))
    simp [pieceHead, pieceTail, e1, e2, -Fin.castSucc_mk, -Fin.succ_mk]

/-- The first piece of an arc begins at the arc's beginning. -/
lemma node_first (i : Fin K.numEdges) :
    (K.shape N).node (K.pieceAt N (.inr i) 0) false =
      (K.shape N).stopNode (K.arcStop i false) := by
  have e1 : wrap N 0 = 0 := by simpa using wrap_natCast (0 : Fin (N + 1))
  simp [node_segment_tail, pieceTail, e1, arcStop]

/-- The last piece of an arc finishes at the arc's end. -/
lemma node_last (i : Fin K.numEdges) :
    (K.shape N).node (K.pieceAt N (.inr i) N) true =
      (K.shape N).stopNode (K.arcStop i true) := by
  have e1 : wrap N (N : ℤ) = Fin.last N := by simpa using wrap_natCast (Fin.last N)
  simp [node_segment_head, pieceHead, e1, arcStop]

/-- Every vertex lies between two consecutive pieces of a curve. -/
lemma exists_pieceAt (v : Fin (K.shape N).numVertices) : ∃ e l, InRange N e (l - 1) ∧
    InRange N e l ∧ 0 ≤ l ∧ l ≤ N ∧ (e.isRight → 0 < l) ∧
    (K.shape N).segmentAt v true = K.pieceAt N e (l - 1) ∧
    (K.shape N).segmentAt v false = K.pieceAt N e l := by
  obtain ⟨e, j, hj⟩ := K.exists_segment_eq N ((K.shape N).segmentAt v false)
  have hn := ((K.shape N).node_false_eq_inl_iff (v := v)).2 hj.symm
  have hr : ∀ l, 0 ≤ l → l ≤ (N : ℤ) → InRange N e l := fun l h₀ h₁ _ => ⟨h₀, h₁⟩
  have hl : (e.isRight → (0 : ℤ) < (j : ℕ)) := fun he => by
    rcases e with i | i
    · simp at he
    by_contra h0
    obtain rfl : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [node_segment_tail] at hn
    exact stopNode_ne_inl _ _ hn
  have h₁ : InRange N e ((j : ℤ) - 1) := fun he => ⟨by have := hl he; omega, by omega⟩
  have h₂ : InRange N e j := hr _ (by omega) (by omega)
  refine ⟨e, j, h₁, h₂, by omega, by omega, hl, ((K.shape N).node_true_eq_inl_iff).1 ?_, ?_⟩
  · rw [node_pieceAt_succ h₁ (by simpa using h₂), sub_add_cancel, pieceAt, wrap_natCast, hn]
  · rw [pieceAt, wrap_natCast, hj]

variable (L : Layout (K.shape N))

/-- The framed polygonal line of a layout along a curve, with the parameter of the curve. -/
def path (e : K.Curve) (t : ℝ) : Point × Point :=
  polyLine (K.grid N L e) (t * (N + 1))

/-- The polygonal line passes the nodes at the grid of parameters. -/
lemma path_intCast_div (e : K.Curve) (l : ℤ) :
    path L e (l / (N + 1 : ℝ)) = K.grid N L e l := by
  rw [path, div_mul_cancel₀ _ (by positivity), polyLine_intCast]

/-- A piece is part of the polygonal line of its curve. -/
lemma path_pieceAt {e : K.Curve} {l : ℤ} (h : InRange N e l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    path L e ((l + t) / (N + 1)) =
      (L.point (K.pieceAt N e l) t, L.frameAt (K.pieceAt N e l) t) := by
  have h0 := grid_pieceAt L h false
  have h1 := grid_pieceAt L h true
  simp only [Bool.false_eq_true, if_false, if_true, add_zero] at h0 h1
  rw [path, div_mul_cancel₀ _ (by positivity), polyLine_intCast_add _ l ht, h0, h1]
  simp only [Layout.point, Layout.frameAt, Layout.dir, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq,
    and_true]
  module

/-- The vector of a piece is the difference of two nodes of the grid. -/
lemma dir_pieceAt {e : K.Curve} {l : ℤ} (h : InRange N e l) :
    L.dir (K.pieceAt N e l) = (K.grid N L e (l + 1)).1 - (K.grid N L e l).1 := by
  have h0 := grid_pieceAt L h false
  have h1 := grid_pieceAt L h true
  simp only [Bool.false_eq_true, if_false, if_true, add_zero] at h0 h1
  rw [h0, h1, Layout.dir]

/-- The line of an arc begins and ends at the arc's stops. -/
lemma path_endParam (i : Fin K.numEdges) (b : Bool) :
    path L (.inr i) (endParam b) = (L.pos ((K.shape N).stopNode (K.arcStop i b)),
      L.stopFrame (K.arcStop i b)) := by
  cases b
  · have h := path_intCast_div L (.inr i) 0
    simpa [grid, arcStop, endParam] using h
  · have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    have h := path_intCast_div L (.inr i) (N + 1)
    simpa [grid, arcStop, endParam, hN, show ¬((N : ℤ) + 1 ≤ 0) by omega] using h

/-- The line of a circle closes after one round. -/
lemma path_add_intCast {e : K.Curve} {m : ℤ} (h : e.isRight → m = 0) (t : ℝ) :
    path L e (t + m) = path L e t := by
  rcases e with i | i
  · have e1 : (t + m) * (N + 1 : ℝ) = t * (N + 1) + ((m * (N + 1) : ℤ) : ℝ) := by
      push_cast; ring
    rw [path, path, e1, polyLine_add_intCast]
    congr 1
    exact funext fun l => by simp only [grid, wrap_add_mul]
  · simp [h rfl]

namespace Family

variable (F : K.Family)

/-- The layout follows the curves of the time `s`: its lines are `d`-near the curves, with
framings `ε`-near theirs, and for parameters less than `δ` apart its chords, like the velocities,
differ from the tangents by at most `ε` in slope. -/
structure Follows (s ε δ d : ℝ) : Prop where
  dist_fst_le : ∀ e, ∀ t ∈ K.window e, dist (path L e t).1 (F.curve e s t).1 ≤ d
  dist_snd_le : ∀ e, ∀ t ∈ K.window e, dist (path L e t).2 (F.curve e s t).2 ≤ ε
  chord : ∀ e, ∀ t ∈ K.window e, ∀ t' ∈ K.window e, |t' - t| ≤ δ →
    ‖(path L e t').1 - (path L e t).1 - (t' - t) • F.velocity e s t‖ ≤ ε * |t' - t|
  dist_velocity_le : ∀ e, ∀ t ∈ K.window e, ∀ t' ∈ K.window e, |t' - t| ≤ δ →
    dist (F.velocity e s t') (F.velocity e s t) ≤ ε

variable {F} {L}

/-- The parameters followed are whole multiples of the period at their ends. -/
lemma window_eq (e : K.Curve) :
    ∃ a b : ℤ, K.window e = Icc (a : ℝ) b ∧ (e.isRight → a = 0 ∧ b = 1) := by
  rcases e with i | i
  · exact ⟨-1, 2, by simp [window], by simp⟩
  · exact ⟨0, 1, by simp [window], fun _ => ⟨rfl, rfl⟩⟩

/-- A layout that is very near a polygon with short pieces follows the curves. -/
lemma follows_of_isNear {s ε δ d η : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hR : F.IsRibbon s)
    (hε : 0 < ε)
    (hT : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ K.window e, ∀ t' ∈ K.window e, |t' - t| ≤ δ →
      ‖(F.curve e s t').1 - (F.curve e s t).1 - (t' - t) • F.velocity e s t‖ ≤ ε * |t' - t| ∧
      dist (F.velocity e s t') (F.velocity e s t) ≤ ε ∧
      dist (F.curve e s t').2 (F.curve e s t).2 ≤ ε)
    (hN : 2 ≤ δ * (N + 1)) (hη : 0 < η) (hηN : 2 * η * (N + 1) ≤ ε)
    (hd : 5 * ε ≤ d * (N + 1)) (hL : (F.polygon N s).IsNear L η) :
    F.Follows L s (5 * ε) (δ / 2) d := by
  set M : ℝ := N + 1 with hMdef
  have hM : 1 ≤ M := by simp [hMdef]
  have hM0 : 0 < M := one_pos.trans_le hM
  have hδ : 0 < δ := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hM0.le]
  have hh : M⁻¹ ≤ δ / 2 := by rw [inv_le_iff_one_le_mul₀ hM0]; linarith
  have hηM : η ≤ ε * M⁻¹ / 2 := by
    have h : η ≤ ε / (2 * M) := by rw [le_div_iff₀ (by positivity)]; linarith
    calc η ≤ ε / (2 * M) := h
      _ = ε * M⁻¹ / 2 := by field_simp
  have hgrid : ∀ e (l : ℤ), (l : ℝ) / M ∈ K.window e →
      dist (K.grid N L e l) (F.curve e s (l / M)) ≤ η := by
    intro e l hl
    refine le_of_eq_of_le ?_ (K.dist_grid_le (F.polygon N s) hη hL e l)
    congr 1
    rcases e with i | i
    · exact (grid_polygon_loop N s i l).symm
    · refine (grid_polygon_edge hR N i ?_ ?_).symm
      · have : (0 : ℝ) ≤ l := by simpa using (le_div_iff₀ hM0).1 hl.1
        exact_mod_cast this
      · have : (l : ℝ) ≤ M := by simpa using (div_le_iff₀ hM0).1 hl.2
        rw [hMdef] at this
        exact_mod_cast this
  have hint : ∀ e (x : ℝ), x / M ∈ K.window e → ∀ l : ℤ, ⌊x⌋ ≤ l →
      ((l : ℝ) ≤ x → (l : ℝ) / M ∈ K.window e) ∧
        (∀ y, y / M ∈ K.window e → (l : ℝ) < y →
          (l : ℝ) / M ∈ K.window e ∧ ((l + 1 : ℤ) : ℝ) / M ∈ K.window e) := by
    intro e x hx l hl
    obtain ⟨a, b, hab, -⟩ := window_eq (K := K) e
    simp only [hab, mem_Icc, le_div_iff₀ hM0, div_le_iff₀ hM0] at hx ⊢
    have h0 : (a : ℝ) * M ≤ l := by
      have : ((a * (N + 1) : ℤ) : ℝ) ≤ x := by push_cast; exact hx.1
      calc (a : ℝ) * M = ((a * (N + 1) : ℤ) : ℝ) := by push_cast [hMdef]; ring
        _ ≤ l := by exact_mod_cast (Int.le_floor.2 this).trans hl
    refine ⟨fun hlx => ⟨h0, hlx.trans hx.2⟩, fun y hy hly => ⟨⟨h0, ?_⟩, ?_, ?_⟩⟩
    · exact hly.le.trans hy.2
    · push_cast; linarith
    · have : (l : ℝ) < ((b * (N + 1) : ℤ) : ℝ) := by push_cast; linarith [hy.2]
      calc ((l + 1 : ℤ) : ℝ) ≤ ((b * (N + 1) : ℤ) : ℝ) := by
            exact_mod_cast (show l + 1 ≤ b * (N + 1) by exact_mod_cast this)
        _ = b * M := by push_cast [hMdef]; ring
  have hchord : ∀ e, ∀ t ∈ K.window e, ∀ t' ∈ K.window e, |t' - t| ≤ δ / 2 →
      ‖(path L e t').1 - (path L e t).1 - (t' - t) • F.velocity e s t‖ ≤
        3 * ε * |t' - t| := by
    intro e t ht t' ht' htt
    have hP : ∀ u, (path L e u).1 = polyLine (fun l => (K.grid N L e l).1) (u * M) := fun u => rfl
    have key : ∀ p q, p ∈ K.window e → q ∈ K.window e → p ≤ q → |p - t| ≤ δ / 2 →
        |q - t| ≤ δ / 2 →
        ‖(path L e q).1 - (path L e p).1 - (q - p) • F.velocity e s t‖ ≤ 3 * ε * (q - p) := by
      intro p q hp hq hpq hpt hqt
      have h := norm_polyLine_sub_le (fun l => (K.grid N L e l).1) (w := M⁻¹ • F.velocity e s t)
        (ε := 3 * ε * M⁻¹) (mul_le_mul_of_nonneg_right hpq hM0.le) ?_
      · rwa [smul_smul, ← sub_mul, mul_inv_cancel_right₀ hM0.ne', ← hP, ← hP,
          show 3 * ε * M⁻¹ * ((q - p) * M) = 3 * ε * (q - p) by field_simp] at h
      intro l hl hlq
      obtain ⟨hw0, hw1⟩ := (hint e _ (by rwa [mul_div_cancel_right₀ _ hM0.ne']) l hl).2 _
        (by rwa [mul_div_cancel_right₀ _ hM0.ne']) hlq
      have e1 : ((l + 1 : ℤ) : ℝ) / M - (l : ℝ) / M = M⁻¹ := by push_cast; field_simp; ring
      have hlow : p - M⁻¹ < (l : ℝ) / M := by
        have h1 : p * M - 1 < l :=
          (Int.sub_one_lt_floor _).trans_le (by exact_mod_cast hl)
        rw [lt_div_iff₀ hM0, sub_mul, inv_mul_cancel₀ hM0.ne']
        exact h1
      have hhigh : (l : ℝ) / M < q := by rwa [div_lt_iff₀ hM0]
      have hb : |(l : ℝ) / M - t| ≤ δ := by
        rw [abs_le] at hpt hqt ⊢
        constructor <;> linarith
      obtain ⟨g1, -, -⟩ := hT e s hs _ hw0 _ hw1
        (by rw [e1, abs_of_pos (by positivity)]; linarith)
      obtain ⟨-, g2, -⟩ := hT e s hs t ht _ hw0 hb
      rw [e1, abs_of_pos (inv_pos.2 hM0)] at g1
      have a0 := (norm_fst_le (K.grid N L e l - F.curve e s (l / M))).trans
        (by simpa [dist_eq_norm] using hgrid e l hw0)
      have a1 := (norm_fst_le (K.grid N L e (l + 1) - F.curve e s (((l + 1 : ℤ) : ℝ) / M))).trans
        (by simpa [dist_eq_norm] using hgrid e (l + 1) hw1)
      simp only [Prod.fst_sub] at a0 a1
      have g3 : ‖M⁻¹ • (F.velocity e s (l / M) - F.velocity e s t)‖ ≤ M⁻¹ * ε := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM0.le)]
        exact mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) (inv_nonneg.2 hM0.le)
      have e2 : (K.grid N L e (l + 1)).1 - (K.grid N L e l).1 - M⁻¹ • F.velocity e s t =
          ((K.grid N L e (l + 1)).1 - (F.curve e s (((l + 1 : ℤ) : ℝ) / M)).1) -
            ((K.grid N L e l).1 - (F.curve e s (l / M)).1) +
            ((F.curve e s (((l + 1 : ℤ) : ℝ) / M)).1 - (F.curve e s (l / M)).1 -
              M⁻¹ • F.velocity e s (l / M)) +
            M⁻¹ • (F.velocity e s (l / M) - F.velocity e s t) := by module
      simp only [e2]
      refine (norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le a1 a0) g1) g3).trans ?_
      nlinarith [hηM]
    rcases le_total t t' with h | h
    · simpa [abs_of_nonneg (sub_nonneg.2 h)] using key t t' ht ht' h (by simp; positivity) htt
    · have hk := key t' t ht' ht h htt (by simp; positivity)
      rw [← norm_neg] at hk
      rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
      refine le_of_eq_of_le ?_ hk
      congr 1
      module
  refine ⟨fun e t ht => ?_, fun e t ht => ?_, fun e t ht t' ht' htt => ?_,
    fun e t ht t' ht' htt => ?_⟩
  · have hx : t * M / M ∈ K.window e := by rwa [mul_div_cancel_right₀ _ hM0.ne']
    have hl := (hint e _ hx _ le_rfl).1 (Int.floor_le _)
    set l := ⌊t * M⌋
    have h0 : 0 ≤ t - (l : ℝ) / M := by
      rw [sub_nonneg, div_le_iff₀ hM0]; exact Int.floor_le _
    have h1 : t - (l : ℝ) / M ≤ M⁻¹ := by
      rw [sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ hM0]
      linarith [Int.lt_floor_add_one (t * M)]
    have hb : |t - (l : ℝ) / M| ≤ δ / 2 := by rw [abs_of_nonneg h0]; linarith
    have g1 := hchord e _ hl t ht hb
    have g2 := (hT e s hs _ hl t ht (by linarith)).1
    have g0 := (norm_fst_le (K.grid N L e l - F.curve e s (l / M))).trans
      (by simpa [dist_eq_norm] using hgrid e l hl)
    rw [path_intCast_div L e l, abs_of_nonneg h0] at g1
    rw [abs_of_nonneg h0] at g2
    simp only [Prod.fst_sub] at g0
    rw [dist_eq_norm]
    have e3 : (path L e t).1 - (F.curve e s t).1 =
        ((path L e t).1 - (K.grid N L e l).1 - (t - l / M) • F.velocity e s (l / M)) +
          ((K.grid N L e l).1 - (F.curve e s (l / M)).1) -
          ((F.curve e s t).1 - (F.curve e s (l / M)).1 -
            (t - l / M) • F.velocity e s (l / M)) := by module
    rw [e3]
    refine (norm_sub_le_of_le (norm_add_le_of_le g1 g0) g2).trans ?_
    have : 5 * ε * M⁻¹ ≤ d := by rw [← div_eq_mul_inv, div_le_iff₀ hM0]; exact hd
    nlinarith
  · have hx : t * M / M ∈ K.window e := by rwa [mul_div_cancel_right₀ _ hM0.ne']
    have hl := (hint e _ hx _ le_rfl).1 (Int.floor_le _)
    obtain ⟨p, hp, hpe⟩ : ∃ p ∈ Ico (0 : ℝ) 1, t * M = ⌊t * M⌋ + p :=
      ⟨Int.fract (t * M), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (Int.floor_add_fract _).symm⟩
    set l := ⌊t * M⌋
    have hball : ∀ m : ℤ, (m : ℝ) / M ∈ K.window e → |(m : ℝ) / M - t| ≤ δ →
        K.grid N L e m ∈ Prod.snd ⁻¹' Metric.closedBall (F.curve e s t).2 (5 * ε) := by
      intro m hm hmt
      have g0 := (le_max_right _ _).trans (hgrid e m hm)
      have g := (hT e s hs t ht _ hm hmt).2.2
      have : η ≤ ε := hηM.trans (by
        have : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
        nlinarith)
      exact (dist_triangle _ _ _).trans ((add_le_add g0 g).trans (by linarith))
    have e1 : (l : ℝ) / M - t = -(p * M⁻¹) := by
      field_simp; linarith
    have hp1 : p * M⁻¹ ≤ M⁻¹ := by
      nlinarith [inv_pos.2 hM0, hp.2]
    have hl' := hball l hl (by
      rw [e1, abs_neg, abs_of_nonneg (mul_nonneg hp.1 (by positivity))]; linarith)
    have hpath : path L e t = polyLine (K.grid N L e) (l + p) := by rw [← hpe]; rfl
    rw [hpath]
    rcases hp.1.eq_or_lt with rfl | hp0
    · simpa [polyLine_intCast] using hl'
    have hw := ((hint e _ hx l le_rfl).2 _ hx (by linarith)).2
    have e2 : ((l + 1 : ℤ) : ℝ) / M - t = (1 - p) * M⁻¹ := by
      push_cast; field_simp; linarith
    exact polyLine_mem _
      ((convex_closedBall _ _).linear_preimage (LinearMap.snd ℝ Point Point)) l
      ⟨hp.1, hp.2.le⟩ hl' (hball _ hw (by
        rw [e2, abs_of_nonneg (mul_nonneg (by linarith [hp.2]) (by positivity))]
        nlinarith [inv_pos.2 hM0]))
  · exact (hchord e t ht t' ht' htt).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · exact (hT e s hs t ht t' ht' (htt.trans (by linarith))).2.1.trans (by linarith)

end Family

end Strands

end Canon.Skein.RibbonLevel

end
