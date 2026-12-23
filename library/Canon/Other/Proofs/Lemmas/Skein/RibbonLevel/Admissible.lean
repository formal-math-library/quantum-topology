import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Follows

/-!
# Layouts that follow a ribbon graph are admissible

A layout that follows the curves of a ribbon graph closely is a polygonal ribbon graph: a point
that two of its lines share lies on one short piece of a curve, where the chords are almost
tangent, or at a coupon, where the strands diverge.

## Main definitions

* `Canon.Skein.RibbonLevel.Strands.Family.Bounds`: margins of a ribbon graph at one time.

## Main results

* `Canon.Skein.RibbonLevel.Strands.Family.Follows.isAdmissible`
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {K : Strands κ Coupon}

namespace Strands

namespace Family

/-- The margins of a ribbon graph at one time: the open conditions hold up to `ε`, and up to `r`
points are close only for parameters less than `δ` apart or less than `δ` from ends at a coupon. -/
structure Bounds (F : K.Family) (s ε δ r : ℝ) : Prop where
  independent : ∀ e, ∀ t ∈ K.window e, ∀ a b, dist a (F.velocity e s t) ≤ 2 * ε →
    dist b (F.curve e s t).2 ≤ 2 * ε → LinearIndependent ℝ ![a, b]
  narrow : ∀ e, ∀ t ∈ K.window e, ∀ a b, dist a (F.velocity e s t) ≤ 2 * ε →
    dist b (F.velocity e s t) ≤ 2 * ε → Layout.IsNarrow a b
  sign : ∀ a w, dist w (F.outward s a) ≤ ε →
    Sum.elim (fun p => Sum.elim (fun _ => w 1 < 0) (fun _ => 0 < w 1) p.2)
      (Sum.elim (fun _ => 0 < w 1) fun _ => w 1 < 0) a
  order : ∀ c,
    (∀ i i', i < i' → ∀ w w' : Point, dist w (F.outward s (.inl ⟨c, .inl i⟩)) ≤ ε →
      dist w' (F.outward s (.inl ⟨c, .inl i'⟩)) ≤ ε → w 0 / -w 1 < w' 0 / -w' 1) ∧
    (∀ j j', j < j' → ∀ w w' : Point, dist w (F.outward s (.inl ⟨c, .inr j⟩)) ≤ ε →
      dist w' (F.outward s (.inl ⟨c, .inr j'⟩)) ≤ ε → w 0 / w 1 < w' 0 / w' 1)
  diverge : ∀ c p p', p ≠ p' → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < x + y →
    ε * (x + y) < ‖x • F.outward s (.inl ⟨c, p⟩) - y • F.outward s (.inl ⟨c, p'⟩)‖
  meets : ∀ e e', ∀ t ∈ K.window e, ∀ t' ∈ K.window e',
    dist (F.curve e s t).1 (F.curve e' s t').1 ≤ r → K.Meets δ e e' t t'
  nearStop : ∀ e c, ∀ t ∈ K.window e, dist (F.curve e s t).1 (F.coupon c s) ≤ r →
    K.NearStop (fun a => ∃ p, a = .inl ⟨c, p⟩) δ e t
  coupon : ∀ c, (∀ c', c' ≠ c → r < dist (F.coupon c' s) (F.coupon c s)) ∧
    ∀ z, dist z (F.coupon c s) ≤ r → z 1 ∈ Ioo (-1 : ℝ) 1
  bottom : ∀ e, ∀ t ∈ K.window e, ¬K.NearStop (fun a => ∃ i, a = .inr (.inl i)) δ e t →
    ∀ z, dist z (F.curve e s t).1 ≤ r → -1 < z 1
  top : ∀ e, ∀ t ∈ K.window e, ¬K.NearStop (fun a => ∃ j, a = .inr (.inr j)) δ e t →
    ∀ z, dist z (F.curve e s t).1 ≤ r → z 1 < 1

end Family

variable {N : ℕ} (L : Layout (K.shape N))

/-- A vertex is the node of the grid at the piece that leaves it. -/
lemma grid_vertex {e : K.Curve} {l : ℤ} (h : InRange N e l)
    {v : Fin (K.shape N).numVertices} (hv : (K.shape N).segmentAt v false = K.pieceAt N e l) :
    K.grid N L e l = L.vertex v := by
  have g := grid_pieceAt L h false
  simp only [Bool.false_eq_true, if_false, add_zero] at g
  rw [g, ← hv, ((K.shape N).node_false_eq_inl_iff).2 rfl]
  simp [Layout.pos, Layout.frame, Shape.segmentAt]

/-- The vector at a stop belongs to the first or the last piece of its arc. -/
lemma outward_arcStop (i : Fin K.numEdges) (b : Bool) :
    L.outward (K.arcStop i b) = (bif b then -1 else 1 : ℝ) •
      L.dir (K.pieceAt N (.inr i) (bif b then (N : ℤ) else 0)) := by
  have e0 : wrap N 0 = 0 := by simpa using wrap_natCast (0 : Fin (N + 1))
  have e1 : wrap N (N : ℤ) = Fin.last N := by simpa using wrap_natCast (Fin.last N)
  cases b <;> unfold Layout.outward
  · split_ifs with h
    · exact absurd ((K.tail i).2.symm.trans h) Bool.false_ne_true
    · simp only [cond_false, one_smul]
      refine congrArg L.dir ?_
      rw [Equiv.symm_apply_eq, pieceAt, e0, tail_segment]
      simp [pieceTail, arcStop]
      rfl
  · split_ifs with h
    · simp only [cond_true, neg_one_smul, neg_inj]
      refine congrArg L.dir ?_
      rw [Equiv.symm_apply_eq, pieceAt, e1, head_segment]
      simp [pieceHead, arcStop]
      rfl
    · exact absurd (K.head i).2 h

/-- A piece near the unit interval lies among the parameters followed. -/
lemma piece_subset_window {e : K.Curve} {l : ℤ} (h : InRange N e l) (h₀ : -1 ≤ l)
    (h₁ : l ≤ (N : ℤ) + 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((l : ℝ) + t) / (N + 1) ∈ K.window e := by
  have hM : (0 : ℝ) < N + 1 := by positivity
  rcases e with i | i
  · have a : (-1 : ℝ) ≤ l := by exact_mod_cast h₀
    have b : (l : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h₁
    simp only [window, Sum.elim_inl, mem_Icc, le_div_iff₀ hM, div_le_iff₀ hM]
    constructor <;> linarith [ht.1, ht.2, (N.cast_nonneg : (0 : ℝ) ≤ N)]
  · obtain ⟨a, b⟩ := h rfl
    have a' : (0 : ℝ) ≤ l := by exact_mod_cast a
    have b' : (l : ℝ) ≤ N := by exact_mod_cast b
    simp only [window, Sum.elim_inr, mem_Icc, le_div_iff₀ hM, div_le_iff₀ hM]
    constructor <;> linarith [ht.1, ht.2]

namespace Family

variable {F : K.Family} {L} {s ε δ d r : ℝ} (hF : F.Follows L s ε (3 * δ) d)
  (B : F.Bounds s ε δ r)
include hF B

omit B in
/-- A point of the hull of points of a line on a short interval is traced by a parameter of it:
it is near that point of the curve and its differences from the line outside are almost tangent. -/
lemma Follows.exists_trace {e : K.Curve} {α β : ℝ} {T : Set ℝ} (hT : T ⊆ Icc α β)
    (hαβ : Icc α β ⊆ K.window e) (hlen : β - α ≤ δ) (hlend : ε * (β - α) ≤ d) (hε : 0 ≤ ε)
    {z : Point} (hz : z ∈ convexHull ℝ ((fun u => (path L e u).1) '' T)) :
    ∃ τ ∈ Icc α β, dist z (F.curve e s τ).1 ≤ 2 * d ∧
      ∀ τ' ∈ K.window e, τ' ∉ Ioo α β → |τ - τ'| ≤ 2 * δ →
        ‖z - (path L e τ').1 - (τ - τ') • F.velocity e s τ'‖ ≤ ε * |τ - τ'| := by
  obtain ⟨ι, _, w, q, hw0, hw1, hq, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hz
  choose u hu huq using hq
  have hτ : ∑ i, w i * u i ∈ Icc α β :=
    (convex_Icc α β).sum_mem (fun i _ => hw0 i) hw1 (fun i _ => hT (hu i))
  set τ := ∑ i, w i * u i with hτdef
  have key : ∀ (τ' : ℝ) (v : Point) (c : ℝ),
      (∀ i, ‖(path L e (u i)).1 - (path L e τ').1 - (u i - τ') • v‖ ≤ c * |u i - τ'|) →
      ‖z - (path L e τ').1 - (τ - τ') • v‖ ≤ c * ∑ i, w i * |u i - τ'| := by
    intro τ' v c h
    have e1 : z - (path L e τ').1 - (τ - τ') • v =
        ∑ i, w i • ((path L e (u i)).1 - (path L e τ').1 - (u i - τ') • v) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, huq, hsum,
        smul_smul, mul_sub, ← Finset.sum_mul, hτdef, one_mul]
    rw [e1, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hw0 i), mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (h i) (hw0 i)
  refine ⟨τ, hτ, ?_, fun τ' hτ' hout hclose => ?_⟩
  · have hδ : β - α ≤ 3 * δ := by linarith [hτ.1, hτ.2]
    have h := key τ (F.velocity e s τ) ε fun i =>
      hF.chord e τ (hαβ hτ) (u i) (hαβ (hT (hu i))) <| by
      rw [abs_le]; constructor <;> linarith [(hT (hu i)).1, (hT (hu i)).2, hτ.1, hτ.2]
    simp only [sub_self, zero_smul, sub_zero] at h
    have h' : ∑ i, w i * |u i - τ| ≤ β - α :=
      calc ∑ i, w i * |u i - τ| ≤ ∑ i, w i * (β - α) := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [(hT (hu i)).1, hτ.2],
              by linarith [(hT (hu i)).2, hτ.1]⟩) (hw0 i)
        _ = β - α := by rw [← Finset.sum_mul, hw1, one_mul]
    have h2 := hF.dist_fst_le e τ (hαβ hτ)
    have h3 : dist z (path L e τ).1 ≤ d := by
      rw [dist_eq_norm]
      exact h.trans ((mul_le_mul_of_nonneg_left h' hε).trans hlend)
    linarith [dist_triangle z (path L e τ).1 (F.curve e s τ).1]
  · have h := key τ' (F.velocity e s τ') ε fun i => hF.chord e τ' hτ' (u i) (hαβ (hT (hu i))) <| by
      have h1 := abs_sub_le (u i) τ τ'
      have h2 : |u i - τ| ≤ δ := abs_le.2 ⟨by linarith [(hT (hu i)).1, hτ.2],
        by linarith [(hT (hu i)).2, hτ.1]⟩
      linarith
    refine h.trans (le_of_eq (congrArg (ε * ·) ?_))
    have e2 : τ - τ' = ∑ i, w i * (u i - τ') := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, hτdef, one_mul]
    rcases le_or_gt τ' α with h' | h'
    · have hsign : ∀ i, 0 ≤ u i - τ' := fun i => by linarith [(hT (hu i)).1]
      rw [abs_of_nonneg (by linarith [hτ.1] : 0 ≤ τ - τ'), e2]
      exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hsign i)]
    · have h'' : β ≤ τ' := le_of_not_gt fun hlt => hout ⟨h', hlt⟩
      have hsign : ∀ i, u i - τ' ≤ 0 := fun i => by linarith [(hT (hu i)).2]
      rw [abs_of_nonpos (by linarith [hτ.2] : τ - τ' ≤ 0), e2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonpos (hsign i)]; ring

omit hF in
/-- Velocities have a length above the margin. -/
lemma Bounds.lt_norm_velocity (hε : 0 ≤ ε) {e : K.Curve} {t : ℝ} (ht : t ∈ K.window e) :
    ε < ‖F.velocity e s t‖ := by
  by_contra! h
  exact (B.independent e t ht 0 (F.curve e s t).2 (by rw [dist_zero_left]; linarith)
    (by rw [dist_self]; linarith)).ne_zero 0 (by simp)

omit hF in
/-- A traced point equal to a point of the line at a parameter outside is at that parameter. -/
lemma Bounds.eq_of_trace (hε : 0 ≤ ε) {e : K.Curve} {τ τ' : ℝ} {z : Point}
    (hτ' : τ' ∈ K.window e) (hz : z = (path L e τ').1)
    (h : ‖z - (path L e τ').1 - (τ - τ') • F.velocity e s τ'‖ ≤ ε * |τ - τ'|) : τ = τ' := by
  rw [hz, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, mul_comm ε] at h
  by_contra hne
  exact absurd (le_of_mul_le_mul_left h (abs_pos.2 (sub_ne_zero.2 hne)))
    (B.lt_norm_velocity hε hτ').not_ge

omit hF B in
/-- Near an end of an arc the line leaves the stop almost along the outward velocity. -/
lemma norm_sub_end_le {i : Fin K.numEdges} {b : Bool} {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {z : Point}
    (h : ‖z - (path L (.inr i) (endParam b)).1 -
      (τ - endParam b) • F.velocity (.inr i) s (endParam b)‖ ≤ ε * |τ - endParam b|) :
    ‖z - L.pos ((K.shape N).stopNode (K.arcStop i b)) -
      |τ - endParam b| • F.outward s (K.arcStop i b)‖ ≤ ε * |τ - endParam b| := by
  have e1 : |τ - endParam b| * (bif b then -1 else 1 : ℝ) = τ - endParam b := by
    cases b <;> simp [endParam, abs_of_nonneg hτ.1, abs_of_nonpos (sub_nonpos.2 hτ.2)]
  have e2 : (path L (.inr i) (endParam b)).1 = L.pos ((K.shape N).stopNode (K.arcStop i b)) :=
    congrArg Prod.fst (path_endParam L i b)
  rw [outward_arcStop, smul_smul, e1]
  rwa [e2] at h

/-- A traced point on a line is at one parameter of one curve, inside the interval or at the
tracing parameter, or it is a coupon where two strands begin. -/
lemma Follows.eq_or_coupon (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hε : 0 ≤ ε) (hdr : 3 * d ≤ r)
    {e e' : K.Curve} {α β τ τ' : ℝ} (hτ : τ ∈ K.window e)
    (hloop : e.isLeft → τ ∈ Icc (-(1 / 2) : ℝ) (3 / 2)) (harc : e.isRight → 0 ≤ α ∧ β ≤ 1)
    (hτ' : τ' ∈ Icc (0 : ℝ) 1) {z : Point} (hz0 : dist z (F.curve e s τ).1 ≤ 2 * d)
    (hz : ∀ u ∈ K.window e, u ∉ Ioo α β → |τ - u| ≤ 2 * δ →
      ‖z - (path L e u).1 - (τ - u) • F.velocity e s u‖ ≤ ε * |τ - u|)
    (heq : (path L e' τ').1 = z) :
    (e = e' ∧ ∃ m : ℤ, (e.isRight → m = 0) ∧ τ' + m ∈ K.window e ∧
      (τ' + m ∈ Ioo α β ∨ τ' + m = τ)) ∨
    ∃ i b i' b' c, e = .inr i ∧ e' = .inr i' ∧ (∃ p, K.arcStop i b = .inl ⟨c, p⟩) ∧
      (∃ p, K.arcStop i' b' = .inl ⟨c, p⟩) ∧ τ = endParam b ∧ τ' = endParam b' := by
  have hw' : τ' ∈ K.window e' := by
    rcases e' with i | i
    · exact ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
    · exact hτ'
  have hnear : e = e' → ∀ m : ℤ, (e.isRight → m = 0) → |τ - (τ' + m)| < 2 * δ →
      τ' + m ∈ K.window e ∧ (τ' + m ∈ Ioo α β ∨ τ' + m = τ) := by
    rintro rfl m hm hclose
    have hw : τ' + m ∈ K.window e := by
      rcases e with i | i
      · have := hloop rfl
        rw [abs_lt] at hclose
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · simpa [hm rfl, window] using hτ'
    refine ⟨hw, or_iff_not_imp_left.2 fun hout => (B.eq_of_trace hε hw ?_
      (hz _ hw hout hclose.le)).symm⟩
    rw [path_add_intCast L hm, heq]
  have hdist : dist (F.curve e s τ).1 (F.curve e' s τ').1 ≤ r := by
    have h := hF.dist_fst_le e' τ' hw'
    rw [heq] at h
    linarith [dist_triangle_left (F.curve e s τ).1 (F.curve e' s τ').1 z]
  rcases B.meets e e' τ hτ τ' hw' hdist with
    ⟨hee, m, hm, hclose⟩ |
      ⟨c, ⟨i, b, rfl, ⟨p, hp⟩, hb⟩, i', b', rfl, ⟨p', hp'⟩, hb'⟩
  · exact .inl ⟨hee, m, hm, hnear hee m hm (by linarith)⟩
  by_cases hpp : p = p'
  · subst hpp
    obtain ⟨rfl, rfl⟩ := arcStop_inj (hp.trans hp'.symm)
    refine .inl ⟨rfl, 0, fun _ => rfl, hnear rfl 0 (fun _ => rfl) ?_⟩
    have := abs_sub_le τ (endParam b) τ'
    rw [abs_sub_comm (endParam b) τ'] at this
    simp only [Int.cast_zero, add_zero]
    linarith
  refine .inr ⟨i, b, i', b', c, rfl, rfl, ⟨p, hp⟩, ⟨p', hp'⟩, ?_⟩
  have hbw : ∀ (j : Fin K.numEdges) (b : Bool), endParam b ∈ K.window (.inr j) := fun j b => by
    cases b <;> simp [window, endParam]
  have hout : endParam b ∉ Ioo α β := fun hb0 => by
    obtain ⟨h0, h1⟩ := harc rfl
    cases b <;> simp only [endParam, cond_false, cond_true, mem_Ioo] at hb0 <;> linarith [hb0.1]
  have h1 := norm_sub_end_le hτ (hz _ (hbw i b) hout (by linarith))
  have h2 := norm_sub_end_le hτ' (hF.chord (.inr i') _ (hbw i' b') τ' hw' (by linarith))
  rw [heq] at h2
  rw [hp] at h1
  rw [hp'] at h2
  change ‖z - L.coupon c - _‖ ≤ _ at h1 h2
  set x := |τ - endParam b| with hx
  set y := |τ' - endParam b'| with hy
  have h3 : ‖x • F.outward s (.inl ⟨c, p⟩) - y • F.outward s (.inl ⟨c, p'⟩)‖ ≤ ε * (x + y) := by
    refine le_of_eq_of_le ?_ ((norm_sub_le_of_le h2 h1).trans (by linarith))
    congr 1
    module
  by_contra hne
  have hxy : 0 < x + y := by
    by_contra! hle
    have h0 := abs_nonneg (τ - endParam b)
    have h0' := abs_nonneg (τ' - endParam b')
    exact hne ⟨sub_eq_zero.1 (abs_eq_zero.1 (by linarith)),
      sub_eq_zero.1 (abs_eq_zero.1 (by linarith))⟩
  linarith [B.diverge c p p' hpp x y (abs_nonneg _) (abs_nonneg _) hxy]

omit B in
/-- The vector of a piece, measured in the parameter, is close to the velocity on the piece. -/
lemma Follows.dist_dir_le (hN : 1 ≤ 3 * δ * (N + 1)) {e : K.Curve} {l : ℤ} (h : InRange N e l)
    (h₀ : -1 ≤ l) (h₁ : l ≤ (N : ℤ) + 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist ((N + 1 : ℝ) • L.dir (K.pieceAt N e l))
      (F.velocity e s (((l : ℝ) + t) / (N + 1))) ≤ ε := by
  have hM : (0 : ℝ) < N + 1 := by positivity
  set τ := ((l : ℝ) + t) / (N + 1) with hτ
  have hw := piece_subset_window h h₀ h₁ ht
  have hw0 := piece_subset_window h h₀ h₁ (left_mem_Icc.2 zero_le_one)
  have hw1 := piece_subset_window h h₀ h₁ (right_mem_Icc.2 zero_le_one)
  rw [add_zero] at hw0
  have a0 : (l : ℝ) / (N + 1) - τ = -(t / (N + 1)) := by rw [hτ]; ring
  have a1 : ((l : ℝ) + 1) / (N + 1) - τ = (1 - t) / (N + 1) := by rw [hτ]; ring
  have b0 : |(l : ℝ) / (N + 1) - τ| = t / (N + 1) := by
    rw [a0, abs_neg, abs_of_nonneg (div_nonneg ht.1 hM.le)]
  have b1 : |((l : ℝ) + 1) / (N + 1) - τ| = (1 - t) / (N + 1) := by
    rw [a1, abs_of_nonneg (div_nonneg (by linarith [ht.2]) hM.le)]
  have g0 := hF.chord e τ hw _ hw0 (by rw [b0, div_le_iff₀ hM]; linarith [ht.2])
  have g1 := hF.chord e τ hw _ hw1 (by rw [b1, div_le_iff₀ hM]; linarith [ht.1])
  rw [b0, path_intCast_div L e l] at g0
  rw [b1, show ((l : ℝ) + 1) = ((l + 1 : ℤ) : ℝ) by push_cast; rfl,
    path_intCast_div L e (l + 1)] at g1
  push_cast at g1
  have g := norm_sub_le_of_le g1 g0
  rw [dist_eq_norm, dir_pieceAt L h]
  have e1 : (N + 1 : ℝ) • ((K.grid N L e (l + 1)).1 - (K.grid N L e l).1) - F.velocity e s τ =
      (N + 1 : ℝ) • (((K.grid N L e (l + 1)).1 - (path L e τ).1 -
        (((l : ℝ) + 1) / (N + 1) - τ) • F.velocity e s τ) -
        ((K.grid N L e l).1 - (path L e τ).1 - ((l : ℝ) / (N + 1) - τ) • F.velocity e s τ)) := by
    have hcancel : (N + 1 : ℝ) * (((l : ℝ) + 1) / (N + 1) - τ - ((l : ℝ) / (N + 1) - τ)) = 1 := by
      field_simp; ring
    have hv : F.velocity e s τ = ((N + 1 : ℝ) * (((l : ℝ) + 1) / (N + 1) - τ -
        ((l : ℝ) / (N + 1) - τ))) • F.velocity e s τ := by rw [hcancel, one_smul]
    conv_lhs => rw [hv]
    module
  rw [e1, norm_smul, Real.norm_of_nonneg hM.le]
  refine (mul_le_mul_of_nonneg_left g hM.le).trans (le_of_eq ?_)
  field_simp
  ring

omit B in
/-- The vector at a stop, measured in the parameter, is close to the outward velocity. -/
lemma Follows.dist_outward_le (hN : 1 ≤ 3 * δ * (N + 1))
    (a : Stop K.label K.numBottom K.numTop) :
    dist ((N + 1 : ℝ) • L.outward a) (F.outward s a) ≤ ε := by
  obtain ⟨i, b, rfl⟩ := K.exists_arcStop_eq a
  have hM : (N + 1 : ℝ) ≠ 0 := by positivity
  rw [Strands.outward_arcStop L, F.outward_arcStop, smul_comm, dist_smul₀]
  cases b
  · simpa [endParam] using hF.dist_dir_le hN (e := .inr i) (l := 0) (fun _ => ⟨le_rfl, by omega⟩)
      (by omega) (by omega) (left_mem_Icc.2 zero_le_one)
  · simpa [endParam, hM] using hF.dist_dir_le hN (e := .inr i) (l := N)
      (fun _ => ⟨by omega, le_rfl⟩) (by omega) (by omega) (right_mem_Icc.2 zero_le_one)

/-- The inner vertices of a layout that follows a ribbon graph lie between the two faces. -/
lemma Follows.vertex_mem (hdr : d ≤ r) {e : K.Curve} {t : ℝ}
    (ht : t ∈ K.window e) (ht' : e.isRight → 0 < t ∧ t < 1) :
    (path L e t).1 1 ∈ Ioo (-1 : ℝ) 1 := by
  have hz := (hF.dist_fst_le e t ht).trans hdr
  have key : ∀ i b, e = .inr i → |t - endParam b| < δ → ∃ p : ℝ, 0 < p ∧ ∃ w : Point,
      dist w (F.outward s (K.arcStop i b)) ≤ ε ∧
      (path L e t).1 = L.pos ((K.shape N).stopNode (K.arcStop i b)) + p • w := by
    rintro i b rfl hb
    obtain ⟨h0, h1⟩ := ht' rfl
    have hp : 0 < |t - endParam b| := abs_pos.2 (sub_ne_zero.2 (by
      cases b <;> simp only [endParam, cond_false, cond_true] <;> intro h <;> linarith))
    have g := norm_sub_end_le (z := (path L (.inr i) t).1) ⟨h0.le, h1.le⟩
      (hF.chord (.inr i) (endParam b)
      (by cases b <;> simp [window, endParam]) t ht (by linarith))
    refine ⟨_, hp, |t - endParam b|⁻¹ •
      ((path L (.inr i) t).1 - L.pos ((K.shape N).stopNode (K.arcStop i b))), ?_, ?_⟩
    · rw [dist_eq_norm, ← inv_smul_smul₀ hp.ne' (F.outward s (K.arcStop i b)), ← smul_sub,
        norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp, mul_comm _ ε]
      exact g
    · rw [smul_inv_smul₀ hp.ne', add_sub_cancel]
  constructor
  · by_cases hn : K.NearStop (fun a => ∃ i, a = .inr (.inl i)) δ e t
    · obtain ⟨i, b, he, ⟨i₀, hi₀⟩, hb⟩ := hn
      obtain ⟨p, hp, w, hw, heq⟩ := key i b he hb
      have := B.sign _ w hw
      rw [hi₀] at heq this
      simp only [Sum.elim_inr, Sum.elim_inl] at this
      change (path L e t).1 = (!₂[(L.bottom i₀).1.1, -1, (L.bottom i₀).1.2] : Point) + p • w
        at heq
      simp [heq, mul_pos hp this]
    · exact B.bottom e t ht hn _ hz
  · by_cases hn : K.NearStop (fun a => ∃ j, a = .inr (.inr j)) δ e t
    · obtain ⟨i, b, he, ⟨j₀, hj₀⟩, hb⟩ := hn
      obtain ⟨p, hp, w, hw, heq⟩ := key i b he hb
      have := B.sign _ w hw
      rw [hj₀] at heq this
      simp only [Sum.elim_inr] at this
      change (path L e t).1 = (!₂[(L.top j₀).1.1, 1, (L.top j₀).1.2] : Point) + p • w
        at heq
      simp [heq, mul_neg_of_pos_of_neg hp this]
    · exact B.top e t ht hn _ hz

variable (hc : ∀ c, dist (L.coupon c) (F.coupon c s) ≤ d) (hb : L.bottom = F.bottom)
  (ht : L.top = F.top) (hR : F.IsRibbon s) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hε : 0 ≤ ε)
  (hd : 0 ≤ d) (hdr : 3 * d ≤ r) (hN : 1 ≤ δ * (N + 1))
include hc hb ht hR hδ hδ' hε hd hdr hN

/-- A layout that follows a ribbon graph closely is a polygonal ribbon graph. -/
theorem Follows.isAdmissible : L.IsAdmissible := by
  have hM : (0 : ℝ) < N + 1 := by positivity
  have hN3 : 1 ≤ 3 * δ * (N + 1) := by linarith
  have hpoint : ∀ {e : K.Curve} {l : ℤ}, InRange N e l → 0 ≤ l → l ≤ N → ∀ t ∈ Icc (0 : ℝ) 1,
      ((l : ℝ) + t) / (N + 1) ∈ Icc (0 : ℝ) 1 ∧
      (L.point (K.pieceAt N e l) t, L.frameAt (K.pieceAt N e l) t) =
        path L e (((l : ℝ) + t) / (N + 1)) := by
    intro e l h h₀ h₁ t ht
    have a' : (0 : ℝ) ≤ l := by exact_mod_cast h₀
    have b' : (l : ℝ) ≤ N := by exact_mod_cast h₁
    refine ⟨?_, (path_pieceAt L h ht).symm⟩
    rw [mem_Icc, le_div_iff₀ hM, div_le_iff₀ hM]
    constructor <;> linarith [ht.1, ht.2]
  have hvert : ∀ v, ∃ e l, InRange N e (l - 1) ∧ InRange N e l ∧ 0 ≤ l ∧ l ≤ (N : ℤ) ∧
      (K.shape N).segmentAt v true = K.pieceAt N e (l - 1) ∧
      (K.shape N).segmentAt v false = K.pieceAt N e l ∧
      L.vertex v = path L e ((l : ℝ) / (N + 1)) ∧ (l : ℝ) / (N + 1) ∈ K.window e ∧
      (l : ℝ) / (N + 1) ∈ Icc (0 : ℝ) 1 ∧
      (e.isRight → 0 < (l : ℝ) / (N + 1) ∧ (l : ℝ) / (N + 1) < 1) := by
    intro v
    obtain ⟨e, l, h₁, h₂, h0, hlN, hpos, hin, hout⟩ := K.exists_pieceAt v
    have hw := piece_subset_window h₂ (by omega) (by omega) (left_mem_Icc.2 zero_le_one)
    rw [add_zero] at hw
    have a : (0 : ℝ) ≤ l := by exact_mod_cast h0
    have b : (l : ℝ) ≤ N := by exact_mod_cast hlN
    refine ⟨e, l, h₁, h₂, h0, hlN, hin, hout, ?_, hw, ?_, fun he => ?_⟩
    · rw [path_intCast_div, grid_vertex L h₂ hout]
    · rw [mem_Icc, le_div_iff₀ hM, div_le_iff₀ hM]; constructor <;> linarith
    · have : (0 : ℝ) < l := by exact_mod_cast hpos he
      rw [lt_div_iff₀ hM, div_lt_iff₀ hM]; constructor <;> linarith
  have hsmul : ∀ a b : Point,
      LinearIndependent ℝ ![(N + 1 : ℝ) • a, b] → LinearIndependent ℝ ![a, b] := by
    intro a b h
    rw [LinearIndependent.pair_iff] at h ⊢
    intro x y hxy
    have := h (x / (N + 1)) y (by rwa [smul_smul, div_mul_cancel₀ _ hM.ne'])
    exact ⟨(div_eq_zero_iff.1 this.1).resolve_right hM.ne', this.2⟩
  have hvmem : ∀ v, (L.vertex v).1 1 ∈ Ioo (-1 : ℝ) 1 := fun v => by
    obtain ⟨e, l, -, -, -, -, -, -, hv, hw, -, hends⟩ := hvert v
    rw [hv]
    exact hF.vertex_mem B (by linarith) hw hends
  have hcmem : ∀ c, L.coupon c 1 ∈ Ioo (-1 : ℝ) 1 := fun c =>
    (B.coupon c).2 _ ((hc c).trans (by linarith))
  have hout := fun a => hF.dist_outward_le hN3 a
  have hcoupon : ∀ e, ∀ τ ∈ K.window e, ∀ c, (path L e τ).1 = L.coupon c →
      ∃ i b, e = .inr i ∧ τ = endParam b := by
    intro e τ hw c h
    have g := hF.dist_fst_le e _ hw
    rw [h] at g
    obtain ⟨i, b, rfl, ⟨p, hp⟩, hb'⟩ := B.nearStop e c _ hw
      (by linarith [dist_triangle_left (F.curve e s τ).1 (F.coupon c s) (L.coupon c), hc c])
    have hwb : endParam b ∈ K.window (.inr i) := by cases b <;> simp [window, endParam]
    refine ⟨i, b, rfl, B.eq_of_trace hε hwb (z := (path L (.inr i) τ).1) ?_
      (hF.chord _ _ hwb _ hw (by linarith))⟩
    rw [h, path_endParam, hp]
    rfl
  refine
    { independent := ?_, independent_turn := ?_, embedded := ?_, pos_injective := ?_
      ne_coupon := ?_
      isLevel_bottom := hb ▸ hR.isLevel_bottom, isLevel_top := ht ▸ hR.isLevel_top
      vertex_mem := hvmem, coupon_mem := hcmem
      outward_bottom := ?_, outward_top := ?_, outward_start := ?_, outward_finish := ?_
      order_bottom := ?_, order_top := ?_ }
  · intro k t ht'
    obtain ⟨e, j, rfl⟩ := K.exists_segment_eq N k
    rw [← wrap_natCast j]
    have h : InRange N e (j : ℕ) := fun _ => ⟨by omega, by omega⟩
    obtain ⟨hI, hP⟩ := hpoint h (by omega) (by omega) t ht'
    have hw := piece_subset_window h (by omega) (by omega) ht'
    refine hsmul _ _ (B.independent e _ hw _ _
      ((hF.dist_dir_le hN3 h (by omega) (by omega) ht').trans (by linarith)) ?_)
    have g := hF.dist_snd_le e _ hw
    rw [← hP] at g
    exact g.trans (by linarith)
  · intro v α hα
    obtain ⟨e, l, h₁, h₂, h0, hlN, hin, hout', hv, hw, -, -⟩ := hvert v
    rw [hin, hout', hv]
    refine hsmul _ _ (B.independent e _ hw _ _ ?_ ((hF.dist_snd_le e _ hw).trans (by linarith)))
    rw [smul_add, smul_comm _ (1 - α), smul_comm _ α]
    have g1 := hF.dist_dir_le hN3 h₁ (by omega) (by omega) (right_mem_Icc.2 zero_le_one)
    have g2 := hF.dist_dir_le hN3 h₂ (by omega) (by omega) (left_mem_Icc.2 zero_le_one)
    push_cast at g1 g2
    rw [sub_add_cancel] at g1
    rw [add_zero] at g2
    exact Metric.mem_closedBall.1 (convex_closedBall (F.velocity e s ((l : ℝ) / (N + 1))) (2 * ε)
      (Metric.mem_closedBall.2 (g1.trans (by linarith)))
      (Metric.mem_closedBall.2 (g2.trans (by linarith)))
      (by linarith [hα.2]) hα.1 (by ring))
  · intro k k' t ht₁ t' ht₁' heq
    obtain ⟨e, j, rfl⟩ := K.exists_segment_eq N k
    obtain ⟨e', j', rfl⟩ := K.exists_segment_eq N k'
    rw [← wrap_natCast j, ← wrap_natCast j'] at heq ⊢
    have h : InRange N e (j : ℕ) := fun _ => ⟨by omega, by omega⟩
    have h' : InRange N e' (j' : ℕ) := fun _ => ⟨by omega, by omega⟩
    obtain ⟨hI, hP⟩ := hpoint h (by omega) (by omega) t ht₁
    obtain ⟨hI', hP'⟩ := hpoint h' (by omega) (by omega) t' ht₁'
    set τ := (((j : ℕ) : ℤ) + t : ℝ) / (N + 1) with hτ
    set τ' := (((j' : ℕ) : ℤ) + t' : ℝ) / (N + 1) with hτ'
    have hw : τ ∈ K.window e := piece_subset_window h (by omega) (by omega) ht₁
    have hlp : (path L e' τ').1 = (path L e τ).1 := by rw [← hP, ← hP']; exact heq.symm
    obtain ⟨τ₀, hτ₀, hz0, hz⟩ := hF.exists_trace (e := e) (α := τ) (β := τ) (T := {τ})
      (by simp) (by simpa using hw) (by simpa using hδ.le) (by simpa using hd) hε
      (subset_convexHull ℝ _ ⟨τ, rfl, rfl⟩)
    obtain rfl : τ₀ = τ := le_antisymm hτ₀.2 hτ₀.1
    rcases hF.eq_or_coupon B hδ hδ' hε hdr hw
        (fun _ => ⟨by linarith [hI.1], by linarith [hI.2]⟩) (fun _ => ⟨hI.1, hI.2⟩) hI' hz0 hz hlp
      with ⟨rfl, m, hm, -, hmem | heq'⟩ | ⟨i, b, i', b', c, rfl, rfl, ⟨p, hp⟩, ⟨p', hp'⟩, hb₁, hb₂⟩
    · simp at hmem
    · set l : ℤ := ((j' : ℕ) : ℤ) + m * (N + 1) with hl
      have e1 : (l : ℝ) + t' = ((j : ℕ) : ℤ) + t := by
        have := congrArg (· * (N + 1 : ℝ)) heq'
        simp only [hτ, hτ', add_mul, div_mul_cancel₀ _ hM.ne'] at this
        rw [hl]; push_cast at this ⊢; linarith
      have hlr : InRange N e l := fun he => by
        rw [hl, hm he]; omega
      have hwl : wrap N l = wrap N ((j' : ℕ) : ℤ) := wrap_add_mul _ _
      have hk' : K.segment N e (wrap N ((j' : ℕ) : ℤ)) = K.pieceAt N e l := by rw [pieceAt, hwl]
      rw [hk']
      have hlo : ((j : ℕ) : ℤ) - 1 ≤ l := by
        have : (((j : ℕ) : ℤ) : ℝ) - 1 ≤ l := by linarith [ht₁.1, ht₁'.2]
        exact_mod_cast this
      have hhi : l ≤ ((j : ℕ) : ℤ) + 1 := by
        have : (l : ℝ) ≤ (((j : ℕ) : ℤ) : ℝ) + 1 := by linarith [ht₁.2, ht₁'.1]
        exact_mod_cast this
      rcases (show l = (j : ℕ) - 1 ∨ l = (j : ℕ) ∨ l = (j : ℕ) + 1 by omega) with hl' | hl' | hl'
      · right
        rw [hl'] at e1 hlr ⊢
        push_cast at e1
        refine ⟨false, true, ?_, ?_, ?_⟩
        · simp; linarith [ht₁.1, ht₁'.2]
        · simp; linarith [ht₁.1, ht₁'.2]
        · rw [node_pieceAt_succ hlr (by simpa using h), sub_add_cancel]
      · left
        rw [hl'] at e1 ⊢
        exact ⟨rfl, by linarith⟩
      · right
        rw [hl'] at e1 hlr ⊢
        push_cast at e1
        refine ⟨true, false, ?_, ?_, ?_⟩
        · simp; linarith [ht₁.2, ht₁'.1]
        · simp; linarith [ht₁.2, ht₁'.1]
        · exact node_pieceAt_succ h hlr
    · right
      have key : ∀ (i : Fin K.numEdges) (b : Bool) (j : Fin (N + 1)) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
          (((j : ℕ) : ℤ) + t : ℝ) / (N + 1) = endParam b → t = (if b then 1 else 0) ∧
            (K.shape N).node (K.segment N (.inr i) (wrap N ((j : ℕ) : ℤ))) b =
              (K.shape N).stopNode (K.arcStop i b) := by
        intro i b j t ht he
        rw [div_eq_iff hM.ne'] at he
        push_cast at he
        have hj : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.lt_succ_iff.1 j.isLt)
        cases b <;> simp only [endParam, cond_false, cond_true, zero_mul, one_mul] at he
        · obtain rfl : j = 0 := Fin.ext (by
            have : ((j : ℕ) : ℝ) ≤ 0 := by linarith [ht.1]
            simpa using this)
          exact ⟨by simp at he ⊢; linarith, node_first i⟩
        · obtain rfl : j = Fin.last N := Fin.ext (by
            have : (N : ℝ) ≤ (j : ℕ) := by linarith [ht.2]
            exact le_antisymm (Nat.lt_succ_iff.1 j.isLt) (by exact_mod_cast this))
          exact ⟨by simp at he ⊢; linarith, node_last i⟩
      obtain ⟨k1, k2⟩ := key i b j t ht₁ hb₁
      obtain ⟨k1', k2'⟩ := key i' b' j' t' ht₁' hb₂
      exact ⟨b, b', k1, k1', by rw [k2, k2', hp, hp']; rfl⟩
  · have hcc : ∀ c c', L.coupon c = L.coupon c' → c = c' := fun c c' h => by
      by_contra hne
      have h1 := (B.coupon c').1 c hne
      have h2 := hc c
      rw [h] at h2
      linarith [dist_triangle_left (F.coupon c s) (F.coupon c' s) (L.coupon c'), hc c']
    have hvc : ∀ v c, (L.vertex v).1 ≠ L.coupon c := fun v c h => by
      obtain ⟨e, l, -, -, -, -, -, -, hv, hw, -, hends⟩ := hvert v
      rw [hv] at h
      obtain ⟨i, b, rfl, hb'⟩ := hcoupon e _ hw c h
      obtain ⟨hlt, hgt⟩ := hends rfl
      cases b <;> simp only [endParam, cond_false, cond_true] at hb' <;> linarith
    have hvv : ∀ v v', (L.vertex v).1 = (L.vertex v').1 → v = v' := fun v v' h => by
      obtain ⟨e, l, -, h₂, -, -, -, hout₁, hv, hw, hI, hends⟩ := hvert v
      obtain ⟨e', l', -, h₂', -, -, -, hout₂, hv', -, hI', hends'⟩ := hvert v'
      rw [hv, hv'] at h
      set τ := (l : ℝ) / (N + 1) with hτ
      obtain ⟨τ₀, hτ₀, hz0, hz⟩ := hF.exists_trace (e := e) (α := τ) (β := τ) (T := {τ})
        (by simp) (by simpa using hw) (by simpa using hδ.le) (by simpa using hd) hε
        (subset_convexHull ℝ _ ⟨τ, rfl, rfl⟩)
      obtain rfl : τ₀ = τ := le_antisymm hτ₀.2 hτ₀.1
      rcases hF.eq_or_coupon B hδ hδ' hε hdr hw
          (fun _ => ⟨by linarith [hI.1], by linarith [hI.2]⟩) (fun _ => ⟨hI.1, hI.2⟩) hI' hz0 hz
          h.symm with
        ⟨rfl, m, hm, -, hmem | heq'⟩ | ⟨i, b, i', b', c, rfl, rfl, -, -, hb₁, -⟩
      · simp at hmem
      · have e1 : l = l' + m * (N + 1) := by
          have := congrArg (· * (N + 1 : ℝ)) heq'
          simp only [hτ, add_mul, div_mul_cancel₀ _ hM.ne'] at this
          exact_mod_cast this.symm
        have e2 : (K.shape N).segmentAt v false = (K.shape N).segmentAt v' false := by
          rw [hout₁, hout₂, e1, pieceAt, pieceAt, wrap_add_mul]
        simpa [Shape.segmentAt] using e2
      · obtain ⟨hlt, hgt⟩ := hends rfl
        cases b <;> simp only [endParam, cond_false, cond_true] at hb₁ <;> linarith
    have hy : ∀ x y : Point, x = y → x 1 = y 1 := fun x y h => congrArg (fun z : Point => z 1) h
    have hylo : ∀ i, L.pos (.inr (.inr (.inl i))) 1 = -1 := fun i => by simp [Layout.pos]
    have hyhi : ∀ j, L.pos (.inr (.inr (.inr j))) 1 = 1 := fun j => by simp [Layout.pos]
    have hyv : ∀ v, L.pos (.inl v) 1 ∈ Ioo (-1 : ℝ) 1 := hvmem
    have hyc : ∀ c, L.pos (.inr (.inl c)) 1 ∈ Ioo (-1 : ℝ) 1 := hcmem
    rintro (v | c | i | j) (v' | c' | i' | j') h
    · exact congrArg _ (hvv v v' h)
    · exact absurd h (hvc v c')
    · linarith [hy _ _ h, (hyv v).1, hylo i']
    · linarith [hy _ _ h, (hyv v).2, hyhi j']
    · exact absurd h.symm (hvc v' c)
    · exact congrArg _ (congrArg Sum.inl (hcc c c' h))
    · linarith [hy _ _ h, (hyc c).1, hylo i']
    · linarith [hy _ _ h, (hyc c).2, hyhi j']
    · linarith [hy _ _ h, (hyv v').1, hylo i]
    · linarith [hy _ _ h, (hyc c').1, hylo i]
    · have h0 := congrArg (fun z : Point => z 0) h
      have h2 := congrArg (fun z : Point => z 2) h
      simp [Layout.pos] at h0 h2
      rw [(show IsLevel L.bottom from hb ▸ hR.isLevel_bottom).1 (Prod.ext h0 h2)]
    · linarith [hy _ _ h, hylo i, hyhi j']
    · linarith [hy _ _ h, (hyv v').2, hyhi j]
    · linarith [hy _ _ h, (hyc c').2, hyhi j]
    · linarith [hy _ _ h, hylo i', hyhi j]
    · have h0 := congrArg (fun z : Point => z 0) h
      have h2 := congrArg (fun z : Point => z 2) h
      simp [Layout.pos] at h0 h2
      rw [(show IsLevel L.top from ht ▸ hR.isLevel_top).1 (Prod.ext h0 h2)]
  · intro k c t ht₁ h
    obtain ⟨e, j, rfl⟩ := K.exists_segment_eq N k
    rw [← wrap_natCast j] at h
    have hr : InRange N e (j : ℕ) := fun _ => ⟨by omega, by omega⟩
    have ht' := Ioo_subset_Icc_self ht₁
    obtain ⟨-, hP⟩ := hpoint hr (by omega) (by omega) t ht'
    obtain ⟨i, b, rfl, hb'⟩ := hcoupon e _ (piece_subset_window hr (by omega) (by omega) ht') c
      (by rw [← hP]; exact h)
    rw [div_eq_iff hM.ne'] at hb'
    push_cast at hb'
    have hjN : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.lt_succ_iff.1 j.isLt)
    cases b <;> simp only [endParam, cond_false, cond_true, zero_mul, one_mul] at hb'
    · linarith [ht₁.1, (j : ℕ).cast_nonneg (α := ℝ)]
    · linarith [ht₁.2]
  · intro c i
    have := B.sign _ _ (hout (.inl ⟨c, .inl i⟩))
    change ((N + 1 : ℝ) • L.outward _) 1 < 0 at this
    simp at this
    exact neg_of_mul_neg_right this hM.le
  · intro c j
    have := B.sign _ _ (hout (.inl ⟨c, .inr j⟩))
    change 0 < ((N + 1 : ℝ) • L.outward _) 1 at this
    simp at this
    exact pos_of_mul_pos_right this hM.le
  · intro i
    have := B.sign _ _ (hout (.inr (.inl i)))
    change 0 < ((N + 1 : ℝ) • L.outward _) 1 at this
    simp at this
    exact pos_of_mul_pos_right this hM.le
  · intro j
    have := B.sign _ _ (hout (.inr (.inr j)))
    change ((N + 1 : ℝ) • L.outward _) 1 < 0 at this
    simp at this
    exact neg_of_mul_neg_right this hM.le
  · intro c i i' hii
    have := (B.order c).1 i i' hii _ _ (hout _) (hout _)
    simp [← mul_neg, mul_div_mul_left _ _ hM.ne'] at this
    exact this
  · intro c j j' hjj
    have := (B.order c).2 j j' hjj _ _ (hout _) (hout _)
    simp [mul_div_mul_left _ _ hM.ne'] at this
    exact this

end Family

end Strands

end Canon.Skein.RibbonLevel

end
