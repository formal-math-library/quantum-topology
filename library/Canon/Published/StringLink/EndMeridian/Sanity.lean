/-
Tests of `Published.StringLink.endMeridian`: the positions of the loop; the loop in the top face is
homotopic to that of the meridian of the string link; in the trivial string link the loop in the
bottom face, moved up along the front face, is homotopic to the one in the top face.
-/
import Canon.Published.StringLink.EndMeridian
import Canon.Lemmas.Tangle.ComplementPaths
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath

namespace Published.StringLink

open Set unitInterval TangleB

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0} {z : ℝ}

/-- Two paths in a set with the same end points that run in a star-shaped part of the set are
homotopic. -/
theorem homotopic_of_starConvex {S U : Set (ℝ × ℝ × ℝ)} (hUS : U ⊆ S) {x : ℝ × ℝ × ℝ} (hx : x ∈ U)
    (hU : StarConvex ℝ x U) {a b : S} {γ γ' : Path a b} (h : ∀ t, (γ t : ℝ × ℝ × ℝ) ∈ U)
    (h' : ∀ t, (γ' t : ℝ × ℝ × ℝ) ∈ U) : γ.Homotopic γ' := by
  have := hU.contractibleSpace ⟨x, hx⟩
  have ha : (a : ℝ × ℝ × ℝ) ∈ U := by simpa using h 0
  have hb : (b : ℝ × ℝ × ℝ) ∈ U := by simpa using h 1
  have key := (SimplyConnectedSpace.paths_homotopic
    (⟨⟨fun t => ⟨γ t, h t⟩, by fun_prop⟩, by simp, by simp⟩ : Path (⟨a, ha⟩ : U) ⟨b, hb⟩)
    ⟨⟨fun t => ⟨γ' t, h' t⟩, by fun_prop⟩, by simp, by simp⟩).map
      ⟨inclusion hUS, continuous_inclusion hUS⟩
  exact key

/-- Two paths in a face of the box of a string link are homotopic in the complement when they cross
the line through the end points of the strings only at one and the same point. -/
theorem homotopic_of_gate (hL : L.IsStringLink p) (hz : z = 0 ∨ z = L.height) {x : ℝ}
    (hx : ∀ l, x ≠ p l) (hx' : x ∈ Icc (0 : ℝ) 1) {a b : L.complement} {γ γ' : Path a b}
    (h : ∀ t, (γ t : ℝ × ℝ × ℝ).2.2 = z ∧ ((γ t : ℝ × ℝ × ℝ).2.1 ≠ 0 ∨ (γ t : ℝ × ℝ × ℝ).1 = x))
    (h' : ∀ t, (γ' t : ℝ × ℝ × ℝ).2.2 = z ∧
      ((γ' t : ℝ × ℝ × ℝ).2.1 ≠ 0 ∨ (γ' t : ℝ × ℝ × ℝ).1 = x)) : γ.Homotopic γ' := by
  let B : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height)
  have hzz : z ∈ Icc (0 : ℝ) L.height := by
    rcases hz with rfl | rfl <;> simp [L.height_pos.le]
  have hB : (x, 0, z) ∈ B := ⟨by rwa [hL.1], ⟨by norm_num, by norm_num⟩, hzz⟩
  have hconv : Convex ℝ B := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  refine homotopic_of_starConvex (x := (x, 0, z))
    (U := {q | q ∈ B ∧ q.2.2 = z ∧ (q.2.1 ≠ 0 ∨ q.1 = x)}) ?_ ⟨hB, rfl, .inr rfl⟩ ?_
    (fun t => ⟨(γ t).2.1, h t⟩) fun t => ⟨(γ' t).2.1, h' t⟩
  · rintro q ⟨hq, hqz, hq'⟩
    refine mem_complement_face hL hq (by rwa [hqz]) (hq'.imp_right ?_)
    rintro rfl
    exact hx
  · rintro q ⟨hq, hqz, hq'⟩ s t hs ht hst
    refine ⟨hconv hB hq hs ht hst, ?_, ?_⟩
    · change s * z + t * q.2.2 = z
      rw [hqz, ← add_mul, hst, one_mul]
    · change s * 0 + t * q.2.1 ≠ 0 ∨ s * x + t * q.1 = x
      rcases eq_or_ne t 0 with rfl | ht0
      · right
        simp [show s = 1 by linarith]
      · refine hq'.imp (fun h => by simpa using ⟨ht0, h⟩) fun h => ?_
        rw [h, ← add_mul, hst, one_mul]

/-- A path is the composite of its two parts, up to homotopy. -/
theorem homotopic_trans_subpath {X : Type*} [TopologicalSpace X] {a b : X} (γ : Path a b) (s : I) :
    γ.Homotopic (((γ.subpath 0 s).cast γ.source.symm rfl).trans
      ((γ.subpath s 1).cast rfl γ.target.symm)) := by
  have h := (Path.Homotopic.pathCast ⟨Path.Homotopy.subpathTransSubpath γ 0 s 1⟩ γ.source.symm
    γ.target.symm).symm
  rw [Path.subpath_zero_one] at h
  exact h

/-- Two loops in a face of the box of a string link are homotopic in the complement when both cross
the line through the end points of the strings to the back at one point, and to the front at one
point. -/
theorem homotopic_of_two_gates (hL : L.IsStringLink p) (hz : z = 0 ∨ z = L.height) {x x' : ℝ}
    (hx : ∀ l, x ≠ p l) (hx1 : x ∈ Icc (0 : ℝ) 1) (hx' : ∀ l, x' ≠ p l) (hx1' : x' ∈ Icc (0 : ℝ) 1)
    {a b : L.complement} {γ γ' : Path a b} (s s' : I)
    (hs : 0 < (γ s : ℝ × ℝ × ℝ).2.1) (hs' : 0 < (γ' s' : ℝ × ℝ × ℝ).2.1)
    (h : ∀ t, (γ t : ℝ × ℝ × ℝ).2.2 = z ∧ ((γ t : ℝ × ℝ × ℝ).2.1 = 0 →
      (t ≤ s → (γ t : ℝ × ℝ × ℝ).1 = x) ∧ (s ≤ t → (γ t : ℝ × ℝ × ℝ).1 = x')))
    (h' : ∀ t, (γ' t : ℝ × ℝ × ℝ).2.2 = z ∧ ((γ' t : ℝ × ℝ × ℝ).2.1 = 0 →
      (t ≤ s' → (γ' t : ℝ × ℝ × ℝ).1 = x) ∧ (s' ≤ t → (γ' t : ℝ × ℝ × ℝ).1 = x'))) :
    γ.Homotopic γ' := by
  have hr (t : I) : segPoint (γ s) (γ' s') t ∈ L.complement ∧
      (segPoint (γ s) (γ' s') t).2.2 = z ∧ (segPoint (γ s) (γ' s') t).2.1 ≠ 0 := by
    have hz' : (segPoint (γ s) (γ' s') t).2.2 = z := by
      change (1 - (t : ℝ)) * (γ s : ℝ × ℝ × ℝ).2.2 + t * (γ' s' : ℝ × ℝ × ℝ).2.2 = z
      rw [(h s).1, (h' s').1]
      ring
    have hy : (segPoint (γ s) (γ' s') t).2.1 ≠ 0 :=
      ((convex_Ioi (0 : ℝ)) hs hs' (sub_nonneg.2 t.2.2) t.2.1 (by ring) : (0 : ℝ) < _).ne'
    exact ⟨mem_complement_face hL (segPoint_mem_box (γ s).2.1 (γ' s').2.1 t.2) (by rwa [hz'])
      (.inl hy), hz', hy⟩
  let ρ : Path (γ s) (γ' s') := segPath _ _ fun t => (hr t).1
  have trans_mem {a b c : L.complement} (P : ℝ × ℝ × ℝ → Prop) (δ : Path a b) (δ' : Path b c)
      (h : ∀ t, P (δ t)) (h' : ∀ t, P (δ' t)) (t : I) : P (δ.trans δ' t) := by
    rw [Path.trans_apply]
    split_ifs
    exacts [h _, h' _]
  have first {γ : Path a b} {s : I} {x x' : ℝ}
      (h : ∀ t, (γ t : ℝ × ℝ × ℝ).2.2 = z ∧ ((γ t : ℝ × ℝ × ℝ).2.1 = 0 →
        (t ≤ s → (γ t : ℝ × ℝ × ℝ).1 = x) ∧ (s ≤ t → (γ t : ℝ × ℝ × ℝ).1 = x'))) (t : I) :
      (γ.subpath 0 s t : ℝ × ℝ × ℝ).2.2 = z ∧
        ((γ.subpath 0 s t : ℝ × ℝ × ℝ).2.1 ≠ 0 ∨ (γ.subpath 0 s t : ℝ × ℝ × ℝ).1 = x) := by
    obtain ⟨r, hr1, hrt⟩ := (γ.range_subpath_of_le 0 s s.2.1).subset (mem_range_self t)
    rw [← hrt]
    exact ⟨(h r).1, (eq_or_ne _ 0).symm.imp_right fun h0 => ((h r).2 h0).1 hr1.2⟩
  have second {γ : Path a b} {s : I} {x x' : ℝ}
      (h : ∀ t, (γ t : ℝ × ℝ × ℝ).2.2 = z ∧ ((γ t : ℝ × ℝ × ℝ).2.1 = 0 →
        (t ≤ s → (γ t : ℝ × ℝ × ℝ).1 = x) ∧ (s ≤ t → (γ t : ℝ × ℝ × ℝ).1 = x'))) (t : I) :
      (γ.subpath s 1 t : ℝ × ℝ × ℝ).2.2 = z ∧
        ((γ.subpath s 1 t : ℝ × ℝ × ℝ).2.1 ≠ 0 ∨ (γ.subpath s 1 t : ℝ × ℝ × ℝ).1 = x') := by
    obtain ⟨r, hr1, hrt⟩ := (γ.range_subpath_of_le s 1 s.2.2).subset (mem_range_self t)
    rw [← hrt]
    exact ⟨(h r).1, (eq_or_ne _ 0).symm.imp_right fun h0 => ((h r).2 h0).2 hr1.1⟩
  have left : (((γ.subpath 0 s).cast γ.source.symm rfl).trans ρ).Homotopic
      ((γ'.subpath 0 s').cast γ'.source.symm rfl) :=
    homotopic_of_gate hL hz hx hx1 (trans_mem (fun q => q.2.2 = z ∧ (q.2.1 ≠ 0 ∨ q.1 = x)) _ _
      (first h) fun t => (hr t).2.imp_right .inl) (first h')
  have right : ((γ.subpath s 1).cast rfl γ.target.symm).Homotopic
      (ρ.trans ((γ'.subpath s' 1).cast rfl γ'.target.symm)) :=
    homotopic_of_gate hL hz hx' hx1' (second h) (trans_mem
      (fun q => q.2.2 = z ∧ (q.2.1 ≠ 0 ∨ q.1 = x')) _ _ (fun t => (hr t).2.imp_right .inl)
      (second h'))
  refine (homotopic_trans_subpath γ s).trans (((Path.Homotopic.refl _).hcomp right).trans ?_)
  refine (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩).trans ?_
  exact (left.hcomp (.refl _)).trans (homotopic_trans_subpath γ' s').symm

/-- A statement on the points of a composite of two paths that holds for the points of both. -/
theorem forall_trans {X : Type*} [TopologicalSpace X] {a b c : X} (γ : Path a b) (γ' : Path b c)
    (P : ℝ → X → Prop) (h : ∀ r : I, P (r / 2) (γ r)) (h' : ∀ r : I, P ((r + 1) / 2) (γ' r))
    (t : I) : P t (γ.trans γ' t) := by
  rw [Path.trans_apply]
  split_ifs with ht
  · simpa using h ⟨2 * t, _⟩
  · simpa using h' ⟨2 * t - 1, _⟩

/-- The loop stays in its face, and crosses the line through the end points of the strings once to
the back, on the left of the end point, and once to the front, on its right. -/
theorem endMeridian_crossing (hL : L.IsStringLink p) (hz : z = 0 ∨ z = L.height) (i : Fin n)
    (t : I) : (endMeridian hL hz i t : ℝ × ℝ × ℝ).2.2 = z ∧
      ((endMeridian hL hz i t : ℝ × ℝ × ℝ).2.1 = 0 →
        ((t : ℝ) ≤ 5 / 8 → (endMeridian hL hz i t : ℝ × ℝ × ℝ).1 = p i - gap p i) ∧
        (5 / 8 ≤ (t : ℝ) → (endMeridian hL hz i t : ℝ × ℝ × ℝ).1 = p i + gap p i)) := by
  have hg := gap_pos hL.point_injective hL.point_mem i
  have seg {x y x' y' : ℝ} (hy : y < 0) (hy' : y' < 0) (r : I) (P : Prop) :
      (segPoint (x, y, z) (x', y', z) r).2.2 = z ∧
        ((segPoint (x, y, z) (x', y', z) r).2.1 = 0 → P) := by
    refine ⟨?_, fun h => ?_⟩
    · change (1 - (r : ℝ)) * z + r * z = z
      ring
    · have : (1 - (r : ℝ)) * y + r * y' < 0 :=
        (convex_Iio (0 : ℝ)) hy hy' (sub_nonneg.2 r.2.2) r.2.1 (by ring)
      exact absurd h this.ne
  refine forall_trans _ _ (fun t (q : L.complement) => (q : ℝ × ℝ × ℝ).2.2 = z ∧
    ((q : ℝ × ℝ × ℝ).2.1 = 0 → (t ≤ 5 / 8 → (q : ℝ × ℝ × ℝ).1 = p i - gap p i) ∧
      (5 / 8 ≤ t → (q : ℝ × ℝ × ℝ).1 = p i + gap p i))) (fun r => ?_) (fun r => ?_) t
  · exact seg (by norm_num) (by linarith) r _
  refine forall_trans _ _ (fun t (q : L.complement) => (q : ℝ × ℝ × ℝ).2.2 = z ∧
    ((q : ℝ × ℝ × ℝ).2.1 = 0 → ((t + 1) / 2 ≤ 5 / 8 → (q : ℝ × ℝ × ℝ).1 = p i - gap p i) ∧
      (5 / 8 ≤ (t + 1) / 2 → (q : ℝ × ℝ × ℝ).1 = p i + gap p i))) (fun r => ?_) (fun r => ?_) r
  · have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * r)
    refine ⟨rfl, fun h0 => ?_⟩
    have hcos : Real.cos (2 * Real.pi * r) = 0 := by
      have : -(gap p i * Real.cos (2 * Real.pi * r)) = 0 := h0
      simpa [hg.ne'] using this
    have hsin : Real.sin (2 * Real.pi * r) ^ 2 = 1 := by simpa [hcos] using hsc
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h0 : 0 ≤ Real.sin (2 * Real.pi * r) := Real.sin_nonneg_of_nonneg_of_le_pi
        (by have := r.2.1; positivity) (by nlinarith [Real.pi_pos])
      have h1 : Real.sin (2 * Real.pi * r) = 1 := by nlinarith
      change p i - gap p i * Real.sin (2 * Real.pi * r) = p i - gap p i
      rw [h1, mul_one]
    · have h0 : 0 ≤ Real.sin (2 * Real.pi * r - Real.pi) := Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, r.2.2])
      rw [Real.sin_sub_pi] at h0
      have h1 : Real.sin (2 * Real.pi * r) = -1 := by nlinarith
      change p i - gap p i * Real.sin (2 * Real.pi * r) = p i + gap p i
      rw [h1]
      ring
  · exact seg (by linarith) (by norm_num) r _

/-- The loop of a meridian of a string link crosses the line through the end points of the strings
once to the back, on the left of the end point, and once to the front, on its right. -/
theorem meridianLoop_crossing (hL : L.IsStringLink p) (i : Fin n) (t : I) :
    (hL.meridianLoop i t : ℝ × ℝ × ℝ).2.2 = L.height ∧
      ((hL.meridianLoop i t : ℝ × ℝ × ℝ).2.1 = 0 →
        ((t : ℝ) ≤ 13 / 16 → (hL.meridianLoop i t : ℝ × ℝ × ℝ).1 = p i - gap p i) ∧
        (13 / 16 ≤ (t : ℝ) → (hL.meridianLoop i t : ℝ × ℝ × ℝ).1 = p i + gap p i)) := by
  have seg {x y x' y' : ℝ} (r : I) (P : Prop) (h : (1 - (r : ℝ)) * y + r * y' = 0 → P) :
      (segPoint (x, y, L.height) (x', y', L.height) r).2.2 = L.height ∧
        ((segPoint (x, y, L.height) (x', y', L.height) r).2.1 = 0 → P) :=
    ⟨show (1 - (r : ℝ)) * L.height + r * L.height = L.height by ring, h⟩
  refine forall_trans _ _ (fun t (q : L.complement) => (q : ℝ × ℝ × ℝ).2.2 = L.height ∧
    ((q : ℝ × ℝ × ℝ).2.1 = 0 → (t ≤ 13 / 16 → (q : ℝ × ℝ × ℝ).1 = p i - gap p i) ∧
      (13 / 16 ≤ t → (q : ℝ × ℝ × ℝ).1 = p i + gap p i))) (fun r => ?_) (fun r => ?_) t
  · exact seg r _ fun h => by linarith
  refine forall_trans _ _ (fun t (q : L.complement) => (q : ℝ × ℝ × ℝ).2.2 = L.height ∧
    ((q : ℝ × ℝ × ℝ).2.1 = 0 → ((t + 1) / 2 ≤ 13 / 16 → (q : ℝ × ℝ × ℝ).1 = p i - gap p i) ∧
      (13 / 16 ≤ (t + 1) / 2 → (q : ℝ × ℝ × ℝ).1 = p i + gap p i))) (fun r => ?_) (fun r => ?_) r
  · refine seg r _ fun _ => ⟨fun _ => ?_, fun h => by linarith [r.2.2]⟩
    change (1 - (r : ℝ)) * (p i - gap p i) + r * (p i - gap p i) = p i - gap p i
    ring
  refine forall_trans _ _ (fun t (q : L.complement) => (q : ℝ × ℝ × ℝ).2.2 = L.height ∧
    ((q : ℝ × ℝ × ℝ).2.1 = 0 →
      (((t + 1) / 2 + 1) / 2 ≤ 13 / 16 → (q : ℝ × ℝ × ℝ).1 = p i - gap p i) ∧
      (13 / 16 ≤ ((t + 1) / 2 + 1) / 2 → (q : ℝ × ℝ × ℝ).1 = p i + gap p i)))
    (fun r => ?_) (fun r => ?_) r
  · exact seg r _ fun h => by linarith
  refine forall_trans _ _ (fun t (q : L.complement) => (q : ℝ × ℝ × ℝ).2.2 = L.height ∧
    ((q : ℝ × ℝ × ℝ).2.1 = 0 →
      ((((t + 1) / 2 + 1) / 2 + 1) / 2 ≤ 13 / 16 → (q : ℝ × ℝ × ℝ).1 = p i - gap p i) ∧
      (13 / 16 ≤ (((t + 1) / 2 + 1) / 2 + 1) / 2 → (q : ℝ × ℝ × ℝ).1 = p i + gap p i)))
    (fun r => ?_) (fun r => ?_) r
  · refine seg r _ fun _ => ⟨fun h => by linarith [r.2.1], fun _ => ?_⟩
    change (1 - (r : ℝ)) * (p i + gap p i) + r * (p i + gap p i) = p i + gap p i
    ring
  · exact seg r _ fun h => by linarith

/-- The loop of a meridian of a string link is behind the line through the end points of the strings
at the time `13/16`. -/
theorem meridianLoop_back (hL : L.IsStringLink p) (i : Fin n) (t : I) (ht : (t : ℝ) = 13 / 16) :
    0 < (hL.meridianLoop i t : ℝ × ℝ × ℝ).2.1 := by
  refine forall_trans _ _ (fun t (q : L.complement) => t = 13 / 16 → 0 < (q : ℝ × ℝ × ℝ).2.1)
    (fun r h => ?_) (fun r => ?_) t ht
  · linarith [r.2.2]
  refine forall_trans _ _ (fun t (q : L.complement) => (t + 1) / 2 = 13 / 16 →
    0 < (q : ℝ × ℝ × ℝ).2.1) (fun r h => ?_) (fun r => ?_) r
  · linarith [r.2.2]
  refine forall_trans _ _ (fun t (q : L.complement) => ((t + 1) / 2 + 1) / 2 = 13 / 16 →
    0 < (q : ℝ × ℝ × ℝ).2.1) (fun r _ => ?_) (fun r h => ?_) r
  · change 0 < (1 - (r : ℝ)) * (1 / 2) + r * (1 / 2)
    linarith
  · linarith [r.2.1]

/-- The loop runs around the end point with the back on its way from the left to the right: at the
times `9/16`, `5/8` and `11/16` it is on the left of the end point, behind it and on its right. -/
theorem endMeridian_apply (hL : L.IsStringLink p) (hz : z = 0 ∨ z = L.height) (i : Fin n) (t : I) :
    ((t : ℝ) = 9 / 16 → (endMeridian hL hz i t : ℝ × ℝ × ℝ) = (p i - gap p i, 0, z)) ∧
      ((t : ℝ) = 5 / 8 → (endMeridian hL hz i t : ℝ × ℝ × ℝ) = (p i, gap p i, z)) ∧
      ((t : ℝ) = 11 / 16 → (endMeridian hL hz i t : ℝ × ℝ × ℝ) = (p i + gap p i, 0, z)) := by
  refine forall_trans _ _ (fun t (q : L.complement) =>
    (t = 9 / 16 → (q : ℝ × ℝ × ℝ) = (p i - gap p i, 0, z)) ∧
      (t = 5 / 8 → (q : ℝ × ℝ × ℝ) = (p i, gap p i, z)) ∧
      (t = 11 / 16 → (q : ℝ × ℝ × ℝ) = (p i + gap p i, 0, z))) (fun r => ?_) (fun r => ?_) t
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith [r.2.2]
  refine forall_trans _ _ (fun t (q : L.complement) =>
    ((t + 1) / 2 = 9 / 16 → (q : ℝ × ℝ × ℝ) = (p i - gap p i, 0, z)) ∧
      ((t + 1) / 2 = 5 / 8 → (q : ℝ × ℝ × ℝ) = (p i, gap p i, z)) ∧
      ((t + 1) / 2 = 11 / 16 → (q : ℝ × ℝ × ℝ) = (p i + gap p i, 0, z)))
    (fun r => ?_) (fun r => ?_) r
  · have h2 {a b : ℝ} (ha : Real.sin (2 * Real.pi * r) = a) (hb : Real.cos (2 * Real.pi * r) = b) :
        ((p i - gap p i * Real.sin (2 * Real.pi * r), -(gap p i * Real.cos (2 * Real.pi * r)), z) :
          ℝ × ℝ × ℝ) = (p i - gap p i * a, -(gap p i * b), z) := by
      rw [ha, hb]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hr : 2 * Real.pi * (r : ℝ) = Real.pi / 2 := by
        rw [show (r : ℝ) = 1 / 4 by linarith]
        ring
      exact (h2 (by rw [hr, Real.sin_pi_div_two]) (by rw [hr, Real.cos_pi_div_two])).trans (by simp)
    · have hr : 2 * Real.pi * (r : ℝ) = Real.pi := by
        rw [show (r : ℝ) = 1 / 2 by linarith]
        ring
      exact (h2 (by rw [hr, Real.sin_pi]) (by rw [hr, Real.cos_pi])).trans (by simp)
    · have hr : 2 * Real.pi * (r : ℝ) = Real.pi / 2 + Real.pi := by
        rw [show (r : ℝ) = 3 / 4 by linarith]
        ring
      exact (h2 (by rw [hr, Real.sin_add_pi, Real.sin_pi_div_two])
        (by rw [hr, Real.cos_add_pi, Real.cos_pi_div_two])).trans (by simp)
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith [r.2.1]

/-- In the top face the loop is homotopic to the loop of the meridian of the string link. -/
theorem endMeridian_homotopic_meridianLoop (hL : L.IsStringLink p) (i : Fin n) :
    (endMeridian hL (.inr rfl) i).Homotopic (hL.meridianLoop i) := by
  have hg := gap_pos hL.point_injective hL.point_mem i
  have h1 := hL.gap_lt_left i
  have h2 := hL.gap_lt_right i
  have hp := hL.point_mem i
  have h58 : (5 / 8 : ℝ) ∈ I := by constructor <;> norm_num
  have h1316 : (13 / 16 : ℝ) ∈ I := by constructor <;> norm_num
  refine homotopic_of_two_gates hL (.inr rfl) (hL.sub_gap_ne i) ⟨by linarith, by linarith [hp.2]⟩
    (hL.add_gap_ne i) ⟨by linarith [hp.1], by linarith⟩ ⟨5 / 8, h58⟩ ⟨13 / 16, h1316⟩ ?_ ?_
    (endMeridian_crossing hL (.inr rfl) i) (meridianLoop_crossing hL i)
  · rw [(endMeridian_apply hL (.inr rfl) i _).2.1 rfl]
    exact hg
  · exact meridianLoop_back hL i _ rfl

/-- The class of the loop in the top face is the meridian `x_i` of the string link. -/
theorem meridianHom_of_eq_endMeridian (hL : L.IsStringLink p) (i : Fin n) :
    hL.meridianHom (FreeGroup.of i) = MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (endMeridian hL (.inr rfl) i))) := by
  rw [IsStringLink.meridianHom, FreeGroup.lift_apply_of,
    Path.Homotopic.Quotient.eq.2 (endMeridian_homotopic_meridianLoop hL i)]
  rfl

/-- Let a square be mapped to a space so that two opposite sides become loops and the other two
sides the same path between their base points. Then the first loop is homotopic to the second one,
moved along this path. -/
theorem homotopic_of_square {X : Type*} [TopologicalSpace X] (K : C(I × I, X)) {a b : X}
    {δ : Path a a} {δ' : Path b b} {γ : Path a b} (h₀ : ∀ t, K (0, t) = δ t)
    (h₁ : ∀ t, K (1, t) = δ' t) (h : ∀ s, K (s, 0) = γ s ∧ K (s, 1) = γ s) :
    δ.Homotopic (γ.trans (δ'.trans γ.symm)) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let front : Path ((0 : I), (0 : I)) (1, 0) := ⟨⟨fun s => (s, 0), by fun_prop⟩, rfl, rfl⟩
  let back : Path ((0 : I), (1 : I)) (1, 1) := ⟨⟨fun s => (s, 1), by fun_prop⟩, rfl, rfl⟩
  let left : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let right : Path ((1 : I), (0 : I)) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  have key := ((SimplyConnectedSpace.paths_homotopic left
    (front.trans (right.trans back.symm))).map K).pathCast
      (show a = K (0, 0) by rw [h₀, δ.source]) (show a = K (0, 1) by rw [h₀, δ.target])
  convert key using 1
  · ext t
    exact (h₀ t).symm
  · ext t
    simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp]
    split_ifs
    · exact (h _).1.symm
    · exact (h₁ _).symm
    · exact (h _).2.symm

/-- The loops around an end point in the bottom face and in the top face have the same position over
the horizontal plane. -/
theorem endMeridian_horizontal (hL : L.IsStringLink p) (i : Fin n) (t : I) :
    (endMeridian hL (.inr rfl) i t : ℝ × ℝ × ℝ) =
      ((endMeridian hL (.inl rfl) i t : ℝ × ℝ × ℝ).1,
        (endMeridian hL (.inl rfl) i t : ℝ × ℝ × ℝ).2.1, L.height) := by
  have trans {a b c a' b' c' : L.complement} (γ : Path a b) (γ' : Path b c) (δ : Path a' b')
      (δ' : Path b' c') (R : L.complement → L.complement → Prop) (h : ∀ r, R (γ r) (δ r))
      (h' : ∀ r, R (γ' r) (δ' r)) (t : I) : R (γ.trans γ' t) (δ.trans δ' t) := by
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [h _, h' _]
  have height (t : I) (x : ℝ) : (1 - (t : ℝ)) * x + t * x = x := by ring
  refine trans _ _ _ _ (fun q q' => (q : ℝ × ℝ × ℝ) =
    ((q' : ℝ × ℝ × ℝ).1, (q' : ℝ × ℝ × ℝ).2.1, L.height)) (fun r => ?_) (fun r => ?_) t
  · exact Prod.ext rfl (Prod.ext rfl (height r L.height))
  refine trans _ _ _ _ (fun q q' => (q : ℝ × ℝ × ℝ) =
    ((q' : ℝ × ℝ × ℝ).1, (q' : ℝ × ℝ × ℝ).2.1, L.height)) (fun r => ?_) (fun r => ?_) r
  · rfl
  · exact Prod.ext rfl (Prod.ext rfl (height r L.height))

/-- In the trivial string link the loop in the bottom face, moved up along the middle of the front
face, is homotopic to the loop in the top face. -/
theorem endMeridian_verticalStrands {h : ℝ} (hh : 0 < h) (hp : Function.Injective p)
    (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p) (i : Fin n) :
    ∃ γ : Path (faceBasePoint (verticalStrands 1 h one_pos hh p hp hpw) (.inl rfl))
        (faceBasePoint (verticalStrands 1 h one_pos hh p hp hpw) (.inr rfl)),
      (∀ t, (γ t : ℝ × ℝ × ℝ) = (1 / 2, -1, t * h)) ∧
        (endMeridian hL (.inl rfl) i).Homotopic
          (γ.trans ((endMeridian hL (.inr rfl) i).trans γ.symm)) := by
  have hmem (q : (verticalStrands 1 h one_pos hh p hp hpw).complement) (s : I) :
      ((q : ℝ × ℝ × ℝ).1, (q : ℝ × ℝ × ℝ).2.1, s * h) ∈
        (verticalStrands 1 h one_pos hh p hp hpw).complement := by
    have hq := (mem_complement_verticalStrands_iff h hh p hp hpw).1 q.2
    refine (mem_complement_verticalStrands_iff h hh p hp hpw).2
      ⟨⟨hq.1.1, hq.1.2.1, ?_, ?_⟩, hq.2⟩
    · exact mul_nonneg s.2.1 hh.le
    · exact mul_le_of_le_one_left hh.le s.2.2
  let O := faceBasePoint (verticalStrands 1 h one_pos hh p hp hpw) (.inl rfl)
  refine ⟨⟨⟨fun s => ⟨_, hmem O s⟩, by fun_prop⟩, ?_, ?_⟩, fun t => rfl, ?_⟩
  · exact Subtype.ext (by simp [O, faceBasePoint])
  · exact Subtype.ext (by simp [O, faceBasePoint])
  · refine homotopic_of_square ⟨fun q => ⟨_, hmem (endMeridian hL (.inl rfl) i q.2) q.1⟩,
      by fun_prop⟩ (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) fun s => ⟨?_, ?_⟩
    · exact Prod.ext rfl (Prod.ext rfl (by simp [(endMeridian_crossing hL (.inl rfl) i t).1]))
    · simpa using (endMeridian_horizontal hL i t).symm
    · exact Subtype.ext (by simp [O]; rfl)
    · exact Subtype.ext (by simp [O]; rfl)

end Published.StringLink
