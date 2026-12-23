import Canon.Topology.Plane.JordanSchoenflies.Defs
import Mathlib.Algebra.Order.Star.Real

noncomputable section
open Set Topology Metric

namespace Schoenflies

namespace Limit

lemma jordan_compact {J : Set ℂ} (hJ : IsJordan J) : IsCompact J := by
  obtain ⟨γ, hγ, -, rfl⟩ := hJ; exact isCompact_range hγ

lemma jordan_nonempty {J : Set ℂ} (hJ : IsJordan J) : J.Nonempty := by
  obtain ⟨γ, -, -, rfl⟩ := hJ; exact ⟨γ 1, 1, rfl⟩

lemma ins_bounded {J : Set ℂ} (hJ : IsJordan J) : Bornology.IsBounded (ins J) := by
  obtain ⟨R, hR⟩ := (jordan_compact hJ).isBounded.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := R)).subset ?_
  intro z hz
  by_contra hzR
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hzR
  set L := (fun t : ℝ => (t:ℂ) * z) '' Ici 1 with hL
  have hLc : IsPreconnected L := isPreconnected_Ici.image _ (by fun_prop)
  have hLJ : L ⊆ Jᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hmem
    have h1 := hR hmem
    simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs] at h1
    have ht' : (1:ℝ) ≤ |t| := by rw [abs_of_nonneg (by simp at ht; linarith)]; exact ht
    nlinarith [norm_nonneg z]
  have hzL : z ∈ L := ⟨1, by simp, by simp⟩
  have hb := hz.2.subset (hLc.subset_connectedComponentIn hzL hLJ)
  obtain ⟨M, hM⟩ := hb.subset_closedBall 0
  have hz0 : 0 < ‖z‖ := by
    obtain ⟨w, hw⟩ := jordan_nonempty hJ
    have := hR hw
    simp only [Metric.mem_closedBall, dist_zero_right] at this
    linarith [norm_nonneg w]
  have hmem : (((|M| + 1) / ‖z‖ + 1 : ℝ) : ℂ) * z ∈ L :=
    ⟨(|M| + 1) / ‖z‖ + 1, by simp; positivity, rfl⟩
  have := hM hmem
  simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_eq_abs] at this
  rw [abs_of_nonneg (by positivity), add_mul, div_mul_cancel₀ _ hz0.ne'] at this
  linarith [le_abs_self M]

lemma cl_eq (hJCT : JCT) {J : Set ℂ} (hJ : IsJordan J) : ins J ∪ J = closure (ins J) := by
  rw [closure_eq_self_union_frontier, (hJCT J hJ).2.2.2.1]

lemma cl_compact (hJCT : JCT) {J : Set ℂ} (hJ : IsJordan J) : IsCompact (ins J ∪ J) := by
  rw [cl_eq hJCT hJ]; exact (ins_bounded hJ).isCompact_closure

lemma exists_common {α : Type*} (S : ℕ → Set α) (A B : α → Set ℂ) (x : ℂ)
    (hfin : ∀ n, (S n).Finite) (hB : ∀ n, ∀ F ∈ S n, IsCompact (B F))
    (href : ∀ n, ∀ F' ∈ S (n+1), ∃ F ∈ S n, A F' ⊆ A F ∧ B F' ⊆ B F)
    (hx : ∀ n, ∃ F ∈ S n, x ∈ A F ∧ (B F).Nonempty) :
    ∃ y, ∀ n, ∃ F ∈ S n, x ∈ A F ∧ y ∈ B F := by
  let T : ℕ → Set ℂ := fun n => ⋃ F ∈ {F | F ∈ S n ∧ x ∈ A F}, B F
  have hTc : ∀ n, IsCompact (T n) := fun n =>
    ((hfin n).subset (fun F hF => hF.1)).isCompact_biUnion (fun F hF => hB n F hF.1)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun n => by
      intro y hy
      simp only [T, mem_iUnion, mem_ofPred_eq, exists_prop] at hy ⊢
      obtain ⟨F', ⟨hF', hxF'⟩, hyF'⟩ := hy
      obtain ⟨F, hF, hA, hB⟩ := href n F' hF'
      exact ⟨F, ⟨hF, hA hxF'⟩, hB hyF'⟩)
    (fun n => by
      obtain ⟨F, hF, hxF, y, hy⟩ := hx n
      exact ⟨y, by simp only [T, mem_iUnion, mem_ofPred_eq, exists_prop]; exact ⟨F, ⟨hF, hxF⟩, hy⟩⟩)
    (hTc 0) (fun n => (hTc n).isClosed)
  refine ⟨y, fun n => ?_⟩
  have := mem_iInter.1 hy n
  simp only [T, mem_iUnion, mem_ofPred_eq, exists_prop] at this
  obtain ⟨F, ⟨hF, hxF⟩, hyF⟩ := this
  exact ⟨F, hF, hxF, hyF⟩

lemma link {C : Set ℂ} (K : Cx C) {F G : Set ℂ × Set ℂ} (hF : F ∈ K.faces) (hG : G ∈ K.faces)
    {x : ℂ} (h1 : x ∈ ins F.1 ∪ F.1) (h2 : x ∈ ins G.1 ∪ G.1) :
    ∃ w, w ∈ ins F.2 ∪ F.2 ∧ w ∈ ins G.2 ∪ G.2 := by
  by_cases hFG : F = G
  · subst hFG
    obtain ⟨w, hw⟩ := jordan_nonempty (K.jordan F hF).2
    exact ⟨w, Or.inr hw, Or.inr hw⟩
  · have hx1 : x ∈ F.1 :=
      h1.resolve_left (fun hi => Set.disjoint_left.1 (K.disj F hF G hG hFG).1 hi h2)
    have hx2 : x ∈ G.1 :=
      h2.resolve_left (fun hi => Set.disjoint_left.1 (K.disj G hG F hF (Ne.symm hFG)).1 hi h1)
    refine ⟨K.h x, Or.inr ?_, Or.inr ?_⟩
    · rw [← K.image F hF]; exact mem_image_of_mem _ hx1
    · rw [← K.image G hG]; exact mem_image_of_mem _ hx2

lemma link' {C : Set ℂ} (K : Cx C) {F G : Set ℂ × Set ℂ} (hF : F ∈ K.faces) (hG : G ∈ K.faces)
    {y : ℂ} (h1 : y ∈ ins F.2 ∪ F.2) (h2 : y ∈ ins G.2 ∪ G.2) :
    ∃ z, z ∈ ins F.1 ∪ F.1 ∧ z ∈ ins G.1 ∪ G.1 := by
  by_cases hFG : F = G
  · subst hFG
    obtain ⟨w, hw⟩ := jordan_nonempty (K.jordan F hF).1
    exact ⟨w, Or.inr hw, Or.inr hw⟩
  · have hy1 : y ∈ F.2 :=
      h1.resolve_left (fun hi => Set.disjoint_left.1 (K.disj F hF G hG hFG).2 hi h2)
    have hy2 : y ∈ G.2 :=
      h2.resolve_left (fun hi => Set.disjoint_left.1 (K.disj G hG F hF (Ne.symm hFG)).2 hi h1)
    rw [← K.image F hF] at hy1
    obtain ⟨p, hp, rfl⟩ := hy1
    rw [← K.image G hG] at hy2
    obtain ⟨q, hq, hpq⟩ := hy2
    have : q = p := K.inj (mem_biUnion hG hq) (mem_biUnion hF hp) hpq
    subst this
    exact ⟨q, Or.inr hp, Or.inr hq⟩

lemma eq_of_close {a b : ℂ} (h : ∀ n : ℕ, dist a b ≤ 2 / (n + 1)) : a = b := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  have := h n
  have h2 : 2 / ((n:ℝ) + 1) = 2 * (1 / (n + 1)) := by ring
  linarith

end Limit

open Limit in
theorem schoen : JCT → SqFacts → SplitStep → Mesh → Schoen := by
  intro hJCT _ hSplit hMesh C hC h hh hbij
  obtain ⟨K₀, hK₀⟩ := (hSplit C hC).1 h hh hbij
  have step : ∀ (K : Cx C) (n : ℕ), ∃ K' : Cx C, K'.Refines K ∧ ∀ F ∈ K'.faces,
      diam (ins F.1 ∪ F.1) ≤ 1 / ((n:ℝ) + 1) ∧ diam (ins F.2 ∪ F.2) ≤ 1 / ((n:ℝ) + 1) :=
    fun K n => hMesh C hC K _ (by positivity)
  choose next hnext using step
  let K : ℕ → Cx C := fun n => Nat.rec (next K₀ 0) (fun n Kn => next Kn (n+1)) n
  have hK0 : K 0 = next K₀ 0 := rfl
  have hKs : ∀ n, K (n+1) = next (K n) (n+1) := fun n => rfl
  have hmesh : ∀ n, ∀ F ∈ (K n).faces,
      diam (ins F.1 ∪ F.1) ≤ 1 / ((n:ℝ) + 1) ∧ diam (ins F.2 ∪ F.2) ≤ 1 / ((n:ℝ) + 1) := by
    intro n
    cases n with
    | zero => rw [hK0]; exact (hnext K₀ 0).2
    | succ n => rw [hKs]; exact (hnext (K n) (n+1)).2
  have href : ∀ n, (K (n+1)).Refines (K n) := fun n => by rw [hKs]; exact (hnext _ _).1
  have hEq : ∀ n, EqOn (K n).h h C := by
    intro n
    induction n with
    | zero => intro x hx; rw [hK0, (hnext K₀ 0).1.2.1 (K₀.bdry.1 hx)]; exact hK₀ hx
    | succ n ih =>
      intro x hx; rw [hKs, (hnext (K n) (n+1)).1.2.1 ((K n).bdry.1 hx)]; exact ih hx
  have hcpt : ∀ n, ∀ F ∈ (K n).faces,
      IsCompact (ins F.1 ∪ F.1) ∧ IsCompact (ins F.2 ∪ F.2) := fun n F hF =>
    ⟨cl_compact hJCT ((K n).jordan F hF).1, cl_compact hJCT ((K n).jordan F hF).2⟩
  let R : ℕ → ℂ → ℂ → Prop := fun n x y =>
    ∃ F ∈ (K n).faces, x ∈ ins F.1 ∪ F.1 ∧ y ∈ ins F.2 ∪ F.2
  have hclose : ∀ n x x' y y', R n x y → R n x' y' → (x = x' ∨ y = y') →
      dist x x' ≤ 2 / ((n:ℝ) + 1) ∧ dist y y' ≤ 2 / ((n:ℝ) + 1) := by
    rintro n x x' y y' ⟨F, hF, hxF, hyF⟩ ⟨G, hG, hxG, hyG⟩ hor
    have hzw : ∃ z w, (z ∈ ins F.1 ∪ F.1 ∧ z ∈ ins G.1 ∪ G.1) ∧
        (w ∈ ins F.2 ∪ F.2 ∧ w ∈ ins G.2 ∪ G.2) := by
      rcases hor with rfl | rfl
      · obtain ⟨w, hw⟩ := link (K n) hF hG hxF hxG
        exact ⟨x, w, ⟨hxF, hxG⟩, hw⟩
      · obtain ⟨z, hz⟩ := link' (K n) hF hG hyF hyG
        exact ⟨z, y, hz, ⟨hyF, hyG⟩⟩
    obtain ⟨z, w, ⟨hzF, hzG⟩, ⟨hwF, hwG⟩⟩ := hzw
    have e : 2 / ((n:ℝ) + 1) = 1 / (n + 1) + 1 / (n + 1) := by ring
    constructor
    · have h1 := dist_le_diam_of_mem (hcpt n F hF).1.isBounded hxF hzF
      have h2 := dist_le_diam_of_mem (hcpt n G hG).1.isBounded hzG hxG
      linarith [dist_triangle x z x', (hmesh n F hF).1, (hmesh n G hG).1]
    · have h1 := dist_le_diam_of_mem (hcpt n F hF).2.isBounded hyF hwF
      have h2 := dist_le_diam_of_mem (hcpt n G hG).2.isBounded hwG hyG
      linarith [dist_triangle y w y', (hmesh n F hF).2, (hmesh n G hG).2]
  have hclmono : ∀ n, ∀ F' ∈ (K (n+1)).faces, ∃ F ∈ (K n).faces,
      ins F'.1 ∪ F'.1 ⊆ ins F.1 ∪ F.1 ∧ ins F'.2 ∪ F'.2 ⊆ ins F.2 ∪ F.2 := by
    intro n F' hF'
    obtain ⟨F, hF, h1, h2⟩ := (href n).2.2 F' hF'
    refine ⟨F, hF, ?_, ?_⟩
    · rw [cl_eq hJCT ((K (n+1)).jordan F' hF').1, cl_eq hJCT ((K n).jordan F hF).1]
      exact closure_mono h1
    · rw [cl_eq hJCT ((K (n+1)).jordan F' hF').2, cl_eq hJCT ((K n).jordan F hF).2]
      exact closure_mono h2
  have hex : ∀ x ∈ ins C ∪ C, ∃ y, ∀ n, R n x y := by
    intro x hx
    refine exists_common (fun n => (K n).faces) (fun F => ins F.1 ∪ F.1)
      (fun F => ins F.2 ∪ F.2) x (fun n => (K n).finite) (fun n F hF => (hcpt n F hF).2)
      (fun n F' hF' => hclmono n F' hF') (fun n => ?_)
    rw [(K n).cover] at hx
    obtain ⟨F, hF, hxF⟩ := mem_iUnion₂.1 hx
    obtain ⟨w, hw⟩ := jordan_nonempty ((K n).jordan F hF).2
    exact ⟨F, hF, hxF, w, Or.inr hw⟩
  have hex' : ∀ y ∈ ins Sq ∪ Sq, ∃ x, ∀ n, R n x y := by
    intro y hy
    have hcov : ∀ n, ∃ F ∈ (K n).faces, y ∈ ins F.2 ∪ F.2 ∧ (ins F.1 ∪ F.1).Nonempty := by
      intro n
      have hy' := hy
      rw [(K n).cover'] at hy'
      obtain ⟨F, hF, hyF⟩ := mem_iUnion₂.1 hy'
      obtain ⟨w, hw⟩ := jordan_nonempty ((K n).jordan F hF).1
      exact ⟨F, hF, hyF, w, Or.inr hw⟩
    obtain ⟨x, hx⟩ := exists_common (fun n => (K n).faces) (fun F => ins F.2 ∪ F.2)
      (fun F => ins F.1 ∪ F.1) y (fun n => (K n).finite) (fun n F hF => (hcpt n F hF).1)
      (fun n F' hF' => (hclmono n F' hF').imp fun F hF => ⟨hF.1, hF.2.2, hF.2.1⟩) hcov
    exact ⟨x, fun n => (hx n).imp fun F hF => ⟨hF.1, hF.2.2, hF.2.1⟩⟩
  have huniq : ∀ x y y', (∀ n, R n x y) → (∀ n, R n x y') → y = y' := fun x y y' h1 h2 =>
    eq_of_close fun n => (hclose n x x y y' (h1 n) (h2 n) (Or.inl rfl)).2
  classical
  let H : ℂ → ℂ := fun x => if hx : ∃ y, ∀ n, R n x y then hx.choose else 0
  have hH : ∀ x ∈ ins C ∪ C, ∀ n, R n x (H x) := by
    intro x hx
    simp only [H, dif_pos (hex x hx)]
    exact (hex x hx).choose_spec
  refine ⟨H, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    let U := ⋃ F ∈ {F | F ∈ (K n).faces ∧ x ∉ ins F.1 ∪ F.1}, ins F.1 ∪ F.1
    have hU : IsClosed U := ((K n).finite.subset fun F hF => hF.1).isClosed_biUnion
      fun F hF => (hcpt n F hF.1).1.isClosed
    have hxU : x ∉ U := by
      intro hx'
      obtain ⟨F, hF, hxF⟩ := mem_iUnion₂.1 hx'
      exact hF.2 hxF
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU.isOpen_compl x hxU
    refine ⟨δ, hδ, fun {y} hy hyx => ?_⟩
    obtain ⟨F, hF, hyF, hHF⟩ := hH y hy n
    have hxF : x ∈ ins F.1 ∪ F.1 := by
      by_contra hc
      exact hball (Metric.mem_ball.2 hyx) (mem_biUnion (x := F) ⟨hF, hc⟩ hyF)
    have := (hclose n x x (H y) (H x) ⟨F, hF, hxF, hHF⟩ (hH x hx n) (Or.inl rfl)).2
    have e : 2 / ((n:ℝ) + 1) = 2 * (1 / (n + 1)) := by ring
    linarith
  · intro x hx
    obtain ⟨F, hF, -, hy⟩ := hH x hx 0
    rw [(K 0).cover']
    exact mem_biUnion hF hy
  · intro x hx x' hx' he
    exact eq_of_close fun n =>
      (hclose n x x' (H x) (H x') (hH x hx n) (hH x' hx' n) (Or.inr he)).1
  · intro y hy
    obtain ⟨x, hx⟩ := hex' y hy
    have hxC : x ∈ ins C ∪ C := by
      obtain ⟨F, hF, hxF, -⟩ := hx 0
      rw [(K 0).cover]
      exact mem_biUnion hF hxF
    exact ⟨x, hxC, huniq x _ _ (hH x hxC) hx⟩
  · intro x hx
    have hxC : x ∈ ins C ∪ C := Or.inr hx
    refine huniq x _ _ (hH x hxC) fun n => ?_
    obtain ⟨F, hF, hxF⟩ := mem_iUnion₂.1 ((K n).bdry.1 hx)
    refine ⟨F, hF, Or.inr hxF, Or.inr ?_⟩
    rw [← hEq n hx, ← (K n).image F hF]
    exact mem_image_of_mem _ hxF

end Schoenflies
