import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InKeep

/-!
# Walls in with intervals on both sides

Let the members at a time be between walls, with the conditions on their profiles, at the three
corners of walls in, with intervals on both sides in each direction.  Then the inner ends of the
intervals of the axis are first times at which the profile has left the windows and those of the
last time bound a gap of its critical values, so the profile is a straight fold on the whole way;
and the axis over the windows is inside the other spans.

## Main definitions

* `TangleGeneral.Higher.IsWalledIn`: **walls at the corners of walls in.**

## Main results

* `TangleGeneral.Higher.IsWalled.base_mem`: the axis inside the other spans.
* `TangleGeneral.Higher.IsWalledIn.exists_isStraightFold`: **straight folds on the way in.**
* `TangleGeneral.Higher.IsWalledIn.base_mem_start`, `base_mem_end`: **the axis in the box.**
-/

open Set Function HigherBord Canon.Bordism
open CobordismLow.Sites (IsStraightFold)

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {T : Type} [TopologicalSpace T] {kk : Fin (k + (n + 1)) → ℕ}

/-- The last of the intervals on the lower side and the first on the upper. -/
theorem exists_split {K : ℕ} {side : Fin (K + 1) → Bool} (h₀ : side 0 = false)
    (h₁ : side (Fin.last _) = true) :
    ∃ a b, side a = false ∧ side b = true ∧
      ∀ j, (side j = false → j ≤ a) ∧ (side j = true → b ≤ j) := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j ↦ side j = false) id ⟨0, by simp [h₀]⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun j ↦ side j = true) id ⟨Fin.last _, by simp [h₁]⟩
  exact ⟨a, b, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2, fun j ↦
    ⟨fun e ↦ hmax j (by simp [e]), fun e ↦ hmin j (by simp [e])⟩⟩

variable {p : Fin (n + 1)} {side : ∀ i, Fin (kk i + 1) → Bool}

/-- **The axis is inside the spans across it** where walls have intervals on both sides. -/
theorem IsWalled.base_mem {B : WallBudget} {M : BoxMember k n kk} (h : IsWalled p side B M)
    (hlt : ∀ i j, M.lo i j < M.hi i j)
    (hmono : M.lo (Fin.last (k + n)) 0 ≤ M.lo (Fin.last (k + n)) (Fin.last _))
    (hends : ∀ i, side i 0 = false ∧ side i (Fin.last _) = true) {X : ℝ}
    (hX : X ∈ Icc B.left B.right) {r : Fin (k + n)} (hr : (r : ℕ) + 1 < k + n) :
    M.base X r ∈ Ioo (M.lo r.castSucc 0) (M.hi r.castSucc (Fin.last _)) := by
  obtain ⟨h₀, h₁⟩ := hends r.castSucc
  have l₀ := hlt r.castSucc 0
  have l₁ := hlt r.castSucc (Fin.last _)
  by_cases hu : IsUnread p r
  · have e₀ := (h.avoid r hu 0 X hX).2 h₀
    have e₁ := (h.avoid r hu (Fin.last _) X hX).1 h₁
    have hH : 0 ≤ B.height := by
      have := h.high X hX
      have := hlt (Fin.last (k + n)) (Fin.last _)
      linarith
    have hroom : 0 ≤ B.room := by
      refine (abs_nonneg _).trans (h.confined 0 (Submodule.zero_mem _) (fun a ha ↦ ?_)
        (by simpa using hH) r hu)
      have := (h.row a ha (Fin.last _) X hX).1 (hends a.castSucc).2
      have := (h.row_span a ha X hX).2
      have := hlt a.castSucc (Fin.last _)
      simp only [Pi.zero_apply, abs_zero]
      linarith [h.gap_nonneg]
    constructor <;> linarith
  · have hlow : IsLowerRow p r := ⟨by
      by_contra e
      exact hu (Or.inl (by omega)), by
      by_contra e
      exact hu (Or.inr (by omega)), hr⟩
    have e₀ := (h.row r hlow 0 X hX).2 h₀
    have e₁ := (h.row r hlow (Fin.last _) X hX).1 h₁
    have := h.gap_nonneg
    constructor <;> linarith

/-- **Walls at the corners of walls in**, with intervals on both sides in each direction. -/
structure IsWalledIn (p : Fin (n + 1)) (Q : SaddlePath k n (ExtSimplex l) T) (τ : T)
    (side : ∀ i, Fin (kk i + 1) → Bool) (J₀ J₁ : ∀ i, IntSimplex (kk i) l) : Prop where
  /-- There are intervals on both sides. -/
  ends : ∀ i, side i 0 = false ∧ side i (Fin.last _) = true
  /-- The members are between walls at the corners. -/
  corners : ∀ t, ∃ B₀ B : WallBudget,
    let M := Q.member (t, τ) (fun a b ↦ (J₁ a).a b t) fun a b ↦ (J₁ a).b b t
    let lo := Function.update (fun a b ↦ (J₀ a).a b t) (Fin.last (k + n))
      fun b ↦ (J₁ (Fin.last (k + n))).a b t
    let hi := Function.update (fun a b ↦ (J₀ a).b b t) (Fin.last (k + n))
      fun b ↦ (J₁ (Fin.last (k + n))).b b t
    let far : BoxMember k n kk :=
      { M with lo := fun a b ↦ (J₀ a).a b t, hi := fun a b ↦ (J₀ a).b b t }
    let mid : BoxMember k n kk := { M with lo := lo, hi := hi }
    (IsWalled p side B far ∧ IsWalledFold side far) ∧
      (IsWalled p side B mid ∧ IsWalledFold side mid) ∧
        (IsWalled p side B₀ M ∧ IsWalledFold side M) ∧
          IsOutward side M.lo M.hi lo hi ∧ B.left ≤ B₀.left ∧ B₀.right ≤ B.right

namespace IsWalledIn

/-- **It reads only the members at the time.** -/
theorem congr {T' : Type} [TopologicalSpace T'] {Q : SaddlePath k n (ExtSimplex l) T}
    {Q' : SaddlePath k n (ExtSimplex l) T'} {τ : T} {τ' : T'} {J₀ J₁ : ∀ i, IntSimplex (kk i) l}
    (h : IsWalledIn p Q τ side J₀ J₁)
    (e : ∀ t (lo hi : ∀ i, Fin (kk i + 1) → ℝ),
      Q'.member (t, τ') lo hi = Q.member (t, τ) lo hi) :
    IsWalledIn p Q' τ' side J₀ J₁ :=
  ⟨h.ends, fun t ↦ by
    obtain ⟨B₀, B, hB⟩ := h.corners t
    refine ⟨B₀, B, ?_⟩
    dsimp only
    rw [e t]
    exact hB⟩

variable {Q : SaddlePath k n (ExtSimplex l) T} {τ : T} {J₀ J₁ : ∀ i, IntSimplex (kk i) l}
  (h : IsWalledIn p Q τ side J₀ J₁) {t : ExtSimplex l} {ax : Fin (k + n)}
  (hax : (ax : ℕ) + 1 = k + n)
include h hax

/-- **Over the moving span the axis is inside the far spans.** -/
theorem base_mem_start {w : Fin (l + 1) → ℝ} {Y : ℝ}
    (hY : Y ∈ Icc ((inIntervals p J₀ J₁ w ax.castSucc).a 0 t)
      ((inIntervals p J₀ J₁ w ax.castSucc).b (Fin.last _) t))
    {r : Fin (k + n)} (hr : (r : ℕ) + 1 < k + n) :
    Q.centre (t, τ) r + Y * Q.speed (t, τ) r ∈
      Ioo ((J₀ r.castSucc).a 0 t) ((J₀ r.castSucc).b (Fin.last _) t) := by
  obtain ⟨B₀, B, ⟨hfar, -⟩, -, ⟨hend, -⟩, -, hl, hr'⟩ := h.corners t
  refine hfar.base_mem (fun i j ↦ (J₀ i).lt j t) ((J₀ _).a_mono 0 _ (Fin.zero_le _) t) h.ends
    ?_ hr
  obtain ⟨θ, hθ, e⟩ := inIntervals_apply (p := p) (J₀ := J₀) (J₁ := J₁) (w := w) ax.castSucc t
  rw [(e 0).1, (e _).2] at hY
  have l₀ : B.left ≤ (J₀ ax.castSucc).a 0 t ∧ (J₀ ax.castSucc).b (Fin.last _) t ≤ B.right :=
    hfar.axis_span ax hax
  have l₁ : B₀.left ≤ (J₁ ax.castSucc).a 0 t ∧ (J₁ ax.castSucc).b (Fin.last _) t ≤ B₀.right :=
    hend.axis_span ax hax
  exact ⟨le_trans (convex_Ici B.left (mem_Ici.2 l₀.1) (mem_Ici.2 (hl.trans l₁.1))
      (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 _)) hY.1,
    hY.2.trans (convex_Iic B.right (mem_Iic.2 l₀.2) (mem_Iic.2 (l₁.2.trans hr'))
      (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 _))⟩

/-- **Over the window of the end the axis is inside the given spans.** -/
theorem base_mem_end {Y : ℝ} (hY : Q.profile (Y, (t, τ)) ∈
      Ioo ((J₁ (Fin.last (k + n))).a 0 t) ((J₁ (Fin.last (k + n))).b (Fin.last _) t))
    {r : Fin (k + n)} (hr : (r : ℕ) + 1 < k + n) :
    Q.centre (t, τ) r + Y * Q.speed (t, τ) r ∈
      Ioo ((J₁ r.castSucc).a 0 t) ((J₁ r.castSucc).b (Fin.last _) t) := by
  obtain ⟨B₀, B, -, -, ⟨hend, hfold⟩, -⟩ := h.corners t
  refine hend.base_mem (fun i j ↦ (J₁ i).lt j t) ((J₁ _).a_mono 0 _ (Fin.zero_le _) t) h.ends
    ?_ hr
  have l₁ : B₀.left ≤ (J₁ ax.castSucc).a 0 t ∧ (J₁ ax.castSucc).b (Fin.last _) t ≤ B₀.right :=
    hend.axis_span ax hax
  obtain ⟨s₀, s₁⟩ := h.ends ax.castSucc
  constructor
  · by_contra e
    exact hY.1.not_ge ((hfold.first ax hax 0 Y).2 s₀
      ((le_of_not_ge e).trans (l₁.1.trans ((J₁ ax.castSucc).lt 0 t).le)))
  · by_contra e
    exact hY.2.not_ge ((hfold.first ax hax (Fin.last _) Y).1 s₁
      ((((J₁ ax.castSucc).lt _ t).le.trans l₁.2).trans (le_of_not_ge e)))

/-- **The profiles are straight folds on the way in.** -/
theorem exists_isStraightFold (hn : 0 < n) {μ : ℝ × ExtSimplex l → ℝ}
    (hμ : ∀ X t, μ (X, t) = Q.profile (X, (t, τ))) (hs : IsSmoothAlongFibres μ univ)
    (hi : ∀ t, ∃ x₀, IsInflectedProfile (fun X ↦ μ (X, t)) x₀) (w : Fin (l + 1) → ℝ) :
    ∃ g₁ g₂ : ExtSimplex l → ℝ,
      (∀ J ∈ ({J₀, J₁} : Set _), ∀ s, (J (Fin.last (k + n))).a 0 s ≤ g₁ s ∧
        g₂ s ≤ (J (Fin.last (k + n))).b (Fin.last _) s) ∧
      (∀ s X, deriv (fun x ↦ μ (x, s)) X = 0 → μ (X, s) ∈ Ioo (g₁ s) (g₂ s)) ∧
      ∃ t₁ t₂ : C(ExtSimplex l, ℝ),
        IsStraightFold (lastTwoIntervals (inIntervals p J₀ J₁ w)) μ t₁ t₂ := by
  have hlast : k + n - 1 < k + n := Nat.sub_lt (Nat.add_pos_right k hn) one_pos
  obtain rfl : ax = ⟨k + n - 1, hlast⟩ := Fin.ext (by simp only; omega)
  obtain ⟨a, b, ha, hb, hab⟩ := exists_split (h.ends (axisDir k n)).1 (h.ends (axisDir k n)).2
  obtain ⟨c, c', hc, hc', hcc⟩ :=
    exists_split (h.ends (Fin.last (k + n))).1 (h.ends (Fin.last (k + n))).2
  set g₁ := fun s ↦ max ((J₀ (Fin.last (k + n))).b c s) ((J₁ (Fin.last (k + n))).b c s)
  set g₂ := fun s ↦ min ((J₀ (Fin.last (k + n))).a c' s) ((J₁ (Fin.last (k + n))).a c' s)
  have hwin : ∀ J ∈ ({J₀, J₁} : Set _), ∀ s, (J (Fin.last (k + n))).a 0 s ≤ g₁ s ∧
      g₂ s ≤ (J (Fin.last (k + n))).b (Fin.last _) s := fun J hJ s ↦ by
    have l₁ : (J (Fin.last (k + n))).a 0 s ≤ (J (Fin.last (k + n))).b c s :=
      ((J _).a_mono 0 c (Fin.zero_le c) s).trans ((J _).lt c s).le
    have l₂ : (J (Fin.last (k + n))).a c' s ≤ (J (Fin.last (k + n))).b (Fin.last _) s :=
      ((J _).lt c' s).le.trans ((J _).b_mono c' _ (Fin.le_last c') s)
    rcases hJ with rfl | rfl
    · exact ⟨l₁.trans (le_max_left _ _), (min_le_left _ _).trans l₂⟩
    · exact ⟨l₁.trans (le_max_right _ _), (min_le_right _ _).trans l₂⟩
  -- the facts at a parameter
  have facts : ∀ s,
      (∀ J ∈ ({J₀, J₁} : Set _), μ ((J₀ (axisDir k n)).b a s, s) ≤ (J (Fin.last (k + n))).a 0 s ∧
        (J (Fin.last (k + n))).b (Fin.last _) s ≤ μ ((J₀ (axisDir k n)).a b s, s)) ∧
      (μ ((J₁ (axisDir k n)).b a s, s) ≤ (J₁ (Fin.last (k + n))).a 0 s ∧
        (J₁ (Fin.last (k + n))).b (Fin.last _) s ≤ μ ((J₁ (axisDir k n)).a b s, s)) ∧
      ∀ X, deriv (fun x ↦ μ (x, s)) X = 0 → μ (X, s) ∈ Ioo (g₁ s) (g₂ s) := fun s ↦ by
    obtain ⟨B₀, B, ⟨-, hfar⟩, ⟨-, hmid⟩, ⟨-, hend⟩, -⟩ := h.corners s
    refine ⟨?_, ⟨?_, ?_⟩, fun X hX ↦ ?_⟩
    · rintro J (rfl | rfl) <;> simp only [hμ]
      · exact ⟨(hfar.first ⟨k + n - 1, hlast⟩ hax _ _).2 ha le_rfl,
          (hfar.first ⟨k + n - 1, hlast⟩ hax _ _).1 hb le_rfl⟩
      · have hne : axisDir k n ≠ Fin.last (k + n) := fun e ↦ by
          simp [Fin.ext_iff, axisDir] at e; omega
        have h₁ := (hmid.first ⟨k + n - 1, hlast⟩ hax a ((J₀ (axisDir k n)).b a s)).2 ha
        have h₂ := (hmid.first ⟨k + n - 1, hlast⟩ hax b ((J₀ (axisDir k n)).a b s)).1 hb
        simp only [Function.update_self] at h₁ h₂
        exact ⟨h₁ (congrFun (Function.update_of_ne hne _ fun a b ↦ (J₀ a).b b s) a).ge,
          h₂ (congrFun (Function.update_of_ne hne _ fun a b ↦ (J₀ a).a b s) b).le⟩
    · simp only [hμ]
      exact (hend.first ⟨k + n - 1, hlast⟩ hax _ _).2 ha le_rfl
    · simp only [hμ]
      exact (hend.first ⟨k + n - 1, hlast⟩ hax _ _).1 hb le_rfl
    · have hX' : deriv (fun x ↦ Q.profile (x, (s, τ))) X = 0 := by simpa only [hμ] using hX
      rw [hμ]
      exact ⟨max_lt ((hfar.last X hX' c).2 hc) ((hend.last X hX' c).2 hc),
        lt_min ((hfar.last X hX' c').1 hc') ((hend.last X hX' c').1 hc')⟩
  refine ⟨g₁, g₂, hwin, fun s ↦ (facts s).2.2, exists_isStraightFold_inIntervals hn hs hi
    (u₀ := ⟨_, (J₀ (axisDir k n)).continuous_b a⟩) (v₀ := ⟨_, (J₀ (axisDir k n)).continuous_a b⟩)
    (u₁ := ⟨_, (J₁ (axisDir k n)).continuous_b a⟩) (v₁ := ⟨_, (J₁ (axisDir k n)).continuous_a b⟩)
    (sideA := side _) (sideT := side _) (fun s ↦ ?_) (fun s ↦ ?_) (fun s j ↦ ?_)
    (fun J hJ s ↦ (facts s).1 J hJ) (fun s ↦ (facts s).2.1) (fun J hJ s j ↦ ?_) hwin
    fun s ↦ (facts s).2.2⟩
  · obtain ⟨x₀, hx₀⟩ := hi s
    have hv := fun J hJ Y hY ↦
      Ioo_subset_Ioo (hwin J hJ s).1 (hwin J hJ s).2 ((facts s).2.2 Y hY)
    have key : ∀ J ∈ ({J₀, J₁} : Set _), ∀ u v : ℝ, μ (u, s) ≤ (J (Fin.last (k + n))).a 0 s →
        (J (Fin.last (k + n))).b (Fin.last _) s ≤ μ (v, s) → u < v := fun J hJ u v hu hv' ↦ by
      by_contra hle
      have := (hx₀.beyond (p := u) (q := v) (X := v) (hv J hJ)).1 hu (le_of_not_gt hle)
      have l₁ : (J (Fin.last (k + n))).a 0 s < (J (Fin.last (k + n))).b (Fin.last _) s :=
        ((J _).lt 0 s).trans_le ((J _).b_mono 0 _ (Fin.zero_le _) s)
      linarith
    exact ⟨key J₀ (mem_insert _ _) _ _ ((facts s).1 J₀ (mem_insert _ _)).1
        ((facts s).1 J₀ (mem_insert _ _)).2,
      key J₁ (mem_insert_of_mem _ rfl) _ _ (facts s).2.1.1 (facts s).2.1.2⟩
  · have l : ∀ J : ∀ i, IntSimplex (kk i) l, (J (axisDir k n)).a 0 s < (J (axisDir k n)).b a s ∧
        (J (axisDir k n)).a b s < (J (axisDir k n)).b (Fin.last _) s := fun J ↦
      ⟨((J _).a_mono 0 a (Fin.zero_le a) s).trans_lt ((J _).lt a s),
        ((J _).lt b s).trans_le ((J _).b_mono b _ (Fin.le_last b) s)⟩
    exact ⟨l J₀, l J₁⟩
  · exact ⟨fun hj ↦ ⟨(J₀ _).a_mono b j ((hab j).2 hj) s, (J₁ _).a_mono b j ((hab j).2 hj) s⟩,
      fun hj ↦ ⟨(J₀ _).b_mono j a ((hab j).1 hj) s, (J₁ _).b_mono j a ((hab j).1 hj) s⟩⟩
  · refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩ <;> rcases hJ with rfl | rfl
    · exact (min_le_left _ _).trans ((J _).a_mono c' j ((hcc j).2 hj) s)
    · exact (min_le_right _ _).trans ((J _).a_mono c' j ((hcc j).2 hj) s)
    · exact ((J _).b_mono j c ((hcc j).1 hj) s).trans (le_max_left _ _)
    · exact ((J _).b_mono j c ((hcc j).1 hj) s).trans (le_max_right _ _)

end IsWalledIn

end TangleGeneral.Higher
