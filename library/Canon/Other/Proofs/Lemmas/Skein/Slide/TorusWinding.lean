import Canon.Other.Proofs.Lemmas.Manifold.Surgery.WallTube
import Canon.Other.Proofs.Lemmas.Skein.LinkingForm.ArcWinding
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry

/-!
# Windings in the punctured torus and in a punctured annulus

A function without zeros on the punctured torus winds along the diagonal `x₃` as along the
longitude and the meridian together. On an annulus with one point removed its windings along the
two sides differ by the winding round the removed point.

## Main results

* `Canon.Skein.Slide.hasLogShift_comp_x₃`
* `Canon.Skein.Slide.winding_sub_eq_of_punctured_annulus`
-/

noncomputable section

open Set Filter Complex
open scoped Topology Real Manifold

namespace Canon.Skein.Slide

open Torus

/-- A function without zeros on a convex set of the plane has a logarithm there. -/
private lemma exists_log_convex {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (hne : C.Nonempty)
    {f : ℝ × ℝ → ℂ} (hf : ContinuousOn f C) (h0 : ∀ v ∈ C, f v ≠ 0) :
    ∃ F : ℝ × ℝ → ℂ, ContinuousOn F C ∧ ∀ v ∈ C, exp (F v) = f v := by
  simpa using exists_log_image (φ := id) Topology.IsOpenEmbedding.id hC hne (h := f)
    (by simpa using hf) (by simpa using h0)

/-- Two logarithms of one function on a connected set differ by a constant. -/
private lemma log_sub_eq {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {F G : X → ℂ} (hF : ContinuousOn F S) (hG : ContinuousOn G S)
    (h : ∀ x ∈ S, exp (F x) = exp (G x)) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    F x - G x = F y - G y := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  exact WallTube.sub_eq_of_exp_eq (F := S.domRestrict F) (G := S.domRestrict G)
    (continuousOn_iff_continuous_domRestrict.1 hF) (continuousOn_iff_continuous_domRestrict.1 hG)
    (fun z => h z z.2) ⟨x, hx⟩ ⟨y, hy⟩

/-- A logarithm along a path follows a logarithm on a set that contains the path. -/
private lemma log_sub_eq_path {θ : ℝ → ℂ} (hθ : Continuous θ) {σ : ℝ → ℝ × ℝ} (hσ : Continuous σ)
    {f F : ℝ × ℝ → ℂ} {C : Set (ℝ × ℝ)} (hF : ContinuousOn F C)
    (eF : ∀ v ∈ C, exp (F v) = f v) {a b : ℝ} (hab : a ≤ b) (hmem : ∀ t ∈ Icc a b, σ t ∈ C)
    (eθ : ∀ t ∈ Icc a b, exp (θ t) = f (σ t)) : θ b - θ a = F (σ b) - F (σ a) := by
  have h := log_sub_eq (isPreconnected_Icc (a := a) (b := b)) hθ.continuousOn
    (hF.comp hσ.continuousOn hmem) (fun t ht => (eθ t ht).trans (eF _ (hmem t ht)).symm)
    (right_mem_Icc.2 hab) (left_mem_Icc.2 hab)
  simp only [Function.comp_apply] at h
  linear_combination h

/-- A function without zeros on the punctured torus winds along the diagonal as along the
longitude and the meridian together. -/
theorem hasLogShift_comp_x₃ {f : punctured → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0)
    {k₁ k₂ : ℤ} (h₁ : HasLogShift (fun t => f (x₁ t)) k₁)
    (h₂ : HasLogShift (fun t => f (x₂ t)) k₂) :
    HasLogShift (fun t => f (x₃ t)) (k₁ + k₂) := by
  set H : Set (ℝ × ℝ) := univ ×ˢ Ioo (-π) π with hHdef
  set W : Set (ℝ × ℝ) := Ioo π (3 * π) ×ˢ univ with hWdef
  have hπ := Real.pi_pos
  have hHc : Convex ℝ H := convex_univ.prod (convex_Ioo _ _)
  have hWc : Convex ℝ W := (convex_Ioo _ _).prod convex_univ
  have hmem : ∀ v ∈ H ∪ W, angleMap 1 v ∈ punctured := fun v hv =>
    angleMap_mem_punctured fun m n hm hn => by
      rcases hv with hv | hv <;> obtain ⟨⟨a, b⟩, c, d⟩ := hv
      · have h1 : ((-1 : ℤ) : ℝ) < n := by push_cast; nlinarith [c]
        have h2 : (n : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; nlinarith [d]
        have := Int.cast_lt.1 h1
        have := Int.cast_lt.1 h2
        omega
      · have h1 : ((0 : ℤ) : ℝ) < m := by push_cast; nlinarith
        have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith
        have := Int.cast_lt.1 h1
        have := Int.cast_lt.1 h2
        omega
  set g : ℝ × ℝ → ℂ := fun v => f (toPunctured v) with hgdef
  have hgc : ContinuousOn g (H ∪ W) := by
    refine hf.comp_continuousOn (continuousOn_iff_continuous_domRestrict.2 ?_)
    refine continuous_induced_rng.2 ?_
    exact ((contMDiff_angleMap (1 : Canon.Torus)).continuous.comp continuous_subtype_val).congr
      fun v => (coe_toPunctured (hmem v v.2)).symm
  have hg0 : ∀ v, g v ≠ 0 := fun v => h0 _
  have hgeq : ∀ {v : ℝ × ℝ} {x : punctured}, v ∈ H ∪ W → (x : Canon.Torus) = angleMap 1 v →
      g v = f x := fun {v x} hv e =>
    congrArg f (Subtype.ext ((coe_toPunctured (hmem v hv)).trans e.symm))
  obtain ⟨F, hF, eF⟩ := exists_log_convex hHc ⟨(0, 0), by simp [hHdef, hπ]⟩
    (hgc.mono subset_union_left) fun v _ => hg0 v
  obtain ⟨G, hG, eG⟩ := exists_log_convex hWc
    ⟨(2 * π, 0), by simp [hWdef]; constructor <;> linarith⟩
    (hgc.mono subset_union_right) fun v _ => hg0 v
  obtain ⟨θ₁, hθ₁, eθ₁, pθ₁⟩ := h₁
  obtain ⟨θ₂, hθ₂, eθ₂, pθ₂⟩ := h₂
  -- the turns of the two logarithms along the axes
  have hF0 : F (2 * π, 0) - F (0, 0) = k₁ * (2 * π * I) := by
    have h := log_sub_eq_path hθ₁ (σ := fun t => (2 * π * t, 0)) (by fun_prop) hF eF
      zero_le_one (fun t _ => by simp [hHdef, hπ])
      fun t _ => (eθ₁ t).trans (hgeq (.inl (by simp [hHdef, hπ])) (coe_x₁ t)).symm
    have e := pθ₁ 0
    rw [zero_add] at e
    simp only [mul_one, mul_zero] at h
    linear_combination e - h
  have hG0 : G (2 * π, 2 * π) - G (2 * π, 0) = k₂ * (2 * π * I) := by
    have h := log_sub_eq_path hθ₂ (σ := fun t => (2 * π, 2 * π * t)) (by fun_prop) hG eG
      zero_le_one (fun t _ => by simp [hWdef]; constructor <;> linarith)
      fun t _ => (eθ₂ t).trans (hgeq (.inr (by simp [hWdef]; constructor <;> linarith))
        ((coe_x₂ t).trans (angleMap_one_eq_iff.2 ⟨⟨-1, by simp⟩, 0, by simp⟩))).symm
    have e := pθ₂ 0
    rw [zero_add] at e
    simp only [mul_one, mul_zero] at h
    linear_combination e - h
  have hFp : F (5 * π / 2, -(π / 2)) - F (π / 2, -(π / 2)) = k₁ * (2 * π * I) := by
    have h := log_sub_eq hHc.isPreconnected (F := fun v => F (v.1 + 2 * π, v.2)) (G := F)
      (hF.comp (f := fun v : ℝ × ℝ => (v.1 + 2 * π, v.2)) (by fun_prop) fun v hv =>
        ⟨mem_univ _, hv.2⟩) hF (fun v hv => by
          rw [eF (v.1 + 2 * π, v.2) ⟨mem_univ _, hv.2⟩, eF v hv]
          exact hgeq (v := (v.1 + 2 * π, v.2)) (.inl ⟨mem_univ _, hv.2⟩)
            ((coe_toPunctured (hmem v (.inl hv))).trans
              (angleMap_one_eq_iff.2 ⟨⟨-1, by simp⟩, 0, by simp⟩)))
      (x := (π / 2, -(π / 2))) (y := (0, 0))
      ⟨mem_univ _, by constructor <;> linarith⟩ ⟨mem_univ _, by constructor <;> linarith⟩
    simp only [zero_add, show π / 2 + 2 * π = 5 * π / 2 by ring] at h
    linear_combination h + hF0
  have hGp : G (5 * π / 2, 3 * π / 2) - G (5 * π / 2, -(π / 2)) = k₂ * (2 * π * I) := by
    have h := log_sub_eq hWc.isPreconnected (F := fun v => G (v.1, v.2 + 2 * π)) (G := G)
      (hG.comp (f := fun v : ℝ × ℝ => (v.1, v.2 + 2 * π)) (by fun_prop) fun v hv =>
        ⟨hv.1, mem_univ _⟩) hG (fun v hv => by
          rw [eG (v.1, v.2 + 2 * π) ⟨hv.1, mem_univ _⟩, eG v hv]
          exact hgeq (v := (v.1, v.2 + 2 * π)) (.inr ⟨hv.1, mem_univ _⟩)
            ((coe_toPunctured (hmem v (.inr hv))).trans
              (angleMap_one_eq_iff.2 ⟨⟨0, by simp⟩, -1, by simp⟩)))
      (x := (5 * π / 2, -(π / 2))) (y := (2 * π, 0))
      ⟨by constructor <;> linarith, mem_univ _⟩ ⟨by constructor <;> linarith, mem_univ _⟩
    simp only [zero_add, show -(π / 2) + 2 * π = 3 * π / 2 by ring] at h
    linear_combination h + hG0
  -- the diagonal from a corner through the square between the strips
  set σ : ℝ → ℝ × ℝ := fun t => (π + 2 * π * t, 2 * π * t) with hσdef
  have hσc : Continuous σ := by rw [hσdef]; fun_prop
  have hσF : ∀ t ∈ Icc (-(1 / 4) : ℝ) (1 / 4), σ t ∈ H := fun t ht =>
    ⟨mem_univ _, by constructor <;> simp only [hσdef] <;> nlinarith [ht.1, ht.2]⟩
  have hσG : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), σ t ∈ W := fun t ht =>
    ⟨by constructor <;> simp only [hσdef] <;> nlinarith [ht.1, ht.2], mem_univ _⟩
  have hx₃ : ∀ t, (x₃ (t + 1 / 2) : Canon.Torus) = angleMap 1 (σ t) := fun t =>
    (coe_x₃ _).trans (angleMap_one_eq_iff.2
      ⟨⟨0, by simp [hσdef]; ring⟩, 1, by simp [hσdef]; ring⟩)
  obtain ⟨k, θ, hθ, eθ, pθ⟩ := exists_hasLogShift
    (f := fun t => f (x₃ t)) (hf.comp x₃.contMDiff_toFun.continuous)
    (fun t => by simp only [x₃.periodic t]) fun t => h0 _
  have hFd := log_sub_eq_path (θ := fun t => θ (t + 1 / 2)) (by fun_prop) hσc hF eF
    (show -(1 / 4 : ℝ) ≤ 1 / 4 by norm_num) hσF
    fun t ht => (eθ _).trans (hgeq (.inl (hσF t ht)) (hx₃ t)).symm
  have hGd := log_sub_eq_path (θ := fun t => θ (t + 1 / 2)) (by fun_prop) hσc hG eG
    (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num) hσG
    fun t ht => (eθ _).trans (hgeq (.inr (hσG t ht)) (hx₃ t)).symm
  have hjoin := log_sub_eq (hHc.inter hWc).isPreconnected (hF.mono inter_subset_left)
    (hG.mono inter_subset_right) (fun v hv => (eF v hv.1).trans (eG v hv.2).symm)
    (x := σ (1 / 4)) (y := (5 * π / 2, -(π / 2)))
    ⟨hσF _ (by norm_num), hσG _ (by norm_num)⟩
    ⟨⟨mem_univ _, by constructor <;> linarith⟩, ⟨by constructor <;> linarith, mem_univ _⟩⟩
  have ea : σ (-(1 / 4)) = (π / 2, -(π / 2)) := by
    simp only [hσdef]; exact Prod.ext (by ring) (by ring)
  have ec : σ (3 / 4) = (5 * π / 2, 3 * π / 2) := by
    simp only [hσdef]; exact Prod.ext (by ring) (by ring)
  rw [ea] at hFd
  rw [ec] at hGd
  have ep := pθ (1 / 4)
  norm_num at hFd hGd ep
  have hk : k = k₁ + k₂ := by
    have h : ((k : ℂ) - (k₁ + k₂ : ℤ)) * (2 * π * I) = 0 := by
      push_cast
      linear_combination hFd + hGd + hjoin + hFp + hGp - ep
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right
      (by simp [Real.pi_ne_zero, I_ne_zero]))
  exact hk ▸ ⟨θ, hθ, eθ, pθ⟩

/-- On an annulus with one point removed, the windings along the lower and the upper side differ
by the winding along a small oval from the left over the top round the removed point. -/
theorem winding_sub_eq_of_punctured_annulus {g : ℝ × ℝ → ℂ}
    (hc : ContinuousOn g {v | v.2 ∈ Ioo (0 : ℝ) 1 ∧ (v.2 = 1 / 2 → ∀ n : ℤ, v.1 ≠ n)})
    (h0 : ∀ v, g v ≠ 0) (hp : ∀ x z, g (x + 1, z) = g (x, z)) {ρ σ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) (1 / 2)) (hσ : σ ∈ Ioo (0 : ℝ) (1 / 4)) {l u k : ℤ}
    (hl : HasLogShift (fun t => g (t, 1 / 4)) l) (hu : HasLogShift (fun t => g (t, 3 / 4)) u)
    (hk : HasLogShift
      (fun s => g (-(ρ * Real.cos (2 * π * s)), 1 / 2 + σ * Real.sin (2 * π * s))) k) :
    u - l = k := by
  set O := {v : ℝ × ℝ | v.2 ∈ Ioo (0 : ℝ) 1 ∧ (v.2 = 1 / 2 → ∀ n : ℤ, v.1 ≠ n)}
  set T : Set (ℝ × ℝ) := univ ×ˢ Ioo (1 / 2 : ℝ) 1
  set B : Set (ℝ × ℝ) := univ ×ˢ Ioo (0 : ℝ) (1 / 2)
  set Q : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hTO : T ⊆ O := fun v hv => ⟨⟨by linarith [hv.2.1], hv.2.2⟩, fun e => by linarith [hv.2.1]⟩
  have hBO : B ⊆ O := fun v hv => ⟨⟨hv.2.1, by linarith [hv.2.2]⟩, fun e => by linarith [hv.2.2]⟩
  have hQO : Q ⊆ O := fun v hv => ⟨hv.2, fun _ n e => by
    have h1 : ((0 : ℤ) : ℝ) < n := by rw [← e]; exact_mod_cast hv.1.1
    have h2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by rw [← e]; exact_mod_cast hv.1.2
    have := Int.cast_lt.1 h1
    have := Int.cast_lt.1 h2
    omega⟩
  have hTc : Convex ℝ T := convex_univ.prod (convex_Ioo _ _)
  have hBc : Convex ℝ B := convex_univ.prod (convex_Ioo _ _)
  have hQc : Convex ℝ Q := (convex_Ioo _ _).prod (convex_Ioo _ _)
  obtain ⟨Λt, hΛt, et⟩ := exists_log_convex hTc ⟨(0, 3 / 4), by simp [T]; norm_num⟩ (hc.mono hTO)
    fun v _ => h0 v
  obtain ⟨Λb, hΛb, eb⟩ := exists_log_convex hBc ⟨(0, 1 / 4), by simp [B]; norm_num⟩ (hc.mono hBO)
    fun v _ => h0 v
  obtain ⟨Λr, hΛr, er⟩ := exists_log_convex hQc ⟨(1 / 2, 1 / 2), by simp [Q]; norm_num⟩
    (hc.mono hQO) fun v _ => h0 v
  -- the logarithm on the square to the left of the removed point
  set Q' : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 0 ×ˢ Ioo (0 : ℝ) 1
  set Λq : ℝ × ℝ → ℂ := fun v => Λr (v.1 + 1, v.2) with hΛqdef
  have hQQ : ∀ v ∈ Q', (v.1 + 1, v.2) ∈ Q := fun v hv =>
    ⟨⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩, hv.2⟩
  have hΛq : ContinuousOn Λq Q' :=
    hΛr.comp (f := fun v : ℝ × ℝ => (v.1 + 1, v.2)) (by fun_prop) hQQ
  have eq' : ∀ v ∈ Q', exp (Λq v) = g v := fun v hv => by
    rw [hΛqdef, er _ (hQQ v hv), hp]
  have hQ'c : Convex ℝ Q' := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have join : ∀ {C D : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℂ}, Convex ℝ C → Convex ℝ D →
      ContinuousOn F C → ContinuousOn G D → (∀ v ∈ C, exp (F v) = g v) →
      (∀ v ∈ D, exp (G v) = g v) → ∀ {x y}, x ∈ C ∩ D → y ∈ C ∩ D → F x - G x = F y - G y :=
    fun hC hD hF hG eF eG _ _ hx hy => log_sub_eq (hC.inter hD).isPreconnected
      (hF.mono inter_subset_left) (hG.mono inter_subset_right)
      (fun v hv => (eF v hv.1).trans (eG v hv.2).symm) hx hy
  obtain ⟨θl, hθl, eθl, pθl⟩ := hl
  obtain ⟨θu, hθu, eθu, pθu⟩ := hu
  have el : Λb (1 / 2, 1 / 4) - Λb (-(1 / 2), 1 / 4) = l * (2 * π * I) := by
    have h := log_sub_eq_path hθl (σ := fun t => (t, 1 / 4)) (by fun_prop) hΛb eb
      (show -(1 / 2 : ℝ) ≤ 1 / 2 by norm_num) (fun t _ => by simp [B]; norm_num) fun t _ => eθl t
    have e := pθl (-(1 / 2))
    norm_num at e h
    linear_combination e - h
  have eu : Λt (1 / 2, 3 / 4) - Λt (-(1 / 2), 3 / 4) = u * (2 * π * I) := by
    have h := log_sub_eq_path hθu (σ := fun t => (t, 3 / 4)) (by fun_prop) hΛt et
      (show -(1 / 2 : ℝ) ≤ 1 / 2 by norm_num) (fun t _ => by simp [T]; norm_num) fun t _ => eθu t
    have e := pθu (-(1 / 2))
    norm_num at e h
    linear_combination e - h
  -- the oval, cut at four points in the quarters
  obtain ⟨θ, hθ, eθ, pθ⟩ := hk
  set ω : ℝ → ℝ × ℝ :=
    fun s => (-(ρ * Real.cos (2 * π * s)), 1 / 2 + σ * Real.sin (2 * π * s)) with hωdef
  have hωc : Continuous ω := by rw [hωdef]; fun_prop
  have hbd : ∀ s, (ω s).1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ (ω s).2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
    intro s
    have h1 := abs_le.1 (Real.abs_cos_le_one (2 * π * s))
    have h2 := abs_le.1 (Real.abs_sin_le_one (2 * π * s))
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [hωdef] <;> nlinarith [hρ.1, hρ.2, hσ.1, hσ.2]
  have hπ := Real.pi_pos
  have top : ∀ s ∈ Icc (1 / 8 : ℝ) (3 / 8), ω s ∈ T := fun s hs => by
    have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * π * s) (by nlinarith [hs.1])
      (by nlinarith [hs.2])
    exact ⟨mem_univ _, by simp only [hωdef]; nlinarith [hσ.1], by linarith [(hbd s).2.2]⟩
  have bot : ∀ s ∈ Icc (5 / 8 : ℝ) (7 / 8), ω s ∈ B := fun s hs => by
    have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * π * s - π) (by nlinarith [hs.1])
      (by nlinarith [hs.2])
    rw [Real.sin_sub_pi] at this
    exact ⟨mem_univ _, by linarith [(hbd s).2.1], by simp only [hωdef]; nlinarith [hσ.1]⟩
  have right : ∀ s ∈ Icc (3 / 8 : ℝ) (5 / 8), ω s ∈ Q := fun s hs => by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * π * s - π)
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    rw [Real.cos_sub_pi] at this
    exact ⟨⟨by simp only [hωdef]; nlinarith [hρ.1], by linarith [(hbd s).1.2]⟩,
      by linarith [(hbd s).2.1], by linarith [(hbd s).2.2]⟩
  have left : ∀ s ∈ Icc (7 / 8 : ℝ) (9 / 8), ω s ∈ Q' := fun s hs => by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * π * s - 2 * π)
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    rw [Real.cos_sub_two_pi] at this
    exact ⟨⟨by linarith [(hbd s).1.1], by simp only [hωdef]; nlinarith [hρ.1]⟩,
      by linarith [(hbd s).2.1], by linarith [(hbd s).2.2]⟩
  have ω9 : ω (9 / 8) = ω (1 / 8) := by
    simp only [hωdef]
    rw [show 2 * π * (9 / 8) = 2 * π * (1 / 8) + 2 * π by ring, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  have d1 := log_sub_eq_path hθ hωc hΛt et (show (1 / 8 : ℝ) ≤ 3 / 8 by norm_num) top
    fun t _ => eθ t
  have d2 := log_sub_eq_path hθ hωc hΛr er (show (3 / 8 : ℝ) ≤ 5 / 8 by norm_num) right
    fun t _ => eθ t
  have d3 := log_sub_eq_path hθ hωc hΛb eb (show (5 / 8 : ℝ) ≤ 7 / 8 by norm_num) bot
    fun t _ => eθ t
  have d4 := log_sub_eq_path hθ hωc hΛq eq' (show (7 / 8 : ℝ) ≤ 9 / 8 by norm_num) left
    fun t _ => eθ t
  rw [ω9] at d4
  have c1 := join hTc hQc hΛt hΛr et er
    (⟨top _ (right_mem_Icc.2 (by norm_num)), right _ (left_mem_Icc.2 (by norm_num))⟩)
    (show ((1 / 2, 3 / 4) : ℝ × ℝ) ∈ T ∩ Q by simp [T, Q]; norm_num)
  have c2 := join hBc hQc hΛb hΛr eb er
    (⟨bot _ (left_mem_Icc.2 (by norm_num)), right _ (right_mem_Icc.2 (by norm_num))⟩)
    (show ((1 / 2, 1 / 4) : ℝ × ℝ) ∈ B ∩ Q by simp [B, Q]; norm_num)
  have c3 := join hBc hQ'c hΛb hΛq eb eq'
    (⟨bot _ (right_mem_Icc.2 (by norm_num)), left _ (left_mem_Icc.2 (by norm_num))⟩)
    (show ((-(1 / 2), 1 / 4) : ℝ × ℝ) ∈ B ∩ Q' by simp [B, Q']; norm_num)
  have c4 := join hTc hQ'c hΛt hΛq et eq'
    (⟨top _ (left_mem_Icc.2 (by norm_num)), ω9 ▸ left _ (right_mem_Icc.2 (by norm_num))⟩)
    (show ((-(1 / 2), 3 / 4) : ℝ × ℝ) ∈ T ∩ Q' by simp [T, Q']; norm_num)
  simp only [hΛqdef] at c3 c4 d4
  norm_num at c3 c4
  have ep := pθ (1 / 8)
  norm_num at ep
  have h : ((k : ℂ) - (u - l : ℤ)) * (2 * π * I) = 0 := by
    push_cast
    linear_combination d1 + d2 + d3 + d4 + c1 - c2 + c3 - c4 + eu - el - ep
  exact (by exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right
    (by simp [Real.pi_ne_zero, I_ne_zero])) : k = u - l).symm

end Canon.Skein.Slide
