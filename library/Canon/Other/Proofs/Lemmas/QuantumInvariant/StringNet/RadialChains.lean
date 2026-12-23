import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.ContractionStep
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.IdentityStrandsGraph

/-!
# Chains along rays

A chain whose edges run along the image of one ray, by a map of the plane into a surface, with
radii that are monotone functions of the parameters, is straight in the sense needed for
contracting it.
-/

open CategoryTheory MonoidalCategory Set Function Filter Topology

noncomputable section

namespace Canon.StringNet

universe s v u

/-- The chart of the plane given by the coordinates along the ray of a point of the circle. -/
def chainChart (u : Circle) (c : ℝ) : OpenPartialHomeomorph ℂ ℂ :=
  ((Homeomorph.addLeft (c : ℂ)).trans
    (Homeomorph.mulLeft₀ (u : ℂ) (Circle.coe_ne_zero u))).toOpenPartialHomeomorph

/-- The chart is the frame of the ray. -/
theorem chainChart_apply (u : Circle) (c : ℝ) (z : ℂ) : chainChart u c z = chainFrame u c z := rfl

/-- A box in the frame of a ray that lies in `V` is a chart of a chain there. -/
theorem isChainChart_chainChart {u : Circle} {c δ : ℝ} {V : Set ℂ} (hδ : 0 < δ)
    (hbox : ∀ w : ℂ, |w.re| ≤ 1 / 5 → |w.im| ≤ δ → chainFrame u c w ∈ V) :
    IsChainChart SurfaceOrientation.plane V (chainChart u c) δ :=
  ⟨hδ, fun _ _ => mem_univ _, fun _ _ => SurfaceOrientation.isPositiveAt_plane
    ((chainChart u c).continuousAt (mem_univ _))
    ((isPlaneOrientationPreservingAt_affine (Circle.coe_ne_zero u) ((u : ℂ) * c) _).congr
      (.of_forall fun w => by simp [chainChart_apply, chainFrame]; ring)),
    fun w hw => hbox w (mem_chainBox.1 hw).1 (mem_chainBox.1 hw).2⟩

/-- An increasing function on an interval has an increasing continuous inverse on the values. -/
theorem exists_inverse_mono {g : ℝ → ℝ} {a b l r : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hm : StrictMonoOn g (Icc a b)) (hl : g a ≤ l) (hr : r ≤ g b) :
    ∃ p : ℝ → ℝ, ContinuousOn p (Icc l r) ∧ StrictMonoOn p (Icc l r) ∧
      MapsTo p (Icc l r) (Icc a b) ∧ ∀ x ∈ Icc l r, g (p x) = x := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun τ => g (max a (min τ b)) + (τ - max a (min τ b)) :=
    ⟨_, rfl⟩
  have hcl : ∀ τ : ℝ, max a (min τ b) ∈ Icc a b := fun τ =>
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hQc : Continuous Q := by
    rw [hQ]
    exact (hg.comp_continuous (by fun_prop) hcl).add (by fun_prop)
  have hQm : StrictMono Q := fun s t hst => by
    rw [hQ]
    dsimp only
    have h1 : max a (min s b) ≤ max a (min t b) := max_le_max le_rfl (min_le_min hst.le le_rfl)
    have h2 : max a (min t b) - max a (min s b) ≤ t - s := by
      rcases max_cases a (min t b) with ⟨ht, ht'⟩ | ⟨ht, ht'⟩ <;>
        rcases max_cases a (min s b) with ⟨hs, hs'⟩ | ⟨hs, hs'⟩ <;>
          rcases min_cases s b with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩ <;>
            rcases min_cases t b with ⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩ <;> linarith
    rcases h1.eq_or_lt with he | hlt
    · rw [he]; linarith
    · linarith [hm (hcl s) (hcl t) hlt]
  have hQe : ∀ τ ∈ Icc a b, Q τ = g τ := fun τ hτ => by
    simp [hQ, min_eq_left hτ.2, max_eq_right hτ.1]
  have hsurj : Surjective Q := by
    refine hQc.surjective ?_ ?_
    · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (g b - b) tendsto_id)
      filter_upwards [eventually_ge_atTop b] with τ hτ
      rw [hQ]
      simp only [min_eq_right hτ, max_eq_right hab, id]
      linarith
    · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ (g a - a) tendsto_id)
      filter_upwards [eventually_le_atBot a] with τ hτ
      rw [hQ]
      simp only [min_eq_left (hτ.trans hab), max_eq_left hτ, id]
      linarith
  let e := hQm.orderIsoOfSurjective Q hsurj
  have he : ∀ x, Q (e.symm x) = x := fun x => e.apply_symm_apply x
  have hmem : ∀ x ∈ Icc l r, e.symm x ∈ Icc a b := fun x hx => by
    constructor <;> rw [← hQm.le_iff_le, he]
    · rw [hQe a ⟨le_rfl, hab⟩]; linarith [hx.1]
    · rw [hQe b ⟨hab, le_rfl⟩]; linarith [hx.2]
  exact ⟨e.symm, e.symm.continuous.continuousOn, e.symm.strictMono.strictMonoOn _, hmem,
    fun x hx => by rw [← hQe _ (hmem x hx), he]⟩

/-- A monotone function on an interval has a continuous inverse on the values. -/
theorem exists_inverse {g : ℝ → ℝ} {a b l r : ℝ} {o : Bool} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b))
    (hm : cond o (StrictMonoOn g (Icc a b)) (StrictAntiOn g (Icc a b)))
    (hl : cond o (g a) (g b) ≤ l) (hr : r ≤ cond o (g b) (g a)) :
    ∃ p : ℝ → ℝ, ContinuousOn p (Icc l r) ∧
      cond o (StrictMonoOn p (Icc l r)) (StrictAntiOn p (Icc l r)) ∧
      MapsTo p (Icc l r) (Icc a b) ∧ ∀ x ∈ Icc l r, g (p x) = x := by
  cases o
  · have hmaps : MapsTo (fun t => a + b - t) (Icc a b) (Icc a b) := fun t ht =>
      ⟨show a ≤ a + b - t by linarith [ht.2], show a + b - t ≤ b by linarith [ht.1]⟩
    obtain ⟨p, hc, hp, hpm, hpe⟩ := exists_inverse_mono (g := fun t => g (a + b - t)) hab
      (hg.comp (by fun_prop) hmaps)
      (fun s hs t ht hst => hm (hmaps ht) (hmaps hs) (show a + b - t < a + b - s by linarith))
      (show g (a + b - a) ≤ l by rw [add_sub_cancel_left]; exact hl)
      (show r ≤ g (a + b - b) by rw [add_sub_cancel_right]; exact hr)
    refine ⟨fun x => a + b - p x, continuousOn_const.sub hc,
      fun s hs t ht hst => ?_, fun x hx => hmaps (hpm hx), hpe⟩
    show a + b - p t < a + b - p s
    linarith [hp hs ht hst]
  · exact exists_inverse_mono hab hg hm hl hr

/-- A path that runs on a ray with monotone radius runs straight over the frame of the ray. -/
theorem exists_straight {T : Type*} {γ : ℝ → T} {J : ℂ → T} {g : ℝ → ℝ} {u : ℂ} {c a b l r : ℝ}
    {o : Bool} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, γ t = J ((g t : ℂ) * u)) (hg : ContinuousOn g (Icc a b))
    (hm : cond o (StrictMonoOn g (Icc a b)) (StrictAntiOn g (Icc a b)))
    (hl : cond o (g a) (g b) ≤ c + l) (hr : c + r ≤ cond o (g b) (g a))
    (hI : Icc a b ⊆ Icc 0 1) :
    ∃ p : ℝ → ℝ, ContinuousOn p (Icc l r) ∧
      cond o (StrictMonoOn p (Icc l r)) (StrictAntiOn p (Icc l r)) ∧
      MapsTo p (Icc l r) (Icc 0 1) ∧ ∀ x ∈ Icc l r, γ (p x) = J (chainFrame u c x) := by
  obtain ⟨p, hc, hp, hpm, hpe⟩ := exists_inverse hab hg hm hl hr
  have hmaps : MapsTo (fun x => c + x) (Icc l r) (Icc (c + l) (c + r)) := fun x hx =>
    ⟨show c + l ≤ c + x by linarith [hx.1], show c + x ≤ c + r by linarith [hx.2]⟩
  refine ⟨fun x => p (c + x), hc.comp (by fun_prop) hmaps, ?_, fun x hx => hI (hpm (hmaps hx)),
    fun x hx => ?_⟩
  · cases o <;> exact fun s hs t ht hst => hp (hmaps hs) (hmaps ht) (by linarith)
  · rw [hγ _ (hpm (hmaps hx)), hpe _ (hmaps hx), chainFrame]
    push_cast
    ring_nf

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] {σ : SurfaceOrientation S} {U : Set S} {B : BoundaryValue S C}
  {G : ColouredGraph σ U B}
  {ι : Type} (D : Chains G ι)

/-- The chain `x` runs along the ray of `u`, outwards if `o`: the second half of its first edge
with radius `g₁`, its middle edge with radius `g₂`, its last with `g₃`, the vertices at the places
of a chain in the frame at `c` and the ends beyond its segment. -/
structure IsRadialChain (x : ι) (J : ℂ → S) (u : Circle) (c : ℝ) (o : Bool)
    (g₁ g₂ g₃ : ℝ → ℝ) : Prop where
  /-- The first edge ends on the ray. -/
  edge₁ : ∀ s ∈ Icc (1 / 2 : ℝ) 1, G.edge (D.first x) s = J ((g₁ s : ℂ) * u)
  /-- The middle edge runs on it. -/
  edge₂ : ∀ s ∈ Icc (0 : ℝ) 1, G.edge (D.mid x) s = J ((g₂ s : ℂ) * u)
  /-- So does the last edge. -/
  edge₃ : ∀ s ∈ Icc (0 : ℝ) 1, G.edge (D.last x) s = J ((g₃ s : ℂ) * u)
  /-- The radius of the first edge is continuous. -/
  cont₁ : Continuous g₁
  /-- So is that of the middle edge. -/
  cont₂ : Continuous g₂
  /-- So is that of the last edge. -/
  cont₃ : Continuous g₃
  /-- The first edge runs forwards. -/
  mono₁ : cond o (StrictMonoOn g₁ (Icc (1 / 2) 1)) (StrictAntiOn g₁ (Icc (1 / 2) 1))
  /-- The middle edge runs back. -/
  mono₂ : cond o (StrictAntiOn g₂ (Icc 0 1)) (StrictMonoOn g₂ (Icc 0 1))
  /-- The last edge runs forwards. -/
  mono₃ : cond o (StrictMonoOn g₃ (Icc 0 1)) (StrictAntiOn g₃ (Icc 0 1))
  /-- The near vertex is in its place. -/
  near₁ : g₁ 1 = c + cond o (-(1 / 9)) (7 / 120)
  /-- On the middle edge too. -/
  near₂ : g₂ 1 = c + cond o (-(1 / 9)) (7 / 120)
  /-- The far vertex is in its place. -/
  far₂ : g₂ 0 = c + cond o (7 / 120) (-(1 / 9))
  /-- On the last edge too. -/
  far₃ : g₃ 0 = c + cond o (7 / 120) (-(1 / 9))
  /-- The first edge reaches beyond the segment. -/
  beyond₁ : cond o (g₁ (1 / 2) ≤ c - 1 / 6) (c + 1 / 6 ≤ g₁ (1 / 2))
  /-- So does the last one. -/
  beyond₃ : cond o (c + 1 / 6 ≤ g₃ 1) (g₃ 1 ≤ c - 1 / 6)

variable {D} {x : ι} {J : ℂ → S} {u : Circle} {c : ℝ} {o : Bool} {g₁ g₂ g₃ : ℝ → ℝ}

/-- The radius along three joined monotone radii is continuous and monotone. -/
theorem chainPath_regular {g₁ g₂ g₃ : ℝ → ℝ} {o : Bool} (hc₁ : Continuous g₁)
    (hc₂ : Continuous g₂) (hc₃ : Continuous g₃)
    (h₁ : cond o (StrictMonoOn g₁ (Icc (1 / 2) 1)) (StrictAntiOn g₁ (Icc (1 / 2) 1)))
    (h₂ : cond o (StrictAntiOn g₂ (Icc 0 1)) (StrictMonoOn g₂ (Icc 0 1)))
    (h₃ : cond o (StrictMonoOn g₃ (Icc 0 1)) (StrictAntiOn g₃ (Icc 0 1)))
    (hjoin₁ : g₁ 1 = g₂ 1) (hjoin₂ : g₂ 0 = g₃ 0) :
    ContinuousOn (chainPath g₁ g₂ g₃) (Icc (1 / 4) 1) ∧
      cond o (StrictMonoOn (chainPath g₁ g₂ g₃) (Icc (1 / 4) 1))
        (StrictAntiOn (chainPath g₁ g₂ g₃) (Icc (1 / 4) 1)) := by
  refine ⟨?_, ?_⟩
  · refine (continuousOn_joinPaths hc₁.continuousOn (continuousOn_joinPaths
      ((hc₂.comp (by fun_prop)).continuousOn) hc₃.continuousOn (by simp [hjoin₂]))
      ?_).mono (Icc_subset_Icc (by norm_num) le_rfl)
    simp [joinPaths, hjoin₁]
  · have hA : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), chainPath g₁ g₂ g₃ t = g₁ (2 * t) :=
      fun t ht => chainPath_of_le _ _ _ ht.2
    have hB : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4), chainPath g₁ g₂ g₃ t = g₂ (3 - 4 * t) := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with e | e
      · rw [chainPath_of_le _ _ _ e.symm.le, ← e]; norm_num [hjoin₁]
      · exact chainPath_mid _ _ _ e ht.2
    have hC : ∀ t ∈ Icc (3 / 4 : ℝ) 1, chainPath g₁ g₂ g₃ t = g₃ (4 * t - 3) := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with e | e
      · rw [chainPath_mid _ _ _ (by linarith) e.symm.le, ← e]; norm_num [hjoin₂]
      · exact chainPath_of_gt _ _ _ e
    have m1 : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), 2 * t ∈ Icc (1 / 2 : ℝ) 1 :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have m2 : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4), 3 - 4 * t ∈ Icc (0 : ℝ) 1 :=
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have m3 : ∀ t ∈ Icc (3 / 4 : ℝ) 1, 4 * t - 3 ∈ Icc (0 : ℝ) 1 :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← Icc_union_Icc_eq_Icc (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num)
        (show (3 / 4 : ℝ) ≤ 1 by norm_num),
      ← Icc_union_Icc_eq_Icc (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)]
    have g12 : IsGreatest (Icc (1 / 4 : ℝ) (1 / 2) ∪ Icc (1 / 2) (3 / 4)) (3 / 4) := by
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
      exact isGreatest_Icc (by norm_num)
    cases o
    · refine StrictAntiOn.union (StrictAntiOn.union ?_ ?_ (isGreatest_Icc (by norm_num))
        (isLeast_Icc (by norm_num))) ?_ g12 (isLeast_Icc (by norm_num))
      · intro s hs t ht hst
        rw [hA s hs, hA t ht]
        exact h₁ (m1 s hs) (m1 t ht) (by linarith)
      · intro s hs t ht hst
        rw [hB s hs, hB t ht]
        exact h₂ (m2 t ht) (m2 s hs) (by linarith)
      · intro s hs t ht hst
        rw [hC s hs, hC t ht]
        exact h₃ (m3 s hs) (m3 t ht) (by linarith)
    · refine StrictMonoOn.union (StrictMonoOn.union ?_ ?_ (isGreatest_Icc (by norm_num))
        (isLeast_Icc (by norm_num))) ?_ g12 (isLeast_Icc (by norm_num))
      · intro s hs t ht hst
        rw [hA s hs, hA t ht]
        exact h₁ (m1 s hs) (m1 t ht) (by linarith)
      · intro s hs t ht hst
        rw [hB s hs, hB t ht]
        exact h₂ (m2 t ht) (m2 s hs) (by linarith)
      · intro s hs t ht hst
        rw [hC s hs, hC t ht]
        exact h₃ (m3 s hs) (m3 t ht) (by linarith)

/-- The radius along the joined edges. -/
theorem IsRadialChain.path (h : IsRadialChain D x J u c o g₁ g₂ g₃) :
    ContinuousOn (chainPath g₁ g₂ g₃) (Icc (1 / 4) 1) ∧
      cond o (StrictMonoOn (chainPath g₁ g₂ g₃) (Icc (1 / 4) 1))
        (StrictAntiOn (chainPath g₁ g₂ g₃) (Icc (1 / 4) 1)) ∧
      ∀ t ∈ Icc (1 / 4 : ℝ) 1,
        chainPath (G.edge (D.first x)) (G.edge (D.mid x)) (G.edge (D.last x)) t =
          J (((chainPath g₁ g₂ g₃ t : ℝ) : ℂ) * u) := by
  obtain ⟨hc, hm⟩ := chainPath_regular h.cont₁ h.cont₂ h.cont₃ h.mono₁ h.mono₂ h.mono₃
    (h.near₁.trans h.near₂.symm) (h.far₂.trans h.far₃.symm)
  refine ⟨hc, hm, fun t ht => ?_⟩
  rcases le_or_gt t (1 / 2) with h1 | h1
  · rw [chainPath_of_le _ _ _ h1, chainPath_of_le _ _ _ h1,
      h.edge₁ _ ⟨by linarith [ht.1], by linarith⟩]
  rcases le_or_gt t (3 / 4) with h2 | h2
  · rw [chainPath_mid _ _ _ h1 h2, chainPath_mid _ _ _ h1 h2,
      h.edge₂ _ ⟨by linarith, by linarith⟩]
  · rw [chainPath_of_gt _ _ _ h2, chainPath_of_gt _ _ _ h2,
      h.edge₃ _ ⟨by linarith, by linarith [ht.2]⟩]

/-- The radius along the joined edges at their ends. -/
theorem chainPath_ends (g₁ g₂ g₃ : ℝ → ℝ) :
    chainPath g₁ g₂ g₃ (1 / 4) = g₁ (1 / 2) ∧ chainPath g₁ g₂ g₃ 1 = g₃ 1 := by
  rw [chainPath_of_le _ _ _ (by norm_num), chainPath_of_gt _ _ _ (by norm_num)]
  norm_num

/-- The middle edge lies on the segment. -/
theorem IsRadialChain.mid_mem (h : IsRadialChain D x J u c o g₁ g₂ g₃) {R : ℂ → S}
    (hJ : ∀ r : ℝ, |r| ≤ 1 / 6 → R r = J (chainFrame u c r)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : G.edge (D.mid x) t ∈
      (fun r : ℝ => R r) '' Icc (-(1 / 6)) (1 / 6) := by
  suffices hI : g₂ t - c ∈ Icc (-(1 / 6) : ℝ) (1 / 6) by
    refine ⟨g₂ t - c, hI, ?_⟩
    show R ((g₂ t - c : ℝ) : ℂ) = _
    rw [hJ _ (abs_le.2 hI), h.edge₂ t ht, chainFrame]
    push_cast
    ring_nf
  have hm := h.mono₂
  have h0 := h.far₂
  have h1 := h.near₂
  have l0 := left_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  have l1 := right_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  cases o <;> simp only [cond_true, cond_false] at hm h0 h1
  · exact ⟨by linarith [hm.monotoneOn l0 ht ht.1], by linarith [hm.monotoneOn ht l1 ht.2]⟩
  · exact ⟨by linarith [hm.antitoneOn ht l1 ht.2], by linarith [hm.antitoneOn l0 ht ht.1]⟩

/-- The three edges run straight over their parts of the segment and together over all of it. -/
theorem IsRadialChain.pieces (h : IsRadialChain D x J u c o g₁ g₂ g₃)
    {R : OpenPartialHomeomorph ℂ S} (hJ : ∀ r : ℝ, |r| ≤ 1 / 6 → R r = J (chainFrame u c r)) :
    IsStraightPiece G.toGraphData R (D.first x) o
        (cond o (-(1 / 6)) (7 / 120)) (cond o (-(1 / 9)) (1 / 6)) ∧
      IsStraightPiece G.toGraphData R (D.mid x) (!o) (-(1 / 9)) (7 / 120) ∧
      IsStraightPiece G.toGraphData R (D.last x) o
        (cond o (7 / 120) (-(1 / 6))) (cond o (1 / 6) (-(1 / 9))) ∧
      ∃ p : ℝ → ℝ, ContinuousOn p (Icc (-(1 / 6)) (1 / 6)) ∧
        cond o (StrictMonoOn p (Icc (-(1 / 6)) (1 / 6)))
          (StrictAntiOn p (Icc (-(1 / 6)) (1 / 6))) ∧
        MapsTo p (Icc (-(1 / 6)) (1 / 6)) (Icc 0 1) ∧ ∀ r ∈ Icc (-(1 / 6) : ℝ) (1 / 6),
          chainPath (G.edge (D.first x)) (G.edge (D.mid x)) (G.edge (D.last x)) (p r) =
            R r := by
  obtain ⟨hc, hm, he⟩ := h.path
  obtain ⟨e0, e1⟩ := chainPath_ends g₁ g₂ g₃
  have hb₁ := h.beyond₁
  have hb₃ := h.beyond₃
  have n1 := h.near₁
  have n2 := h.near₂
  have f2 := h.far₂
  have f3 := h.far₃
  have key : ∀ {γ : ℝ → S} {l r : ℝ} {P : (ℝ → ℝ) → Prop}, -(1 / 6) ≤ l → r ≤ 1 / 6 →
      (∃ p : ℝ → ℝ, ContinuousOn p (Icc l r) ∧ P p ∧ MapsTo p (Icc l r) (Icc 0 1) ∧
        ∀ x ∈ Icc l r, γ (p x) = J (chainFrame u c x)) →
      ∃ p : ℝ → ℝ, ContinuousOn p (Icc l r) ∧ P p ∧ MapsTo p (Icc l r) (Icc 0 1) ∧
        ∀ x ∈ Icc l r, γ (p x) = R x :=
    fun hl hr ⟨p, h1, h2, h3, h4⟩ => ⟨p, h1, h2, h3, fun x hx =>
      (h4 x hx).trans (hJ x (abs_le.2 ⟨hl.trans hx.1, hx.2.trans hr⟩)).symm⟩
  refine ⟨key (by cases o <;> norm_num) (by cases o <;> norm_num)
      (exists_straight (by norm_num) h.edge₁ h.cont₁.continuousOn h.mono₁ ?_ ?_
        (Icc_subset_Icc (by norm_num) le_rfl)),
    key (by norm_num) (by norm_num) (exists_straight zero_le_one h.edge₂ h.cont₂.continuousOn
      (o := !o) ?_ ?_ ?_ subset_rfl),
    key (by cases o <;> norm_num) (by cases o <;> norm_num)
      (exists_straight zero_le_one h.edge₃ h.cont₃.continuousOn h.mono₃ ?_ ?_ subset_rfl),
    key le_rfl le_rfl
      (exists_straight (by norm_num) he hc hm ?_ ?_ (Icc_subset_Icc (by norm_num) le_rfl))⟩
  case refine_3 => cases o <;> exact h.mono₂
  all_goals cases o <;> simp only [Bool.not_true, Bool.not_false, cond_true, cond_false] at * <;>
    linarith

variable [PivotalCategory C]

/-- A chain that runs outwards from a junction to the vertex of an identity strand is straight. -/
theorem isStraightChain_outward {δ : ℝ} (h : IsRadialChain D x J u c true g₁ g₂ g₃) {X : C}
    (hn : G.halfEdges (D.near x) = [(D.first x, false), (D.mid x, false)])
    (hf : G.halfEdges (D.far x) = [(D.mid x, true), (D.last x, true)])
    (h₁ : G.colour (D.first x) = X) (h₂ : G.colour (D.mid x) = (Xᘁ : C))
    (hcn : ∃ he : G.ends (D.near x) = [(X, false), ((Xᘁ : C), false)],
      G.vertexColour (D.near x) ≫ eqToHom (congrArg (endsObject id) he) = junctionColour X)
    (hcf : ∃ he : G.ends (D.far x) = [((Xᘁ : C), true), (X, true)],
      G.vertexColour (D.far x) ≫ eqToHom (congrArg (endsObject id) he) = strandColour X)
    {R : OpenPartialHomeomorph ℂ S} (hR : IsChainChart σ (U \ range B.point) R δ)
    (hJ : ∀ r : ℝ, |r| ≤ 1 / 6 → R r = J (chainFrame u c r))
    (hl : StaysOnLine G.toGraphData R δ)
    (hv : ∀ v, ∀ r ∈ Icc (-(1 / 6) : ℝ) (1 / 6),
      G.vertex v = R r → v = D.near x ∨ v = D.far x) :
    IsStraightChain D x R δ := by
  obtain ⟨p₁, p₂, p₃, hp⟩ := h.pieces hJ
  refine ⟨hR, hl, fun t ht => h.mid_mem hJ ht,
    (X, false), ((Xᘁ : C), false), junctionColour X, strandColour X, D.near x, D.far x, D.first x,
    D.last x, .inl ⟨rfl, rfl, rfl, rfl⟩,
    ⟨hn, hf, h₁, h₂, (D.colour_eq x).symm.trans h₁, hcn, hcf, ?_, ?_, p₁, p₂, p₃, hv⟩,
    SlicedNet.value_chainPicture_junction X, hp⟩
  · have := h.edge₂ 1 (right_mem_Icc.2 zero_le_one)
    rw [G.edge_one, D.target_mid, Sum.elim_inl] at this
    rw [this, h.near₂, hJ _ (by norm_num), chainFrame]
    push_cast [cond_true]
    ring_nf
  · have := h.edge₂ 0 (left_mem_Icc.2 zero_le_one)
    rw [G.edge_zero, D.source_mid] at this
    rw [this, h.far₂, hJ _ (by norm_num), chainFrame]
    push_cast [cond_true]
    ring_nf

/-- A chain that runs inwards from a junction to the vertex of an identity strand is straight. -/
theorem isStraightChain_inward {δ : ℝ} (h : IsRadialChain D x J u c false g₁ g₂ g₃) {X : C}
    (hn : G.halfEdges (D.near x) = [(D.mid x, false), (D.first x, false)])
    (hf : G.halfEdges (D.far x) = [(D.last x, true), (D.mid x, true)])
    (h₁ : G.colour (D.first x) = (Xᘁ : C)) (h₂ : G.colour (D.mid x) = X)
    (hcn : ∃ he : G.ends (D.near x) = [(X, false), ((Xᘁ : C), false)],
      G.vertexColour (D.near x) ≫ eqToHom (congrArg (endsObject id) he) = junctionColour X)
    (hcf : ∃ he : G.ends (D.far x) = [((Xᘁ : C), true), (X, true)],
      G.vertexColour (D.far x) ≫ eqToHom (congrArg (endsObject id) he) = strandColour X)
    {R : OpenPartialHomeomorph ℂ S} (hR : IsChainChart σ (U \ range B.point) R δ)
    (hJ : ∀ r : ℝ, |r| ≤ 1 / 6 → R r = J (chainFrame u c r))
    (hl : StaysOnLine G.toGraphData R δ)
    (hv : ∀ v, ∀ r ∈ Icc (-(1 / 6) : ℝ) (1 / 6),
      G.vertex v = R r → v = D.near x ∨ v = D.far x) :
    IsStraightChain D x R δ := by
  obtain ⟨p₁, p₂, p₃, hp⟩ := h.pieces hJ
  refine ⟨hR, hl, fun t ht => h.mid_mem hJ ht,
    ((Xᘁ : C), true), (X, true), strandColour X, junctionColour X, D.far x, D.near x, D.last x,
    D.first x, .inr ⟨rfl, rfl, rfl, rfl⟩,
    ⟨hf, hn, (D.colour_eq x).symm.trans h₁, h₂, h₁, hcf, hcn, ?_, ?_, p₃, p₂, p₁,
      fun v r hr e => (hv v r hr e).symm⟩,
    SlicedNet.value_chainPicture_identity X, hp⟩
  · have := h.edge₂ 0 (left_mem_Icc.2 zero_le_one)
    rw [G.edge_zero, D.source_mid] at this
    rw [this, h.far₂, hJ _ (by norm_num), chainFrame]
    push_cast [cond_false]
    ring_nf
  · have := h.edge₂ 1 (right_mem_Icc.2 zero_le_one)
    rw [G.edge_one, D.target_mid, Sum.elim_inl] at this
    rw [this, h.near₂, hJ _ (by norm_num), chainFrame]
    push_cast [cond_false]
    ring_nf

omit [PivotalCategory C] in
/-- A narrow box around a ray is inside the annulus and off its boundary. -/
theorem chainFrame_mem_annulus {V W : BoundaryValue Circle C} (u : Circle) {c δ : ℝ}
    (hc : 5 / 4 ≤ c) (hc' : c ≤ 7 / 4) (hδ : δ ≤ 1 / 25) {w : ℂ} (hw : |w.re| ≤ 1 / 5)
    (hw' : |w.im| ≤ δ) :
    chainFrame u c w ∈ annulus \ range (annulusValue V W).point ∧
      c + w.re ≤ ‖chainFrame u c w‖ ∧ ‖chainFrame u c w‖ ≤ c + w.re + δ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hw
  have hn : ‖chainFrame u c w‖ = ‖(c : ℂ) + w‖ := by
    rw [chainFrame, norm_mul, Circle.norm_coe, one_mul]
  have hlo : c + w.re ≤ ‖(c : ℂ) + w‖ := by
    have := Complex.re_le_norm ((c : ℂ) + w)
    simpa using this
  have hhi : ‖(c : ℂ) + w‖ ≤ c + w.re + δ := by
    have := Complex.norm_le_abs_re_add_abs_im ((c : ℂ) + w)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
      zero_add] at this
    rw [abs_of_nonneg (show 0 ≤ c + w.re by linarith)] at this
    linarith
  rw [← hn] at hlo hhi
  refine ⟨⟨⟨by linarith, by linarith⟩, fun ⟨b, hb⟩ => ?_⟩, hlo, hhi⟩
  rcases norm_annulusValue_point b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hb] at h <;> linarith

end Canon.StringNet
