import Canon.Topology.Knot.StringLink.Monoid.Core
import Mathlib.Topology.Order.ProjIcc

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓢 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : SurfaceMarking 𝓢 S n}

namespace StringLinkStacking

open Set unitInterval SurfaceMarking
open scoped Manifold

/-- Doubling of heights onto the lower half, clipped: `t ↦ min (2t) 1` on `[0,1]`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
def dblLo (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 := projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ))

/-- Doubling of heights onto the upper half, clipped: `t ↦ max (2t - 1) 0` on `[0,1]`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
def dblHi (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 := projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1)

/-- The map `h₀(y, t) = (y, t/2)` of `Σ × [0,1]` onto its lower half.
Catalogue: qt-con-stacking-composition-of-string-links. -/
def lo (p : S × Icc (0 : ℝ) 1) : S × Icc (0 : ℝ) 1 :=
  (p.1, ⟨(p.2 : ℝ) / 2, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)

/-- The map `h₁(y, t) = (y, (1 + t)/2)` of `Σ × [0,1]` onto its upper half.
Catalogue: qt-con-stacking-composition-of-string-links. -/
def hi (p : S × Icc (0 : ℝ) 1) : S × Icc (0 : ℝ) 1 :=
  (p.1, ⟨(1 + (p.2 : ℝ)) / 2, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)

/-- A self-map `f` of `Σ × [0,1]` squeezed into the lower half: `h₀ ∘ f ∘ h₀⁻¹` at heights
`≤ ½`, the identity above.
Catalogue: qt-con-stacking-composition-of-string-links. -/
def lowerConj (f : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1) (p : S × Icc (0 : ℝ) 1) :
    S × Icc (0 : ℝ) 1 :=
  if (p.2 : ℝ) ≤ 1 / 2 then lo (f (p.1, dblLo p.2)) else p

/-- A self-map `f` of `Σ × [0,1]` squeezed into the upper half: `h₁ ∘ f ∘ h₁⁻¹` at heights
`≥ ½`, the identity below.
Catalogue: qt-con-stacking-composition-of-string-links. -/
def upperConj (f : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1) (p : S × Icc (0 : ℝ) 1) :
    S × Icc (0 : ℝ) 1 :=
  if 1 / 2 ≤ (p.2 : ℝ) then hi (f (p.1, dblHi p.2)) else p

/-- On heights `≤ ½` the lower doubling is `t ↦ 2t`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem dblLo_val (t : Icc (0 : ℝ) 1) (h : (t : ℝ) ≤ 1 / 2) : (dblLo t : ℝ) = 2 * t := by
  rw [dblLo, projIcc_of_mem (h := zero_le_one) (hx := ⟨by linarith [t.2.1], by linarith⟩)]

/-- On heights `≥ ½` the upper doubling is `t ↦ 2t - 1`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem dblHi_val (t : Icc (0 : ℝ) 1) (h : 1 / 2 ≤ (t : ℝ)) : (dblHi t : ℝ) = 2 * t - 1 := by
  rw [dblHi, projIcc_of_mem (h := zero_le_one) (hx := ⟨by linarith, by linarith [t.2.2]⟩)]

omit [TopologicalSpace S] in
/-- `h₀` undoes the lower doubling on the lower half.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem lo_dblLo (p : S × Icc (0 : ℝ) 1) (h : (p.2 : ℝ) ≤ 1 / 2) : lo (p.1, dblLo p.2) = p :=
  Prod.ext rfl (Subtype.ext (by
    change (dblLo p.2 : ℝ) / 2 = p.2
    rw [dblLo_val _ h]
    ring))

omit [TopologicalSpace S] in
/-- `h₁` undoes the upper doubling on the upper half.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem hi_dblHi (p : S × Icc (0 : ℝ) 1) (h : 1 / 2 ≤ (p.2 : ℝ)) : hi (p.1, dblHi p.2) = p :=
  Prod.ext rfl (Subtype.ext (by
    change (1 + (dblHi p.2 : ℝ)) / 2 = p.2
    rw [dblHi_val _ h]
    ring))

omit [TopologicalSpace S] in
/-- The lower doubling undoes `h₀`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem dblLo_lo (q : S × Icc (0 : ℝ) 1) : dblLo (lo q).2 = q.2 :=
  Subtype.ext (by
    rw [dblLo_val _ (by change (q.2 : ℝ) / 2 ≤ 1 / 2; linarith [q.2.2.2])]
    change 2 * ((q.2 : ℝ) / 2) = q.2
    ring)

omit [TopologicalSpace S] in
/-- The upper doubling undoes `h₁`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem dblHi_hi (q : S × Icc (0 : ℝ) 1) : dblHi (hi q).2 = q.2 :=
  Subtype.ext (by
    rw [dblHi_val _ (by change 1 / 2 ≤ (1 + (q.2 : ℝ)) / 2; linarith [q.2.2.1])]
    change 2 * ((1 + (q.2 : ℝ)) / 2) - 1 = q.2
    ring)

omit [TopologicalSpace S] in
/-- The squeezed map on the lower half: `lowerConj f (h₀ q) = h₀ (f q)`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem lowerConj_lo (f : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1) (q : S × Icc (0 : ℝ) 1) :
    lowerConj f (lo q) = lo (f q) := by
  rw [lowerConj, if_pos (by change (q.2 : ℝ) / 2 ≤ 1 / 2; linarith [q.2.2.2])]
  rw [show ((lo q).1, dblLo (lo q).2) = q from Prod.ext rfl (dblLo_lo q)]

omit [TopologicalSpace S] in
/-- The squeezed map on the upper half: `upperConj f (h₁ q) = h₁ (f q)`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem upperConj_hi (f : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1) (q : S × Icc (0 : ℝ) 1) :
    upperConj f (hi q) = hi (f q) := by
  rw [upperConj, if_pos (by change 1 / 2 ≤ (1 + (q.2 : ℝ)) / 2; linarith [q.2.2.1])]
  rw [show ((hi q).1, dblHi (hi q).2) = q from Prod.ext rfl (dblHi_hi q)]

omit [TopologicalSpace S] in
/-- If `f` fixes the top `Σ × {1}`, its lower squeeze is the identity at heights `≥ ½`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem lowerConj_of_half_le {f : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1}
    (hf : ∀ y, f (y, 1) = (y, 1)) {p : S × Icc (0 : ℝ) 1} (h : 1 / 2 ≤ (p.2 : ℝ)) :
    lowerConj f p = p := by
  rw [lowerConj]
  split_ifs with h'
  · have e : dblLo p.2 = 1 := Subtype.ext (by rw [dblLo_val _ h']; simp; linarith)
    rw [e, hf]
    exact Prod.ext rfl (Subtype.ext (by change (1 : ℝ) / 2 = p.2; linarith))
  · rfl

omit [TopologicalSpace S] in
/-- If `f` fixes the bottom `Σ × {0}`, its upper squeeze is the identity at heights `≤ ½`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem upperConj_of_le_half {f : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1}
    (hf : ∀ y, f (y, 0) = (y, 0)) {p : S × Icc (0 : ℝ) 1} (h : (p.2 : ℝ) ≤ 1 / 2) :
    upperConj f p = p := by
  rw [upperConj]
  split_ifs with h'
  · have e : dblHi p.2 = 0 := Subtype.ext (by rw [dblHi_val _ h']; simp; linarith)
    rw [e, hf]
    exact Prod.ext rfl (Subtype.ext (by change (1 + (0 : ℝ)) / 2 = p.2; linarith))
  · rfl

omit [TopologicalSpace S] in
/-- The lower squeeze of a map that fixes every point fixes every point.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem lowerConj_of_eq {f : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1} (hf : ∀ p, f p = p)
    (p : S × Icc (0 : ℝ) 1) : lowerConj f p = p := by
  rw [lowerConj]
  split_ifs with h
  · rw [hf, lo_dblLo p h]
  · rfl

omit [TopologicalSpace S] in
/-- The upper squeeze of a map that fixes every point fixes every point.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem upperConj_of_eq {f : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1} (hf : ∀ p, f p = p)
    (p : S × Icc (0 : ℝ) 1) : upperConj f p = p := by
  rw [upperConj]
  split_ifs with h
  · rw [hf, hi_dblHi p h]
  · rfl

omit [TopologicalSpace S] in
/-- Lower squeezing respects inverses: if `g ∘ f = id` then the squeezes compose to `id`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem lowerConj_leftInv {f g : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1} (hfg : ∀ p, g (f p) = p)
    (p : S × Icc (0 : ℝ) 1) : lowerConj g (lowerConj f p) = p := by
  by_cases h : (p.2 : ℝ) ≤ 1 / 2
  · have e : lowerConj f p = lo (f (p.1, dblLo p.2)) := by rw [lowerConj, if_pos h]
    rw [e, lowerConj_lo, hfg, lo_dblLo p h]
  · have e : lowerConj f p = p := by rw [lowerConj, if_neg h]
    rw [e, lowerConj, if_neg h]

omit [TopologicalSpace S] in
/-- Upper squeezing respects inverses: if `g ∘ f = id` then the squeezes compose to `id`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem upperConj_leftInv {f g : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1} (hfg : ∀ p, g (f p) = p)
    (p : S × Icc (0 : ℝ) 1) : upperConj g (upperConj f p) = p := by
  by_cases h : 1 / 2 ≤ (p.2 : ℝ)
  · have e : upperConj f p = hi (f (p.1, dblHi p.2)) := by rw [upperConj, if_pos h]
    rw [e, upperConj_hi, hfg, hi_dblHi p h]
  · have e : upperConj f p = p := by rw [upperConj, if_neg h]
    rw [e, upperConj, if_neg h]

/-- Points at height `0` or `1` lie on `∂(Σ × [0,1])`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem mem_boundary_of_height {p : S × Icc (0 : ℝ) 1} (h : (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) :
    p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1) := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  refine Or.inl ⟨mem_univ _, ?_⟩
  rcases h with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- Points over `∂Σ` lie on `∂(Σ × [0,1])`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem mem_boundary_of_fst {p : S × Icc (0 : ℝ) 1} (h : p.1 ∈ 𝓢.boundary S) :
    p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1) := by
  rw [ModelWithCorners.boundary_prod]
  exact Or.inr ⟨h, mem_univ _⟩

/-- A point of `∂(Σ × [0,1])` is at height `0` or `1`, or lies over `∂Σ`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem boundary_cases {p : S × Icc (0 : ℝ) 1}
    (h : p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1)) :
    (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 ∨ p.1 ∈ 𝓢.boundary S := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc] at h
  rcases h with ⟨_, h | h⟩ | ⟨h, _⟩
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (Or.inl (congrArg Subtype.val h))
  · exact Or.inr (Or.inr h)

/-- The lower squeeze of a map fixing `∂(Σ × [0,1])` pointwise fixes it pointwise.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem lowerConj_boundary {f : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1}
    (hf : ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), f p = p) :
    ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), lowerConj f p = p := by
  intro p hp
  by_cases h : (p.2 : ℝ) ≤ 1 / 2
  · have hb : ((p.1, dblLo p.2) : S × Icc (0 : ℝ) 1) ∈
        (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1) := by
      rcases boundary_cases hp with h0 | h1 | hS
      · exact mem_boundary_of_height (Or.inl (by
          change (dblLo p.2 : ℝ) = 0
          rw [dblLo_val _ h, h0]
          ring))
      · linarith
      · exact mem_boundary_of_fst hS
    rw [lowerConj, if_pos h, hf _ hb, lo_dblLo p h]
  · exact lowerConj_of_half_le (fun y => hf _ (mem_boundary_of_height (Or.inr rfl))) (by linarith)

/-- The upper squeeze of a map fixing `∂(Σ × [0,1])` pointwise fixes it pointwise.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem upperConj_boundary {f : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1}
    (hf : ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), f p = p) :
    ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), upperConj f p = p := by
  intro p hp
  by_cases h : 1 / 2 ≤ (p.2 : ℝ)
  · have hb : ((p.1, dblHi p.2) : S × Icc (0 : ℝ) 1) ∈
        (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1) := by
      rcases boundary_cases hp with h0 | h1 | hS
      · linarith
      · exact mem_boundary_of_height (Or.inr (by
          change (dblHi p.2 : ℝ) = 1
          rw [dblHi_val _ h, h1]
          ring))
      · exact mem_boundary_of_fst hS
    rw [upperConj, if_pos h, hf _ hb, hi_dblHi p h]
  · exact upperConj_of_le_half (fun y => hf _ (mem_boundary_of_height (Or.inl rfl))) (by linarith)

/-- The lower squeeze of a continuous family of maps fixing the top is jointly continuous.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem continuous_lowerConj₂ {X : Type*} [TopologicalSpace X]
    (F : X → S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1)
    (hF : Continuous fun q : X × (S × Icc (0 : ℝ) 1) => F q.1 q.2)
    (h1 : ∀ a y, F a (y, 1) = (y, 1)) :
    Continuous fun q : X × (S × Icc (0 : ℝ) 1) => lowerConj (F q.1) q.2 := by
  have hlo : Continuous (lo : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1) :=
    continuous_fst.prodMk (Continuous.subtype_mk
      (by fun_prop : Continuous fun p : S × Icc (0 : ℝ) 1 => (p.2 : ℝ) / 2) _)
  have hd : Continuous (dblLo : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) :=
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  refine Continuous.if_le (hlo.comp (hF.comp (continuous_fst.prodMk
    (continuous_snd.fst.prodMk (hd.comp continuous_snd.snd))))) continuous_snd
    (continuous_subtype_val.comp continuous_snd.snd) continuous_const fun q hq => ?_
  have e : dblLo q.2.2 = 1 := Subtype.ext (by rw [dblLo_val _ hq.le]; simp; linarith)
  change lo (F q.1 (q.2.1, dblLo q.2.2)) = q.2
  rw [e, h1]
  exact Prod.ext rfl (Subtype.ext (by change (1 : ℝ) / 2 = q.2.2; linarith))

/-- The upper squeeze of a continuous family of maps fixing the bottom is jointly continuous.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem continuous_upperConj₂ {X : Type*} [TopologicalSpace X]
    (F : X → S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1)
    (hF : Continuous fun q : X × (S × Icc (0 : ℝ) 1) => F q.1 q.2)
    (h0 : ∀ a y, F a (y, 0) = (y, 0)) :
    Continuous fun q : X × (S × Icc (0 : ℝ) 1) => upperConj (F q.1) q.2 := by
  have hhi : Continuous (hi : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1) :=
    continuous_fst.prodMk (Continuous.subtype_mk
      (by fun_prop : Continuous fun p : S × Icc (0 : ℝ) 1 => (1 + (p.2 : ℝ)) / 2) _)
  have hd : Continuous (dblHi : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) :=
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  refine Continuous.if_le (hhi.comp (hF.comp (continuous_fst.prodMk
    (continuous_snd.fst.prodMk (hd.comp continuous_snd.snd))))) continuous_snd
    continuous_const (continuous_subtype_val.comp continuous_snd.snd) fun q hq => ?_
  have e : dblHi q.2.2 = 0 := Subtype.ext (by rw [dblHi_val _ hq.le]; simp; linarith)
  change hi (F q.1 (q.2.1, dblHi q.2.2)) = q.2
  rw [e, h0]
  exact Prod.ext rfl (Subtype.ext (by change (1 + (0 : ℝ)) / 2 = q.2.2; linarith))

/-- The lower squeeze of a homeomorphism of `Σ × [0,1]` fixing the boundary pointwise, as a
homeomorphism.
Catalogue: qt-con-stacking-composition-of-string-links. -/
def lowerHomeo (e : S × Icc (0 : ℝ) 1 ≃ₜ S × Icc (0 : ℝ) 1)
    (he : ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), e p = p) :
    S × Icc (0 : ℝ) 1 ≃ₜ S × Icc (0 : ℝ) 1 where
  toFun := lowerConj e
  invFun := lowerConj e.symm
  left_inv := lowerConj_leftInv e.symm_apply_apply
  right_inv := lowerConj_leftInv e.apply_symm_apply
  continuous_toFun := (continuous_lowerConj₂ (fun (_ : Unit) => ⇑e) (e.continuous.comp
    continuous_snd) fun _ y => he _ (mem_boundary_of_height (Or.inr rfl))).comp
    ((continuous_const : Continuous fun _ : S × Icc (0 : ℝ) 1 => ()).prodMk continuous_id)
  continuous_invFun := (continuous_lowerConj₂ (fun (_ : Unit) => ⇑e.symm)
    (e.symm.continuous.comp continuous_snd) fun _ y => by
      rw [e.symm_apply_eq]
      exact (he _ (mem_boundary_of_height (Or.inr rfl))).symm).comp
    ((continuous_const : Continuous fun _ : S × Icc (0 : ℝ) 1 => ()).prodMk continuous_id)

/-- The upper squeeze of a homeomorphism of `Σ × [0,1]` fixing the boundary pointwise, as a
homeomorphism.
Catalogue: qt-con-stacking-composition-of-string-links. -/
def upperHomeo (e : S × Icc (0 : ℝ) 1 ≃ₜ S × Icc (0 : ℝ) 1)
    (he : ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), e p = p) :
    S × Icc (0 : ℝ) 1 ≃ₜ S × Icc (0 : ℝ) 1 where
  toFun := upperConj e
  invFun := upperConj e.symm
  left_inv := upperConj_leftInv e.symm_apply_apply
  right_inv := upperConj_leftInv e.apply_symm_apply
  continuous_toFun := (continuous_upperConj₂ (fun (_ : Unit) => ⇑e) (e.continuous.comp
    continuous_snd) fun _ y => he _ (mem_boundary_of_height (Or.inl rfl))).comp
    ((continuous_const : Continuous fun _ : S × Icc (0 : ℝ) 1 => ()).prodMk continuous_id)
  continuous_invFun := (continuous_upperConj₂ (fun (_ : Unit) => ⇑e.symm)
    (e.symm.continuous.comp continuous_snd) fun _ y => by
      rw [e.symm_apply_eq]
      exact (he _ (mem_boundary_of_height (Or.inl rfl))).symm).comp
    ((continuous_const : Continuous fun _ : S × Icc (0 : ℝ) 1 => ()).prodMk continuous_id)

/-- The lower squeeze homeomorphism acts as the lower squeeze of its map.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem lowerHomeo_apply (e : S × Icc (0 : ℝ) 1 ≃ₜ S × Icc (0 : ℝ) 1)
    (he : ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), e p = p)
    (p : S × Icc (0 : ℝ) 1) : lowerHomeo e he p = lowerConj e p :=
  rfl

/-- The upper squeeze homeomorphism acts as the upper squeeze of its map.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem upperHomeo_apply (e : S × Icc (0 : ℝ) 1 ≃ₜ S × Icc (0 : ℝ) 1)
    (he : ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), e p = p)
    (p : S × Icc (0 : ℝ) 1) : upperHomeo e he p = upperConj e p :=
  rfl

/-- The end `φ` of an ambient isotopy rel boundary is a homeomorphism fixing the boundary.
Catalogue: qt-def-monoid-of-equivalence-classes-of-string-links. -/
theorem homotopicWith_end {φ : C(S × Icc (0 : ℝ) 1, S × Icc (0 : ℝ) 1)}
    (hφ : (ContinuousMap.id _).HomotopicWith φ (fun f => (∃ e : S × Icc (0 : ℝ) 1 ≃ₜ
      S × Icc (0 : ℝ) 1, ⇑e = ⇑f) ∧ ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1),
        f p = p)) :
    (∃ e : S × Icc (0 : ℝ) 1 ≃ₜ S × Icc (0 : ℝ) 1, ⇑e = ⇑φ) ∧
      ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), φ p = p := by
  obtain ⟨F⟩ := hφ
  obtain ⟨⟨e, he⟩, hfix⟩ := F.prop' 1
  have hF : ∀ p, F.toFun (1, p) = φ p := F.map_one_left
  exact ⟨⟨e, funext fun p => (congrFun he p).trans (hF p)⟩,
    fun p hp => (hF p).symm.trans (hfix p hp)⟩

/-- Squeezing an ambient isotopy rel boundary into the lower half gives an ambient isotopy rel
boundary, ending at the lower squeeze of its end.
Catalogue: qt-def-monoid-of-equivalence-classes-of-string-links. -/
theorem homotopicWith_lowerConj {φ : C(S × Icc (0 : ℝ) 1, S × Icc (0 : ℝ) 1)}
    (hφ : (ContinuousMap.id _).HomotopicWith φ (fun f => (∃ e : S × Icc (0 : ℝ) 1 ≃ₜ
      S × Icc (0 : ℝ) 1, ⇑e = ⇑f) ∧ ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1),
        f p = p)) :
    ∃ ψ : C(S × Icc (0 : ℝ) 1, S × Icc (0 : ℝ) 1), (ContinuousMap.id _).HomotopicWith ψ
      (fun f => (∃ e : S × Icc (0 : ℝ) 1 ≃ₜ S × Icc (0 : ℝ) 1, ⇑e = ⇑f) ∧
        ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), f p = p) ∧
      ⇑ψ = lowerConj φ := by
  obtain ⟨F⟩ := hφ
  have hQ := F.prop'
  have h1 : ∀ (a : I) y, F.toFun (a, (y, 1)) = (y, 1) :=
    fun a y => (hQ a).2 _ (mem_boundary_of_height (Or.inr rfl))
  have hc := continuous_lowerConj₂ (fun a p => F.toFun (a, p))
    (F.continuous_toFun.comp (continuous_fst.prodMk continuous_snd)) h1
  have hF1 : (fun p => F.toFun (1, p)) = ⇑φ := funext F.map_one_left
  refine ⟨⟨lowerConj φ, ?_⟩, ⟨{
      toFun := fun q => lowerConj (fun p => F.toFun (q.1, p)) q.2
      continuous_toFun := hc
      map_zero_left := fun p => lowerConj_of_eq (fun q => F.map_zero_left q) p
      map_one_left := fun p => by
        change lowerConj (fun p => F.toFun (1, p)) p = lowerConj φ p
        rw [hF1]
      prop' := fun t => ?_ }⟩, rfl⟩
  · rw [← hF1]
    exact hc.comp (continuous_const.prodMk continuous_id)
  · obtain ⟨⟨e, he⟩, hfix⟩ := hQ t
    have hfe : ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), e p = p :=
      fun p hp => (congrFun he p).trans (hfix p hp)
    refine ⟨⟨lowerHomeo e hfe, ?_⟩, fun p hp => ?_⟩
    · funext p
      rw [lowerHomeo_apply, he]
      rfl
    · exact lowerConj_boundary (fun q hq => hfix q hq) p hp

/-- Squeezing an ambient isotopy rel boundary into the upper half gives an ambient isotopy rel
boundary, ending at the upper squeeze of its end.
Catalogue: qt-def-monoid-of-equivalence-classes-of-string-links. -/
theorem homotopicWith_upperConj {φ : C(S × Icc (0 : ℝ) 1, S × Icc (0 : ℝ) 1)}
    (hφ : (ContinuousMap.id _).HomotopicWith φ (fun f => (∃ e : S × Icc (0 : ℝ) 1 ≃ₜ
      S × Icc (0 : ℝ) 1, ⇑e = ⇑f) ∧ ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1),
        f p = p)) :
    ∃ ψ : C(S × Icc (0 : ℝ) 1, S × Icc (0 : ℝ) 1), (ContinuousMap.id _).HomotopicWith ψ
      (fun f => (∃ e : S × Icc (0 : ℝ) 1 ≃ₜ S × Icc (0 : ℝ) 1, ⇑e = ⇑f) ∧
        ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), f p = p) ∧
      ⇑ψ = upperConj φ := by
  obtain ⟨F⟩ := hφ
  have hQ := F.prop'
  have h0 : ∀ (a : I) y, F.toFun (a, (y, 0)) = (y, 0) :=
    fun a y => (hQ a).2 _ (mem_boundary_of_height (Or.inl rfl))
  have hc := continuous_upperConj₂ (fun a p => F.toFun (a, p))
    (F.continuous_toFun.comp (continuous_fst.prodMk continuous_snd)) h0
  have hF1 : (fun p => F.toFun (1, p)) = ⇑φ := funext F.map_one_left
  refine ⟨⟨upperConj φ, ?_⟩, ⟨{
      toFun := fun q => upperConj (fun p => F.toFun (q.1, p)) q.2
      continuous_toFun := hc
      map_zero_left := fun p => upperConj_of_eq (fun q => F.map_zero_left q) p
      map_one_left := fun p => by
        change upperConj (fun p => F.toFun (1, p)) p = upperConj φ p
        rw [hF1]
      prop' := fun t => ?_ }⟩, rfl⟩
  · rw [← hF1]
    exact hc.comp (continuous_const.prodMk continuous_id)
  · obtain ⟨⟨e, he⟩, hfix⟩ := hQ t
    have hfe : ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), e p = p :=
      fun p hp => (congrFun he p).trans (hfix p hp)
    refine ⟨⟨upperHomeo e hfe, ?_⟩, fun p hp => ?_⟩
    · funext p
      rw [upperHomeo_apply, he]
      rfl
    · exact upperConj_boundary (fun q hq => hfix q hq) p hp

/-- A string link moved by a homeomorphism of `Σ × [0,1]` fixing the boundary pointwise.
Catalogue: qt-def-string-link-2. -/
def mapLink (e : S × Icc (0 : ℝ) 1 ≃ₜ S × Icc (0 : ℝ) 1)
    (he : ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), e p = p)
    (γ : StringLink x) : StringLink x where
  toFun := (e : C(S × Icc (0 : ℝ) 1, S × Icc (0 : ℝ) 1)).comp γ.toFun
  toFun_boundaryPoint b := by
    change e (γ.toFun _) = _
    rw [γ.toFun_boundaryPoint]
    exact he _ (x.pattern.endpoint_mem b)
  mem_interior p hp := by
    have hq := γ.mem_interior p hp
    change e (γ.toFun p) ∈ _
    by_contra hn
    have hb : e (γ.toFun p) ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1) := by
      rw [← ModelWithCorners.compl_interior]
      exact hn
    have h2 : e (γ.toFun p) = γ.toFun p := e.injective (he _ hb)
    rw [h2] at hb
    exact Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hq hb
  tame := by
    obtain ⟨T, hT, hc, hb⟩ := γ.tame
    refine ⟨(e : C(S × Icc (0 : ℝ) 1, S × Icc (0 : ℝ) 1)).comp T, e.injective.comp hT,
      fun q => ?_, fun b s u => ?_⟩
    · change e (T _) = e (γ.toFun q)
      rw [hc]
    · change e (T _) ∈ _
      rw [he _ (hb b s u)]
      exact hb b s u

/-- The moved string link is the composite `e ∘ γ`.
Catalogue: qt-def-string-link-2. -/
theorem mapLink_apply (e : S × Icc (0 : ℝ) 1 ≃ₜ S × Icc (0 : ℝ) 1)
    (he : ∀ p ∈ (𝓢.prod (𝓡∂ 1)).boundary (S × Icc (0 : ℝ) 1), e p = p)
    (γ : StringLink x) (p : x.pattern.Source) : (mapLink e he γ).toFun p = e (γ.toFun p) :=
  rfl

/-- Transport of a property `R a d` along the equivalence closure of a relation `r` that can be
followed one step at a time in both directions.
Catalogue: qt-def-monoid-of-equivalence-classes-of-string-links. -/
theorem eqvGen_transport {α : Type*} {r : α → α → Prop} (R : α → α → Prop)
    (fwd : ∀ a b, r a b → ∀ d, R a d → ∃ d', R b d' ∧ r d d')
    (bwd : ∀ a b, r a b → ∀ d', R b d' → ∃ d, R a d ∧ r d d') {a b : α}
    (hab : Relation.EqvGen r a b) :
    (∀ d, R a d → ∃ d', R b d' ∧ Relation.EqvGen r d d') ∧
      ∀ d', R b d' → ∃ d, R a d ∧ Relation.EqvGen r d d' := by
  induction hab with
  | rel a b hr =>
    exact ⟨fun d hd => (fwd a b hr d hd).imp fun _ h => ⟨h.1, .rel _ _ h.2⟩,
      fun d' hd => (bwd a b hr d' hd).imp fun _ h => ⟨h.1, .rel _ _ h.2⟩⟩
  | refl a => exact ⟨fun d hd => ⟨d, hd, .refl _⟩, fun d hd => ⟨d, hd, .refl _⟩⟩
  | symm a b _ ih =>
    exact ⟨fun d hd => (ih.2 d hd).imp fun _ h => ⟨h.1, .symm _ _ h.2⟩,
      fun d' hd => (ih.1 d' hd).imp fun _ h => ⟨h.1, .symm _ _ h.2⟩⟩
  | trans a b c _ _ ih₁ ih₂ =>
    refine ⟨fun d hd => ?_, fun d' hd => ?_⟩
    · obtain ⟨d₁, h₁, e₁⟩ := ih₁.1 d hd
      obtain ⟨d₂, h₂, e₂⟩ := ih₂.1 d₁ h₁
      exact ⟨d₂, h₂, .trans _ _ _ e₁ e₂⟩
    · obtain ⟨d₁, h₁, e₁⟩ := ih₂.2 d' hd
      obtain ⟨d₂, h₂, e₂⟩ := ih₁.2 d₁ h₁
      exact ⟨d₂, h₂, .trans _ _ _ e₂ e₁⟩

end StringLinkStacking
