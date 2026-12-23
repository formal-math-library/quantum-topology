import Canon.TangleGeneral.Higher.Proofs.Birth.Across
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldTangent
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothForm

/-!
# Members contracted across their axis

A member with an aligned birth chart of all its points has at every scale a contracted member,
the points at this scale in new boxes.  They do not depend on the chart: the points of the axis,
the profile and, at scale `0`, the forms across the axis are those of the member.  So every chart
of a part of a family which holds the two points over which a contracted point lies gives it
alike, with the same scaled point, and the contracted family restricts along maps of vertices.

## Main definitions

* `TangleGeneral.Higher.acrossSet p M T J`: the contracted points in the boxes.
* `TangleGeneral.Higher.IsAcrossRoom p σ J`: the axes of the members reach through the boxes.

## Main results

* `TangleGeneral.Higher.IsBirthChart.exists_acrossPath_eq`: independence of the chart.
* `TangleGeneral.Higher.IsBirthChart.exists_acrossPath_member`, `exists_acrossPath_of_member`:
  charts of families against charts of whole members.
* `TangleGeneral.Higher.IsAcrossRoom.acrossSet_of_eq_one`: at scale `1` the points stay.
* `TangleGeneral.Higher.IsAcrossRoom.spatial`: naturality of room.
-/

open Set Filter HigherBord
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}


/-- The parameter of a family over the point. -/
abbrev pointParam : Fin (0 + 1) → ℝ :=
  (ExtSimplex.vertex 0 : ExtSimplex 0).1

/-- **The points at the scales `T` in the boxes `J`**, by charts of whole members. -/
def acrossSet (p : Fin (n + 1)) (M : Set (Total 0 (k + (n + 1)) l))
    (T : (Fin (l + 1) → ℝ) → ℝ) {K' : Fin (k + (n + 1)) → ℕ} (J : ∀ i, IntSimplex (K' i) l) :
    Set (Total 0 (k + (n + 1)) l) :=
  Prod.snd ⁻¹' boxFamily J ∩ {z | ∃ dom φ F sh,
    IsBirthChart (l := 0) p (memberOverPoint M z.2.2) dom φ F sh ∧
      ∃ x, (x, pointParam, T z.2.2.1) ∈ blowDom p dom ∧
        acrossPath p φ F (T z.2.2.1) (x, pointParam) = z.2.1}

variable {K K' : Fin (k + (n + 1)) → ℕ}

/-- **Room to contract across the axis**: the new boxes are in the old ones, and every member
has a chart of all its points whose axis reaches through the new boxes. -/
structure IsAcrossRoom (p : Fin (n + 1)) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (J : ∀ i, IntSimplex (K' i) l) : Prop where
  /-- The new boxes are in the old ones. -/
  box : boxFamily J ⊆ boxFamily σ.I
  /-- The axes of the members reach through them. -/
  exists_chart : ∀ s, ∃ dom φ F sh,
    IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh ∧
      ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
        (Pi.single p X, pointParam) ∈ dom

/-- The contracted points are in the new boxes. -/
theorem acrossSet_subset_box {M : Set (Total 0 (k + (n + 1)) l)} {T : (Fin (l + 1) → ℝ) → ℝ}
    {J : ∀ i, IntSimplex (K' i) l} {z : Total 0 (k + (n + 1)) l} (hz : z ∈ acrossSet p M T J) :
    z.2 ∈ boxFamily J :=
  hz.1

/-- **Room restricts along maps of vertices.** -/
theorem IsAcrossRoom.spatial {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    {J : ∀ i, IntSimplex (K' i) l} (h : IsAcrossRoom p σ J) {m : ℕ}
    (f : Fin (m + 1) → Fin (l + 1)) : IsAcrossRoom p (σ.spatial f) fun i ↦ (J i).spatial f where
  box y hy := h.box (show (y.1, ExtSimplex.map f y.2) ∈ boxFamily J from hy)
  exists_chart s := h.exists_chart (ExtSimplex.map f s)

namespace IsBirthChart

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {M M' : Set (Total 0 (k + (n + 1)) l)}
  {dom dom' : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ φ' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F F' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh sh' : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
include h

/-- **The points at a scale depend on one slice of the chart alone.** -/
theorem acrossPath_congr {m : ℕ} {N : Set (Total 0 (k + (n + 1)) m)}
    {D : Set ((Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    {sg : ℝ × (Fin (m + 1) → ℝ) → Fin (n + 1) → ℝ} (g : IsBirthChart p N D ψ G sg)
    {w : Fin (l + 1) → ℝ} {w' : Fin (m + 1) → ℝ} {t : ℝ} {x : Fin (n + 1) → ℝ}
    (hev : (fun y ↦ φ (y, w)) =ᶠ[𝓝 (Pi.single p (x p))] fun y ↦ ψ (y, w'))
    (hsc : φ (axisScale p t x, w) = ψ (axisScale p t x, w')) (hF : ∀ u, F (u, w) = G (u, w')) :
    acrossPath p φ F t (x, w) = acrossPath p ψ G t (x, w') := by
  have hax : φ (Pi.single p (x p), w) = ψ (Pi.single p (x p), w') := hev.eq_of_nhds
  have hh : acrossHeight p F t (x, w) = acrossHeight p G t (x, w') := by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [acrossHeight_zero h.contDiff_height, acrossHeight_zero g.contDiff_height]
      simp only [axisQuadratic, axisForm, hF]
    · have e₁ := height_axisScale h.contDiff_height h.isAxisFunction t (x, w)
      have e₂ := height_axisScale g.contDiff_height g.isAxisFunction t (x, w')
      simp only [hF] at e₁
      exact sub_left_injective (mul_left_cancel₀ (pow_ne_zero 2 ht)
        (add_left_cancel (e₁.symm.trans e₂)))
  have hb : axisBlow p (fun r ↦ horizontal k n (φ r)) (x, w, t) =
      axisBlow p (fun r ↦ horizontal k n (ψ r)) (x, w', t) := by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [axisBlow_zero, axisBlow_zero]
      exact DFunLike.congr_fun (hev.fun_comp (horizontal k n)).fderiv_eq _
    · rw [axisBlow_of_ne p ht, axisBlow_of_ne p ht, hax, hsc]
  simp only [acrossPath, hax, hb, hh]

variable (hn : 1 ≤ n) (hM : M ⊆ σ.M) {x : Fin (n + 1) → ℝ} {s : ExtSimplex l} {t : ℝ}
include hn hM

/-- **Independence of the chart**: a chart of a part with the point of the axis and the scaled
point gives the point at the scale, and the scaled point, alike. -/
theorem exists_acrossPath_eq (h' : IsBirthChart p M' dom' φ' F' sh') (hM' : M' ⊆ σ.M)
    (hx : (x, s.1, t) ∈ blowDom p dom)
    (hax : ((0 : Fin 0 → ℝ), φ (Pi.single p (x p), s.1), s) ∈ M')
    (hsc : ((0 : Fin 0 → ℝ), φ (axisScale p t x, s.1), s) ∈ M') :
    ∃ x', (x', s.1, t) ∈ blowDom p dom' ∧
      acrossPath p φ' F' t (x', s.1) = acrossPath p φ F t (x, s.1) ∧
        φ' (axisScale p t x', s.1) = φ (axisScale p t x, s.1) := by
  obtain ⟨hax', hφax, hFax⟩ := h.axisRestriction_eq hn h' hM hM' hx.1 hax
  have hFax' : F' (Pi.single p (x p), s.1) = F (Pi.single p (x p), s.1) := hFax
  rcases eq_or_ne t 0 with rfl | ht
  · obtain ⟨ψ, -, hψp, hψd, hψH⟩ := h.hessian_eq_transition hn h' hM hM' hx.1 hax
    let v := fderiv ℝ ψ (Pi.single p (x p)) (axisCross p x)
    have hv : v p = 0 := (hψp _).trans (axisCross_self p x)
    let x' : Fin (n + 1) → ℝ := Pi.single p (x p) + v
    have e : x' p = x p := by simp [x', hv]
    have hcross : axisCross p x' = v := by simp [x', map_add, axisCross_eq_self p hv]
    refine ⟨x', ⟨by simpa [e] using hax', by simpa [e, axisScale_zero] using hax'⟩, ?_,
      by simpa [e, axisScale_zero] using hφax⟩
    have hd : ∀ {N : Set (Total 0 (k + (n + 1)) l)} {D ψ₁ G sg},
        IsBirthChart p N D ψ₁ G sg → (Pi.single p (x p), s.1) ∈ D → ∀ u,
          fderiv ℝ (fun y ↦ horizontal k n (ψ₁ (y, s.1))) (Pi.single p (x p)) u =
            horizontal k n (fderiv ℝ (fun y ↦ ψ₁ (y, s.1)) (Pi.single p (x p)) u) :=
      fun g hg u ↦ DFunLike.congr_fun ((horizontal k n).hasFDerivAt.comp _
        ((g.contDiffAt_slice hg).differentiableAt (by simp)).hasFDerivAt).fderiv u
    rw [h.acrossPath_zero, h'.acrossPath_zero]
    dsimp only
    rw [e, hcross, hd h' hax', hd h hx.1, hψd, hφax]
    congr 1
    simp only [axisQuadratic, axisForm, e, hFax', FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.bilinearComp_apply, hcross, hψH, v]
  · obtain ⟨y, hy, hye⟩ := (h'.mem_iff _ s).1 hsc
    have hyp : y p = x p := (h'.axis_eq hn h hy hx.2 hye).trans (axisScale_self p t x)
    have e : axisScale p t (axisScale p t⁻¹ y) = y := by
      simp [axisScale_axisScale, mul_inv_cancel₀ ht]
    have hp : (axisScale p t⁻¹ y) p = x p := (axisScale_self p _ y).trans hyp
    refine ⟨axisScale p t⁻¹ y, ⟨by simpa [hp] using hax', by simpa [e] using hy⟩, ?_,
      by rw [e]; exact hye⟩
    have hh₁ := horizontal_axisScale (p := p) (φ := φ') (F := F') t
      (axisScale p t⁻¹ y, s.1)
    have hh₂ := horizontal_axisScale (p := p) (φ := φ) (F := F) t (x, s.1)
    have hz₁ := height_axisScale h'.contDiff_height h'.isAxisFunction t
      (axisScale p t⁻¹ y, s.1)
    have hz₂ := height_axisScale h.contDiff_height h.isAxisFunction t (x, s.1)
    dsimp only at hh₁ hh₂ hz₁ hz₂
    rw [e, hp, hφax, hye, hh₂] at hh₁
    rw [e, hp, hFax', ← h'.last_eq _ hy, hye, h.last_eq _ hx.2, hz₂] at hz₁
    have hH := sub_left_injective (smul_right_injective _ ht (add_left_cancel hh₁))
    have hZ := sub_left_injective (mul_left_cancel₀ (pow_ne_zero 2 ht) (add_left_cancel hz₁))
    funext i
    induction i using Fin.lastCases with
    | last => simpa [acrossPath] using hZ.symm
    | cast i => simpa [horizontal] using congrFun hH.symm i

variable {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg)
include g

/-- A point at a scale of a family chart is one of a chart of the whole member. -/
theorem exists_acrossPath_member (hx : (x, s.1, t) ∈ blowDom p dom) :
    ∃ x', (x', pointParam, t) ∈ blowDom p D ∧
      acrossPath p ψ G t (x', pointParam) = acrossPath p φ F t (x, s.1) ∧
      ψ (axisScale p t x', pointParam) = φ (axisScale p t x, s.1) := by
  let C : Set (Fin (k + (n + 1)) → ℝ) :=
    {φ (Pi.single p (x p), s.1), φ (axisScale p t x, s.1)}
  have hC : ∀ y ∈ C, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M := by
    rintro _ (rfl | rfl)
    · exact hM ((h.mem_iff _ s).2 ⟨_, hx.1, rfl⟩)
    · exact hM ((h.mem_iff _ s).2 ⟨_, hx.2, rfl⟩)
  obtain ⟨V, dom₁, φ₁, F₁, sh₁, hV, hCV, -, h₁, -, hF₁, -, hφ₁⟩ :=
    exists_isBirthChart_near σ isOpen_univ
      (W₀ := univ) (by simpa using g) (((finite_singleton _).insert _).isCompact : IsCompact C)
      (subset_univ _) hC
  obtain ⟨x', hx', he, hes⟩ := h.exists_acrossPath_eq hn hM h₁ inter_subset_left hx
    ⟨hC _ (mem_insert _ _), hCV _ (mem_insert _ _)⟩
    ⟨hC _ (mem_insert_of_mem _ rfl), hCV _ (mem_insert_of_mem _ rfl)⟩
  obtain ⟨ha, hae⟩ := hφ₁ _ hx'.1 rfl
  obtain ⟨hb, hbe⟩ := hφ₁ _ hx'.2 rfl
  refine ⟨x', ⟨ha, hb⟩, ?_, hbe.symm.trans hes⟩
  rw [← he]
  exact ((h₁.acrossPath_congr g ((h₁.eventually_mem hx'.1).mono fun y hy ↦ (hφ₁ _ hy rfl).2)
    hbe hF₁)).symm

/-- A point at a scale of a chart of the whole member is one of a family chart with the point of
the axis and the scaled point. -/
theorem exists_acrossPath_of_member (hx : (x, pointParam, t) ∈ blowDom p D)
    (hax : ((0 : Fin 0 → ℝ), ψ (Pi.single p (x p), pointParam), s) ∈ M)
    (hsc : ((0 : Fin 0 → ℝ), ψ (axisScale p t x, pointParam), s) ∈ M) :
    ∃ x', (x', s.1, t) ∈ blowDom p dom ∧
      acrossPath p φ F t (x', s.1) = acrossPath p ψ G t (x, pointParam) ∧
        φ (axisScale p t x', s.1) = ψ (axisScale p t x, pointParam) := by
  let C : Set (Fin (k + (n + 1)) → ℝ) :=
    {ψ (Pi.single p (x p), pointParam), ψ (axisScale p t x, pointParam)}
  have hC : ∀ y ∈ C, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M := by
    rintro _ (rfl | rfl)
    exacts [hM hax, hM hsc]
  obtain ⟨V, dom₁, φ₁, F₁, sh₁, hV, hCV, -, h₁, -, hF₁, -, hφ₁⟩ :=
    exists_isBirthChart_near σ isOpen_univ
      (W₀ := univ) (by simpa using g) (((finite_singleton _).insert _).isCompact : IsCompact C)
      (subset_univ _) hC
  have hdom : ∀ e, (e, pointParam) ∈ D → ψ (e, pointParam) ∈ C →
      (e, s.1) ∈ dom₁ ∧ φ₁ (e, s.1) = ψ (e, pointParam) :=
    fun e he heC ↦ h₁.mem_dom_of_slice g hφ₁ he ⟨hC _ heC, hCV _ heC⟩
  obtain ⟨ha, hae⟩ := hdom _ hx.1 (mem_insert _ _)
  obtain ⟨hb, hbe⟩ := hdom _ hx.2 (mem_insert_of_mem _ rfl)
  obtain ⟨x', hx', he, hes⟩ := h₁.exists_acrossPath_eq hn inter_subset_left h hM
    (x := x) ⟨ha, hb⟩ (by rwa [hae]) (by rwa [hbe])
  refine ⟨x', hx', he.trans ?_, hes.trans hbe⟩
  exact h₁.acrossPath_congr g ((h₁.eventually_mem ha).mono fun y hy ↦ (hφ₁ _ hy rfl).2) hbe hF₁

end IsBirthChart

/-- The row of the axis is the direction of the axis. -/
theorem axisDir_eq_row (p : Fin (n + 1)) (h : k + n + p - ((p : ℕ) + 1) < k + (n + 1)) :
    (⟨k + n + p - ((p : ℕ) + 1), h⟩ : Fin (k + (n + 1))) = axisDir k n :=
  Fin.ext (show k + n + (p : ℕ) - ((p : ℕ) + 1) = k + n - 1 by omega)

namespace IsAcrossRoom

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ i, IntSimplex (K' i) l}
  {T : (Fin (l + 1) → ℝ) → ℝ} (hroom : IsAcrossRoom p σ J) (hn : 1 ≤ n)
include hroom hn

/-- **At scale `1` the points in the new boxes stay.** -/
theorem acrossSet_of_eq_one (hT : ∀ s : ExtSimplex l, T s.1 = 1) :
    acrossSet p σ.M T J = σ.M ∩ Prod.snd ⁻¹' boxFamily J := by
  ext z
  obtain ⟨a, y, s⟩ := z
  obtain rfl : a = 0 := Subsingleton.elim _ _
  constructor
  · rintro ⟨hz, dom, φ, F, sh, h, x, hx, hxe⟩
    dsimp only at hx hxe
    rw [hT s] at hx hxe
    have hx' : (x, pointParam) ∈ dom := by simpa using hx.2
    rw [h.acrossPath_one hx'] at hxe
    exact ⟨(h.mem_iff y (ExtSimplex.vertex 0)).2 ⟨x, hx', hxe⟩, hz⟩
  · rintro ⟨hz, hzJ⟩
    obtain ⟨dom, φ, F, sh, h, hax⟩ := hroom.exists_chart s
    obtain ⟨x, hx, hxe⟩ := (h.mem_iff y (ExtSimplex.vertex 0)).1 hz
    refine ⟨hzJ, dom, φ, F, sh, h, x, ?_, ?_⟩
    · have hp : y (axisDir k n) = x p := by
        have e := h.axis_row hn hx
        rwa [axisDir_eq_row, hxe] at e
      refine ⟨hax _ ?_, by simpa [hT s] using hx⟩
      show x p ∈ _
      rw [← hp]
      exact mem_Ioo.2 (hzJ (axisDir k n))
    · dsimp only
      rw [hT s, h.acrossPath_one hx, hxe]

end IsAcrossRoom

end TangleGeneral.Higher
