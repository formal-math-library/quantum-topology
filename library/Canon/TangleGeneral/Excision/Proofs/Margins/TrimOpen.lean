import Canon.TangleGeneral.Excision.Proofs.CutTrim
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Conditions on trimmed members are open

When a property of members passes from a box to the boxes inside a compact part of a family over
nearby parameters, the members which have it trimmed by some factor above a given one are those
of an open set of parameters in every family over a locally compact space.

## Main results

* `TangleGeneral.Excision.CutModel.isOpen_exists_trimMember`: this set is open.
-/

open Set Filter Canon.Bordism HigherBord
open scoped Topology

noncomputable section

namespace TangleGeneral.Excision

variable {n N : ℕ}

/-- A smaller factor moves the left ends inwards. -/
theorem trimLo_lt_trimLo {K : Fin N → ℕ} {r r' : ℝ} (hr : r < r')
    {lo hi : ∀ i, Fin (K i + 1) → ℝ} {i : Fin N} {j : Fin (K i + 1)} (h : lo i j < hi i j) :
    trimLo r' lo hi i j < trimLo r lo hi i j := by
  unfold trimLo
  nlinarith

/-- A smaller factor moves the right ends inwards. -/
theorem trimHi_lt_trimHi {K : Fin N → ℕ} {r r' : ℝ} (hr : r < r')
    {lo hi : ∀ i, Fin (K i + 1) → ℝ} {i : Fin N} {j : Fin (K i + 1)} (h : lo i j < hi i j) :
    trimHi r lo hi i j < trimHi r' lo hi i j := by
  unfold trimHi
  nlinarith

namespace CutModel

variable {M : CutModel n N} {Pr : ∀ {K : Fin N → ℕ}, M.Member K → Prop}
  {P : Type} [TopologicalSpace P] [T2Space P] [WeaklyLocallyCompactSpace P]
  {K : Fin N → ℕ} {v : P → M.Member K}

/-- The points of a family in the trimmed boxes over a compact set of parameters lie in a compact
part of the family, which over each of them lies in every less trimmed box. -/
theorem exists_isCompact_trimmed (hv : M.IsFamily v) {S : Set P} (hS : IsCompact S) {r r' : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r < r') :
    ∃ C : Set (Canon.Bordism.Ambient N × P), IsCompact C ∧
      (∀ p ∈ C, p.1 ∈ (M.base (v p.2)).part 0 ∧ p.1 ∈ timesInside
        (trimLo r' (M.base (v p.2)).lo (M.base (v p.2)).hi)
        (trimHi r' (M.base (v p.2)).lo (M.base (v p.2)).hi)) ∧
      ∀ q ∈ S, ∀ e ∈ (M.base (v q)).part 0, e ∈ timesInside
        (trimLo r (M.base (v q)).lo (M.base (v q)).hi)
        (trimHi r (M.base (v q)).lo (M.base (v q)).hi) → (e, q) ∈ C := by
  obtain ⟨F, hF⟩ := M.isMemberFamily hv
  obtain ⟨D, hD⟩ := F.isFamily 0
  simp only [← congrFun hF]
  set L : P → Fin N → ℝ := fun q i ↦ trimLo r (F.member q).lo (F.member q).hi i 0 with hL
  set H : P → Fin N → ℝ :=
    fun q i ↦ trimHi r (F.member q).lo (F.member q).hi i (Fin.last _) with hH
  have hlt : ∀ q i j, (F.member q).lo i j < (F.member q).hi i j := fun q i j ↦
    F.grid.lo_lt_hi i j q
  have hLH : ∀ q i, L q i < H q i := fun q i ↦
    (trimLo_lt_trimHi hr.1 (hlt q i 0)).trans_le
      (monotone_trimHi ⟨hr.1, hr.2.le⟩ (F.grid.monotone_lo i q) (F.grid.monotone_hi i q)
        (Fin.zero_le _))
  let μ : (Fin N → ℝ) × P → (Fin N → ℝ) × P := fun z ↦
    (fun i ↦ (1 - z.1 i) * L z.2 i + z.1 i * H z.2 i, z.2)
  have hμ : Continuous μ := by
    simp only [μ, hL, hH, trimLo, trimHi, ParamFamily.member]
    fun_prop
  let T : Set ((Fin N → ℝ) × P) := μ '' ((univ.pi fun _ ↦ Icc (0 : ℝ) 1) ×ˢ S)
  have hT : IsCompact T := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod hS).image hμ
  have hTIcc : ∀ z ∈ T, ∀ i, z.1 i ∈ Icc (L z.2 i) (H z.2 i) := by
    rintro _ ⟨⟨u, q⟩, ⟨hu, -⟩, rfl⟩ i
    have h := hu i trivial
    exact ⟨by nlinarith [h.1, hLH q i], by nlinarith [h.2, hLH q i]⟩
  have hTbox : T ⊆ F.grid.box := fun z hz i ↦
    ⟨lt_of_lt_of_le (by
        change (F.member z.2).lo i 0 < trimLo r (F.member z.2).lo (F.member z.2).hi i 0
        unfold trimLo
        nlinarith [hr.2, hlt z.2 i 0]) (hTIcc z hz i).1,
      lt_of_le_of_lt (hTIcc z hz i).2 (by
        change trimHi r (F.member z.2).lo (F.member z.2).hi i _ < (F.member z.2).hi i _
        unfold trimHi
        nlinarith [hr.2, hlt z.2 i (Fin.last _)])⟩
  refine ⟨F.part 0 ∩ paramTime ⁻¹' T, hD.proper hT hTbox, fun p hp ↦ ⟨hp.1, fun i ↦ ?_⟩,
    fun q hq e he hin ↦ ⟨he, ?_⟩⟩
  · have h := hTIcc _ hp.2 i
    exact ⟨(trimLo_lt_trimLo hr' (hlt p.2 i 0)).trans_le h.1,
      h.2.trans_lt (trimHi_lt_trimHi hr' (hlt p.2 i _))⟩
  · refine ⟨(fun i ↦ (e.2 i - L q i) / (H q i - L q i), q), ⟨fun i _ ↦ ?_, hq⟩, ?_⟩
    · have h := hin i
      rw [mem_Icc, le_div_iff₀ (sub_pos.2 (hLH q i)), div_le_one (sub_pos.2 (hLH q i)), zero_mul]
      exact ⟨sub_nonneg.2 h.1.le, sub_le_sub_right h.2.le _⟩
    · refine Prod.ext (funext fun i ↦ ?_) rfl
      change (1 - _) * L q i + _ * H q i = e.2 i
      have := (sub_pos.2 (hLH q i)).ne'
      field_simp
      ring

/-- **Having a property after some smaller trimming is open** along families over locally compact
spaces, when the property persists on compact parts over nearby parameters. -/
theorem isOpen_exists_trimMember
    (hPr : ∀ {K' : Fin N → ℕ} (x : P) (C : Set (Canon.Bordism.Ambient N × P)), IsCompact C →
      (∀ p ∈ C, p.1 ∈ (M.base (v p.2)).part 0) →
      ∀ lo hi : ∀ i, Fin (K' i + 1) → ℝ, Pr (M.regrid lo hi (v x)) →
      (∀ p ∈ C, p.2 = x → p.1 ∈ timesInside lo hi) →
      ∀ᶠ s in 𝓝 x, ∀ {K'' : Fin N → ℕ} (lo' hi' : ∀ i, Fin (K'' i + 1) → ℝ),
        (∀ e ∈ (M.base (v s)).part 0, e ∈ timesInside lo' hi' → (e, s) ∈ C) →
          Pr (M.regrid lo' hi' (v s)))
    (hv : M.IsFamily v) {r : ℝ} (hr : 0 ≤ r) :
    IsOpen {q | ∃ r' ∈ Ioo r 1, Pr (M.trimMember r' (v q))} := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨r', hr', hx⟩ ↦ ?_
  obtain ⟨r'', hr₁, hr₂⟩ := exists_between hr'.1
  obtain ⟨S, hS, hxS⟩ := exists_compact_mem_nhds x
  obtain ⟨C, hC, hCv, hCS⟩ :=
    exists_isCompact_trimmed hv hS ⟨hr.trans_lt hr₁, hr₂.trans hr'.2⟩ hr₂
  filter_upwards [hxS, hPr x C hC (fun p hp ↦ (hCv p hp).1) _ _ hx fun p hp hpx ↦
    hpx ▸ (hCv p hp).2] with q hq hnear
  exact ⟨r'', ⟨hr₁, hr₂.trans hr'.2⟩, hnear _ _ (hCS q hq)⟩

end CutModel

end TangleGeneral.Excision
