/-
Pictures of surfaces glued into the legs of a pair of pants and the maps which draw their 2-cells.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotPicture

/-!
# Slots on the legs of a pair of pants

If two planar surfaces with slots are glued into the legs of a pair of pants, the slots of the
second come after those of the first.  Two 2-cells on the legs drawn by maps of the plane give a
2-cell of the glued surface which is drawn by the first map and the shifted second map.

## Main definitions

* `PlanarBook.Slotted.legs`: the slots of the glued surface.

## Main results

* `PlanarBook.Draws.legs`: the map which draws the 2-cell on the legs.
-/

open Set Filter Function CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model
open Manifold (halfLineMk halfLineCoord halfLineCoord_nonneg)
open PlanarDomain
open scoped ContDiff Topology Manifold ComplexConjugate CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.PlanarBook

variable {m : (tensorAssociator 1).tensorObj (CobBicat.of circle) (CobBicat.of circle) ⟶
    CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ} {σ : BordismB.carrier m → BordismB.carrier m}
  {X₁ X₂ : CobBicat 1} {f₁ g₁ : X₁ ⟶ CobBicat.of circle} {f₂ g₂ : X₂ ⟶ CobBicat.of circle}
  {ρ₁ : X₁.as.carrier → X₁.as.carrier} {ρ₂ : X₂.as.carrier → X₂.as.carrier}

/-- **Pictures of the legs give a picture of the glued surface.** -/
theorem exists_legsPicture (hs : IsStandardPants m ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
    (s₁ : Slotted f₁ ρ₁) (s₂ : Slotted f₂ ρ₂) {δ : ℝ} (hδ : 0 < δ) {B : ℂ ≃ₜ ℂ}
    (hB : IsRealDiffeo (1 / 2) B) (hB₁ : ∀ p ∈ slotDisc s₁.num, B (-1 / 4 + δ * p) = δ * p)
    (hB₂ : ∀ p ∈ slotDisc s₂.num, B (1 / 4 + δ * p) = δ * (s₁.num + p))
    {κ₁ : BordismB.carrier f₁ → ℂ} {κ₂ : BordismB.carrier f₂ → ℂ}
    (h₁ : s₁.IsPicture (12 * δ) κ₁) (h₂ : s₂.IsPicture (12 * δ) κ₂) :
    ∃ κ, IsPicture ((tensorAssociator 1).tensorHom f₁ f₂ ≫ m)
        (Sum.elim s₁.slot fun y => s₁.num + s₂.slot y) (Sum.elim s₁.dir s₂.dir)
        (mapGlue (Sum.map s₁.refl s₂.refl) σ) δ κ ∧
      (∀ w, κ (glueL (homSum f₁ f₂) m (Sum.inl w)) = B (-1 / 4 + κ₁ w / 12)) ∧
      (∀ w, κ (glueL (homSum f₁ f₂) m (Sum.inr w)) = B (1 / 4 + κ₂ w / 12)) ∧
      ∀ v, κ (glueR (homSum f₁ f₂) m v) = B (ι v) := by
  obtain ⟨κ, hκ, e₁, e₂, e₃⟩ := (isGluing_glueL_glueR (homSum f₁ f₂) m).exists_isAxialModel_legs
    hs h₁.isAxialModel h₂.isAxialModel h₁.outCollar_eq h₂.outCollar_eq
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have near : ∀ {c z : ℂ} {k N : ℕ}, k < N → ‖z - (c + δ * k)‖ ≤ δ / 10 →
      ∃ p ∈ slotDisc N, z = c + δ * p := fun {c z k N} hk hz => by
    refine ⟨(z - c) / δ, mem_slotDisc_of_near hk ?_, by rw [mul_div_cancel₀ _ hδ']; ring⟩
    rw [show (z - c) / δ - k = (z - (c + δ * k)) / δ by field_simp; ring, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hδ.le, div_le_iff₀ hδ]
    linarith
  have hax : IsAxialModel ((tensorAssociator 1).tensorHom f₁ f₂ ≫ m) (B ∘ κ)
      (fun y => ((δ * (Sum.elim s₁.slot (fun y => s₁.num + s₂.slot y) y : ℕ) : ℝ) : ℂ))
      (Sum.elim s₁.dir s₂.dir) (δ / 20) := by
    refine (congrArg (IsAxialModel _ _ _ _) ?_).mpr
      (isAxialModel_comp (s := δ / 10) (k := 1) hκ (by positivity) hB (by norm_num) ?_ one_pos ?_)
    · ring
    · linarith
    · rintro (y | y) z hz
      · simp only [Sum.elim_inl] at hz ⊢
        rw [show -1 / 4 + ((12 * δ * s₁.slot y : ℝ) : ℂ) / 12 = -1 / 4 + δ * s₁.slot y by
          push_cast; ring] at hz ⊢
        obtain ⟨p, hp, rfl⟩ := near (s₁.slot_lt y) hz
        rw [hB₁ p hp, one_smul]
        push_cast
        ring
      · simp only [Sum.elim_inr] at hz ⊢
        rw [show 1 / 4 + ((12 * δ * s₂.slot y : ℝ) : ℂ) / 12 = 1 / 4 + δ * s₂.slot y by
          push_cast; ring] at hz ⊢
        obtain ⟨p, hp, rfl⟩ := near (s₂.slot_lt y) hz
        rw [hB₂ p hp, one_smul]
        push_cast
        ring
  refine ⟨B ∘ κ, ⟨hax, fun x => ?_, fun p hp => ?_⟩, fun w => congrArg B (e₁ w),
    fun w => congrArg B (e₂ w), fun v => congrArg B (e₃ v)⟩
  · refine (congrArg B ?_).trans (hB.conj_eq (κ x))
    rcases glue_cases (homSum f₁ f₂) m x with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · refine (congrArg κ (BordismPresentation.Model.mapGlue_glueL _ _ w)).trans ?_
      rcases w with w | w
      · refine (e₁ (s₁.refl w)).trans ((?_ : _ = _).trans (congrArg conj (e₁ w)).symm)
        rw [h₁.conj_eq]
        simp [map_add, map_div₀, Complex.conj_ofNat]
      · refine (e₂ (s₂.refl w)).trans ((?_ : _ = _).trans (congrArg conj (e₂ w)).symm)
        rw [h₂.conj_eq]
        simp [map_add, map_div₀, Complex.conj_ofNat]
    · exact (congrArg κ (mapGlue_glueR (s₁.isReflection.sum s₂.isReflection)
        (isReflection_pants hs hσ) v)).trans
          ((e₃ _).trans ((hσ v).trans (congrArg conj (e₃ v)).symm))
  · have e : κ (((tensorAssociator 1).tensorHom f₁ f₂ ≫ m).outCollar p) =
        polar 0 1 (-halfLineCoord p.1, p.2) := (e₃ (m.outCollar p)).trans (hs.outCollar_eq_polar p)
    refine (congrArg B e).trans (hB.eq_of_le _ ?_)
    rw [← sub_zero (polar 0 1 (-halfLineCoord p.1, p.2)), norm_polar_sub 0 one_pos, one_mul]
    exact (half_lt_kappa _).le

/-- A property of all small scales holds for all small multiples. -/
theorem eventually_mul {P : ℝ → Prop} (h : ∀ᶠ δ : ℝ in 𝓝[>] 0, P δ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, P (c * δ) := by
  have ht : Tendsto (fun δ : ℝ => c * δ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero c)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun δ hδ => mul_pos hc hδ⟩
  exact ht.eventually h

/-- Small scales are small. -/
theorem eventually_mul_le (N : ℝ) {a : ℝ} (ha : 0 < a) : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ * N ≤ a :=
  ((((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul N)).mono_left
    nhdsWithin_le_nhds).eventually_lt_const ha).mono fun _ h => h.le

/-- **The slots of a surface glued into the legs of a pair of pants**: those of the second leg come
after those of the first. -/
def Slotted.legs (hs : IsStandardPants m ι) (hσ : ∀ p, ι (σ p) = conj (ι p)) (s₁ : Slotted f₁ ρ₁)
    (s₂ : Slotted f₂ ρ₂) : Slotted ((tensorAssociator 1).tensorHom f₁ f₂ ≫ m) (Sum.map ρ₁ ρ₂) where
  num := s₁.num + s₂.num
  slot := Sum.elim s₁.slot fun y => s₁.num + s₂.slot y
  dir := Sum.elim s₁.dir s₂.dir
  refl := mapGlue (Sum.map s₁.refl s₂.refl) σ
  slot_lt y := by
    rcases y with y | y
    · exact (s₁.slot_lt y).trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (s₂.slot_lt y) _
  isReflection := (s₁.isReflection.sum s₂.isReflection).comp (isReflection_pants hs hσ)
  exists_picture := by
    filter_upwards [eventually_mul s₁.exists_picture (c := 12) (by norm_num),
      eventually_mul s₂.exists_picture (c := 12) (by norm_num),
      eventually_mul_le (s₁.num + s₂.num) (a := 1 / 16) (by norm_num), self_mem_nhdsWithin]
      with δ ⟨κ₁, h₁⟩ ⟨κ₂, h₂⟩ hδ hδ₀
    obtain ⟨B, hB, hB₁, hB₂⟩ := exists_gather s₁.num s₂.num hδ₀ hδ
    obtain ⟨κ, hκ, -⟩ := exists_legsPicture hs hσ s₁ s₂ hδ₀ hB hB₁ hB₂ h₁ h₂
    exact ⟨κ, hκ⟩

/-- **A 2-cell on the legs of a pair of pants is drawn by the maps of the legs**, the second one
shifted behind the slots of the first leg. -/
theorem Draws.legs (hs : IsStandardPants m ι) (hσ : ∀ p, ι (σ p) = conj (ι p)) {s₁ : Slotted f₁ ρ₁}
    {t₁ : Slotted g₁ ρ₁} {s₂ : Slotted f₂ ρ₂} {t₂ : Slotted g₂ ρ₂} {e₁ : f₁ ≅ g₁} {e₂ : f₂ ≅ g₂}
    {G₁ G₂ : ℂ → ℂ} (h₁ : Draws s₁ t₁ e₁.hom G₁) (h₂ : Draws s₂ t₂ e₂.hom G₂)
    (hn₁ : t₁.num = s₁.num) (hn₂ : t₂.num = s₂.num) (hG₁ : IsSlotMap s₁.num G₁)
    (hG₂ : IsSlotMap s₂.num G₂) :
    Draws (s₁.legs hs hσ s₂) (t₁.legs hs hσ t₂)
      (whiskerRightIso ((tensorAssociator 1).tensorHomIso e₁ e₂) m).hom
      fun p => G₁ (s₁.num + G₂ (p - s₁.num)) := by
  refine Draws.of_eventually ?_
  filter_upwards [eventually_mul s₁.exists_picture (c := 12) (by norm_num),
    eventually_mul s₂.exists_picture (c := 12) (by norm_num),
    eventually_mul t₁.exists_picture (c := 12) (by norm_num),
    eventually_mul t₂.exists_picture (c := 12) (by norm_num),
    eventually_mul h₁ (c := 12) (by norm_num), eventually_mul h₂ (c := 12) (by norm_num),
    eventually_mul_le (s₁.num + s₂.num) (a := 1 / 16) (by norm_num), self_mem_nhdsWithin]
    with δ ⟨κ₁, k₁⟩ ⟨κ₂, k₂⟩ ⟨κ₁', k₁'⟩ ⟨κ₂', k₂'⟩ h₁ h₂ hδ hδ₀
  have hδ₀ : 0 < δ := hδ₀
  obtain ⟨B, hB, hB₁, hB₂⟩ := exists_gather s₁.num s₂.num hδ₀ hδ
  obtain ⟨κ, hκ, a₁, a₂, a₃⟩ := exists_legsPicture hs hσ s₁ s₂ hδ₀ hB hB₁ hB₂ k₁ k₂
  obtain ⟨κ', hκ', b₁, b₂, b₃⟩ := exists_legsPicture hs hσ t₁ t₂ hδ₀ hB (hn₁ ▸ hB₁)
    (hn₁ ▸ hn₂ ▸ hB₂) k₁' k₂'
  obtain ⟨P₁, hP₁, q₁⟩ := h₁ κ₁ κ₁' k₁ k₁'
  obtain ⟨P₂, hP₂, q₂⟩ := h₂ κ₂ κ₂' k₂ k₂'
  refine ⟨κ, κ', hκ, hκ', glueDiffeo (P₁.sum P₂) (CollarDiffeo.refl m), ?_, fun x => ?_⟩
  · have e : ((tensorAssociator 1).tensorHomIso e₁ e₂).hom = Class.ofDiffeo (P₁.sum P₂) :=
      (congrArg₂ (fun a b => Class.sum a b) hP₁ hP₂).trans (Class.sum_ofDiffeo P₁ P₂)
    exact (congrArg (· ▷ m) e).trans (mapCyl_whiskerRight (P₁.sum P₂) m)
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ₀.ne'
  have hre₁ : ∀ p ∈ slotDisc s₁.num, p - s₁.num ∉ slotDisc s₂.num := fun p hp hp' => by
    have h₁ := re_of_mem_slotDisc hp
    have h₂ := re_of_mem_slotDisc hp'
    rw [Complex.sub_re, Complex.natCast_re] at h₂
    linarith [h₁.2, h₂.1]
  -- the points outside the two clusters do not move
  have hfar : ∀ y : ℂ, (∀ p ∈ slotDisc s₁.num, y ≠ -1 / 4 + δ * p) →
      (∀ p ∈ slotDisc s₂.num, y ≠ 1 / 4 + δ * p) →
      B y = δ * G₁ (s₁.num + G₂ (B y / δ - s₁.num)) := fun y h₁ h₂ => by
    have e₂ : B y / δ - s₁.num ∉ slotDisc s₂.num := fun hp => h₂ _ hp (B.injective (by
      rw [hB₂ _ hp, add_sub_cancel, mul_div_cancel₀ _ hδ']))
    have e₁ : B y / δ ∉ slotDisc s₁.num := fun hp => h₁ _ hp (B.injective (by
      rw [hB₁ _ hp, mul_div_cancel₀ _ hδ']))
    rw [hG₂.eq_of_notMem _ e₂, add_sub_cancel, hG₁.eq_of_notMem _ e₁, mul_div_cancel₀ _ hδ']
  have hsmall : ∀ {N : ℕ} {p : ℂ}, p ∈ slotDisc N → δ * N ≤ 1 / 16 → ‖(δ : ℂ) * p‖ < 1 / 12 :=
    fun {N p} hp hN => by
      have h := norm_add_le (p - ((((N : ℝ) - 1) / 2 : ℝ) : ℂ)) ((((N : ℝ) - 1) / 2 : ℝ) : ℂ)
      have h' := re_of_mem_slotDisc hp
      have h₁ : (1 : ℝ) ≤ N := by
        by_contra hcon
        have : N = 0 := Nat.lt_one_iff.1 (by exact_mod_cast not_le.1 hcon)
        exact notMem_slotDisc_zero p (this ▸ hp)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ₀.le]
      nlinarith [mem_slotDisc.1 hp]
  have hN₁ : δ * s₁.num ≤ 1 / 16 := by nlinarith [(s₂.num.cast_nonneg : (0 : ℝ) ≤ _)]
  have hN₂ : δ * s₂.num ≤ 1 / 16 := by nlinarith [(s₁.num.cast_nonneg : (0 : ℝ) ≤ _)]
  have h12 : ∀ z : ℂ, δ * (z / (12 * δ : ℝ)) = z / 12 := fun z => by
    push_cast
    field_simp
  have hcoord : ∀ z : ℂ, ((12 * δ : ℝ) : ℂ) * z / 12 = δ * z := fun z => by
    push_cast
    ring
  have hle : ∀ {X : CobBicat 1} {f : X ⟶ CobBicat.of circle} {ρ} {s : Slotted f ρ}
      {κ : BordismB.carrier f → ℂ}, s.IsPicture (12 * δ) κ → ∀ w, |(κ w / 12).re| ≤ 1 / 12 :=
    fun {X f ρ s κ} h w => by
      have hw : κ w ∈ range κ := mem_range_self w
      rw [h.isAxialModel.range_eq] at hw
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_div, Complex.norm_ofNat]
      linarith [mem_closedBall_zero_iff.1 hw.1]
  rcases glue_cases (homSum f₁ f₂) m x with ⟨w | w, rfl⟩ | ⟨v, rfl⟩
  · have e : κ' (glueDiffeo (P₁.sum P₂) (CollarDiffeo.refl m) (glueL (homSum f₁ f₂) m
        (Sum.inl w))) = B (-1 / 4 + κ₁' (P₁ w) / 12) :=
      (congrArg κ' (glueDiffeo_glueL _ _ _)).trans (b₁ (P₁ w))
    refine (e.trans ?_).trans
      (congrArg (fun z => δ * G₁ (s₁.num + G₂ (z / δ - s₁.num))) (a₁ w).symm)
    have hw := abs_le.1 (hle k₁ w)
    rw [q₁, hcoord]
    rw [← h12 (κ₁ w)] at hw ⊢
    generalize κ₁ w / (12 * δ : ℝ) = q at *
    by_cases hq : q ∈ slotDisc s₁.num
    · rw [hB₁ _ hq, hB₁ _ (hG₁.mem hq), mul_div_cancel_left₀ _ hδ',
        hG₂.eq_of_notMem _ (hre₁ q hq), add_sub_cancel]
    · rw [hG₁.eq_of_notMem _ hq]
      refine hfar _ (fun p hp h => hq ?_) fun p hp h => ?_
      · rwa [mul_left_cancel₀ hδ' (add_left_cancel h)]
      · have h₁ := congrArg Complex.re h
        have h₂ := abs_le.1 ((Complex.abs_re_le_norm _).trans (hsmall hp hN₂).le)
        rw [Complex.add_re, Complex.add_re] at h₁
        norm_num at h₁ hw h₂
        linarith [hw.2, h₂.1]
  · have e : κ' (glueDiffeo (P₁.sum P₂) (CollarDiffeo.refl m) (glueL (homSum f₁ f₂) m
        (Sum.inr w))) = B (1 / 4 + κ₂' (P₂ w) / 12) :=
      (congrArg κ' (glueDiffeo_glueL _ _ _)).trans (b₂ (P₂ w))
    refine (e.trans ?_).trans
      (congrArg (fun z => δ * G₁ (s₁.num + G₂ (z / δ - s₁.num))) (a₂ w).symm)
    have hw := abs_le.1 (hle k₂ w)
    rw [q₂, hcoord]
    rw [← h12 (κ₂ w)] at hw ⊢
    generalize κ₂ w / (12 * δ : ℝ) = q at *
    by_cases hq : q ∈ slotDisc s₂.num
    · rw [hB₂ _ hq, hB₂ _ (hG₂.mem hq), mul_div_cancel_left₀ _ hδ', add_sub_cancel_left,
        hG₁.eq_of_notMem _ fun h => hre₁ _ h (by rw [add_sub_cancel_left]; exact hG₂.mem hq)]
    · rw [hG₂.eq_of_notMem _ hq]
      refine hfar _ (fun p hp h => ?_) fun p hp h => hq ?_
      · have h₁ := congrArg Complex.re h
        have h₂ := abs_le.1 ((Complex.abs_re_le_norm _).trans (hsmall hp hN₁).le)
        rw [Complex.add_re, Complex.add_re] at h₁
        norm_num at h₁ hw h₂
        linarith [hw.1, h₂.2]
      · rwa [mul_left_cancel₀ hδ' (add_left_cancel h)]
  · have e : κ' (glueDiffeo (P₁.sum P₂) (CollarDiffeo.refl m) (glueR (homSum f₁ f₂) m v)) =
        B (ι v) := (congrArg κ' (glueDiffeo_glueR _ _ _)).trans (b₃ v)
    refine (e.trans (hfar (ι v) (fun p hp h => ?_) fun p hp h => ?_)).trans
      (congrArg (fun z => δ * G₁ (s₁.num + G₂ (z / δ - s₁.num))) (a₃ v).symm)
    · have h₁ : 1 / 12 ≤ ‖ι v - -1 / 4‖ := hs.isAxialModel.le_norm_sub v (Sum.inl (1 : Circle))
      rw [h, add_sub_cancel_left] at h₁
      exact (hsmall hp hN₁).not_ge h₁
    · have h₁ : 1 / 12 ≤ ‖ι v - 1 / 4‖ := hs.isAxialModel.le_norm_sub v (Sum.inr (1 : Circle))
      rw [h, add_sub_cancel_left] at h₁
      exact (hsmall hp hN₂).not_ge h₁

end FurtherProofs.PlanarBook
