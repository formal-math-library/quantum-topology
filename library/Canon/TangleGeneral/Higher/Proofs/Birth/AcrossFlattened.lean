import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossMargin
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossNarrow
import Canon.TangleGeneral.Higher.Proofs.Birth.CrossConfined
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenChart

/-!
# The cuts of the contraction of flattened families

Let a family be flattened less a function of the axis, the values at points of its fold in a core
going to profiles with positive third derivatives.  A chart with steep
rows around the core gives the steepness the rows of the contraction need, and one in which rows
and height keep the horizontal coordinates within a bound gives this within the magnified height.
So where the rows are within the size, the last time within the magnified one and the fold keeps
the bound from the intervals of the directions which are not read, the contraction has its cuts.
The source of such a point is as near, in proportion, so only the points within the bound of the
fold need their source in the core.

## Main results

* `TangleGeneral.Higher.unflattenMove_mem_foldPoints`: the fold comes from the fold.
* `TangleGeneral.Higher.IsCrossNarrow.abs_sub_lt_flattened`: the horizontal coordinates are near.
* `TangleGeneral.Higher.hasAcrossCuts_flattened`: **the cuts.**
-/

open Set Function HigherBord
open CobordismGeneral.Generation (axisZoom axisBlow_zero axisBlow_of_ne)
open scoped ContDiff

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' K'' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}
  {J : ∀ i, IntSimplex (K'' i) l} {T : (Fin (l + 1) → ℝ) → ℝ}
  {Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {Λ : (Fin (l + 1) → ℝ) → ℝ}
  {b : ExtSimplex l → ℝ → ℝ}
  (hg : ∀ s : ExtSimplex l, ContDiff ℝ ∞ fun X ↦ g (X, s.1)) (hb : ∀ s, ContDiff ℝ ∞ (b s))
  (h₃ : ∀ s X, 0 < iteratedDeriv 3 (b s) X)
  (hroom : IsAcrossRoom p τ J) (hn : 1 ≤ n) (hΛ : ∀ s : ExtSimplex l, 0 ≤ Λ s.1)
  (hτ : ∀ (s : ExtSimplex l) y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M ↔ (y, s) ∈ boxFamily τ.I ∧
    ((0 : Fin 0 → ℝ), unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (y, s.1), s) ∈ σ.M)
  (haxis : ∀ (s : ExtSimplex l),
    ∀ X ∈ Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s),
      ∃ a ∈ foldPoints σ (X, s), (a, s) ∈ Z ∧
        b s X = a (Fin.last (k + n)) + Λ s.1 * (a (Fin.last (k + n)) - g (X, s.1)))
include hg hb h₃ hroom hn hΛ hτ haxis

omit hroom in
/-- **The fold of the flattened family comes from the fold** in the core, at the profile. -/
theorem unflattenMove_mem_foldPoints (hcharts : HasMemberCharts σ p) {s : ExtSimplex l} {X : ℝ}
    {a : Fin (k + (n + 1)) → ℝ} (ha : a ∈ foldPoints τ (X, s)) :
    unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (a, s.1) ∈ foldPoints σ (X, s) ∧
      (unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (a, s.1), s) ∈ Z ∧
        a (Fin.last (k + n)) = b s X := by
  obtain ⟨dom, φ, F, sh, h⟩ := hcharts s
  have hc : IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ univ}) dom φ F sh := by
    simpa using h
  obtain ⟨W₁, dom', φ', hW₁, hc', hZ', hh⟩ := hc.exists_flattened (Z := univ) hn (hΛ s) (hg _)
    (hb _) (h₃ _) (hτ s) (fun Y hY ↦
      let ⟨a₀, h₁, _, h₂⟩ := haxis s Y hY
      ⟨a₀, h₁, mem_univ _, h₂⟩) isOpen_univ fun _ _ _ ↦ mem_univ _
  obtain ⟨hXd, e⟩ :=
    hc'.exists_eq_single_of_mem_foldPoints hn hW₁ ha (hZ' a ha.1 (mem_univ _))
  have hX : X ∈ Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s) :=
    mem_Ioo.2 (by simpa only [ha.2.2] using ((hτ s a).1 ha.1).1 (axisDir k n))
  obtain ⟨a₀, ha₀, ha₀Z, hba⟩ := haxis s X hX
  obtain ⟨hXd₀, e₀⟩ := hc.exists_eq_single_of_mem_foldPoints hn isOpen_univ ha₀ (mem_univ _)
  have hne : axisDir k n ≠ Fin.last (k + n) := axisDir_ne_last (k := k) hn
  have hal : a (Fin.last (k + n)) = b s X := by
    rw [← e, hc'.last_eq _ hXd]
    simp [shiftedHeight, TangleGeneral.Higher.flatten, CobordismGeneral.axisRestriction]
  suffices unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (a, s.1) = a₀ from
    ⟨this ▸ ha₀, this ▸ ha₀Z, hal⟩
  funext i
  rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
  · simp only [unflattenMove, update_self, ha.2.2, hal, hba]
    rw [div_eq_iff (by linarith [hΛ s])]
    ring
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    simp only [unflattenMove, update_of_ne hi]
    rw [← e, ← e₀]
    exact congrFun (hh (Pi.single p X, pointParam)) i

/-- **The horizontal coordinates are near**: a contracted point of the flattened family with rows
within the size and last time within the magnified one of the fold in the core has its horizontal
coordinates within the bound of the fold, and its source within it in proportion. -/
theorem IsCrossNarrow.abs_sub_lt_flattened {z : Total 0 (k + (n + 1)) l} {lo hi eps r : ℝ}
    (h : IsCrossNarrow p σ Z z.2.2 lo hi eps r) (hcharts : HasMemberCharts σ p)
    (hT : T z.2.2.1 ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ acrossSet p τ.M T J) (hX : z.2.1 (axisDir k n) ∈ uIcc lo hi)
    {a : Fin (k + (n + 1)) → ℝ} (ha : a ∈ foldPoints τ (z.2.1 (axisDir k n), z.2.2))
    (hrow : ∀ i, IsNarrowRow k n p i → |z.2.1 i - a i| ≤ r)
    (hlast : 2 * |z.2.1 (Fin.last (k + n)) - a (Fin.last (k + n))| ≤ (1 + Λ z.2.2.1) * r)
    {i : Fin (k + (n + 1))} (hi' : i ≠ Fin.last (k + n)) : |z.2.1 i - a i| < eps := by
  have hcτ : HasMemberCharts τ p := fun s ↦
    let ⟨D, ψ, G, sg, g, _⟩ := hroom.exists_chart s
    ⟨D, ψ, G, sg, g⟩
  have hne : axisDir k n ≠ Fin.last (k + n) := axisDir_ne_last (k := k) hn
  have hs := acrossSource_eq_update hn hz hcτ ha
  obtain ⟨ha₀, haZ, -⟩ := unflattenMove_mem_foldPoints hg hb h₃ hn hΛ hτ haxis hcharts ha
  obtain ⟨hT₀, hT₁⟩ := hT
  rcases hT₀.eq_or_lt with h0 | hpos
  · obtain ⟨W₀, dom, φ, F, sh, hW₀, hc, hZ, hsmall⟩ := h.exists_chart
    obtain ⟨W₁, dom', φ', hW₁, hc', hZ', hh⟩ :=
      hc.exists_flattened hn (hΛ z.2.2) (hg _) (hb _) (h₃ _) (hτ z.2.2) (haxis z.2.2) hW₀ hZ
    have hsa : acrossSource p τ.M T z = a := by simp [hs, ← h0]
    refine abs_sub_lt_of_chart hroom hn hz ha hW₁ hc' (hZ' a ha.1 haZ)
      (hsa.symm ▸ hZ' a ha.1 haZ) (eps := eps) (fun v hv hvr hz' ↦ ?_) hrow hlast hi'
    have hc₀ := hc.constantParameter (ExtSimplex.vertex 0)
    rw [axisZoom_shiftedHeight hc₀.contDiff_height hc₀.isAxisFunction (hΛ z.2.2) (hb _) (h₃ _),
      abs_mul,
      abs_of_pos (a := 1 + Λ z.2.2.1) (by linarith [hΛ z.2.2]), mul_left_comm] at hz'
    have hz₀ := le_of_mul_le_mul_left hz' (by linarith [hΛ z.2.2])
    rw [← axisZoom_slice (isSmoothAlongFibres_height hc₀.contDiff_height) (fun w ↦
        hc₀.contDiff_height.comp (contDiff_id.prodMk contDiff_const)) _ pointParam _,
      axisZoom_slice (isSmoothAlongFibres_height hc.contDiff_height) (fun w ↦
        hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)) _ pointParam _] at hz₀
    simpa [← h0, axisBlow_zero, hh, Canon.Bordism.fibreDeriv] using
      (hsmall _ hX _ ⟨hT₀, hT₁⟩ v hv hvr hz₀).2
  · have hmem := ((hτ _ _).1 (acrossSource_mem hn hz)).2
    set t := T z.2.2.1
    set y := unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ
      (acrossSource p τ.M T z, z.2.2.1)
    set a' := unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (a, z.2.2.1)
    have hhor : ∀ j, j ≠ Fin.last (k + n) → y j - a' j = t * (z.2.1 j - a j) := fun j hj ↦ by
      simp [y, a', unflattenMove, hs, hj]
    have hyX : y (axisDir k n) = z.2.1 (axisDir k n) := by
      simp [y, unflattenMove, hs, hne, ha.2.2]
    have hlastd : (1 + Λ z.2.2.1) * (y (Fin.last (k + n)) - a' (Fin.last (k + n))) =
        t ^ 2 * (z.2.1 (Fin.last (k + n)) - a (Fin.last (k + n))) := by
      simp only [y, a', unflattenMove, hs, update_self, update_of_ne hne]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ha.2.2, sub_self, smul_eq_mul,
        mul_zero, add_zero]
      have : 1 + Λ z.2.2.1 ≠ 0 := by linarith [hΛ z.2.2]
      field_simp
      ring
    have key := h.abs_sub_lt_scaled hn hcharts (y := y) (a := a') hmem (hyX.symm ▸ hX)
      (hyX.symm ▸ ha₀) haZ (t := t) ⟨hpos, hT₁⟩ (fun j hj ↦ ?_) ?_ hi'
    · rw [hhor i hi', abs_mul, abs_of_pos hpos] at key
      exact lt_of_mul_lt_mul_left key hpos.le
    · rw [hhor j hj.ne.2, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left (hrow j hj) hpos.le
    · refine le_of_mul_le_mul_left ?_ (show 0 < 1 + Λ z.2.2.1 by linarith [hΛ z.2.2])
      have e := congrArg abs hlastd
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 + Λ z.2.2.1 by linarith [hΛ z.2.2]),
        abs_of_nonneg (sq_nonneg t)] at e
      rw [mul_left_comm, e]
      nlinarith [mul_le_mul_of_nonneg_left hlast (sq_nonneg t)]

/-- **The cuts of the contraction of a flattened family**, from the margins before it. -/
theorem hasAcrossCuts_flattened (hT : ContDiff ℝ ∞ T)
    (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
    (hlast : ∀ j (s : ExtSimplex l), ∃ c, (τ.I (Fin.last (k + n))).a c s ≤
      (J (Fin.last (k + n))).a j s ∧
        (J (Fin.last (k + n))).b j s ≤ (τ.I (Fin.last (k + n))).b c s)
    (hfold : ∀ (s : ExtSimplex l) (X : ℝ), ∀ a ∈ foldPoints τ (X, s), (a, s) ∈ boxFamily J →
      ∀ j, X ∉ Icc ((J (axisDir k n)).a j s) ((J (axisDir k n)).b j s))
    (lo hi W δ eps r : ExtSimplex l → ℝ) (hδ : ∀ s, 0 < δ s)
    (hsteep : ∀ s, HasCoreChart p σ Z s (IsRowSteep p (lo s) (hi s) (W s) (δ s) (Λ s.1)))
    (hnarrow : ∀ s, IsCrossNarrow p σ Z s (lo s) (hi s) (eps s) (r s))
    (hW : ∀ s, 2 * W s ≤ (1 + Λ s.1) * r s)
    (hcharts : HasMemberCharts σ p)
    (hsource : ∀ z ∈ acrossSet p τ.M T J, ∀ a ∈ foldPoints τ (z.2.1 (axisDir k n), z.2.2),
      (∀ i, i ≠ Fin.last (k + n) → |z.2.1 i - a i| < eps z.2.2) →
        (unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ
          (acrossSource p τ.M T z, z.2.2.1), z.2.2) ∈ Z)
    (hcore : ∀ z ∈ acrossSet p τ.M T J, z.2.1 (axisDir k n) ∈ uIcc (lo z.2.2) (hi z.2.2) ∧
        ∀ a ∈ foldPoints τ (z.2.1 (axisDir k n), z.2.2),
            |z.2.1 (Fin.last (k + n)) - a (Fin.last (k + n))| ≤ W z.2.2 ∧
            (∀ i, IsNarrowRow k n p i → |z.2.1 i - a i| ≤ r z.2.2) ∧
            (∀ i, IsNarrowRow k n p i → ∀ j, (J i).a j z.2.2 ≤ z.2.1 i →
              z.2.1 i ≤ (J i).b j z.2.2 → δ z.2.2 ≤ |z.2.1 i - a i|) ∧
            ∀ i : Fin (k + (n + 1)), i < axisDir k n → ¬ IsNarrowRow k n p i → ∀ j,
              a i + eps z.2.2 ≤ (J i).a j z.2.2 ∨ (J i).b j z.2.2 + eps z.2.2 ≤ a i) :
    HasAcrossCuts p τ T J := by
  have key : ∀ z ∈ acrossSet p τ.M T J, ∃ a ∈ foldPoints τ (z.2.1 (axisDir k n), z.2.2),
      ∀ i, i ≠ Fin.last (k + n) → |z.2.1 i - a i| < eps z.2.2 := fun z hz ↦ by
    obtain ⟨M, dom, φ, F, sh, hM, h, x, hx, he⟩ := exists_isBirthChart_acrossPath hn hz
    have ha : φ (Pi.single p (x p), z.2.2.1) ∈ foldPoints τ (z.2.1 (axisDir k n), z.2.2) := by
      refine ⟨hM ((h.mem_iff _ z.2.2).2 ⟨_, hx.1, rfl⟩), h.isFoldTangent_single hn hM hx.1,
        (h.part_axisDir hn hx.1).trans ?_⟩
      rw [← he, ← axisDir_eq_row p (by omega)]
      simpa using (h.acrossPath_axis hn (q := (x, z.2.2.1)) hx).symm
    obtain ⟨hX, hall⟩ := hcore z hz
    obtain ⟨hl, hrow, -⟩ := hall _ ha
    exact ⟨_, ha, fun i hi' ↦ (hnarrow z.2.2).abs_sub_lt_flattened hg hb h₃ hroom hn hΛ hτ haxis
      hcharts (hT01 _) hz hX ha hrow
      ((mul_le_mul_of_nonneg_left hl zero_le_two).trans (hW _)) hi'⟩
  refine hasAcrossCuts_of_steep hroom hn hT hT01 hlast hfold lo hi W δ hδ
    (fun s ↦ (hsteep s).flattened hn (hΛ s) (hg s) (hb s) (h₃ s) (hτ s) (haxis s))
    (fun z hz ↦ ?_) (fun z hz i hi' hk hr j h₁ h₂ a ha ↦ ?_) fun z hz i hi' hun j ↦ ?_
  · obtain ⟨a, ha, hnear⟩ := key z hz
    obtain ⟨hX, hall⟩ := hcore z hz
    refine ⟨hsource z hz a ha hnear, hX,
      fun a h ↦ ⟨(unflattenMove_mem_foldPoints hg hb h₃ hn hΛ hτ haxis hcharts h).2.1, ?_⟩⟩
    linarith [(abs_le.1 (hall a h).1).1]
  · exact ((hcore z hz).2 a ha).2.2.1 i ⟨hk, by
      have : (i : ℕ) < k + n - 1 := hi'
      omega, hr⟩ j h₁ h₂
  · obtain ⟨a, ha, hnear⟩ := key z hz
    obtain ⟨-, -, -, hgap⟩ := (hcore z hz).2 a ha
    obtain ⟨e₁, e₂⟩ := abs_lt.1 (hnear i (ne_of_lt (hi'.trans_le (Fin.le_last _))))
    rintro ⟨h₁, h₂⟩
    rcases hgap i hi' (fun ⟨h₁, _, h₃⟩ ↦ by omega) j with e | e <;> linarith

end TangleGeneral.Higher
