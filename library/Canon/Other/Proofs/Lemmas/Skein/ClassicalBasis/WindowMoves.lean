import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CoordsMove
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueLemmas
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.WindowCore
import Canon.Other.Proofs.Lemmas.Skein.MarkedBar
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Resolutions in different windows at one crossing

Resolutions travel between the windows at one crossing. A window can be rescaled along its axes in
steps that are small enough to be maps of the plane close to the identity, and two windows with the
same directions of their axes differ near the centre by such a map after rescaling. A quarter turn
exchanges the two resolutions. So resolutions in any two windows at a crossing are isotopic, up to
their order, and one window with resolutions gives resolutions in all.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {φ χ : EuclideanSpace ℝ (Fin 2) → S.carrier}

lemma norm_stretch_le {c : Fin 2 → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hc : ∀ i, |c i| ≤ ε) :
    ‖stretch c‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun z => ?_
  have h : ∀ i, (c i * z i) ^ 2 ≤ ε ^ 2 * z i ^ 2 := fun i => by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hc i)).1 (abs_le.1 (hc i)).2)
      (sq_nonneg _)
  have h1 := norm_sq_plane (stretch c z)
  simp only [stretch_apply] at h1
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, norm_sq_plane z, h1]
  linarith [h 0, h 1]

namespace CurveDiagram

variable {D : CurveDiagram S}

/-- Every resolution in the first window is isotopic to one in the second. -/
def CanTransfer (D : CurveDiagram S) (φ χ : EuclideanSpace ℝ (Fin 2) → S.carrier) : Prop :=
  ∀ DA DB, IsResolution φ D DA DB →
    ∃ EA EB, IsResolution χ D EA EB ∧ DA.IsIsotopic EA ∧ DB.IsIsotopic EB

lemma CanTransfer.refl (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) : D.CanTransfer φ φ :=
  fun DA DB h => ⟨DA, DB, h, .refl _, .refl _⟩

lemma CanTransfer.trans {ψ : EuclideanSpace ℝ (Fin 2) → S.carrier} (h : D.CanTransfer φ χ)
    (h' : D.CanTransfer χ ψ) : D.CanTransfer φ ψ := fun DA DB hD => by
  obtain ⟨EA, EB, hE, hA, hB⟩ := h DA DB hD
  obtain ⟨FA, FB, hF, hA', hB'⟩ := h' EA EB hE
  exact ⟨FA, FB, hF, .trans _ _ _ hA hA', .trans _ _ _ hB hB'⟩

/-- Two resolutions in one window are isotopic. -/
lemma IsResolution.isIsotopic {DA DB EA EB : CurveDiagram S} (h : IsResolution φ D DA DB)
    (h' : IsResolution φ D EA EB) : DA.IsIsotopic EA ∧ DB.IsIsotopic EB :=
  ⟨.of_image_eq (h.image_left.trans h'.image_left.symm),
    .of_image_eq (h.image_right.trans h'.image_right.symm)⟩

namespace IsCrossingWindow

/-- An injective map of the plane that keeps the two axes and is the identity outside a disc in the
square keeps the points of the diagram. -/
lemma image_image_eq (hφ : D.IsCrossingWindow φ)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : Continuous g)
    (hinj : Function.Injective g) {r : ℝ} (hr : r < 1)
    (hoff : ∀ z ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, g z = z)
    (haxis : ∀ z i, z i = 0 → g z i = 0) {F : S.carrier → S.carrier}
    (hF : ∀ z, F (φ z) = φ (g z)) (hFnot : ∀ x ∉ range φ, F x = x) :
    F '' D.image = D.image := by
  have hball : closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ modelSquare := fun z hz i =>
    ((Real.norm_eq_abs (z i)).symm.le.trans ((PiLp.norm_apply_le z i).trans
      (mem_closedBall_zero_iff.1 hz))).trans_lt hr
  have hmaps : ∀ z, g z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ↔
      z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := fun z => by
    refine ⟨fun h => by_contra fun hz => hz ?_, fun hz => by_contra fun h => h ?_⟩
    · rwa [hoff z hz] at h
    · rwa [hinj (hoff _ h)]
  have hcross : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      φ z ∈ D.image ↔ ∃ i, z i = 0 := fun z hz => by
    rw [hφ.mem_image_iff (hball hz), Fin.exists_fin_two]
    exact mul_eq_zero
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases hr : y ∈ range φ
    · obtain ⟨z, rfl⟩ := hr
      rw [hF]
      by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r
      · obtain ⟨i, hi⟩ := (hcross z hz).1 hy
        exact (hcross _ ((hmaps z).2 hz)).2 ⟨i, haxis z i hi⟩
      · rwa [hoff z hz]
    · rwa [hFnot y hr]
  · intro hx
    by_cases hrx : x ∈ range φ
    · obtain ⟨y, rfl⟩ := hrx
      by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r
      · obtain ⟨i, hi⟩ := (hcross y hy).1 hx
        obtain ⟨j, hj, hji⟩ : ∃ j, j ≠ i ∧ ∀ m, m ≠ i → m = j :=
          ⟨1 - i, by fin_cases i <;> simp, fun m hm => by
            fin_cases i <;> fin_cases m <;> simp_all⟩
        let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => t • EuclideanSpace.single j 1
        have hend : ∀ t : ℝ, |t| = 1 → g (p t) = p t := fun t ht => hoff _ <| by
          simpa [p, norm_smul, ht] using hr
        obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
          (f := fun t => g (p t) j) ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
            (hg.comp (continuous_id.smul continuous_const))).continuousOn
          (show y j ∈ Icc (g (p (-1)) j) (g (p 1) j) by
            rw [hend _ (by norm_num), hend _ (by norm_num)]
            simpa [p] using abs_le.1 (hball hy j).le)
        have hzy : g (p t) = y := by
          ext m
          by_cases hm : m = i
          · rw [hm, hi, haxis _ _ (by simp [p, hj.symm])]
          · rw [hji m hm]
            exact ht
        refine ⟨φ (p t), (hcross _ ((hmaps _).1 (hzy.symm ▸ hy))).2 ⟨i, by simp [p, hj.symm]⟩, ?_⟩
        rw [hF, hzy]
      · exact ⟨φ y, hx, by rw [hF, hoff y hy]⟩
    · exact ⟨x, hx, hFnot x hrx⟩

/-- A map of the plane near the identity that keeps the axes and is the identity outside a disc in
the square moves the resolutions of a crossing. -/
theorem canTransfer_of_move (hφ : D.IsCrossingWindow φ) (hχ : D.IsCrossingWindow χ)
    {χ' : EuclideanSpace ℝ (Fin 2) → S.carrier} (hχ' : D.IsCrossingWindow χ')
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hw : ContDiff ℝ ∞ w)
    (hoff : ∀ z ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (19 / 20), w z = 0)
    (hder : ∀ z, ‖fderiv ℝ w z‖ ≤ 1 / 2) (haxis : ∀ z i, z i = 0 → w z i = 0)
    (hmove : ∀ z ∈ coreDisc, ∃ y, χ z = φ y ∧ χ' z = φ (y + w y)) :
    D.CanTransfer χ χ' := by
  let κ := hφ.1.coords
  let G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun s z =>
    z + Real.smoothTransition s • w z
  have hlip : ∀ x y, ‖w x - w y‖ ≤ 1 / 2 * ‖x - y‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hw.differentiable (by simp)) z)
      (fun z _ => hder z) trivial trivial
  have hsmall : ∀ (s : ℝ) (v u : EuclideanSpace ℝ (Fin 2)), ‖u‖ ≤ 1 / 2 * ‖v‖ →
      v + Real.smoothTransition s • u = 0 → v = 0 := by
    intro s v u hu e
    have e' : ‖v‖ ≤ ‖u‖ := by
      rw [eq_neg_of_add_eq_zero_left e, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg s)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one s)
    exact norm_le_zero_iff.1 (by linarith)
  have hinj : ∀ s, Function.Injective (G s) := fun s x y e => sub_eq_zero.1 <|
    hsmall s (x - y) (w x - w y) (hlip x y) <| by
      simp only [G] at e
      rw [smul_sub, sub_add_sub_comm, e, sub_self]
  have hG : ContDiff ℝ ∞ (Function.uncurry G) :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (hw.comp contDiff_snd))
  have himm : ∀ s z, Function.Injective (fderiv ℝ (G s) z) := by
    intro s z
    have e : fderiv ℝ (G s) z =
        ContinuousLinearMap.id ℝ _ + Real.smoothTransition s • fderiv ℝ w z :=
      ((hasFDerivAt_id z).add
        (((hw.differentiable (by simp)) z).hasFDerivAt.const_smul
          (Real.smoothTransition s))).fderiv
    refine (injective_iff_map_eq_zero _).2 fun v hv => hsmall s v (fderiv ℝ w z v) ?_ ?_
    · exact ((fderiv ℝ w z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hder z) (norm_nonneg v))
    · rw [e] at hv
      simpa using hv
  have hGoff : ∀ s, ∀ z ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (19 / 20), G s z = z :=
    fun s z hz => by simp [G, hoff z hz]
  have hG1 : ∀ z, G 1 z = z + w z := fun z => by simp [G]
  let F := κ.extend (G 1)
  have hFφ : ∀ z, F (φ z) = φ (G 1 z) := fun z =>
    (κ.extend_of_mem (mem_range_self z)).trans (congrArg (fun v => φ (G 1 v)) (hφ.1.coords_apply z))
  have hFnot : ∀ x, x ∉ range φ → F x = x := fun x hx => κ.extend_of_notMem hx
  have hFinj : Function.Injective F := by
    intro x y e
    by_cases hx : x ∈ range φ
    · obtain ⟨a, rfl⟩ := hx
      by_cases hy : y ∈ range φ
      · obtain ⟨b, rfl⟩ := hy
        rw [hFφ, hFφ] at e
        rw [hinj 1 (hφ.1.2.1 e)]
      · rw [hFφ, hFnot y hy] at e
        exact absurd ⟨_, e⟩ hy
    · by_cases hy : y ∈ range φ
      · obtain ⟨b, rfl⟩ := hy
        rw [hFφ, hFnot x hx] at e
        exact absurd ⟨_, e.symm⟩ hx
      · rwa [hFnot x hx, hFnot y hy] at e
  have hFD : F '' D.image = D.image :=
    hφ.image_image_eq (hG.continuous.comp (continuous_const.prodMk continuous_id)) (hinj 1)
      (by norm_num) (hGoff 1)
      (fun z i hi => show G 1 z i = 0 by rw [hG1, PiLp.add_apply, hi, haxis z i hi, add_zero])
      hFφ hFnot
  have hmove' : ∀ X : CurveDiagram S, ∃ X', X.IsIsotopic X' ∧ X'.image = F '' X.image := by
    intro X
    obtain ⟨X', hiso, h1, h2⟩ := X.exists_isIsotopic_coords κ isOpen_univ
      (by rintro _ ⟨z, rfl⟩; exact hφ.1.mem_freePoints z)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (19 / 20)) (subset_univ _)
      (fun z => by simp [G]) hG hinj himm hGoff
    obtain ⟨e1, e2⟩ := κ.extend_image (G := G) (fun s => mapsTo_univ _ _) X.image 1
    refine ⟨X', hiso, ?_⟩
    rw [← sdiff_union_inter X'.image κ.source, h1, h2, ← e1, ← e2, sdiff_union_inter]
  have hFχ : EqOn (F ∘ χ) χ' coreDisc := fun z hz => by
    obtain ⟨y, e, e'⟩ := hmove z hz
    rw [Function.comp_apply, e, hFφ, hG1, e']
  intro DA DB h
  obtain ⟨hA, hB⟩ := hχ.isResolution_iff.1 h
  obtain ⟨EA, hAE, hEA⟩ := hmove' DA
  obtain ⟨EB, hBE, hEB⟩ := hmove' DB
  have key : ∀ {X : Set S.carrier} {T : Set (EuclideanSpace ℝ (Fin 2))},
      X = D.image \ χ '' coreDisc ∪ χ '' (T ∩ coreDisc) →
      F '' X = D.image \ χ' '' coreDisc ∪ χ' '' (T ∩ coreDisc) := by
    rintro X T rfl
    rw [image_union, image_sdiff hFinj, hFD, ← image_comp, ← image_comp, hFχ.image_eq,
      (hFχ.mono inter_subset_right).image_eq]
  exact ⟨EA, EB, hχ'.isResolution_iff.2 ⟨hEA.trans (key hA), hEB.trans (key hB)⟩, hAE, hBE⟩

/-- Resolutions travel between all scalings of a window along its axes. -/
theorem canTransfer_stretch (hφ : D.IsCrossingWindow φ) {a b : Fin 2 → ℝ}
    (ha : ∀ i, a i ∈ Ioc 0 1) (hb : ∀ i, b i ∈ Ioc 0 1) :
    D.CanTransfer (φ ∘ stretch a) (φ ∘ stretch b) := by
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨7 / 10, 19 / 20, by norm_num, by norm_num⟩
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y => β y • y
  have hu : ContDiff ℝ ∞ u := β.contDiff.smul contDiff_id
  have hus : HasCompactSupport u := β.hasCompactSupport.smul_right
  obtain ⟨M, hM⟩ := (hu.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hus.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hε : 0 < 1 / (2 * (M + 1)) := by positivity
  have step : ∀ {a b : Fin 2 → ℝ}, (∀ i, a i ∈ Ioc 0 1) → (∀ i, b i ∈ Ioc 0 1) →
      (∀ i, |b i / a i - 1| ≤ 1 / (2 * (M + 1))) →
      D.CanTransfer (φ ∘ stretch a) (φ ∘ stretch b) := by
    intro a b ha hb hab
    let L := stretch fun i => b i / a i - 1
    refine hφ.canTransfer_of_move (hφ.comp_stretch ha) (hφ.comp_stretch hb) (w := L ∘ u)
      (L.contDiff.comp hu) (fun z hz => ?_) (fun z => ?_) (fun z i hi => ?_) fun z hz => ?_
    · have : u z = 0 := by
        simp only [u]
        rw [β.zero_of_le_dist (not_le.1 hz).le, zero_smul]
      rw [Function.comp_apply, this, map_zero]
    · rw [fderiv_comp z L.differentiableAt ((hu.differentiable (by simp)) z), L.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul (norm_stretch_le hε.le hab) (hM z) (norm_nonneg _) hε.le).trans ?_
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    · simp [L, u, hi]
    · refine ⟨stretch a z, rfl, congrArg φ ?_⟩
      have hy : stretch a z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (7 / 10) := by
        rw [mem_closedBall_zero_iff]
        refine ((stretch a).le_opNorm z).trans ?_
        refine (mul_le_mul (norm_stretch_le zero_le_one fun i => ?_) (mem_closedBall_zero_iff.1 hz)
          (norm_nonneg z) zero_le_one).trans (by norm_num)
        rw [abs_of_pos (ha i).1]
        exact (ha i).2
      ext i
      have := (ha i).1.ne'
      simp [L, u, β.one_of_mem_closedBall hy]
      field_simp
      ring
  set m := min (min (a 0) (a 1)) (min (b 0) (b 1))
  have hm : 0 < m := lt_min (lt_min (ha 0).1 (ha 1).1) (lt_min (hb 0).1 (hb 1).1)
  have hma : ∀ i, m ≤ a i ∧ m ≤ b i := fun i => by fin_cases i <;> simp [m]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (M + 1) / m)
  have hN0 : 0 < (N : ℝ) := lt_trans (by positivity) hN
  let p : ℕ → Fin 2 → ℝ := fun k i => a i + k / N * (b i - a i)
  have hp : ∀ k ≤ N, ∀ i, p k i ∈ Ioc 0 1 ∧ m ≤ p k i := by
    intro k hk i
    have hk' : (k : ℝ) / N ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast hk)
    have hk0 : (0 : ℝ) ≤ k / N := by positivity
    have h1 : m ≤ p k i := by
      simp only [p]
      nlinarith [hma i]
    refine ⟨⟨hm.trans_le h1, ?_⟩, h1⟩
    simp only [p]
    nlinarith [(ha i).2, (hb i).2]
  have chain : ∀ k ≤ N, D.CanTransfer (φ ∘ stretch a) (φ ∘ stretch (p k)) := by
    intro k hk
    induction k with
    | zero =>
      rw [show p 0 = a from funext fun i => by simp [p]]
      exact CanTransfer.refl _
    | succ k ih =>
      refine (ih (by omega)).trans (step (fun i => (hp k (by omega) i).1)
        (fun i => (hp _ hk i).1) fun i => ?_)
      obtain ⟨⟨h0, -⟩, h1⟩ := hp k (by omega) i
      have e : p (k + 1) i / p k i - 1 = (b i - a i) / (N * p k i) := by
        have : p (k + 1) i = p k i + (b i - a i) / N := by
          simp only [p, Nat.cast_add, Nat.cast_one]
          field_simp
          ring
        rw [this]
        field_simp
        ring
      have h2 : |b i - a i| ≤ 1 :=
        abs_le.2 ⟨by linarith [(ha i).2, (hb i).1], by linarith [(ha i).1, (hb i).2]⟩
      rw [e, abs_div, abs_of_pos (mul_pos hN0 h0), div_le_div_iff₀ (mul_pos hN0 h0)
        (by positivity)]
      rw [div_lt_iff₀ hm] at hN
      nlinarith
  have := chain N le_rfl
  rwa [show p N = b from funext fun i => by simp [p, div_self hN0.ne']] at this

/-- Resolutions in a window and in a scaled one. -/
theorem canTransfer_shrink (hφ : D.IsCrossingWindow φ) {a : Fin 2 → ℝ}
    (ha : ∀ i, a i ∈ Ioc 0 1) :
    D.CanTransfer φ (φ ∘ stretch a) ∧ D.CanTransfer (φ ∘ stretch a) φ := by
  have e : φ ∘ stretch (fun _ : Fin 2 => (1 : ℝ)) = φ := funext fun z =>
    congrArg φ (by ext i; simp)
  have h1 : ∀ _ : Fin 2, (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := fun _ => ⟨one_pos, le_rfl⟩
  constructor
  · simpa [e] using hφ.canTransfer_stretch h1 ha
  · simpa [e] using hφ.canTransfer_stretch ha h1

end IsCrossingWindow

end CurveDiagram

/-- Two windows with one centre differ near it by a smooth change of the parameters. -/
lemma IsPlanarWindow.exists_change (hφ : IsPlanarWindow S φ) (hχ : IsPlanarWindow S χ)
    (he : χ 0 = φ 0) :
    ∃ h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ∃ U ∈ 𝓝 0,
      h 0 = 0 ∧ IsOpen U ∧ ContDiffOn ℝ ∞ h U ∧ (∀ z ∈ U, χ z = φ (h z) ∧ h z ∈ modelSquare) ∧
      ∀ v, mfderiv (𝓡 2) (𝓡∂ 2) χ 0 v = mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (fderiv ℝ h 0 v) := by
  let h := Function.invFun φ ∘ χ
  have hh0 : h 0 = 0 := by
    simp only [h, Function.comp_apply]
    rw [he, Function.leftInverse_invFun hφ.2.1]
  have h0m : (0 : EuclideanSpace ℝ (Fin 2)) ∈ modelSquare := fun i => by simp
  set U := χ ⁻¹' (φ '' modelSquare)
  have hU : IsOpen U := (hφ.isOpenMap _ isOpen_modelSquare).preimage hχ.1.continuous
  have hU0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := ⟨0, h0m, he.symm⟩
  have hval : ∀ z ∈ U, χ z = φ (h z) ∧ h z ∈ modelSquare := by
    rintro z ⟨y, hy, e⟩
    have : h z = y := by
      simp only [h, Function.comp_apply, ← e]
      exact Function.leftInverse_invFun hφ.2.1 y
    rw [this]
    exact ⟨e.symm, hy⟩
  have hsm : ∀ z ∈ U, ContDiffAt ℝ ∞ h z := fun z hz => by
    have := hφ.contMDiffAt_invFun (h z)
    rw [← (hval z hz).1] at this
    exact contMDiffAt_iff_contDiffAt.1 (this.comp z (hχ.1 z))
  refine ⟨h, U, hU.mem_nhds hU0, hh0, hU, fun z hz => (hsm z hz).contDiffWithinAt, hval,
    fun v => ?_⟩
  have e : χ =ᶠ[𝓝 0] φ ∘ h :=
    eventually_of_mem (hU.mem_nhds hU0) fun z hz => (hval z hz).1
  rw [e.mfderiv_eq, mfderiv_comp (0 : EuclideanSpace ℝ (Fin 2))
    ((hφ.1 _).mdifferentiableAt (by simp))
    ((hsm 0 hU0).differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv, hh0]
  rfl

namespace CurveDiagram

variable {D : CurveDiagram S}

namespace IsCrossingWindow

/-- The axes of two windows at a crossing have the same directions at the centre. -/
lemma fderiv_mem_crossingShape (hφ : D.IsCrossingWindow φ) (hχ : D.IsCrossingWindow χ)
    {h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : U ∈ 𝓝 0) (h0 : h 0 = 0)
    (hd : DifferentiableAt ℝ h 0) (hval : ∀ z ∈ U, χ z = φ (h z) ∧ h z ∈ modelSquare) (i : Fin 2) :
    fderiv ℝ h 0 (EuclideanSpace.single i 1) ∈ crossingShape := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
  set v := fderiv ℝ h 0 e
  have hl : HasDerivAt (fun t : ℝ => h (t • e)) v 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e) (by simp)
  have hlim := hasDerivAt_iff_tendsto_slope.1 hl
  have hz : ∀ᶠ t : ℝ in 𝓝[≠] 0, slope (fun t : ℝ => h (t • e)) 0 t ∈ crossingShape := by
    have h1 : Tendsto (fun t : ℝ => t • e) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const e
    filter_upwards [h1.eventually_mem hU,
      h1.eventually_mem (isOpen_modelSquare.mem_nhds fun j => by simp)] with t ht ht'
    obtain ⟨hv, hm⟩ := hval _ ht
    have hc : h (t • e) 0 * h (t • e) 1 = 0 := by
      refine (hφ.mem_image_iff hm).1 (hv ▸ (hχ.mem_image_iff ht').2 ?_)
      fin_cases i <;> simp [e, crossingShape]
    show slope (fun t : ℝ => h (t • e)) 0 t 0 * slope (fun t : ℝ => h (t • e)) 0 t 1 = 0
    simp only [slope_def_module, zero_smul, h0, sub_zero, PiLp.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm, hc, mul_zero]
  have hcl : IsClosed crossingShape := isClosed_eq (by fun_prop) continuous_const
  exact hcl.mem_of_tendsto hlim hz

/-- Windows at one crossing with the same direction of the first axis. -/
theorem canTransfer_of_sameDirection (hφ : D.IsCrossingWindow φ) (hχ : D.IsCrossingWindow χ)
    (he : χ 0 = φ 0) {p : ℝ} (hp : 0 < p)
    (hdir : mfderiv (𝓡 2) (𝓡∂ 2) χ 0 (EuclideanSpace.single 0 1) =
      p • mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 0 1)) :
    D.CanTransfer φ χ := by
  obtain ⟨h, U, hU, h0, hUo, hh, hval, hdh⟩ := hφ.1.exists_change hχ.1 he
  have hd : DifferentiableAt ℝ h 0 := (hh.contDiffAt hU).differentiableAt (by simp)
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
  set L := fderiv ℝ h 0
  have hL0 : L (e 0) = p • e 0 := hφ.1.injective_mfderiv 0
    ((hdh _).symm.trans (hdir.trans (map_smul _ _ _).symm))
  have hLinj : Function.Injective L := fun x y exy => hχ.1.injective_mfderiv 0
    ((hdh x).trans ((congrArg _ exy).trans (hdh y).symm))
  set q := L (e 1) 1
  have hL1 : L (e 1) = q • e 1 := by
    rcases mul_eq_zero.1 (hφ.fderiv_mem_crossingShape hχ hU h0 hd hval 1) with z | z
    · exact plane_ext (by simpa [e] using z) (by simp [e, q])
    · refine absurd (hLinj (show L (e 1) = L ((L (e 1) 0 / p) • e 0) from ?_)) fun c => ?_
      · rw [map_smul, hL0, smul_smul, div_mul_cancel₀ _ hp.ne']
        exact plane_ext (by simp [e]) (by simp [e]; exact z)
      · simpa [e] using congrArg (fun v => v 1) c
  have hq : 0 < q := by
    have f1 := (hχ.1.2.2 0).2.2
    have e1 : mfderiv (𝓡 2) (𝓡∂ 2) χ 0 (EuclideanSpace.single 1 1) =
        q • mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 1 1) :=
      (hdh _).trans ((congrArg _ hL1).trans (map_smul _ _ _))
    rw [hdir, e1, he] at f1
    exact (mul_pos_iff_of_pos_left hp).1 ((((hφ.1.2.2 0).2.2).smul_smul_iff p q).1 f1)
  set l : Fin 2 → ℝ := ![p, q]
  have hl : ∀ i, 0 < l i := Fin.forall_fin_two.2 ⟨hp, hq⟩
  have hL : L = stretch l := ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => by
      have : ∀ i, L (e i) = stretch l (e i) := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · rw [hL0]; exact plane_ext (by simp [e, l]) (by simp [e])
        · rw [hL1]; exact plane_ext (by simp [e]) (by simp [e, l])
      simpa [e] using this i)
  set l' : Fin 2 → ℝ := fun i => (l i)⁻¹
  -- near the centre the change keeps each axis
  obtain ⟨c, hc, hcl⟩ : ∃ c > 0, ∀ i, c < l i :=
    ⟨min p q / 2, by positivity, fun i => by
      have := lt_min hp hq
      fin_cases i <;> simp [l] <;> linarith [min_le_left p q, min_le_right p q]⟩
  have hnear : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ∀ i, z i = 0 → h z i = 0 := by
    have hlo := hd.hasFDerivAt.isLittleO.bound hc
    filter_upwards [hlo, hU, isOpen_modelSquare.mem_nhds fun j => by simp] with z hz hzU hzm i hi
    simp only [h0, sub_zero] at hz
    rw [show fderiv ℝ h 0 = stretch l from hL] at hz
    obtain ⟨hv, hm⟩ := hval z hzU
    have hcross : h z i * h z (1 - i) = 0 := by
      have : h z 0 * h z 1 = 0 := by
        refine (hφ.mem_image_iff hm).1 (hv ▸ (hχ.mem_image_iff hzm).2 ?_)
        show z 0 * z 1 = 0
        fin_cases i
        · exact mul_eq_zero.2 (.inl hi)
        · exact mul_eq_zero.2 (.inr hi)
      fin_cases i
      · exact this
      · exact (mul_comm _ _).trans this
    rcases eq_or_ne (z (1 - i)) 0 with hj | hj
    · have : z = 0 := by ext m; fin_cases i <;> fin_cases m <;> simp_all
      simp [this, h0]
    refine (mul_eq_zero.1 hcross).resolve_right fun e0 => ?_
    have h1 : |h z (1 - i) - l (1 - i) * z (1 - i)| ≤ c * ‖z‖ :=
      (PiLp.norm_apply_le (h z - stretch l z) (1 - i)).trans hz
    have h2 : ‖z‖ = |z (1 - i)| := by
      rw [← Real.sqrt_sq (norm_nonneg z), norm_sq_plane, ← Real.sqrt_sq_eq_abs]
      fin_cases i <;> simp_all
    rw [e0, zero_sub, abs_neg, abs_mul, abs_of_pos (hl _), h2] at h1
    nlinarith [abs_pos.2 hj, hcl (1 - i)]
  -- the correction of the linear part
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y => h (stretch l' y) - y
  have hll : ∀ y, stretch l' (stretch l y) = y := fun y => by
    ext i; simp [l', (hl i).ne']
  have hll' : ∀ y, stretch l (stretch l' y) = y := fun y => by
    ext i; simp [l', (hl i).ne']
  have hlim : Tendsto (stretch l') (𝓝 0) (𝓝 0) := by
    simpa using (stretch l').continuous.tendsto 0
  obtain ⟨V, hV, hVo, hV0⟩ := _root_.eventually_nhds_iff.1
    (hlim.eventually (hnear.and hU : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      (∀ i, z i = 0 → h z i = 0) ∧ z ∈ U))
  have hg : ContDiffOn ℝ ∞ g V :=
    (hh.comp (stretch l').contDiff.contDiffOn fun y hy => (hV y hy).2).sub contDiffOn_id
  have hg0 : g 0 = 0 := by simp [g, h0]
  have hdg : fderiv ℝ g 0 = 0 := by
    have h1 : HasFDerivAt g (L.comp (stretch l') - ContinuousLinearMap.id ℝ _) 0 :=
      ((show HasFDerivAt h L (stretch l' 0) by rw [map_zero]; exact hd.hasFDerivAt).comp 0
        (stretch l').hasFDerivAt).sub (hasFDerivAt_id 0)
    rw [h1.fderiv, hL]
    ext1 y
    simp [hll']
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨7 / 10, 19 / 20, by norm_num, by norm_num⟩
  obtain ⟨M, hM⟩ := (β.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp) 
    |>.bounded_above_of_compact_support
    (β.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set η : ℝ := 1 / (2 * (M + 1))
  have hη : 0 < η := by positivity
  have hsmall : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), y ∈ V ∧ ‖fderiv ℝ g y‖ ≤ η := by
    have hc := ((hg.continuousOn_fderiv_of_isOpen hVo (by simp)).continuousAt
      (hVo.mem_nhds hV0)).norm.tendsto
    rw [hdg, norm_zero] at hc
    exact (eventually_mem_set.2 (hVo.mem_nhds hV0)).and (hc.eventually (ge_mem_nhds hη))
  obtain ⟨δ₁, hδ₁, hball⟩ := nhds_basis_closedBall.eventually_iff.1 hsmall
  set δ := min δ₁ 1
  have hδ : 0 < δ := lt_min hδ₁ one_pos
  have hδV : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ, y ∈ V ∧ ‖fderiv ℝ g y‖ ≤ η :=
    fun y hy => hball (closedBall_subset_closedBall (min_le_left _ _) hy)
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y => β (δ⁻¹ • y) • g y
  have hzero : ∀ y : EuclideanSpace ℝ (Fin 2), 19 / 20 * δ ≤ ‖y‖ → w y = 0 := fun y hy => by
    refine smul_eq_zero.2 (.inl (β.zero_of_le_dist ?_))
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ),
      ← div_eq_inv_mul, le_div_iff₀ hδ]
    exact hy
  have hout : ∀ y ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ, w =ᶠ[𝓝 y] fun _ => 0 :=
    fun y hy => eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy) fun x hx =>
      hzero x (by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
        linarith)
  have hw : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ
    · exact (β.contDiff.comp (contDiff_id.const_smul δ⁻¹)).contDiffAt.smul
        (hg.contDiffAt (hVo.mem_nhds (hδV y hy).1))
    · exact contDiffAt_const.congr_of_eventuallyEq (hout y hy)
  have hder : ∀ y, ‖fderiv ℝ w y‖ ≤ 1 / 2 := fun y => by
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ
    · have hgd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ, DifferentiableAt ℝ g x :=
        fun x hx => (hg.contDiffAt (hVo.mem_nhds (hδV x hx).1)).differentiableAt (by simp)
      have hgy : ‖g y‖ ≤ η * δ := by
        have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2))
          δ).norm_image_sub_le_of_norm_fderiv_le
          hgd (fun x hx => (hδV x hx).2) (mem_closedBall_self hδ.le) hy
        rw [hg0, sub_zero, sub_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) hη.le)
      have h1 : HasFDerivAt (fun y => β (δ⁻¹ • y)) ((fderiv ℝ β (δ⁻¹ • y)).comp
          (δ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) y :=
        ((β.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasFDerivAt.comp y
          ((hasFDerivAt_id y).const_smul δ⁻¹)
      rw [show fderiv ℝ w y = _ from (h1.fun_smul (hgd y hy).hasFDerivAt).fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs,
        abs_of_nonneg β.nonneg]
      have h2 : ‖(fderiv ℝ β (δ⁻¹ • y)).comp
          (δ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))‖ ≤ M * δ⁻¹ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hM _) ?_ (norm_nonneg _) hM0)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ)]
        exact mul_le_of_le_one_right (inv_nonneg.2 hδ.le) ContinuousLinearMap.norm_id_le
      refine (add_le_add (mul_le_mul β.le_one (hδV y hy).2 (norm_nonneg _) zero_le_one)
        (mul_le_mul h2 hgy (norm_nonneg _) (by positivity))).trans_eq ?_
      rw [show M * δ⁻¹ * (η * δ) = M * η * (δ⁻¹ * δ) by ring, inv_mul_cancel₀ hδ.ne']
      simp only [η]
      field_simp
      ring
    · rw [(hout y hy).fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
  have haxis : ∀ y i, y i = 0 → w y i = 0 := fun y i hi => by
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ
    · have := (hV y (hδV y hy).1).1 i (by simp [hi])
      simp [w, g, this, hi]
    · rw [(hout y hy).self_of_nhds]
      rfl
  set ρ := min 1 (δ / (p + q + 1))
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have hρδ : ρ * (p + q + 1) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hlpq : ∀ i, l i ≤ p + q := Fin.forall_fin_two.2
    ⟨by simp [l]; linarith, by simp [l]; linarith⟩
  have hr : ∀ _ : Fin 2, ρ ∈ Ioc (0 : ℝ) 1 := fun _ => ⟨hρ, min_le_left _ _⟩
  have ha : ∀ i, l i * ρ ∈ Ioc (0 : ℝ) 1 := fun i =>
    ⟨mul_pos (hl i) hρ, by nlinarith [hlpq i, min_le_right δ₁ 1, hl i]⟩
  refine ((hφ.canTransfer_shrink ha).1.trans (hφ.canTransfer_of_move (hφ.comp_stretch ha)
    (hχ.comp_stretch hr) hw (fun y hy => hzero y ?_) hder haxis fun z hz => ?_)).trans
    (hχ.canTransfer_shrink hr).2
  · rw [mem_closedBall_zero_iff, not_le] at hy
    nlinarith [min_le_right δ₁ 1]
  refine ⟨stretch (fun i => l i * ρ) z, rfl, ?_⟩
  set y := stretch (fun i => l i * ρ) z
  have hy : ‖y‖ ≤ 7 / 10 * δ := by
    refine ((stretch _).le_opNorm z).trans ?_
    refine (mul_le_mul (norm_stretch_le (ε := (p + q) * ρ) (by positivity) fun i => ?_)
      (mem_closedBall_zero_iff.1 hz) (norm_nonneg z) (by positivity)).trans (by nlinarith)
    rw [abs_of_pos (mul_pos (hl i) hρ)]
    exact mul_le_mul_of_nonneg_right (hlpq i) hρ.le
  have hyz : stretch l' y = stretch (fun _ => ρ) z := by
    ext i
    simp [y, l']
    field_simp [(hl i).ne']
  have hyV := hδV y (mem_closedBall_zero_iff.2 (by linarith))
  have hβ : β (δ⁻¹ • y) = 1 := β.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ),
      ← div_eq_inv_mul, div_le_iff₀ hδ]
    exact hy)
  have hwy : y + w y = h (stretch l' y) := by simp [w, g, hβ]
  show χ (stretch (fun _ => ρ) z) = φ (y + w y)
  rw [hwy, hyz]
  exact (hval _ (hyz ▸ (hV y hyV.1).2)).1

/-- A window turned by a quarter has the resolutions in the other order. -/
theorem isResolution_quarterTurn {DA DB : CurveDiagram S} (h : IsResolution φ D DA DB) :
    IsResolution (φ ∘ discSurface.quarterTurn) D DB DA ∧
      mfderiv (𝓡 2) (𝓡∂ 2) (φ ∘ discSurface.quarterTurn) 0 (EuclideanSpace.single 0 1) =
        mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 1 1) ∧
      mfderiv (𝓡 2) (𝓡∂ 2) (φ ∘ discSurface.quarterTurn) 0 (EuclideanSpace.single 1 1) =
        -mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 0 1) := by
  obtain ⟨-, hd⟩ := h.1.comp_quarterTurn
  have := hd 0
  rw [map_zero] at this
  exact ⟨h.comp_quarterTurn, this⟩

end IsCrossingWindow

/-- Resolutions in one window give resolutions in every window at the crossing, which are isotopic
to them in one of the two orders. -/
theorem IsResolution.exists_isResolution {DA DB : CurveDiagram S} (h : IsResolution φ D DA DB)
    (hχ : D.IsCrossingWindow χ) (he : χ 0 = φ 0) :
    ∃ EA EB, IsResolution χ D EA EB ∧
      (DA.IsIsotopic EA ∧ DB.IsIsotopic EB ∨ DA.IsIsotopic EB ∧ DB.IsIsotopic EA) := by
  obtain ⟨g, U, hU, g0, -, hg, hval, hdg⟩ := h.1.exists_change hχ.1 he
  have hd : DifferentiableAt ℝ g 0 := (hg.contDiffAt hU).differentiableAt (by simp)
  set v := fderiv ℝ g 0 (EuclideanSpace.single 0 1)
  have hv := h.isCrossingWindow.fderiv_mem_crossingShape hχ hU g0 hd hval 0
  have he0 : mfderiv (𝓡 2) (𝓡∂ 2) χ 0 (EuclideanSpace.single 0 1) =
      v 0 • mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 0 1) +
        v 1 • mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 1 1) := by
    have hsplit : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
        v 1 • EuclideanSpace.single 1 (1 : ℝ) :=
      plane_ext (by simp) (by simp)
    refine (hdg _).trans ((congrArg _ hsplit).trans ?_)
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
  have hne : v ≠ 0 := fun e => by
    have h0 := hχ.1.injective_mfderiv 0 ((hdg _).trans
      ((congrArg _ e).trans ((map_zero _).trans (map_zero _).symm)))
    have h00 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h0
    exact one_ne_zero ((by simp : (1 : ℝ) = EuclideanSpace.single 0 (1 : ℝ) 0).trans h00)
  -- the four turns of the window
  obtain ⟨h1, a1, b1⟩ := IsCrossingWindow.isResolution_quarterTurn h
  obtain ⟨h2, a2, b2⟩ := IsCrossingWindow.isResolution_quarterTurn h1
  obtain ⟨h3, a3, -⟩ := IsCrossingWindow.isResolution_quarterTurn h2
  have hz : ∀ k : EuclideanSpace ℝ (Fin 2) → S.carrier, (k ∘ discSurface.quarterTurn) 0 = k 0 :=
    fun k => by simp
  rcases mul_eq_zero.1 hv with z | z
  · rw [show v 0 = 0 from z, zero_smul, zero_add] at he0
    rcases lt_or_gt_of_ne (fun e => hne (plane_ext z e) : v 1 ≠ 0) with hp | hp
    · obtain ⟨EA, EB, hE, hA, hB⟩ := h3.isCrossingWindow.canTransfer_of_sameDirection hχ
        (by rw [hz, hz, hz]; exact he) (neg_pos.2 hp) (he0.trans ((neg_smul_neg _ _).symm.trans
          (congrArg (-v 1 • ·) (a3.trans (b2.trans (congrArg Neg.neg a1))).symm))) _ _ h3
      exact ⟨EA, EB, hE, .inr ⟨hB, hA⟩⟩
    · obtain ⟨EA, EB, hE, hA, hB⟩ := h1.isCrossingWindow.canTransfer_of_sameDirection hχ
        (by rw [hz]; exact he) hp (by rw [a1]; exact he0) _ _ h1
      exact ⟨EA, EB, hE, .inr ⟨hB, hA⟩⟩
  · rw [show v 1 = 0 from z, zero_smul, add_zero] at he0
    rcases lt_or_gt_of_ne (fun e => hne (plane_ext e z) : v 0 ≠ 0) with hp | hp
    · obtain ⟨EA, EB, hE, hA, hB⟩ := h2.isCrossingWindow.canTransfer_of_sameDirection hχ
        (by rw [hz, hz]; exact he) (neg_pos.2 hp) (he0.trans ((neg_smul_neg _ _).symm.trans
          (congrArg (-v 0 • ·) (a2.trans b1).symm))) _ _ h2
      exact ⟨EA, EB, hE, .inl ⟨hA, hB⟩⟩
    · obtain ⟨EA, EB, hE, hA, hB⟩ := h.isCrossingWindow.canTransfer_of_sameDirection hχ he hp
        he0 _ _ h
      exact ⟨EA, EB, hE, .inl ⟨hA, hB⟩⟩

/-- Two resolutions of one crossing are isotopic, possibly in the other order. -/
theorem IsResolution.isIsotopic_or_swap {DA DB EA EB : CurveDiagram S}
    (h : IsResolution φ D DA DB) (h' : IsResolution χ D EA EB) (he : φ 0 = χ 0) :
    DA.IsIsotopic EA ∧ DB.IsIsotopic EB ∨ DA.IsIsotopic EB ∧ DB.IsIsotopic EA := by
  obtain ⟨FA, FB, hF, hor⟩ := h.exists_isResolution h'.isCrossingWindow he.symm
  obtain ⟨hA, hB⟩ := hF.isIsotopic h'
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨.trans _ _ _ h1 hA, .trans _ _ _ h2 hB⟩
  · exact .inr ⟨.trans _ _ _ h1 hB, .trans _ _ _ h2 hA⟩

/-- If each crossing has some window with resolutions, then every crossing window has them. -/
theorem IsCrossingWindow.exists_isResolution
    (hres : ∀ x ∈ D.crossingPoints, ∃ χ DA DB, IsResolution χ D DA DB ∧ χ 0 = x)
    (hφ : D.IsCrossingWindow φ) : ∃ DA DB, IsResolution φ D DA DB := by
  obtain ⟨χ, DA, DB, h, he⟩ := hres _ hφ.mem_crossingPoints
  obtain ⟨EA, EB, hE, -⟩ := h.exists_isResolution hφ he.symm
  exact ⟨EA, EB, hE⟩

end CurveDiagram

end Canon.MarkedSurface

end
