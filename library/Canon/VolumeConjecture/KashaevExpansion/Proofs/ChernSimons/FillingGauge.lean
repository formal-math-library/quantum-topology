/-
A gauge of a compact manifold pulled back to the complement of a tube.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.PullbackIntegral
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.TubeGauge

/-!
# The pulled back gauge of a filling

Let `D` be an equivariant map from the universal cover of a cusped manifold to that of a compact
one, whose image is everything off the translates of a compact set `C` and which carries the ends
high in the cusp near those translates. A gauge of the compact manifold with values in one coset
near `C` pulls back to a map that is triangular high in the cusp, with a logarithm of its corner
whose periods vanish on the kernel, and with the same integral.

## Main results

* `VolumeConjecture.Expansion.exists_separating_translate`
* `VolumeConjecture.Expansion.exists_filledGauge`
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Matrix
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- A connected set inside the translates of an open set met only by the powers of `A` among its
translates lies in one of them. -/
theorem exists_separating_translate {A : S.Γ} {W : Set UpperHalfSpace} (hW : IsOpen W)
    (hinv : ∀ δ ∈ Subgroup.zpowers A, ∀ q ∈ W, δ • q ∈ W)
    (hsep : ∀ δ : S.Γ, ∀ q ∈ W, δ • q ∈ W → δ ∈ Subgroup.zpowers A) {B : Set UpperHalfSpace}
    (hB : IsPreconnected B) (hne : B.Nonempty) (hsub : ∀ q ∈ B, ∃ γ : S.Γ, γ • q ∈ W) :
    ∃ γ : S.Γ, ∀ q ∈ B, γ • q ∈ W := by
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨γ, hγ⟩ := hsub q₀ hq₀
  refine ⟨γ, fun q hq => ?_⟩
  let V : Set UpperHalfSpace := ⋃ δ ∈ {δ : S.Γ | δ * γ⁻¹ ∉ Subgroup.zpowers A},
    (fun q => δ • q) ⁻¹' W
  have hV : IsOpen V := isOpen_biUnion fun δ _ => hW.preimage δ.1.continuous
  have hdis : Disjoint ((fun q => γ • q) ⁻¹' W) V := by
    rw [Set.disjoint_left]
    intro q hqW hqV
    obtain ⟨δ, hδ, hδq⟩ := mem_iUnion₂.1 hqV
    exact hδ (hsep (δ * γ⁻¹) _ hqW (by rwa [mul_smul, inv_smul_smul]))
  refine hB.subset_left_of_subset_union (hW.preimage γ.1.continuous) hV hdis (fun z hz => ?_)
    ⟨q₀, hq₀, hγ⟩ hq
  obtain ⟨δ, hδ⟩ := hsub z hz
  by_cases hmem : δ * γ⁻¹ ∈ Subgroup.zpowers A
  · left
    have h := hinv _ (Subgroup.inv_mem _ hmem) _ hδ
    rwa [← mul_smul, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right] at h
  · exact Or.inr (mem_iUnion₂.2 ⟨δ, hmem, hδ⟩)

/-- The eigenline of a matrix that is not central is kept by the matrices that commute with it. -/
theorem exists_eigen_of_commute {M N : SL(2, ℂ)} (hN : moebius N ≠ 1) (hMN : M * N = N * M)
    (h : SL(2, ℂ)) {b : ℂ}
    (hb : (N : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![(h 0 0 : ℂ), h 1 0] =
      b • ![(h 0 0 : ℂ), h 1 0]) :
    ∃ a : ℂ, a ≠ 0 ∧ (M : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![(h 0 0 : ℂ), h 1 0] =
      a • ![(h 0 0 : ℂ), h 1 0] := by
  set P := h⁻¹ * N * h with hP
  set Q := h⁻¹ * M * h with hQ
  have hfirst : ∀ (R : SL(2, ℂ)) (c : ℂ),
      (R : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![(h 0 0 : ℂ), h 1 0] = c • ![(h 0 0 : ℂ), h 1 0] ↔
        (((h⁻¹ * R * h : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
          ((h⁻¹ * R * h : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = c) := fun R c => by
    have hd : (h 0 0 : ℂ) * h 1 1 - h 0 1 * h 1 0 = 1 := (det_fin_two _).symm.trans h.det_coe
    show _ ↔ ((h : Matrix (Fin 2) (Fin 2) ℂ).adjugate * (R : Matrix (Fin 2) (Fin 2) ℂ) *
      (h : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = 0 ∧ ((h : Matrix (Fin 2) (Fin 2) ℂ).adjugate *
      (R : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = c
    simp only [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, funext_iff, Fin.forall_fin_two,
      mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    simp
    constructor
    · rintro ⟨h0, h1⟩
      constructor
      · linear_combination (-(h 1 0 : ℂ)) * h0 + (h 0 0 : ℂ) * h1
      · linear_combination (h 1 1 : ℂ) * h0 - (h 0 1 : ℂ) * h1 + c * hd
    · rintro ⟨h0, h1⟩
      constructor
      · linear_combination (h 0 1 : ℂ) * h0 + (h 0 0 : ℂ) * h1 +
          (-(R 0 0 : ℂ) * h 0 0 - R 0 1 * h 1 0) * hd
      · linear_combination (h 1 1 : ℂ) * h0 + (h 1 0 : ℂ) * h1 +
          (-(R 1 0 : ℂ) * h 0 0 - R 1 1 * h 1 0) * hd
  obtain ⟨hP10, -⟩ := (hfirst N b).1 hb
  rw [← hP] at hP10
  have hPQ : Q * P = P * Q := by
    have e : ∀ A B : SL(2, ℂ), h⁻¹ * A * h * (h⁻¹ * B * h) = h⁻¹ * (A * B) * h := fun A B => by
      group
    rw [hP, hQ, e, e, hMN]
  have hcomm := congrArg (fun R : SL(2, ℂ) => (R : Matrix (Fin 2) (Fin 2) ℂ)) hPQ
  have e10 := congrFun (congrFun hcomm 1) 0
  have e00 := congrFun (congrFun hcomm 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, hP10] at e10 e00
  have hQ10 : (Q : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    by_contra hne
    have h1 : (P : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (P : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
      mul_right_cancel₀ hne (by linear_combination -e10)
    have h2 : (P : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hne
      linear_combination -e00
    refine hN ?_
    have hd := P.det_coe
    rw [det_fin_two, h1, h2, zero_mul, sub_zero] at hd
    have : P = 1 ∨ P = -1 := by
      rcases mul_self_eq_one_iff.1 hd with e | e
      · refine Or.inl (Subtype.ext (Matrix.ext fun i j => ?_))
        fin_cases i <;> fin_cases j <;> simp [e, h1, h2, hP10]
      · refine Or.inr (Subtype.ext (Matrix.ext fun i j => ?_))
        fin_cases i <;> fin_cases j <;> simp [e, h1, h2, hP10]
    have e : N = h * P * h⁻¹ := by rw [hP]; group
    rcases this with h' | h' <;> rw [e, h']
    · simp
    · exact (moebius_eq_one_iff _).2 (Or.inr (by simp))
  refine ⟨(Q : Matrix (Fin 2) (Fin 2) ℂ) 0 0, fun h0 => ?_, (hfirst M _).2 ⟨hQ10, rfl⟩⟩
  have hd := Q.det_coe
  rw [det_fin_two, h0, hQ10, zero_mul, mul_zero, sub_zero] at hd
  exact zero_ne_one hd

variable {L : S.Γ →* SL(2, ℂ)} {Γ₀ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  {ρ : Γ₀ →* S.Γ} {D : UpperHalfSpace → UpperHalfSpace}

/-- **The pulled back gauge**: triangular high in the cusp in the coordinate of an eigenline `h` of
the image of a translation `m`, with periods of the logarithm of its corner on the translations
`m`, `m'` that vanish on the kernel, and with the integral of a gauge of the compact manifold. -/
theorem exists_filledGauge [CompactSpace X] [Countable Γ₀] (hL : ∀ γ, moebius (L γ) = γ)
    (hor : ∀ γ ∈ Γ₀, ∃ a, moebius a = γ) (hD : ContDiffOn ℝ ∞ (mapCoords D) {y | 0 < y.2})
    (hdet : ∀ y : ℂ × ℝ, 0 < y.2 → 0 < (fderiv ℝ (mapCoords D) y).det)
    (hDe : ∀ (x : Γ₀) p, D (x • p) = ρ x • D p)
    (hDsep : ∀ p q (γ : S.Γ), γ • D p = D q → ∃ x : Γ₀, x • p = q)
    {C : Set UpperHalfSpace} (hC : IsCompact C) {A : S.Γ}
    (hsep : ∀ δ : S.Γ, ∀ q ∈ C, δ • q ∈ C → δ ∈ Subgroup.zpowers A)
    (hcov : ∀ q, (∀ (γ : S.Γ) p, γ • D p ≠ q) → ∃ γ : S.Γ, γ • q ∈ C)
    (hend : ∀ O, IsOpen O → C ⊆ O →
      ∃ T : ℝ, ∀ p : UpperHalfSpace, T < p.t → ∃ γ : S.Γ, γ • D p ∈ O)
    {m m' : Γ₀} {w w' : ℂ} (hm : ∀ p, m • p = translation w p)
    (hm' : ∀ p, m' • p = translation w' p) (hm1 : ρ m ≠ 1) {h : SL(2, ℂ)} {b : ℂ}
    (hb : (L (ρ m) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![(h 0 0 : ℂ), h 1 0] =
      b • ![(h 0 0 : ℂ), h 1 0])
    {F₀ : Set UpperHalfSpace} (hm₀ : MeasurableSet F₀) (hF₀ : ∀ p, ∃! x : Γ₀, x • p ∈ F₀) :
    ∃ (g : UpperHalfSpace → SL(2, ℂ)) (T : ℝ) (l : ℂ × ℝ → ℂ) (U W : ℂ),
      S.IsGauge g ∧ (∀ (γ : S.Γ) p, g (γ • p) = L γ * g p) ∧
      ContDiffOn ℝ ∞ (gaugeEntries fun p => g (D p)) {y | 0 < y.2} ∧
      0 < T ∧ ContDiffOn ℝ ∞ l {y | T < y.2} ∧
      (∀ p : UpperHalfSpace, T < p.t →
        ((h⁻¹ * g (D p) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
          ((h⁻¹ * g (D p) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
            Complex.exp (l (coords p))) ∧
      (∀ y : ℂ × ℝ, T < y.2 → l (y.1 + w, y.2) = l y + U ∧ l (y.1 + w', y.2) = l y + W) ∧
      Complex.exp U = b ∧
      (∀ i j : ℤ, ρ (m ^ i * m' ^ j) = 1 → (i : ℂ) * U + j * W = 0) ∧
      ∀ F F' : Set UpperHalfSpace, IsFundamentalDomain Γ₀ F → IsFundamentalDomain S.Γ F' →
        chernSimonsIntegral (fun p => g (D p)) F = chernSimonsIntegral g F' := by
  have hDc : Continuous D := by
    rw [isOpenEmbedding_coords.isInducing.continuous_iff]
    exact (hD.continuousOn.comp_continuous continuous_coords fun p => p.t_pos).congr fun p =>
      mapCoords_coords D p
  have htrans : ∀ (c : ℂ) (p : UpperHalfSpace), (translation c p).t = p.t := translation_apply_t
  obtain ⟨ε, hε, hεsep⟩ := exists_separated_nhd hC hsep
  -- the translate of `C` at the end
  obtain ⟨T₀, hT₀⟩ := hend _ (isOpen_thickening (δ := ε) (E := C))
    (self_subset_thickening hε C)
  have hT₁ : (0 : ℝ) < max T₀ 1 := lt_max_of_lt_right one_pos
  have hB : IsPreconnected (D '' {p : UpperHalfSpace | max T₀ 1 < p.t}) := by
    refine IsPreconnected.image ?_ D hDc.continuousOn
    simpa using isPreconnected_image_smul_setOf_lt_t (1 : SL(2, ℂ)) hT₁.le
  have hne : (D '' {p : UpperHalfSpace | max T₀ 1 < p.t}).Nonempty :=
    ⟨_, UpperHalfSpace.mk 0 (max T₀ 1 + 1) (by linarith), show max T₀ 1 < max T₀ 1 + 1 by linarith,
      rfl⟩
  obtain ⟨W₀, hW₀o, hthick, hW₀inv, hW₀sep, -⟩ :=
    exists_invariant_separated (A := A) (isOpen_thickening (δ := ε) (E := C)) fun δ q hq hq' =>
      hεsep δ q (thickening_subset_cthickening ε C hq) (thickening_subset_cthickening ε C hq')
  obtain ⟨γ₀, hγ₀⟩ := exists_separating_translate hW₀o hW₀inv hW₀sep hB hne (by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨γ, hγ⟩ := hT₀ p ((le_max_left _ _).trans_lt hp)
    exact ⟨γ, hthick hγ⟩)
  -- translations act on it by powers of the element
  have hpow : ∀ (x : Γ₀) (c : ℂ), (∀ p, x • p = translation c p) →
      γ₀ * ρ x * γ₀⁻¹ ∈ Subgroup.zpowers A := by
    intro x c hx
    obtain ⟨_, p, hp, rfl⟩ := hne
    refine hW₀sep _ (γ₀ • D p) (hγ₀ _ ⟨p, hp, rfl⟩) ?_
    rw [mul_smul, inv_smul_smul, mul_smul, ← hDe, hx]
    exact hγ₀ _ ⟨_, show max T₀ 1 < (translation c p).t by rw [htrans]; exact hp, rfl⟩
  set A' : S.Γ := γ₀⁻¹ * A * γ₀ with hA'
  have hconj : ∀ (δ : S.Γ), γ₀ * δ * γ₀⁻¹ ∈ Subgroup.zpowers A → δ ∈ Subgroup.zpowers A' := by
    intro δ hδ
    obtain ⟨k, hk⟩ := hδ
    refine ⟨k, ?_⟩
    have e : A' ^ k = γ₀⁻¹ * A ^ k * γ₀ := by
      have h' := conj_zpow (a := γ₀⁻¹) (b := A) (i := k)
      rwa [inv_inv] at h'
    show A' ^ k = δ
    rw [e, show A ^ k = _ from hk]
    group
  obtain ⟨k, hk⟩ := hconj _ (hpow m w hm)
  obtain ⟨k', hk'⟩ := hconj _ (hpow m' w' hm')
  simp only at hk hk'
  have hA1 : A' ≠ 1 := fun e => hm1 (by rw [← hk, e, _root_.one_zpow])
  have hcommA : L A' * L (ρ m) = L (ρ m) * L A' := by
    rw [← map_mul, ← map_mul, ← hk, ← _root_.zpow_one_add, ← _root_.zpow_add_one, add_comm]
  obtain ⟨a, ha, haeig⟩ := exists_eigen_of_commute (M := L A') (N := L (ρ m))
    (by rw [hL]; exact fun e => hm1 (Subtype.ext e)) hcommA h hb
  -- the tube gauge
  set C' : Set UpperHalfSpace := (fun q => γ₀⁻¹ • q) '' C with hC'
  have hC'c : IsCompact C' := hC.image (γ₀⁻¹ : S.Γ).1.continuous
  have hC'sep : ∀ δ : S.Γ, ∀ q ∈ C', δ • q ∈ C' → δ ∈ Subgroup.zpowers A' := by
    rintro δ _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
    refine hconj δ (hsep _ q hq ?_)
    rw [mul_smul, mul_smul, ← show γ₀⁻¹ • q' = δ • γ₀⁻¹ • q from he, smul_inv_smul]
    exact hq'
  have hC'ne : C'.Nonempty := by
    obtain ⟨_, p, hp, rfl⟩ := hne
    obtain ⟨γ, hγ⟩ := hT₀ p ((le_max_left _ _).trans_lt hp)
    exact (thickening_nonempty_iff.1 ⟨_, hγ⟩).2.image _
  obtain ⟨g, W, κ, l, hg, hge, hW, hCW, hWinv, hWsep, hl, hlW, hgW⟩ :=
    exists_tubeGauge hL hC'c hC'ne hC'sep ha haeig
  set W₁ : Set UpperHalfSpace := W ∩ (fun q => γ₀ • q) ⁻¹' W₀ with hW₁
  have hW₁o : IsOpen W₁ := hW.inter (hW₀o.preimage γ₀.1.continuous)
  have hW₁C : C' ⊆ W₁ := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨hCW ⟨q, hq, rfl⟩, ?_⟩
    rw [mem_preimage, smul_inv_smul]
    exact hthick (self_subset_thickening hε C hq)
  obtain ⟨T₂, hT₂⟩ := hend ((fun q => γ₀⁻¹ • q) ⁻¹' W₁) (hW₁o.preimage (γ₀⁻¹ : S.Γ).1.continuous)
    fun q hq => hW₁C ⟨q, hq, rfl⟩
  set T := max (max T₀ 1) T₂ with hT
  have hmem : ∀ p : UpperHalfSpace, T < p.t → D p ∈ W := fun p hp => by
    obtain ⟨γ, hγ⟩ := hT₂ p ((le_max_right _ _).trans_lt hp)
    obtain ⟨hγW, hγW₀⟩ := hγ
    rw [mem_preimage, smul_inv_smul] at hγW₀
    have h1 := hγ₀ _ ⟨p, (le_max_left _ _).trans_lt hp, rfl⟩
    have h2 := hW₀sep (γ * γ₀⁻¹) (γ₀ • D p) h1 (by rwa [mul_smul, inv_smul_smul])
    have h3 := hWinv _ (Subgroup.inv_mem _ (hconj (γ₀⁻¹ * γ) (by simpa [mul_assoc] using h2))) _ hγW
    rw [← mul_smul, ← mul_smul] at h3
    rwa [show (γ₀⁻¹ * γ)⁻¹ * γ₀⁻¹ * γ = 1 by group, one_smul] at h3
  have hshift : ∀ (n : ℤ) (q : UpperHalfSpace), q ∈ W →
      l (coords (A' ^ n • q)) = l (coords q) + n * κ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro q hq
      rw [_root_.zpow_add_one, mul_smul, ih _ (hWinv _ (Subgroup.mem_zpowers A') q hq), hlW q hq]
      push_cast
      ring
    | pred i ih =>
      intro q hq
      have hq' := hWinv _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers A')) q hq
      have e := hlW _ hq'
      rw [smul_inv_smul] at e
      rw [_root_.zpow_sub_one, mul_smul, ih _ hq', e]
      push_cast
      ring
  set l₀ : ℂ × ℝ → ℂ := fun y => l (mapCoords D y) with hl₀
  have hper : ∀ (x : Γ₀) (c : ℂ) (n : ℤ), (∀ p, x • p = translation c p) → A' ^ n = ρ x →
      ∀ p : UpperHalfSpace, T < p.t →
        l₀ (coords (translation c p)) = l₀ (coords p) + n * κ := by
    intro x c n hx hn p hp
    rw [hl₀]
    simp only
    rw [mapCoords_coords, mapCoords_coords, ← hx, hDe, ← hn, hshift n _ (hmem p hp)]
  refine ⟨g, T, l₀, k * κ, k' * κ, hg, hge,
    contDiffOn_gaugeEntries_comp hg.1 hD, hT₁.trans_le (le_max_left _ _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hy0 : 0 < y.2 := (hT₁.trans_le (le_max_left _ _)).trans hy
    obtain ⟨p, rfl⟩ : y ∈ range coords := by rwa [range_coords]
    have h1 := hl (D p) (hmem p hy)
    rw [← mapCoords_coords] at h1
    exact (h1.comp _ (hD.contDiffAt (isOpen_upperHalf.mem_nhds hy0))).contDiffWithinAt
  · intro p hp
    rw [hl₀]
    simp only
    rw [mapCoords_coords]
    exact hgW (D p) (hmem p hp)
  · intro y hy
    have hy0 : 0 < y.2 := (hT₁.trans_le (le_max_left _ _)).trans hy
    obtain ⟨p, rfl⟩ : y ∈ range coords := by rwa [range_coords]
    have hco : ∀ c : ℂ, coords (translation c p) = ((coords p).1 + c, (coords p).2) := fun c =>
      Prod.ext (translation_apply_z c p) (translation_apply_t c p)
    rw [← hco, ← hco]
    exact ⟨hper m w k hm hk p hy, hper m' w' k' hm' hk' p hy⟩
  · obtain ⟨p, hp⟩ : ∃ p : UpperHalfSpace, T < p.t :=
      ⟨UpperHalfSpace.mk 0 (T + 1) (by linarith [hT₁.trans_le (le_max_left (max T₀ 1) T₂)]),
        show T < T + 1 by linarith⟩
    set ξ : Fin 2 → ℂ := ![(h 0 0 : ℂ), h 1 0] with hξ
    have hd : (h 0 0 : ℂ) * h 1 1 - h 0 1 * h 1 0 = 1 := (det_fin_two _).symm.trans h.det_coe
    have hcol : ∀ q ∈ W, (g q : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] =
        Complex.exp (l (coords q)) • ξ := fun q hq => by
      obtain ⟨e1, e2⟩ := hgW q hq
      rw [show g q = h * (h⁻¹ * g q) by group, coe_mul_mulVec]
      generalize hR : h⁻¹ * g q = R at e1 e2 ⊢
      ext i
      fin_cases i <;> simp [ξ, mulVec, dotProduct, Fin.sum_univ_two, e1, e2] <;> ring
    have hmp : D (translation w p) ∈ W := hmem _ (by rwa [translation_apply_t])
    have e3 := hper m w k hm hk p hp
    rw [hl₀] at e3
    simp only [mapCoords_coords] at e3
    have e1 := hcol _ hmp
    rw [← hm, hDe, hge, coe_mul_mulVec, hcol _ (hmem p hp), mulVec_smul, hb, ← hDe, hm, e3,
      Complex.exp_add, smul_smul] at e1
    have hξ0 : ξ ≠ 0 := cuspColumn_ne_zero h
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (smul_left_injective ℂ hξ0 e1).symm
  · intro i j hij
    rw [map_mul, map_zpow, map_zpow, ← hk, ← hk', ← _root_.zpow_mul, ← _root_.zpow_mul,
      ← _root_.zpow_add] at hij
    have hinj : Function.Injective fun n : ℤ => A' ^ n := injective_zpow_iff_not_isOfFinOrder.2
      fun hfin => hA1 (Subtype.ext (eq_one_of_isOfFinOrder_of_forall_fixed_eq_one
        (fun γ hγ => MonoidHom.mem_range.2 ⟨L ⟨γ, hγ⟩, hL _⟩) S.free A'.2
        (S.Γ.subtype.isOfFinOrder hfin)))
    have h0 : k * i + k' * j = 0 := hinj (hij.trans (_root_.zpow_zero A').symm)
    have h0' : (k : ℂ) * i + k' * j = 0 := by exact_mod_cast h0
    linear_combination κ * h0'
  · intro F F' hF hF'
    refine chernSimonsIntegral_comp hg hor (hD.of_le (WithTop.coe_le_coe.2 le_top)) hdet hDe hDsep
      (fun q hq => ?_) hm₀ hF₀ hF hF'
    obtain ⟨γ, hγ⟩ := hcov q hq
    have hmemW : (γ₀⁻¹ * γ) • q ∈ W := hCW ⟨γ • q, hγ, by rw [mul_smul]⟩
    rw [← hyperbolicDensity_chernSimonsDensity_smul hg (γ₀⁻¹ * γ)]
    have h0 : chernSimonsDensity g (coords ((γ₀⁻¹ * γ) • q)) = 0 := by
      refine chernSimonsDensity_eq_zero_of_coset ((γ₀⁻¹ * γ) • q).t_pos
        ((hg.1.contDiffAt (isOpen_upperHalf.mem_nhds ((γ₀⁻¹ * γ) • q).t_pos)).differentiableAt
          (by simp)) ((h⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) h⁻¹.det_coe ?_
      rw [← map_coords_nhds, eventually_map]
      filter_upwards [hW.mem_nhds hmemW] with z hz
      have e := (hgW z hz).1
      simp only [gaugeEntries_coords]
      exact e
    simp [hyperbolicDensity, h0]

end VolumeConjecture.Expansion

end
