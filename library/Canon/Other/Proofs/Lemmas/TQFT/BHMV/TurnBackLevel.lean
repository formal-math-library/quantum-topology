import Canon.Other.Proofs.Lemmas.Analysis.SlitPolar
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.ProductTurn
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscChangeValue
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscTriangular
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SlitRegion

/-!
# A turn back leaves a level with two strands fewer

If a flat link joins, inside the disc of a region seen as a plane with two punctures, two adjacent
rays of one end, a cap over a cup may be put across these rays in a band at that end without
changing the pairing of the rim, hence without changing the class up to powers of the loop value.
The new link has a level of the band where the two rays are missing.

## Main results

* `Canon.exists_endWindow`
* `Canon.IsSlitWindow.exists_level_of_turn_back`
-/

noncomputable section

open Set Function Filter Topology Complex Module
open scoped Manifold ContDiff Real

namespace Canon

open Skein (thickeningOrientation liftPoint)
open Skein.Encircling (rowLines)
open Skein.BoxAlgebra (square exists_squeeze exists_turn_of_support_eq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {ψ : ℂ → F}

omit [T2Space F] in
/-- Reparametrised polar coordinates at an end, or those with the depth reversed, carry a window
of the thickened surface over the chart. -/
theorem exists_endWindow (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (hψ : ∀ z, z ≠ -1 → z ≠ 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ ψ z)
    (hinj : InjOn ψ {-1, 1}ᶜ) (l : Fin 3) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hf' : ∀ x, 0 < deriv f x) (hg' : ∀ y, 0 < deriv g y)
    (hfr : ∀ x, |f x| < 1 / 8) (hgr : ∀ y, g y ∈ Ioc 0 (1 / 200)) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧
      ∃ V : FibreWindow I (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F),
        V.base = (fun z : ℝ × ℝ => ψ (slitEnd l (g (κ * z.2)) (f z.1))) ∧
          V.space = productChart V.base := by
  set φ : ℝ × ℝ → F := fun z => ψ (slitEnd l (g z.2) (f z.1))
  have hmem : ∀ z : ℝ × ℝ, slitEnd l (g z.2) (f z.1) ∈ ({-1, 1}ᶜ : Set ℂ) := fun z =>
    doubleSlitPlane_subset_compl (slitEnd_mem l (hfr _).le (hgr _).1 (hgr _).2)
  have hloc : ∀ z : ℝ × ℝ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ ψ (slitEnd l (g z.2) (f z.1)) :=
    fun z => hψ _ (fun e => hmem z (Or.inl e)) fun e => hmem z (Or.inr e)
  have hsl := contDiff_slitEnd_comp l hf hg fun y => (hgr y).1
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ := fun z =>
    (hloc z).contMDiffAt.comp z (hsl.contMDiff z)
  have hd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ z) := fun z => by
    rw [show φ = ψ ∘ fun z : ℝ × ℝ => slitEnd l (g z.2) (f z.1) from rfl,
      mfderiv_comp z ((hloc z).mdifferentiableAt (by simp))
        (hsl.contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv]
    exact ((hloc z).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (injective_fderiv_slitEnd_comp l hf hg (fun y => (hgr y).1) (fun x => (hf' x).ne')
        (fun y => (hg' y).ne') z)
  have hi : Injective φ := fun z w e => by
    obtain ⟨-, hr, m, hm⟩ := eq_of_slitEnd_eq (hgr _).1 (hgr _).2 (hgr _).1 (hgr _).2
      (hinj (hmem z) (hmem w) e)
    have hm0 : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [abs_lt.1 (hfr z.1), abs_lt.1 (hfr w.1)]
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm0)
    exact Prod.ext ((strictMono_of_deriv_pos hf').injective (by simpa using hm.symm))
      ((strictMono_of_deriv_pos hg').injective hr)
  rcases preservesOrientationAt_productChart_or hφ hd hE o with h0 | h0
  · obtain ⟨V, hb, hs⟩ := exists_fibreWindow_productChart hφ hd hE o h0 contDiff_id
      (hi.comp injective_id) (fun z => by simp [fderiv_id, injective_id]) (by simp)
    exact ⟨1, Or.inl rfl, V, hb.trans (by funext z; simp [φ]), hs.trans (by rw [hb])⟩
  · have hφm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (φ ∘ planeMirror) :=
      hφ.comp planeMirror.contDiff.contMDiff
    have hdm : ∀ z, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (φ ∘ planeMirror) z) := fun z => by
      rw [mfderiv_comp z (hφ.mdifferentiableAt (by simp))
        (planeMirror.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv,
        planeMirror.fderiv]
      exact (hd _).comp planeMirror.injective
    obtain ⟨V, hb, hs⟩ := exists_fibreWindow_productChart hφm hdm hE o h0
      (P := fun z => -z) contDiff_neg
      ((hi.comp planeMirror.injective).comp neg_injective)
      (fun z => by
        rw [fderiv_fun_neg, fderiv_fun_id]
        exact fun a b e => by simpa using e)
      (by rw [fderiv_fun_neg, fderiv_fun_id]; simp)
    exact ⟨-1, Or.inr rfl, V, hb.trans (by funext z; simp [φ]), hs.trans (by rw [hb])⟩

/-- An increasing chart of a neighbourhood of an interval without other given points. -/
private lemma exists_pairChart {n : ℕ} {a : Fin n → ℝ} (ha : ∀ k, |a k| < 1 / 8) {j j' : Fin n}
    (hlt : a j < a j') (hgap : ∀ k, a k ∉ Ioo (a j) (a j')) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ (∀ x, |f x| < 1 / 8) ∧
      f (-(1 / 32)) = a j ∧ f 0 = a j' ∧
      ∀ k x, f x = a k → a k = a j ∨ a k = a j' := by
  set U : Set ℝ := Ioo (-(1 / 8)) (1 / 8) \ (range a \ {a j, a j'})
  have hU : IsOpen U := isOpen_Ioo.sdiff ((finite_range a).sdiff).isClosed
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU (a j)
    ⟨abs_lt.1 (ha j), fun h => h.2 (Or.inl rfl)⟩
  obtain ⟨δ', hδ', hδ'U⟩ := Metric.isOpen_iff.1 hU (a j')
    ⟨abs_lt.1 (ha j'), fun h => h.2 (Or.inr rfl)⟩
  have hsub : Ioo (a j - δ) (a j' + δ') ⊆ U := fun x hx => by
    rcases lt_or_ge x (a j) with h1 | h1
    · exact hδU (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1])
    rcases lt_or_ge (a j') x with h2 | h2
    · exact hδ'U (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.2])
    refine ⟨⟨by linarith [(abs_lt.1 (ha j)).1], by linarith [(abs_lt.1 (ha j')).2]⟩, ?_⟩
    rintro ⟨⟨k, rfl⟩, hk⟩
    rcases eq_or_lt_of_le h1 with e | e
    · exact hk (Or.inl e.symm)
    rcases eq_or_lt_of_le h2 with e' | e'
    · exact hk (Or.inr e')
    exact hgap k ⟨e, e'⟩
  obtain ⟨f, x, hf, hf', hfr, -, hfx⟩ := exists_squeeze
    (a := a j - δ) (b := a j' + δ') (by linarith) one_pos ![a j, a j'] fun i => by
      fin_cases i <;> simp <;> constructor <;> linarith
  have h0 : f (x 0) = a j := hfx 0
  have h1 : f (x 1) = a j' := hfx 1
  have hx : x 0 < x 1 := (strictMono_of_deriv_pos hf').lt_iff_lt.1 (by rw [h0, h1]; exact hlt)
  have hd : ∀ t, HasDerivAt (fun t => f (x 1 + 32 * (x 1 - x 0) * t))
      (deriv f (x 1 + 32 * (x 1 - x 0) * t) * (32 * (x 1 - x 0) * 1)) t := fun t =>
    (hf.differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).const_mul _).const_add _)
  have hin : ∀ t, f (x 1 + 32 * (x 1 - x 0) * t) ∈ U := fun t => hsub (hfr _)
  refine ⟨fun t => f (x 1 + 32 * (x 1 - x 0) * t), hf.comp (by fun_prop), fun t => ?_,
    fun t => abs_lt.2 (hin t).1, ?_, ?_, fun k t e => ?_⟩
  · rw [(hd t).deriv, mul_one]
    exact mul_pos (hf' _) (mul_pos (by norm_num) (sub_pos.2 hx))
  · show f _ = _
    rw [← h0]; congr 1; ring
  · show f _ = _
    rw [← h1]; congr 1; ring
  · by_contra hne
    exact (hin t).2 ⟨⟨k, e.symm⟩, fun h => hne (by rw [← e]; exact h)⟩

/-- Numbers of modulus less than an eighth differ by no non-zero integer. -/
private lemma eq_zero_of_eq_add_int {u v : ℝ} (hu : |u| < 1 / 8) (hv : |v| < 1 / 8) (m : ℤ)
    (h : u = v + m) : m = 0 :=
  Int.abs_lt_one_iff.1 <| by
    have : |(m : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [abs_lt.1 hu, abs_lt.1 hv]
    exact_mod_cast this

/-- A tangle of the cap over the cup has on either side a piece that joins the two ends there. -/
private lemma exists_cap_piece {x : Fin 2 → ℝ} {T : Set (ℝ × ℝ)} {ct : ℕ} {κ : ℝ}
    (hT : Skein.IsPlanarTangle x x (-1) 1 T (PlanarMatching.capCup 0) ct)
    (hκ : κ = 1 ∨ κ = -1) :
    ∃ C, IsPreconnected C ∧ C ⊆ T ∧ ∀ i, (x i, -κ) ∈ C := by
  obtain ⟨K', O, hTeq, hK', -, -, -, -⟩ := hT.exists_pieces
  have hsub : ∀ q, K' q ⊆ T := fun q => hTeq ▸ (subset_iUnion K' q).trans subset_union_left
  rcases hκ with rfl | rfl
  · refine ⟨K' (Sum.inl 0), (hK' _).2.1.isPreconnected, hsub _, fun i => ?_⟩
    fin_cases i
    · exact (hK' (Sum.inl 0)).2.2.1
    · have h := (hK' (Sum.inl 1)).2.2.1
      rwa [← (hK' (Sum.inl 0)).2.2.2.1,
        (PlanarMatching.capCup_partner_fst (n := 2) 0 0 rfl).1]
  · rw [neg_neg]
    refine ⟨K' (Sum.inr 0), (hK' _).2.1.isPreconnected, hsub _, fun i => ?_⟩
    fin_cases i
    · exact (hK' (Sum.inr 0)).2.2.1
    · have h := (hK' (Sum.inr 1)).2.2.1
      rwa [← (hK' (Sum.inr 0)).2.2.2.1,
        (PlanarMatching.capCup_partner_fst (n := 2) 0 0 rfl).2]

/-- The image of an interval of levels under an injective map contains an interval. -/
private lemma exists_levelInterval {ν : ℝ → ℝ} (hνc : Continuous ν) (hνi : Injective ν)
    {lv w : ℝ} (hw : 0 < w) (hlw : |lv| + w < 1) (hl₀ : |ν lv| < 1) :
    ∃ w' : ℝ, 0 < w' ∧ |ν lv| + w' ≤ 1 ∧
      ∀ s, |s - ν lv| < w' → ∃ v, |v - lv| < w ∧ |v| < 1 ∧ ν v = s := by
  set d := min (|ν (lv - w / 2) - ν lv|) (|ν (lv + w / 2) - ν lv|)
  have hd : 0 < d := lt_min (abs_pos.2 (sub_ne_zero.2 (hνi.ne (by linarith))))
    (abs_pos.2 (sub_ne_zero.2 (hνi.ne (by linarith))))
  have hlevel : ∀ s, |s - ν lv| < d → ∃ v, |v - lv| < w ∧ |v| < 1 ∧ ν v = s := fun s hs => by
    obtain ⟨hs₁, hs₂⟩ := lt_min_iff.1 hs
    have hmem : s ∈ uIcc (ν (lv - w / 2)) (ν (lv + w / 2)) := by
      rw [abs_lt] at hs₁ hs₂
      rcases hνc.strictMono_of_inj hνi with hm | hm
      · have ha := hm (show lv - w / 2 < lv by linarith)
        have hb := hm (show lv < lv + w / 2 by linarith)
        rw [abs_of_neg (sub_neg.2 ha)] at hs₁
        rw [abs_of_pos (sub_pos.2 hb)] at hs₂
        exact Icc_subset_uIcc ⟨by linarith, by linarith⟩
      · have ha := hm (show lv - w / 2 < lv by linarith)
        have hb := hm (show lv < lv + w / 2 by linarith)
        rw [abs_of_pos (sub_pos.2 ha)] at hs₁
        rw [abs_of_neg (sub_neg.2 hb)] at hs₂
        exact Icc_subset_uIcc' ⟨by linarith, by linarith⟩
    obtain ⟨v, hv, rfl⟩ := intermediate_value_uIcc hνc.continuousOn hmem
    rw [uIcc_of_le (by linarith), mem_Icc] at hv
    exact ⟨v, abs_lt.2 ⟨by linarith, by linarith⟩,
      abs_lt.2 ⟨by linarith [neg_abs_le lv], by linarith [le_abs_self lv]⟩, rfl⟩
  exact ⟨min d (1 - |ν lv|), lt_min hd (by linarith),
    by linarith [min_le_right d (1 - |ν lv|)],
    fun s hs => hlevel s (hs.trans_le (min_le_left _ _))⟩

variable {c ε ρ : ℝ} {n : Fin 3 → ℕ} {a : ∀ l, Fin (n l) → ℝ}

omit [T2Space F] [I.Boundaryless] in
/-- From the rim inwards a ray runs in one component of a set that contains it over the disc. -/
private lemma IsSlitWindow.ray_mem_connectedComponentIn {o : ManifoldOrientation I F}
    {W : FibreWindow I (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F)}
    (hW : IsSlitWindow ψ c ε W)
    (hψ : ∀ z, z ≠ -1 → z ≠ 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ ψ z)
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} {X : Set F}
    (hS : IsSlitPicture ψ ρ a X) {l : Fin 3} {k : Fin (n l)} {u : F × openUnitInterval}
    (hu : u ∈ W.rim L) (hur : ∃ r ∈ Ioo 0 (ρ / 4), u.1 = ψ (slitEnd l r (a l k)))
    {Z : Set F} {R : ℝ} (hR' : R ∈ Icc (ρ / 4) ρ)
    (hZ : ∀ r ∈ Ioc 0 R, ψ (slitEnd l r (a l k)) ∈ X → ψ (slitEnd l r (a l k)) ∈ Z) :
    ψ (slitEnd l R (a l k)) ∈ connectedComponentIn (Z ∩ W.closedDisc 1) u.1 := by
  obtain ⟨r₁, hr₁, e₁⟩ := hur
  have hk := (hS.abs_lt l k).le
  have hle : r₁ ≤ R := by linarith [hr₁.2, hR'.1]
  have hr₁' : r₁ ≤ 1 / 200 := by linarith [hr₁.2, hS.le, hS.pos]
  have hnorm : ‖slitMap.symm (slitEnd l r₁ (a l k))‖ = c := by
    obtain ⟨q, hq, e, hqc⟩ := hW.exists_of_mem_rim hu
    rwa [← hW.injOn (doubleSlitPlane_subset_compl hq)
      (doubleSlitPlane_subset_compl (slitEnd_mem l hk hr₁.1 hr₁'))
      (e.symm.trans e₁)]
  have hsub : (fun r => ψ (slitEnd l r (a l k))) '' Icc r₁ R ⊆ Z ∩ W.closedDisc 1 := by
    rintro _ ⟨r', hr', rfl⟩
    have h0 : 0 < r' := hr₁.1.trans_le hr'.1
    have h2 : r' ≤ 1 / 200 := hr'.2.trans (hR'.2.trans hS.le)
    refine ⟨hZ r' ⟨h0, hr'.2⟩ ((hS.ends l r' _ h0 (hr'.2.trans hR'.2)).2 ⟨k, 0, by simp⟩), ?_⟩
    have h := (hW.mem_closedDisc_iff (c' := c) (slitEnd_mem l hk h0 h2) hW.pos.le hW.lt_one).2
      (hnorm ▸ (strictAntiOn_norm_slitEnd l hk).antitoneOn ⟨hr₁.1, hr₁'⟩ ⟨h0, h2⟩ hr'.1)
    rwa [div_self (ballScale_pos hW.pos hW.lt_one).ne'] at h
  have hc : ContinuousOn (fun r => ψ (slitEnd l r (a l k))) (Icc r₁ R) := by
    intro r' hr'
    have h0 : 0 < r' := hr₁.1.trans_le hr'.1
    have hm := doubleSlitPlane_subset_compl
      (slitEnd_mem l hk h0 (hr'.2.trans (hR'.2.trans hS.le)))
    exact ((hψ _ (fun e => hm (Or.inl e)) fun e => hm (Or.inr e)).contMDiffAt.continuousAt.comp
      (f := fun r => slitEnd l r (a l k))
      (differentiableAt_slitEnd l h0.ne' _).continuousAt).continuousWithinAt
  exact (isPreconnected_Icc.image _ hc).subset_connectedComponentIn
    ⟨r₁, left_mem_Icc.2 hle, e₁.symm⟩ hsub ⟨R, right_mem_Icc.2 hle, rfl⟩

variable [SecondCountableTopology F] {R : Type*} [CommRing R] {A : Rˣ}

/-- **Turn back.** A flat link that joins two adjacent rays of one end inside the disc of a region
has, up to powers of the loop value, the class of a flat link with the same shadow outside a band
at that end, and outside a smaller disc, and a level in the band where it runs straight at the
other positions only. -/
theorem IsSlitWindow.exists_level_of_turn_back (hE : finrank ℝ E = 2)
    {o : ManifoldOrientation I F}
    {W : FibreWindow I (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F)}
    (hW : IsSlitWindow ψ c ε W)
    (hψ : ∀ z, z ≠ -1 → z ≠ 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ ψ z)
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsFlat)
    (hS : IsSlitPicture ψ ρ a L.shadow) (hR : IsSlitRadius ψ ρ a L.shadow c) {l : Fin 3}
    {j j' : Fin (n l)} (hlt : a l j < a l j') (hgap : ∀ k, a l k ∉ Ioo (a l j) (a l j'))
    {y z : F × openUnitInterval} (hy : y ∈ W.rim L) (hz : z ∈ W.rim L) (hyz : W.IsJoined L y z)
    (hyr : ∃ r ∈ Ioo 0 (ρ / 4), y.1 = ψ (slitEnd l r (a l j)))
    (hzr : ∃ r ∈ Ioo 0 (ρ / 4), z.1 = ψ (slitEnd l r (a l j')))
    {e : ℝ × ℝ → F} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {μ : ℝ → ℝ}
    (hμ : ContinuousOn μ (Icc (ρ / 4) ρ)) (hμi : InjOn μ (Icc (ρ / 4) ρ))
    (hμ1 : ∀ r ∈ Icc (ρ / 4) ρ, |μ r| < 1)
    (he : ∀ r ∈ Icc (ρ / 4) ρ, ∀ t, ψ (slitEnd l r t) = e (σ * t, μ r)) :
    ∃ (L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (k k' : ℕ), L'.IsFlat ∧
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ k • SkeinModule.mk (thickeningOrientation o) R A L =
        (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ k' • SkeinModule.mk (thickeningOrientation o) R A L' ∧
      L'.shadow \ range e = L.shadow \ range e ∧
      (∃ r : ℝ, r ^ 2 < 1 ∧ L'.shadow \ W.closedDisc r = L.shadow \ W.closedDisc r) ∧
      ∃ l₀ w : ℝ, 0 < w ∧ |l₀| + w ≤ 1 ∧ ∃ x : Fin (n l - 2) → ℝ, Injective x ∧
        (∀ i, |x i| < 1 / 8) ∧ ∀ t s, |s - l₀| < w →
          (e (t, s) ∈ L'.shadow ↔ ∃ i, ∃ m : ℤ, t = x i + m) := by
  classical
  have hρ := hS.pos
  have hρ1 := hS.le
  have hzone : ∀ {r}, r ∈ Icc (ρ / 4) ρ → r ∈ Ioc 0 (1 / 200) := fun {r} hr =>
    ⟨by linarith [hr.1], hr.2.trans hρ1⟩
  -- the band window
  obtain ⟨f, hf, hf', hfr, hfj, hfj', hfk⟩ := exists_pairChart (hS.abs_lt l) hlt hgap
  obtain ⟨g, -, hg, hg', hgr, -, -⟩ := exists_squeeze (show ρ / 4 < ρ by linarith) one_pos
    (m := 0) Fin.elim0 fun i => i.elim0
  have hfi : Injective f := (strictMono_of_deriv_pos hf').injective
  have hgs : StrictMono g := strictMono_of_deriv_pos hg'
  obtain ⟨κ, hκ, V, hVb, hVs⟩ := exists_endWindow hE o hψ hW.injOn l hf hg hf' hg' hfr
    fun v => hzone (Ioo_subset_Icc_self (hgr v))
  have hκ2 : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  set G : ℝ → ℝ := fun v => g (κ * v)
  have hG : ∀ v, G v ∈ Icc (ρ / 4) ρ := fun v => Ioo_subset_Icc_self (hgr _)
  have hGi : Injective G := hgs.injective.comp (mul_right_injective₀ (by rintro rfl; simp at hκ2))
  have hGc : Continuous G := hg.continuous.comp (continuous_const.mul continuous_id)
  have hplane : ∀ {r t}, r ∈ Icc (ρ / 4) ρ → |t| ≤ 1 / 8 →
      slitEnd l r t ∈ doubleSlitPlane := fun {r t} hr ht =>
    slitEnd_mem l ht (hzone hr).1 (hzone hr).2
  have hbase : ∀ v : ℝ × ℝ, V.base v = ψ (slitEnd l (G v.2) (f v.1)) := congrFun hVb
  set x₀ : Fin 2 → ℝ := Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0
  set idx : Fin 2 → Fin (n l) := ![j, j']
  have hfx : ∀ i, f (x₀ i) = a l (idx i) := fun i => by
    fin_cases i
    · exact hfj
    · exact hfj'
  have hjj : j ≠ j' := fun h => hlt.ne (by rw [h])
  have hpolar : ∀ (v : ℝ × ℝ) {r t : ℝ}, r ∈ Ioc 0 (1 / 200) → V.base v = ψ (slitEnd l r t) →
      G v.2 = r ∧ ∃ m : ℤ, t = f v.1 + m := fun v {r t} hr h => by
    rw [hbase] at h
    obtain ⟨-, h2, h3⟩ := eq_of_slitEnd_eq (hzone (hG _)).1 (hzone (hG _)).2 hr.1 hr.2
      (hW.injOn (doubleSlitPlane_subset_compl (hplane (hG _) (hfr _).le))
        (slitEnd_mem_compl l hr.1 (hr.2.trans_lt (by norm_num)) t) h)
    exact ⟨h2, h3⟩
  set X := L.shadow
  have hpre : V.base ⁻¹' X = rowLines x₀ := by
    ext v
    rw [mem_preimage, hbase, hS.ends l _ _ (hzone (hG _)).1 (hG _).2]
    constructor
    · rintro ⟨k, m, hk⟩
      obtain rfl := eq_zero_of_eq_add_int (hfr _) (hS.abs_lt l k) m hk
      rw [Int.cast_zero, add_zero] at hk
      rcases hfk k v.1 hk with e | e
      · exact ⟨0, hfi (by rw [hfx, hk, e]; rfl)⟩
      · exact ⟨1, hfi (by rw [hfx, hk, e]; rfl)⟩
    · rintro ⟨i, hi⟩
      exact ⟨idx i, 0, by rw [hi, hfx, Int.cast_zero, add_zero]⟩
  -- the two links at the middle height
  obtain ⟨N, hiso, hNsup⟩ := hL.exists_isIsotopic_support_eq middleHeight one_pos
  obtain ⟨T, ct, lv, w, hw, hlw, hT, hT1, hTlv, L', hL'sup⟩ :=
    exists_turn_of_support_eq hVs hNsup hpre
  obtain ⟨hNflat, hNsh, hNimg⟩ := FramedLink.isFlat_of_support_eq one_pos hNsup
  obtain ⟨hL'flat, hL'sh, hL'img⟩ := FramedLink.isFlat_of_support_eq one_pos hL'sup
  set B := V.base '' square
  set X' := X \ B ∪ V.base '' (T ∩ square)
  -- all changes lie over a smaller disc
  set K : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
  have hKne : K.Nonempty := ⟨(0, 0), ⟨by norm_num, by norm_num⟩⟩
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsquare : square ⊆ K := fun v hv => ⟨abs_le.1 hv.1.le, abs_le.1 hv.2.le⟩
  obtain ⟨v₁, -, hv₁⟩ := hKc.exists_isMaxOn hKne
    (f := fun v => ‖slitMap.symm (slitEnd l (G v.2) (f v.1))‖)
    ((continuousOn_slitMap_symm_slitEnd l).comp
      (f := fun v : ℝ × ℝ => (G v.2, f v.1))
      ((hGc.comp continuous_snd).prodMk (hf.continuous.comp continuous_fst)).continuousOn
      fun v _ => ⟨hzone (hG _), abs_le.1 (hfr _).le⟩).norm
  set c' := ‖slitMap.symm (slitEnd l (G v₁.2) (f v₁.1))‖
  have hc' : c' < c := hR.inner l _ (hfr _).le _ (hG _)
  set r := ballScale c' / ballScale c
  have hr : r ^ 2 < 1 := ballScale_div_sq_lt_one (norm_nonneg _) hc' hW.lt_one
  set D := V.base '' K
  have hDr : D ⊆ W.closedDisc r := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hbase, hW.mem_closedDisc_iff (hplane (hG _) (hfr _).le) (norm_nonneg _)
      (hc'.trans hW.lt_one)]
    exact hv₁ hv
  have hD1 : D ⊆ W.closedDisc 1 := hDr.trans (W.closedDisc_mono (by rw [one_pow]; exact hr.le))
  have hBD : B ⊆ D := image_mono hsquare
  have hDcl : IsClosed D := (hKc.image V.isSurfaceWindow.1.continuous).isClosed
  have hcirc : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 = 1 → W.base q ∉ W.closedDisc r := by
    rintro q hq ⟨q', hq', e⟩
    obtain rfl := W.isSurfaceWindow.2.1 e
    simp only [mem_ofPred_eq, hq] at hq'
    linarith
  have hXD : ∀ x, x ∉ D → (x ∈ X' ↔ x ∈ X) := fun x hx =>
    ⟨fun h => h.elim (fun h => h.1) fun ⟨v, hv, e⟩ => absurd (hBD ⟨v, hv.2, e⟩) hx,
      fun h => Or.inl ⟨h, fun hB => hx (hBD hB)⟩⟩
  have hXr : X \ W.closedDisc r = X' \ W.closedDisc r := by
    ext x
    exact and_congr_left fun hx => (hXD x fun h => hx (hDr h)).symm
  -- the rims
  have hrimN : Prod.fst '' W.rim N = Prod.fst '' W.rim L' := by
    rw [W.image_rim_eq_inter, W.image_rim_eq_inter, show Prod.fst '' N.image = X from hNsh,
      show Prod.fst '' L'.image = X' from hL'sh]
    ext x
    refine and_congr_left fun ⟨q, hq, e⟩ => (hXD x fun h => hcirc q hq (e ▸ hDr h)).symm
  have htN : W.IsTransverseToRim N := by
    have hX : Prod.fst '' N.image = X := hNsh
    exact hW.isTransverseToRim (hX.symm ▸ hS :) (hX.symm ▸ hR :) hNflat.isRegularShadow.immersed
  have htL' : W.IsTransverseToRim L' := by
    refine htN.congr continuous_fst (D := D) ?_ hDcl fun u hu hD => ?_
    · rw [hNimg, hL'img]
      ext u
      refine and_congr_left fun hu => ?_
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, (hXD x hu).2 hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, (hXD x hu).1 hx, rfl⟩
    · obtain ⟨-, q, hq, e⟩ := W.image_rim_eq_inter.subset (mem_image_of_mem Prod.fst hu)
      exact hcirc q hq (e ▸ hDr hD)
  have hsN : W.IsSimpleOverDisc N := hNflat.injOn_fst.mono inter_subset_left
  have hsL : W.IsSimpleOverDisc L := hL.injOn_fst.mono inter_subset_left
  have hsL' : W.IsSimpleOverDisc L' := hL'flat.injOn_fst.mono inter_subset_left
  -- the pair in the new representative
  have hrimLN : Prod.fst '' W.rim L = Prod.fst '' W.rim N := by
    rw [W.image_rim_eq_inter, W.image_rim_eq_inter, show Prod.fst '' N.image = X from hNsh]
    rfl
  obtain ⟨yN, hyN, eyN⟩ := hrimLN.subset (mem_image_of_mem Prod.fst hy)
  obtain ⟨zN, hzN, ezN⟩ := hrimLN.subset (mem_image_of_mem Prod.fst hz)
  set Y := X ∩ W.closedDisc 1
  have hyzY : z.1 ∈ connectedComponentIn Y y.1 :=
    (FibreWindow.isJoined_iff_mem_connectedComponentIn continuous_fst hsL (W.rim_subset L hy)
      (W.rim_subset L hz)).1 hyz
  have hyzN : W.IsJoined N yN zN :=
    (FibreWindow.isJoined_iff_mem_connectedComponentIn continuous_fst hsN (W.rim_subset N hyN)
      (W.rim_subset N hzN)).2 (by
        rw [show Prod.fst '' N.image = X from hNsh, eyN, ezN]; exact hyzY)
  have hne : zN ≠ yN := fun h => by
    obtain ⟨r₁, hr₁, e₁⟩ := hyr
    obtain ⟨r₂, hr₂, e₂⟩ := hzr
    have heq : slitEnd l r₁ (a l j) = slitEnd l r₂ (a l j') := hW.injOn
      (doubleSlitPlane_subset_compl (slitEnd_mem l (hS.abs_lt l j).le hr₁.1 (by linarith [hr₁.2])))
      (doubleSlitPlane_subset_compl (slitEnd_mem l (hS.abs_lt l j').le hr₂.1 (by linarith [hr₂.2])))
      (by rw [← e₁, ← e₂, ← eyN, ← ezN, h])
    obtain ⟨-, -, m, hm⟩ := eq_of_slitEnd_eq hr₁.1 (by linarith [hr₁.2]) hr₂.1
      (by linarith [hr₂.2]) heq
    obtain rfl := eq_zero_of_eq_add_int (hS.abs_lt l j') (hS.abs_lt l j) m hm
    simp at hm
    linarith
  have hends : ∀ i : Fin 2, ∃ u ∈ W.rim L, (u.1 = y.1 ∨ u.1 = z.1) ∧
      ∃ r ∈ Ioo 0 (ρ / 4), u.1 = ψ (slitEnd l r (a l (idx i))) := fun i => by
    fin_cases i
    · exact ⟨y, hy, Or.inl rfl, hyr⟩
    · exact ⟨z, hz, Or.inr rfl, hzr⟩
  have hcomp : Prod.fst '' N.image ∩ W.closedDisc 1 ∩ B ⊆
      connectedComponentIn (Prod.fst '' N.image ∩ W.closedDisc 1) yN.1 := by
    rw [show Prod.fst '' N.image = X from hNsh, eyN]
    rintro _ ⟨⟨hX, -⟩, v, -, rfl⟩
    obtain ⟨i, hi⟩ := hpre.subset hX
    rw [hbase, hi, hfx]
    obtain ⟨u, hu, huy, hur⟩ := hends i
    have h := hW.ray_mem_connectedComponentIn hψ hS hu hur (hG v.2) fun _ _ h => h
    rcases huy with e | e <;> rw [e] at h
    · exact h
    · rwa [connectedComponentIn_eq hyzY]
  -- the cap on the side of the rim joins the pair
  obtain ⟨C, hC, hCT, hCend⟩ :
      ∃ C, IsPreconnected C ∧ C ⊆ T ∧ ∀ i, (x₀ i, -κ) ∈ C := exists_cap_piece hT hκ
  have hbaseT : V.base '' T ⊆ X' ∩ W.closedDisc 1 := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h0, h1⟩ := hT.level_mem hv
    refine ⟨?_, hD1 ⟨v, ⟨abs_le.1 (hT1 v hv).le, h0, h1⟩, rfl⟩⟩
    by_cases hsq : v ∈ square
    · exact Or.inr ⟨v, ⟨hv, hsq⟩, rfl⟩
    · refine Or.inl ⟨hpre.symm.subset ?_, fun h => hsq (V.isSurfaceWindow.2.1.mem_set_image.1 h)⟩
      have hone : 1 ≤ |v.2| := not_lt.1 fun h => hsq ⟨hT1 v hv, h⟩
      exact ⟨_, (Skein.BoxAlgebra.mem_rowTails_of_one_le hT hv hone).2.choose_spec⟩
  have hjoin : z.1 ∈ connectedComponentIn (X' ∩ W.closedDisc 1) y.1 := by
    have hend : ∀ {u} (i : Fin 2), u ∈ W.rim L →
        (∃ r ∈ Ioo 0 (ρ / 4), u.1 = ψ (slitEnd l r (a l (idx i)))) →
        V.base (x₀ i, -κ) ∈ connectedComponentIn (X' ∩ W.closedDisc 1) u.1 := by
      intro u i hu hur
      rw [hbase, hfx]
      refine hW.ray_mem_connectedComponentIn hψ hS hu hur (hG _) fun r hr hX => Or.inl ⟨hX, ?_⟩
      rintro ⟨v, hv, e⟩
      obtain ⟨hGr, -⟩ := hpolar v ⟨hr.1, hr.2.trans (hzone (hG _)).2⟩ e
      have hlt : g (κ * -κ) < g (κ * v.2) := hgs (by
        rw [mul_neg, hκ2]
        rcases hκ with rfl | rfl <;> linarith [abs_lt.1 hv.2])
      exact absurd (hr.2.trans_lt hlt) (not_lt.2 hGr.le)
    have hCc : IsPreconnected (V.base '' C) :=
      hC.image _ V.isSurfaceWindow.1.continuous.continuousOn
    have h1 := hend 0 hy hyr
    have h2 := hend 1 hz hzr
    have h12 := hCc.subset_connectedComponentIn (mem_image_of_mem _ (hCend 0))
      ((image_mono hCT).trans hbaseT) (mem_image_of_mem _ (hCend 1))
    rw [← connectedComponentIn_eq h1] at h12
    rw [connectedComponentIn_eq h12, ← connectedComponentIn_eq h2]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h2⟩)
  have hpair : ∀ u ∈ W.rim N, ∀ v ∈ W.rim N, ∀ u' ∈ W.rim L', ∀ v' ∈ W.rim L',
      u.1 = u'.1 → v.1 = v'.1 → (W.IsJoined N u v ↔ W.IsJoined L' u' v') := by
    intro u hu v hv u' hu' v' hv' eu ev
    refine FibreWindow.isJoined_iff_of_exchange continuous_fst htN htL' hsN hsL' hrimN hyN hzN hne
      hyzN hcomp ?_ ?_ hu hv hu' hv' eu ev
    · rw [show Prod.fst '' N.image = X from hNsh, show Prod.fst '' L'.image = X' from hL'sh]
      exact fun x hx => Or.inl ⟨hx.1.1, hx.2⟩
    · rw [show Prod.fst '' L'.image = X' from hL'sh, eyN, ezN]
      exact hjoin
  -- the classes
  have hval := FramedLink.pow_smul_mk_eq_of_sameJoins (R := R) (A := A) (W := fun _ : Fin 1 => W)
    (L := N) (L' := L') (isIntervalBundleWithZeroSection_prod I F) hE y.1
    (fun i i' h => absurd (Subsingleton.elim i i') h) hr
    (by rw [iUnion_const, show Prod.fst '' N.image = X from hNsh,
      show Prod.fst '' L'.image = X' from hL'sh]; exact hXr)
    hNflat.isRegularShadow hL'flat.isRegularShadow hNflat.shadowCrossings_eq_empty
    hL'flat.shadowCrossings_eq_empty (fun _ => hNflat.isVerticallyFramed.differential_fst_eq_zero)
    (fun _ => hL'flat.isVerticallyFramed.differential_fst_eq_zero) (fun _ => htN) (fun _ => htL')
    fun _ => hpair
  rw [← SkeinModule.mk_eq_mk_of_isIsotopic hiso] at hval
  refine ⟨L', _, _, hL'flat, hval, ?_, ⟨r, hr, hL'sh ▸ hXr.symm⟩, ?_⟩
  -- outside the band
  · have hrange : B ⊆ range e := by
      rintro _ ⟨v, -, rfl⟩
      exact ⟨_, ((hbase v).trans (he _ (hG _) _)).symm⟩
    rw [hL'sh]
    ext x
    refine and_congr_left fun hx => ⟨fun h => h.elim (fun h => h.1) ?_,
      fun h => Or.inl ⟨h, fun hB => hx (hrange hB)⟩⟩
    exact fun ⟨v, hv, e'⟩ => absurd (hrange ⟨v, hv.2, e'⟩) hx
  -- the level
  set ν : ℝ → ℝ := μ ∘ G
  have hνc : Continuous ν := hμ.comp_continuous hGc hG
  have hνi : Injective ν := fun u v h => hGi (hμi (hG u) (hG v) h)
  obtain ⟨w', hw', hlw', hlevel⟩ :=
    exists_levelInterval hνc hνi hw hlw (hμ1 _ (hG lv) : |ν lv| < 1)
  refine ⟨ν lv, w', hw', hlw', ?_⟩
  have hcard : Fintype.card {k : Fin (n l) // k ≠ j ∧ k ≠ j'} = n l - 2 := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun k => k ≠ j ∧ k ≠ j') =
      ({j, j'} : Finset (Fin (n l)))ᶜ by ext; simp, Finset.card_compl, Fintype.card_fin,
      Finset.card_pair hjj]
  set ι := (Fintype.equivFinOfCardEq hcard).symm
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨fun i => σ * a l (ι i).1, fun i i' h => ι.injective (Subtype.ext (hS.injective l
    (mul_left_cancel₀ (by rintro rfl; simp at hσ2) h))), fun i => ?_, fun t s hs => ?_⟩
  · rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
    exact hS.abs_lt l _
  obtain ⟨v, hvw, hv1, rfl⟩ := hlevel s hs
  have hpt : e (t, ν v) = ψ (slitEnd l (G v) (σ * t)) := by
    rw [he _ (hG v), ← mul_assoc, hσ2, one_mul]
    rfl
  rw [hpt, hL'sh]
  constructor
  · rintro (⟨hX, hnB⟩ | ⟨u, ⟨huT, -⟩, hu⟩)
    · obtain ⟨k, m, hk⟩ := (hS.ends l _ _ (hzone (hG v)).1 (hG v).2).1 hX
      have hkj : k ≠ j ∧ k ≠ j' := by
        by_contra h
        obtain ⟨i, rfl⟩ : ∃ i, idx i = k := by
          rcases not_and_or.1 h with h | h
          · exact ⟨0, (not_ne_iff.1 h).symm⟩
          · exact ⟨1, (not_ne_iff.1 h).symm⟩
        refine hnB ⟨(x₀ i, v), ⟨?_, hv1⟩, ?_⟩
        · fin_cases i <;> norm_num [x₀, Fin.snoc]
        · rw [hbase, hfx, hk, slitEnd_add_int]
      rcases hσ with rfl | rfl
      · refine ⟨ι.symm ⟨k, hkj⟩, m, ?_⟩
        simp only [Equiv.apply_symm_apply]
        linarith
      · refine ⟨ι.symm ⟨k, hkj⟩, -m, ?_⟩
        simp only [Equiv.apply_symm_apply, Int.cast_neg]
        linarith
    · obtain ⟨h2, -⟩ := hpolar u (hzone (hG v)) hu
      exact absurd (hTlv u huT) (not_le.2 (hGi h2 ▸ hvw))
  · rintro ⟨i, m, rfl⟩
    have hk : σ * (σ * a l (ι i).1 + m) = a l (ι i).1 + ((if σ = 1 then m else -m : ℤ) : ℝ) := by
      rcases hσ with rfl | rfl <;> (norm_num; try ring)
    refine Or.inl ⟨(hS.ends l _ _ (hzone (hG v)).1 (hG v).2).2 ⟨_, _, hk⟩, ?_⟩
    rintro ⟨u, -, e'⟩
    rw [hk, slitEnd_add_int] at e'
    obtain ⟨-, m', hm'⟩ := hpolar u (hzone (hG v)) e'
    obtain rfl := eq_zero_of_eq_add_int (hS.abs_lt l _) (hfr _) m' hm'
    have h2 : f u.1 = a l (ι i).1 := by simpa using hm'.symm
    rcases hfk _ _ h2 with h | h
    · exact (ι i).2.1 (hS.injective l h)
    · exact (ι i).2.2 (hS.injective l h)

end Canon
