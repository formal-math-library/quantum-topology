import Canon.TangleGeneral.Higher.Proofs.Morse.Inertia
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.MorseModels

/-!
# Births of the plane among the members of the exchange

A critical point of a function of the plane is a birth of the exchange when its Hessian is
positive on the zero line of the covector `(2, -1)`, has a kernel on which the covector does not
vanish, and the cubic term rises along the kernel in the direction of the covector.  With signed
squares of the earlier coordinates it is then a birth of the index the number of negative signs,
so models with such births and with the Morse points of the exchange lie, with the mark of the
exchange, in the step two above this number.

## Main definitions

* `TangleGeneral.Values.HasExchangeFold q z p`: a birth of the exchange.
* `TangleGeneral.Values.ModelTheory.AllowsFolds`: models with Morse points and births are allowed.

## Main results

* `TangleGeneral.Values.isBirth_squaresHeight`: the births over the plane.
* `TangleGeneral.Values.isInFiltration_of_folds`: the data over the plane are allowed.
* `TangleGeneral.Values.ModelTheory.allowsFolds_ofTang`.
-/

open CategoryTheory Opposite Set Matrix CobordismGeneral CobordismGeneral.Generation
open TangleGeneral.Local (Sub Diagram)
open TangleGeneral.Higher
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A birth of the exchange at a point**: the second derivative along the plane is positive on
the zero line of the covector `(2, -1)` and kills a vector on which the covector is `1` and along
which the third derivative is positive. -/
def HasExchangeFold (q : (Fin 2 → ℝ) × E → ℝ) (z : Fin 2 → ℝ) (pt : E) : Prop :=
  let G := fderiv ℝ (fderiv ℝ fun w ↦ q (w, pt)) z
  ∃ v : Fin 2 → ℝ, 2 * v 0 - v 1 = 1 ∧ (∀ w, G v w = 0) ∧ 0 < G ![1, 2] ![1, 2] ∧
    0 < iteratedDeriv 3 (fun r : ℝ ↦ q (z + r • v, pt)) 0

variable {p : ℕ} {ε : Fin p → ℝ}

/-- **Signed squares over a birth of the plane** make a birth of the index the number of negative
signs, framed by their axes and the covector of the plane. -/
theorem isBirth_squaresHeight (hε : ∀ a, |ε a| = 1) {G : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ}
    (hG : ∀ x y, G x y = G y x) {v : Fin 2 → ℝ} (hv : 2 * v 0 - v 1 = 1) (hker : ∀ w, G v w = 0)
    (hpos : 0 < G ![1, 2] ![1, 2]) {J : CriticalData (p + 2)} (hJ : J.IsRegular)
    (hH : ∀ u w, J.hessian u w = G (planeProj p u) (planeProj p w) +
      2 * ∑ a, ε a * (u (Fin.castAdd 2 a) * w (Fin.castAdd 2 a)))
    (hlabel : J.label = exchangeRow ε) (hcub : 0 < J.cubic (Fin.append 0 v)) :
    J.IsBirth (negativeCount ε) := by
  have hc := negativeCount_le ε
  have hk : negativeCount ε < p + 2 := by omega
  -- the form of the plane off the kernel
  have hdec : ∀ y : Fin 2 → ℝ, G y y = (y 0 - (2 * y 0 - y 1) * v 0) ^ 2 * G ![1, 2] ![1, 2] :=
    fun y ↦ by
      have hy : y = (2 * y 0 - y 1) • v + (y 0 - (2 * y 0 - y 1) * v 0) • ![1, 2] :=
        funext (Fin.forall_fin_two.2 ⟨by simp, by simp; linear_combination (2 * y 0 - y 1) * hv⟩)
      generalize 2 * y 0 - y 1 = α at hy ⊢
      generalize y 0 - α * v 0 = β at hy ⊢
      have hwv : G ![1, 2] v = 0 := (hG _ _).trans (hker _)
      rw [hy]
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, hker, hwv, smul_eq_mul]
      ring
  have hlab : ∀ (u : Fin (p + 2) → ℝ) (i : Fin (negativeCount ε)),
      J.label (i.castLE hk.le) ⬝ᵥ u = u (Fin.castAdd 2 (negativeAxis ε i).1) := fun u i ↦ by
    rw [hlabel, exchangeRow_of_lt ε (a := i.castLE hk.le) i.2]
    simp [dotProduct, Fin.sum_univ_add, Pi.single_apply]
  have hlast : ∀ u : Fin (p + 2) → ℝ,
      J.label ⟨negativeCount ε, hk⟩ ⬝ᵥ u = 2 * planeProj p u 0 - planeProj p u 1 := fun u ↦ by
    rw [hlabel, exchangeRow_of_eq ε (a := ⟨negativeCount ε, hk⟩) rfl]
    simp [dotProduct, Fin.sum_univ_add, Fin.sum_univ_two]
    ring
  -- the squares where the labels of the negative ones vanish
  have hsq : ∀ (u : Fin (p + 2) → ℝ), labelValues J hk.le u = 0 → ∀ a,
      ε a * (u (Fin.castAdd 2 a) * u (Fin.castAdd 2 a)) =
        u (Fin.castAdd 2 a) * u (Fin.castAdd 2 a) := fun u hu a ↦ by
    rcases lt_or_ge (ε a) 0 with h | h
    · have := congrFun hu ((negativeAxis ε).symm ⟨a, h⟩)
      simp only [labelValues] at this
      rw [show u (Fin.castAdd 2 a) = 0 by simpa [hlab] using (hlab u _).symm.trans this]
      simp
    · rw [show ε a = 1 by rw [← hε a, abs_of_nonneg h], one_mul]
  refine isBirth_of_labels hJ hk (f := LinearMap.pi (Fin.append
      (fun a ↦ if h : ε a < 0 then LinearMap.proj (R := ℝ) (φ := fun _ : Fin (negativeCount ε) ↦ ℝ)
        ((negativeAxis ε).symm ⟨a, h⟩) else 0)
      (fun _ ↦ 0))) (e := Fin.append 0 v) (fun x hx ↦ ?_) (fun u hu ↦ ?_) (fun u hu hu0 ↦ ?_)
    (fun w ↦ ?_) (fun a ↦ ?_) ?_ hcub
  · rw [hH]
    have h0 : planeProj p (LinearMap.pi (Fin.append
        (fun a ↦ if h : ε a < 0 then LinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (negativeCount ε) ↦ ℝ) ((negativeAxis ε).symm ⟨a, h⟩) else 0)
        fun _ : Fin 2 ↦ 0) x) = 0 := funext fun r ↦ by simp
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    rw [h0, map_zero, zero_add]
    refine mul_neg_of_pos_of_neg two_pos (Finset.sum_neg' (fun a _ ↦ ?_)
      ⟨(negativeAxis ε i).1, Finset.mem_univ _, ?_⟩)
    · by_cases h : ε a < 0
      · exact mul_nonpos_of_nonpos_of_nonneg h.le (mul_self_nonneg _)
      · simp [h]
    · refine mul_neg_of_neg_of_pos (negativeAxis ε i).2 (mul_self_pos.2 ?_)
      simpa [(negativeAxis ε i).2] using hi
  · rw [hH, hdec, Finset.sum_congr rfl fun a _ ↦ hsq u hu a]
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦
      mul_self_nonneg (u (Fin.castAdd 2 a))
    positivity
  · have hu' : labelValues J hk.le u = 0 := funext fun i ↦ congrFun hu i.castSucc
    have h0 : 2 * planeProj p u 0 - planeProj p u 1 = 0 :=
      (hlast u).symm.trans (congrFun hu (Fin.last _))
    rw [hH, hdec, Finset.sum_congr rfl fun a _ ↦ hsq u hu' a, h0]
    simp only [zero_mul, sub_zero]
    have hs := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦
      mul_self_nonneg (u (Fin.castAdd 2 a))
    by_cases hy : planeProj p u 0 = 0
    · have : 0 < ∑ a, u (Fin.castAdd 2 a) * u (Fin.castAdd 2 a) := by
        refine Finset.sum_pos' (fun a _ ↦ mul_self_nonneg _) ?_
        by_contra! hne
        refine hu0 (funext fun i ↦ ?_)
        induction i using Fin.addCases with
        | left a =>
          exact mul_self_eq_zero.1
            (le_antisymm (hne a (Finset.mem_univ a)) (mul_self_nonneg _))
        | right r =>
          revert r
          rw [Fin.forall_fin_two]
          exact ⟨hy, show planeProj p u 1 = 0 by linarith⟩
      rw [hy]
      simpa using this
    · have := mul_pos (sq_pos_of_ne_zero hy) hpos
      linarith
  · rw [hH, show planeProj p (Fin.append 0 v) = v from funext fun r ↦ by simp, hker]
    simp
  · rw [hlab]
    simp
  · rw [hlast]
    simpa using hv

namespace ModelTheory

variable {Z : Diagram 3}

/-- Models with minima, saddles and births of the exchange only at those values are allowed. -/
def AllowsFolds (τ : ModelTheory Z) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Fin 3 → SimplexCategory}
    {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ}, IsSolidModel G q →
    (∀ pt, ∀ z ∈ G.box pt, (∀ r, fderiv ℝ q (z, pt) (Pi.single r 1, 0) = 0) →
      q (z, pt) ∈ G.span 2 pt → HasExchangeForm q z pt ∨ HasExchangeFold q z pt) → τ.Allowed G q

/-- Allowing births allows the Morse models. -/
theorem AllowsFolds.allowsMorse {τ : ModelTheory Z} (h : τ.AllowsFolds) : τ.AllowsMorse :=
  fun hm hr ↦ h hm fun pt z hz hd hs ↦ Or.inl (hr pt z hz hd hs)

end ModelTheory

variable {j : ℕ} {K : Fin 3 → SimplexCategory} {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ}

/-- **The data over a Morse point or a birth of the exchange**, labelled by its covectors, are
allowed in the step two above the negative squares. -/
theorem isInFiltration_of_folds (hq : ContDiff ℝ ∞ q) (hε : ∀ a, |ε a| = 1) {pt : E}
    {x : Fin (p + 2) → ℝ}
    (hm : HasExchangeForm q (planeProj p x) pt ∨ HasExchangeFold q (planeProj p x) pt)
    {J : CriticalData (p + 2)} (hJ : J.IsRegular)
    (hH : ∀ a b, J.hessian a b =
      fderiv ℝ (fderiv ℝ (squaresHeight ε fun z ↦ q (z, pt))) x a b)
    (hlabel : J.label = exchangeRow ε)
    (hC : ∀ u, fderiv ℝ (fderiv ℝ (squaresHeight ε fun z ↦ q (z, pt))) x u = 0 → J.cubic u =
      iteratedDeriv 3 (fun r : ℝ ↦ squaresHeight ε (fun z ↦ q (z, pt)) (x + r • u)) 0) :
    CriticalData.IsInFiltration (negativeCount ε + 2) J := by
  have hg : ContDiff ℝ ∞ fun z ↦ q (z, pt) := hq.comp (contDiff_id.prodMk contDiff_const)
  have hH' : ∀ a b, J.hessian a b =
      fderiv ℝ (fderiv ℝ fun w ↦ q (w, pt)) (planeProj p x) (planeProj p a) (planeProj p b) +
        2 * ∑ i, ε i * (a (Fin.castAdd 2 i) * b (Fin.castAdd 2 i)) :=
    fun a b ↦ (hH a b).trans (fderiv_fderiv_squaresHeight hg x a b)
  have hsymm : ∀ a b, fderiv ℝ (fderiv ℝ fun w ↦ q (w, pt)) (planeProj p x) a b =
      fderiv ℝ (fderiv ℝ fun w ↦ q (w, pt)) (planeProj p x) b a :=
    hg.contDiffAt.isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  refine (CriticalData.isInFiltration_succ J).2 ?_
  rcases hm with (hpos | ⟨hdet, hv⟩) | ⟨v, hv, hker, hpos, hcub⟩
  · exact Or.inl ⟨_, Nat.le_succ _, isMorse_squaresMinimum hε hpos hH' hlabel⟩
  · exact Or.inl ⟨_, le_rfl, isMorse_squaresHeight hε hsymm hdet hv hH' hlabel⟩
  refine Or.inr ⟨_, Nat.lt_succ_self _,
    isBirth_squaresHeight hε hsymm hv hker hpos hJ hH' hlabel ?_⟩
  have hp : planeProj p (Fin.append 0 v) = v := funext fun r ↦ by simp
  rw [hC _ (ContinuousLinearMap.ext fun b ↦ by
    rw [fderiv_fderiv_squaresHeight hg, hp, hker]
    simp), show (fun r : ℝ ↦ squaresHeight ε (fun z ↦ q (z, pt)) (x + r • Fin.append 0 v)) =
      fun r ↦ q (planeProj p x + r • v, pt) + ∑ a, ε a * x (Fin.castAdd 2 a) ^ 2 from
    funext fun r ↦ by simp [squaresHeight, hp]]
  rwa [iteratedDeriv_succ', deriv_add_const', ← iteratedDeriv_succ']

/-- **Members with the Morse points and the births of the exchange** lie in the step two above
the negative squares. -/
theorem markedMember_mem_of_folds (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1)
    (hm : ∀ pt, ∀ z ∈ G.box pt, (∀ r, fderiv ℝ q (z, pt) (Pi.single r 1, 0) = 0) →
      q (z, pt) ∈ G.span 2 pt → HasExchangeForm q z pt ∨ HasExchangeFold q z pt)
    (L : SimplexCategoryᵒᵖ) (w : (SSet.codisc E).obj L) :
    (memberStep j p (negativeCount ε + 2)).Mem
      ((markedMember ε (exchangeMark j ε) h hε).app L w) :=
  markedMember_mem ε _ h hε rfl (fun pt x hz hs hd J hH hl hJ hC ↦ by
    obtain ⟨hval, hcrit⟩ := exists_plane_critical ε h hε hd
    exact isInFiltration_of_folds h.smooth hε (hm pt _ hz hcrit (hval ▸ hs)) hJ hH
      (funext fun a ↦ funext fun b ↦ by simp [hl, exchangeMark]) hC) L w

namespace ModelTheory

variable (ε) (S : Sub (memberTangles j p)) {C : Diagram (j + 1 + (p + 2))} (y : S.toDiagram ⟶ C)
  (hε : ∀ a, |ε a| = 1) (hS : memberStep j p 0 ≤ S)

/-- **With the mark of the exchange the values allow its births** on the classes which contain the
step two above the negative squares. -/
theorem allowsFolds_ofTang (hS' : memberStep j p (negativeCount ε + 2) ≤ S) :
    (ofTang ε (exchangeMark j ε) S y rfl hε hS).AllowsFolds :=
  fun h hm ↦ ⟨h, fun L v ↦ hS' _ (markedMember_mem_of_folds h hε hm L v)⟩

end ModelTheory

end TangleGeneral.Values
