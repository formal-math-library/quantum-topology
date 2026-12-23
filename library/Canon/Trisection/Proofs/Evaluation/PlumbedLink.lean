/-
Plumbed links with the circles of the dots.
-/
import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Trisection.Proofs.Evaluation.PlumbingDot

/-!
# Plumbed links with circles of dots

A plumbed link with circles of dots at some of the handles, squeezed, is isotopic with the
blackboard framings to the link before the squeeze.

## Main definitions

* `HandleCalculus.IsPlumbed.squeezedLink`: the link at a strength of the squeeze.
* `HandleCalculus.IsPlumbed.dottedLink`: the link before the squeeze.

## Main results

* `HandleCalculus.IsPlumbed.isIsotopicVia_squeezedLink`: the two are isotopic.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology

namespace HandleCalculus

open Canon

/-- A smooth family of links with immersed shadows is an isotopy of their blackboard framings. -/
theorem isIsotopicVia_blackboard_of_family {m : ℕ}
    {H : ℝ → Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ∀ j, ContDiff ℝ ∞ (uncurry fun u => H u j)) {U : ℝ} (hU : U ∈ Ico (0 : ℝ) 1)
    (hp : ∀ u ∈ Ico (0 : ℝ) 1, ∀ j, Periodic (H u j) 1)
    (hd : ∀ u ∈ Ico (0 : ℝ) 1, ∀ j t, deriv (H u j) t ≠ 0)
    (heq : ∀ u ∈ Ico (0 : ℝ) 1, ∀ i j s t, H u i s = H u j t → i = j ∧ ∃ k : ℤ, t = s + k)
    (himm : ∀ u ∈ Ico (0 : ℝ) 1, ∀ j t, deriv (fun s => (H u j s 0, H u j s 1)) t ≠ 0)
    (L L' : Canon.Link) (hL : ∀ j t, deriv (L.shadow j) t ≠ 0)
    (hL' : ∀ j t, deriv (L'.shadow j) t ≠ 0) (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (eL : Fin L.numComponents ≃ Fin m) (h0 : ∀ j, L.curve j = H 0 (eL j))
    (h1 : ∀ j, L'.curve (e j) = H U (eL j)) :
    (L.blackboard hL).IsIsotopicVia (L'.blackboard hL') e := by
  let σ : ℝ → ℝ := fun s => U * Real.smoothTransition s
  have hσ : ∀ s, σ s ∈ Ico (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg hU.1 (Real.smoothTransition.nonneg s),
      lt_of_le_of_lt (mul_le_of_le_one_right hU.1 (Real.smoothTransition.le_one s)) hU.2⟩
  have hG : ∀ j, ContDiff ℝ ∞ (uncurry fun s => H (σ s) j) := fun j =>
    (hH j).comp
      (((contDiff_const.mul Real.smoothTransition.contDiff).comp contDiff_fst).prodMk contDiff_snd)
  have hD : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (H (σ p.1) j) p.2 := fun j => by
    have he : (fun p : ℝ × ℝ => deriv (H (σ p.1) j) p.2) =
        fun p => fderiv ℝ (uncurry fun s => H (σ s) j) p (0, 1) := by
      funext p
      have h' : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (((hG j).differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.2 h').deriv
    rw [he]
    exact ((hG j).fderiv_right (by norm_num)).clm_apply contDiff_const
  let Ls : ℝ → Canon.Link := fun s =>
    ⟨m, H (σ s), fun j => (hH j).comp (contDiff_const.prodMk contDiff_id), hp _ (hσ s),
      hd _ (hσ s), heq _ (hσ s)⟩
  have e0 : σ 0 = 0 := by simp [σ]
  have e1 : σ 1 = U := by simp [σ]
  refine SpatialFramedLink.isIsotopicVia_of_family (F := L.blackboard hL) (G := L'.blackboard hL') e
    (H := fun j s => H (σ s) (eL j)) (W := fun j s => blackboardField (H (σ s) (eL j)))
    (fun j => hG (eL j)) (fun j => ?_) (fun j s => hp _ (hσ s) (eL j))
    (fun j s => hd _ (hσ s) (eL j))
    (fun s i j a b hab => ((heq _ (hσ s)) _ _ a b hab).imp_left (eL.injective ·))
    (fun j s => ((Ls s).blackboard (himm _ (hσ s))).isFraming (eL j))
    (fun j => (congrArg (H · (eL j)) e0).trans (h0 j).symm)
    (fun j => (congrArg (fun s => blackboardField (H s (eL j))) e0).trans
      (congrArg blackboardField (h0 j)).symm)
    (fun j => (congrArg (H · (eL j)) e1).trans (h1 j).symm)
    (fun j => (congrArg (fun s => blackboardField (H s (eL j))) e1).trans
      (congrArg blackboardField (h1 j)).symm)
  have hl : ∀ l : Fin 3, ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (H (σ p.1) (eL j)) p.2 l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp (hD (eL j))
  refine contDiff_euclidean.2 fun l => ?_
  fin_cases l
  exacts [(hl 1).neg, hl 0, contDiff_const]

namespace IsPlumbed

variable {n : ℕ} {P : PlumbingCharts n} {M : Canon.Link} (h : IsPlumbed P M) {q : ℕ}
  (d : Fin q → Fin n) (hd : Injective d)

variable (P M) in
/-- The components: those of the link, squeezed, and the circles at the handles `d`. -/
def squeezedCurve (u : ℝ) : Fin (M.numComponents + q) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  Fin.append (fun j t => P.squeeze u (M.curve j t)) fun i => P.dot u (d i)

include h in
/-- The components are smooth, jointly in the strength. -/
theorem contDiff_squeezedCurve (j : Fin (M.numComponents + q)) :
    ContDiff ℝ ∞ (uncurry fun u => squeezedCurve P M d u j) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [squeezedCurve, Fin.append_left]
    exact h.contDiff_squeeze_curve j
  | right i =>
    simp only [squeezedCurve, Fin.append_right]
    exact P.contDiff_dot (d i)

include h in
/-- The shadows of the components are immersed. -/
theorem deriv_squeezedCurve {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (j : Fin (M.numComponents + q))
    (t : ℝ) :
    deriv (fun s => (squeezedCurve P M d u j s 0, squeezedCurve P M d u j s 1)) t ≠ 0 := by
  induction j using Fin.addCases with
  | left j =>
    simp only [squeezedCurve, Fin.append_left]
    exact h.deriv_squeeze_curve hu j t
  | right i =>
    simp only [squeezedCurve, Fin.append_right]
    exact P.deriv_dot hu (d i) t

/-- The squeezed link with the circles of the dots. -/
def squeezedLink (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : Canon.Link where
  numComponents := M.numComponents + q
  curve := squeezedCurve P M d u
  smooth j := (h.contDiff_squeezedCurve d j).comp (contDiff_const.prodMk contDiff_id)
  periodic j := by
    induction j using Fin.addCases with
    | left j =>
      simp only [squeezedCurve, Fin.append_left]
      exact fun t => congrArg (P.squeeze u) (M.periodic j t)
    | right i =>
      simp only [squeezedCurve, Fin.append_right]
      exact P.periodic_dot u (d i)
  deriv_ne_zero j t h0 := by
    have hdiff : Differentiable ℝ (squeezedCurve P M d u j) :=
      ((h.contDiff_squeezedCurve d j).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)
    have hl : ∀ l : Fin 3, HasDerivAt (fun s => squeezedCurve P M d u j s l) 0 t := by
      intro l
      exact ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t
        (hdiff t).hasDerivAt).congr_deriv (by rw [h0, map_zero])
    exact h.deriv_squeezedCurve d hu j t (((hl 0).prodMk (hl 1)).deriv.trans rfl)
  eq_imp i j s t he := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [squeezedCurve, Fin.append_left] at he
        obtain ⟨rfl, hk⟩ := M.eq_imp i j s t (P.injective_squeeze hu he)
        exact ⟨rfl, hk⟩
      | right j =>
        simp only [squeezedCurve, Fin.append_left, Fin.append_right] at he
        exact (h.squeeze_ne_dot hu i s (d j) t he).elim
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [squeezedCurve, Fin.append_left, Fin.append_right] at he
        exact (h.squeeze_ne_dot hu j t (d i) s he.symm).elim
      | right j =>
        simp only [squeezedCurve, Fin.append_right] at he
        obtain ⟨hij, hk⟩ := P.dot_eq_imp hu he
        exact ⟨congrArg _ (hd hij), hk⟩

/-- The shadow of the squeezed link is immersed. -/
theorem immersed_squeezedLink (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1)
    (j : Fin (h.squeezedLink d hd u hu).numComponents) (t : ℝ) :
    deriv ((h.squeezedLink d hd u hu).shadow j) t ≠ 0 :=
  h.deriv_squeezedCurve d hu j t

/-- The plumbed link with the circles of the dots. -/
def dottedLink : Canon.Link := h.squeezedLink d hd 0 (left_mem_Ico.2 one_pos)

/-- Its first components are those of the plumbed link. -/
theorem dottedLink_curve_castAdd (j : Fin M.numComponents) :
    (h.dottedLink d hd).curve (Fin.castAdd q j) = M.curve j :=
  funext fun t => by
    show squeezedCurve P M d 0 (Fin.castAdd q j) t = _
    simp [squeezedCurve, P.squeeze_zero]

/-- Its further components are the circles. -/
theorem dottedLink_curve_natAdd (i : Fin q) :
    (h.dottedLink d hd).curve (Fin.natAdd M.numComponents i) = P.dot 0 (d i) := by
  show squeezedCurve P M d 0 (Fin.natAdd M.numComponents i) = _
  simp [squeezedCurve]

/-- The shadow of the link with the circles is immersed. -/
theorem immersed_dottedLink (j : Fin (h.dottedLink d hd).numComponents) (t : ℝ) :
    deriv ((h.dottedLink d hd).shadow j) t ≠ 0 :=
  h.immersed_squeezedLink d hd 0 _ j t

/-- The plumbed link with the circles with its blackboard framing. -/
def dottedFramedLink : SpatialFramedLink :=
  (h.dottedLink d hd).blackboard (h.immersed_dottedLink d hd)

/-- Squeezing is an isotopy of the links with their blackboard framings. -/
theorem isIsotopicVia_squeezedLink (U : ℝ) (hU : U ∈ Ico (0 : ℝ) 1) :
    (h.dottedFramedLink d hd).IsIsotopicVia
      ((h.squeezedLink d hd U hU).blackboard (h.immersed_squeezedLink d hd U hU))
      (Equiv.refl _) :=
  isIsotopicVia_blackboard_of_family (fun j => h.contDiff_squeezedCurve d j) hU
    (fun u hu => (h.squeezedLink d hd u hu).periodic)
    (fun u hu => (h.squeezedLink d hd u hu).deriv_ne_zero)
    (fun u hu => (h.squeezedLink d hd u hu).eq_imp)
    (fun _ hu => h.deriv_squeezedCurve d hu) _ _ _ _ _ (Equiv.refl _) (fun _ => rfl) fun _ => rfl

end IsPlumbed

end HandleCalculus
