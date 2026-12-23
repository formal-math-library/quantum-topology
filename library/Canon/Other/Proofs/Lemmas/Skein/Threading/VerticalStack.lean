import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundTwistValue

/-!
# Threading curves at descending heights

Simple closed curves with vertical framings at descending heights, each threaded with a polynomial
of its own, give the product of the values of the polynomials at the curves, in the order of the
curves.

## Main results

* `Canon.SkeinAlgebra.threadEach_verticalBand`
-/

noncomputable section

open Set Function Polynomial Canon.Skein
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}

/-- Moving the heights and lengths of vertically framed curves at descending heights keeps the
threaded skein. -/
theorem SkeinModule.threadEach_eq_of_verticalBand {n : ℕ} (γ : Fin n → SimpleClosedCurve I F)
    {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (e : Fin n ≃ Fin L.numComponents) (e' : Fin n ≃ Fin L'.numComponents)
    {h h' : Fin n → openUnitInterval} (hh : StrictAnti h) (hh' : StrictAnti h')
    {w w' : Fin n → ℝ} (hw : ∀ j, 0 < w j) (hw' : ∀ j, 0 < w' j)
    (hL : ∀ j, L.band (e j) = (γ j).verticalBand (h j) (w j))
    (hL' : ∀ j, L'.band (e' j) = (γ j).verticalBand (h' j) (w' j)) (P : Fin n → R[X]) :
    threadEach (Skein.thickeningOrientation o) A L (P ∘ e.symm) =
      threadEach (Skein.thickeningOrientation o) A L' (P ∘ e'.symm) := by
  set τ := Real.smoothTransition
  have hmix : ∀ {x y : ℝ} (a : ℝ), 0 < x → 0 < y → 0 < (1 - τ a) * x + τ a * y := fun a hx hy => by
    have := Real.smoothTransition.nonneg a
    rcases eq_or_lt_of_le (Real.smoothTransition.le_one a) with h1 | h1
    · simp only [τ]; rw [h1]; simpa
    · simp only [τ]; nlinarith [mul_pos (sub_pos.2 h1) hx, mul_nonneg this hy.le]
  have hmem : ∀ j a, (1 - τ a) * (h j : ℝ) + τ a * (h' j : ℝ) ∈ Ioo (0 : ℝ) 1 := fun j a => by
    refine ⟨hmix a (h j).2.1 (h' j).2.1, ?_⟩
    have := hmix a (sub_pos.2 (h j).2.2) (sub_pos.2 (h' j).2.2)
    linarith
  have hsm : ∀ x y : ℝ, ContDiff ℝ ∞ fun a => (1 - τ a) * x + τ a * y := fun x y =>
    ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const)
  let Φ : Fin n → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) := fun j p =>
    (γ j).verticalBand ⟨_, hmem j p.1⟩ ((1 - τ p.1) * w j + τ p.1 * w' j) p.2
  have hs : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞ (Φ j) := fun j =>
    contMDiff_equivTangentBundleProd_symm.comp
      ((((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : F → Type _)).comp
        (γ j).contMDiff_toFun).comp contDiff_snd.contMDiff).prodMk
        ((contMDiff_height_tangent (hsm _ _) (hsm _ _) (hmem j)).comp contDiff_fst.contMDiff))
  have hb : ∀ s, IsFramedLinkBand fun j t => Φ j (s, t) := fun s =>
    isFramedLinkBand_verticalBand γ (fun j => ⟨_, hmem j s⟩) _
      (fun j => hmix s (hw j) (hw' j)) fun i j hij => Or.inr (by
        show ((_ : ℝ) < _)
        have := hmix s (sub_pos.2 (show (h j : ℝ) < h i from hh hij))
          (sub_pos.2 (show (h' j : ℝ) < h' i from hh' hij))
        linarith)
  have hfam : FramedLink.IsSmoothFamily Φ := ⟨hs, hb⟩
  have h₀ := threadEach_of_band_eq (o := Skein.thickeningOrientation o) (A := A)
    (K := hfam.member 0) (K' := L) e (fun _ => false) (fun j t => by
      show L.band (e j) t = Φ j (0, t)
      exact (congrFun (hL j) t).trans (by simp [Φ, τ])) P
  have h₁ := threadEach_of_band_eq (o := Skein.thickeningOrientation o) (A := A)
    (K := hfam.member 1) (K' := L') e' (fun _ => false) (fun j t => by
      show L'.band (e' j) t = Φ j (1, t)
      exact (congrFun (hL' j) t).trans (by simp [Φ, τ])) P
  exact h₀.trans ((hfam.threadEach_eq P 0 1).trans h₁.symm)

namespace SkeinAlgebra

/-- Curves with vertical framings at descending heights, threaded, are the product of the values
of the polynomials at the curves. -/
theorem threadEach_verticalBand : ∀ {n : ℕ} (γ : Fin n → SimpleClosedCurve I F)
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (e : Fin n ≃ Fin L.numComponents)
    {h : Fin n → openUnitInterval} (_ : StrictAnti h) {w : Fin n → ℝ} (_ : ∀ j, 0 < w j)
    (_ : ∀ j, L.band (e j) = (γ j).verticalBand (h j) (w j)) (P : Fin n → R[X]),
    (show SkeinAlgebra o R A from
        SkeinModule.threadEach (Skein.thickeningOrientation o) A L (P ∘ e.symm)) =
      (List.ofFn fun j => aeval (SkeinAlgebra.mk o R A (γ j).flatLift) (P j)).prod
  | 0, γ, L, e, h, _, w, _, _, P => by
    have hd : Pairwise fun a b : Fin 0 => Disjoint (γ a).range (γ b).range := fun a => a.elim0
    have h₁ := SkeinModule.isThreading_iff_eq_threadEach.1
      ((isThreading_flatBand_iff o R A γ hd 1 1).2 (by simp))
    refine (SkeinModule.threadEach_of_band_eq (o := Skein.thickeningOrientation o) (A := A)
      (K := ⟨0, fun c => (γ c).flatBand, isFramedLinkBand_flatBand γ hd⟩) (K' := L) e
      (fun _ => false) (fun c => c.elim0) P).trans ?_
    simp only [List.ofFn_zero, List.prod_nil]
    refine Eq.trans ?_ h₁.symm
    exact congrArg _ (funext fun c => c.elim0)
  | n + 1, γ, L, e, h, hh, w, hw, hL, P => by
    have hd : ∀ i j : Fin n, i < j → Disjoint (γ i.succ).range (γ j.succ).range ∨
        h j.succ < h i.succ := fun i j hij => Or.inr (hh (Fin.succ_lt_succ_iff.2 hij))
    let L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
      ⟨n, fun j => (γ j.succ).verticalBand (h j.succ) (w j.succ),
        isFramedLinkBand_verticalBand _ _ _ (fun j => hw _) hd⟩
    let σ : Fin (n + 1) ≃ Fin (1 + n) := finCongr (Nat.add_comm n 1)
    have hσ₀ : σ 0 = Fin.castAdd n 0 := Fin.ext (by simp [σ])
    have hσ₁ : ∀ j : Fin n, σ j.succ = Fin.natAdd 1 j := fun j =>
      Fin.ext (by simp [σ, Nat.add_comm])
    let hM : Fin (n + 1) → openUnitInterval :=
      Fin.cons (upperHalf.toFun middleHeight) fun j => lowerHalf.toFun (h j.succ)
    let wM : Fin (n + 1) → ℝ :=
      Fin.cons ((upperHalf.hi - upperHalf.lo) * 1)
        fun j => (lowerHalf.hi - lowerHalf.lo) * w j.succ
    have hanti : StrictAnti hM := Fin.strictAnti_iff_succ_lt.2 fun i => by
      rcases Fin.eq_zero_or_eq_succ (Fin.castSucc i) with h0 | ⟨k, hk⟩
      · rw [h0]
        simp only [hM, Fin.cons_zero, Fin.cons_succ]
        show lowerHalf.lo + (lowerHalf.hi - lowerHalf.lo) * (h i.succ : ℝ) <
          upperHalf.lo + (upperHalf.hi - upperHalf.lo) * (middleHeight : ℝ)
        have := (h i.succ).2.2
        simp only [lowerHalf, upperHalf, middleHeight]
        linarith
      · rw [hk]
        simp only [hM, Fin.cons_succ]
        show lowerHalf.lo + (lowerHalf.hi - lowerHalf.lo) * (h i.succ : ℝ) <
          lowerHalf.lo + (lowerHalf.hi - lowerHalf.lo) * (h k.succ : ℝ)
        have : (h i.succ : ℝ) < h k.succ := by
          rw [← hk]; exact hh Fin.castSucc_lt_succ
        simp only [lowerHalf]
        linarith
    have hwM : ∀ j, 0 < wM j := Fin.cases (by simp [wM, upperHalf]; norm_num) fun j => by
      simp only [wM, Fin.cons_succ]
      exact mul_pos (by simp [lowerHalf]) (hw _)
    have hbM : ∀ j, ((γ 0).flatLift.stack L').band (σ j) =
        (γ j).verticalBand (hM j) (wM j) := Fin.cases (by
          rw [hσ₀]
          funext t
          refine (congrFun (FramedLink.stack_band_left (γ 0).flatLift L' ⟨0, Nat.one_pos⟩) t).trans
            ?_
          rw [raise_eq_vmap]
          exact tangentMap_vmap_verticalBand upperHalf (γ 0) middleHeight 1 t) fun j => by
      rw [hσ₁]
      funext t
      refine (congrFun (FramedLink.stack_band_right (γ 0).flatLift L' j) t).trans ?_
      rw [lower_eq_vmap]
      exact tangentMap_vmap_verticalBand lowerHalf _ _ _ t
    have hP : P ∘ σ.symm = Fin.append (fun _ : Fin 1 => P 0) fun j : Fin n => P j.succ := by
      funext c
      induction c using Fin.addCases with
      | left c =>
        rw [Fin.append_left, Subsingleton.elim c 0, comp_apply, ← hσ₀, Equiv.symm_apply_apply]
      | right c => rw [Fin.append_right, comp_apply, ← hσ₁, Equiv.symm_apply_apply]
    refine (SkeinModule.threadEach_eq_of_verticalBand (L' := (γ 0).flatLift.stack L') γ e σ hh
      hanti hw hwM hL hbM P).trans ?_
    rw [List.ofFn_succ, List.prod_cons, ← threadEach_verticalBand (fun j => γ j.succ) (L := L')
      (Equiv.refl _) (h := fun j => h j.succ) (fun i j hij => hh (Fin.succ_lt_succ_iff.2 hij))
      (fun j => hw j.succ) (fun j => rfl) (fun j => P j.succ)]
    refine (congrArg (SkeinModule.threadEach _ A _) hP).trans
      ((threadEach_stack (γ 0).flatLift L' (fun _ => P 0) (fun j => P j.succ)).trans ?_)
    exact congrArg (· * _)
      (SkeinModule.isThreading_iff_eq_threadEach.1 (isThreading_flatLift (γ 0))).symm

end SkeinAlgebra

end Canon

end
