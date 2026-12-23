/-
A coloured meridian of a coloured tube beside a link changes a sum of squared values at most by a
polynomial factor.
-/
import Canon.Other.Proofs.Lemmas.Skein.Slide.MovedCoreMeridian
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.MeridianPairErasure
import Canon.Other.Proofs.Manifold.Oriented
import Canon.TuraevViro.GromovNorm.Proofs.Basic.TrivialCircle.UnknotValue

/-!
# A meridian of one of the tubes

Let a link consist of the core of a tube, a meridian of it framed along the tube, and components
off the tube.  A colour on the meridian multiplies the coloured core by a number of norm at most
the colour plus one.

## Main results

* `Canon.SkeinModule.sum_norm_sq_threadEach_meridian_le`
-/

noncomputable section

open Set Function Polynomial
open Canon.SolidTorus (coverPoint coverLink coreLink windingCurve windingFraming
  isCoverLink_movedCoreMeridian threadEach_coverLink_movedCoreMeridian)
open scoped Manifold ContDiff

namespace Canon

/-- At a number of norm one a colour on a meridian acts by a number of norm at most the colour
plus one. -/
theorem norm_eval_chebyshevS_meridianValue_le {a : ℂˣ} (ha : ‖(a : ℂ)‖ = 1) (n j : ℕ) :
    ‖(Chebyshev.S ℂ (j : ℤ)).eval (SolidTorus.meridianValue a n)‖ ≤ j + 1 := by
  have h : SolidTorus.meridianValue a n = -(((a ^ (n + 1) : ℂˣ) : ℂ) ^ 2 +
      (((a ^ (n + 1))⁻¹ : ℂˣ) : ℂ) ^ 2) := by
    have e : (2 * (n : ℤ) + 2) = (((n + 1) * 2 : ℕ) : ℤ) := by push_cast; ring
    rw [SolidTorus.meridianValue, e, zpow_neg, zpow_natCast, pow_mul]
    simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow]
    ring
  rw [h]
  exact norm_eval_chebyshevS_neg_le (by rw [Units.val_pow_eq_pow_val, norm_pow, ha, one_pow]) j

namespace SkeinModule

variable {X : ClosedOrientedManifold 3} {k m : ℕ} {a : ℂˣ}

/-- **A meridian of a tube.**  The components of `C` are the core of a tube, the components of `K`,
which miss the tube, and a meridian of the core; those of `C'` are all but the meridian.  Then the
sum of squared coloured values of `C` is at most `m³` times that of `C'`. -/
theorem sum_norm_sq_threadEach_meridian_le (ha : ‖(a : ℂ)‖ = 1)
    (Φ : SkeinModule X.orientation ℂ a →ₗ[ℂ] ℂ) {τ : Circle × ℂ → X.carrier}
    (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
    (ho : IsOrientationPreserving SolidTorus.orientation X.orientation τ)
    (K : FramedLink (𝓡 3) X.carrier) (eK : Fin k ≃ Fin K.numComponents)
    (hK : Disjoint K.image (range τ))
    (C C' : FramedLink (𝓡 3) X.carrier) (eC : Fin (k + 2) ≃ Fin C.numComponents)
    (eC' : Fin (k + 1) ≃ Fin C'.numComponents)
    (hb : ∀ j u, C'.band (eC' j) u = C.band (eC j.castSucc) u)
    (hcore : ∀ u, C.band (eC 0) u = tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ
      ((coreLink 0).band (0 : Fin 1) u))
    (hrest : ∀ i u, C.band (eC i.succ.castSucc) u = K.band (eK i) u)
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : η ≠ 0)
    (hmer : ∀ u, C.band (eC (Fin.last (k + 1))) u = tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ
      (coverPoint (windingCurve 0 1 ρ u) (windingFraming 1 η 0 u))) :
    ∑ c : Fin (k + 2) → Fin m, ‖Φ (threadEach X.orientation a C
        fun i => Chebyshev.S ℂ ((c (eC.symm i) : ℕ) : ℤ))‖ ^ 2 ≤
      (m : ℝ) ^ 3 * ∑ c : Fin (k + 1) → Fin m, ‖Φ (threadEach X.orientation a C'
        fun i => Chebyshev.S ℂ ((c (eC'.symm i) : ℕ) : ℤ))‖ ^ 2 := by
  let P₂ := coverLink (isCoverLink_movedCoreMeridian (θ := 0) (w := 0) (η := η) (u := 1) hρ
    one_ne_zero (.inl hη))
  let P₁ := coreLink 0
  have hdis : ∀ L : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      Disjoint (L.map hτ hi ho.injective_mfderiv).image K.image := fun L => by
    rw [FramedLink.image_map]
    exact (hK.mono_right (image_subset_range _ _)).symm
  let e₂ : Fin (2 + K.numComponents) ≃ Fin C.numComponents :=
    (finSumFinEquiv.symm.trans
      (({ toFun := Sum.elim ![0, Fin.last (k + 1)] fun i => (eK.symm i).succ.castSucc
          invFun := Fin.lastCases (Sum.inl 1) (Fin.cases (Sum.inl 0) fun i => Sum.inr (eK i))
          left_inv := by
            rintro (i | i)
            · revert i
              refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
              · show Fin.lastCases (motive := fun _ => Fin 2 ⊕ Fin K.numComponents) _ _
                  (Fin.castSucc (0 : Fin (k + 1))) = _
                rw [Fin.lastCases_castSucc]
                rfl
              · simp
            · simp only [Sum.elim_inr, Fin.lastCases_castSucc, Fin.cases_succ,
                Equiv.apply_symm_apply]
          right_inv := fun j => by
            induction j using Fin.lastCases with
            | last => simp
            | cast j =>
              simp only [Fin.lastCases_castSucc]
              induction j using Fin.cases <;> simp } :
        Fin 2 ⊕ Fin K.numComponents ≃ Fin (k + 2)).trans eC))
  let e₁ : Fin (1 + K.numComponents) ≃ Fin C'.numComponents :=
    (finSumFinEquiv.symm.trans
      (({ toFun := Sum.elim (fun _ => 0) fun i => (eK.symm i).succ
          invFun := Fin.cases (Sum.inl 0) fun i => Sum.inr (eK i)
          left_inv := by
            rintro (i | i)
            · exact congrArg Sum.inl (Subsingleton.elim _ _)
            · simp
          right_inv := fun j => by induction j using Fin.cases <;> simp } :
        Fin 1 ⊕ Fin K.numComponents ≃ Fin (k + 1)).trans eC'))
  have h₂0 : e₂ (Fin.castAdd K.numComponents (0 : Fin 2)) = eC 0 := by simp [e₂]
  have h₂1 : e₂ (Fin.castAdd K.numComponents (1 : Fin 2)) = eC (Fin.last (k + 1)) := by simp [e₂]
  have h₂K : ∀ i, e₂ (Fin.natAdd 2 i) = eC (eK.symm i).succ.castSucc := fun i => by simp [e₂]
  have h₁0 : ∀ i, e₁ (Fin.castAdd K.numComponents (i : Fin 1)) = eC' 0 := fun i => by simp [e₁]
  have h₁K : ∀ i, e₁ (Fin.natAdd 1 i) = eC' (eK.symm i).succ := fun i => by simp [e₁]
  have hb₂ : ∀ i u, C.band (e₂ i) u =
      ((P₂.map hτ hi ho.injective_mfderiv).union K (hdis P₂)).band i u := fun i u => by
    show _ = Fin.append (P₂.map hτ hi ho.injective_mfderiv).band K.band i u
    induction i using Fin.addCases with
    | left i =>
      erw [Fin.append_left]
      revert i
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · erw [h₂0, hcore u]
        rfl
      · erw [h₂1, hmer u]
        show _ = tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ (coverPoint
          (((0 : ℝ), (0 : ℂ)) + windingCurve 0 1 ρ u) (windingFraming 1 η ((0 : ℝ) : ℂ) u))
        rw [Prod.mk_zero_zero, zero_add, Complex.ofReal_zero]
    | right i =>
      erw [Fin.append_right, h₂K]
      rw [hrest, eK.apply_symm_apply]
  have hb₁ : ∀ i u, C'.band (e₁ i) u =
      ((P₁.map hτ hi ho.injective_mfderiv).union K (hdis P₁)).band i u := fun i u => by
    show _ = Fin.append (P₁.map hτ hi ho.injective_mfderiv).band K.band i u
    induction i using Fin.addCases with
    | left i =>
      erw [Fin.append_left, h₁0]
      rw [hb, Fin.castSucc_zero, hcore]
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rfl
    | right i =>
      erw [Fin.append_right, h₁K]
      rw [hb, hrest, eK.apply_symm_apply]
  set g : (Fin (k + 1) → Fin m) → ℝ := fun c => ‖Φ (threadEach X.orientation a C'
    fun i => Chebyshev.S ℂ ((c (eC'.symm i) : ℕ) : ℤ))‖ ^ 2
  have key : ∀ p : Fin m × (Fin (k + 1) → Fin m), ‖Φ (threadEach X.orientation a C fun i =>
      Chebyshev.S ℂ ((Fin.snoc (α := fun _ => Fin m) p.2 p.1 (eC.symm i) : ℕ) : ℤ))‖ ^ 2
      ≤ (m : ℝ) ^ 2 * g p.2 := fun ⟨j, c⟩ => by
    set S : Fin K.numComponents → ℂ[X] := fun i =>
      Chebyshev.S ℂ ((c (eK.symm i).succ : ℕ) : ℤ) with hS
    obtain ⟨Ψ, -, hΨ⟩ := exists_linearMap_threadEach_tube_union (A := a) hτ hi ho K hK S
    have h₂ : threadEach X.orientation a C (fun i =>
        Chebyshev.S ℂ ((Fin.snoc (α := fun _ => Fin m) c j (eC.symm i) : ℕ) : ℤ)) =
        Ψ (threadEach SolidTorus.orientation a P₂
          ![Chebyshev.S ℂ ((c 0 : ℕ) : ℤ), Chebyshev.S ℂ ((j : ℕ) : ℤ)]) := by
      refine Eq.trans (Eq.trans ?_ (threadEach_of_band_eq (R := ℂ) (o := X.orientation) (A := a) e₂
        (fun _ => false) hb₂ _)) (hΨ P₂ _ (hdis P₂))
      refine congrArg (threadEach X.orientation a C) (_root_.funext fun i => ?_)
      obtain ⟨i, rfl⟩ := e₂.surjective i
      show _ = Fin.append _ _ (e₂.symm (e₂ i))
      rw [e₂.symm_apply_apply]
      induction i using Fin.addCases with
      | left i =>
        erw [Fin.append_left]
        revert i
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · erw [h₂0]
          rw [eC.symm_apply_apply, show (0 : Fin (k + 2)) = Fin.castSucc 0 from rfl,
            Fin.snoc_castSucc]
          rfl
        · erw [h₂1]
          rw [eC.symm_apply_apply, Fin.snoc_last]
          rfl
      | right i =>
        erw [Fin.append_right, h₂K]
        rw [eC.symm_apply_apply, Fin.snoc_castSucc, hS]
    have h₁ : threadEach X.orientation a C' (fun i => Chebyshev.S ℂ ((c (eC'.symm i) : ℕ) : ℤ)) =
        Ψ (threadEach SolidTorus.orientation a P₁ fun _ => Chebyshev.S ℂ ((c 0 : ℕ) : ℤ)) := by
      refine Eq.trans (Eq.trans ?_ (threadEach_of_band_eq (R := ℂ) (o := X.orientation) (A := a) e₁
        (fun _ => false) hb₁ _)) (hΨ P₁ _ (hdis P₁))
      refine congrArg (threadEach X.orientation a C') (_root_.funext fun i => ?_)
      obtain ⟨i, rfl⟩ := e₁.surjective i
      show _ = Fin.append _ _ (e₁.symm (e₁ i))
      rw [e₁.symm_apply_apply]
      induction i using Fin.addCases with
      | left i =>
        erw [Fin.append_left, h₁0]
        rw [eC'.symm_apply_apply]
      | right i =>
        erw [Fin.append_right, h₁K]
        rw [eC'.symm_apply_apply, hS]
    rw [h₂, show threadEach SolidTorus.orientation a P₂
        ![Chebyshev.S ℂ ((c 0 : ℕ) : ℤ), Chebyshev.S ℂ ((j : ℕ) : ℤ)] = _ from
        threadEach_coverLink_movedCoreMeridian hρ one_ne_zero hη _ _,
      map_smul, map_smul, ← h₁, norm_smul, mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    exact (norm_eval_chebyshevS_meridianValue_le ha _ _).trans (by exact_mod_cast j.2)
  calc ∑ c : Fin (k + 2) → Fin m, ‖Φ (threadEach X.orientation a C
          fun i => Chebyshev.S ℂ ((c (eC.symm i) : ℕ) : ℤ))‖ ^ 2
      = ∑ p : Fin m × (Fin (k + 1) → Fin m), ‖Φ (threadEach X.orientation a C fun i =>
          Chebyshev.S ℂ ((Fin.snoc (α := fun _ => Fin m) p.2 p.1 (eC.symm i) : ℕ) : ℤ))‖ ^ 2 :=
        (Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (k + 2) => Fin m) _).symm
    _ ≤ ∑ p : Fin m × (Fin (k + 1) → Fin m), (m : ℝ) ^ 2 * g p.2 :=
        Finset.sum_le_sum fun p _ => key p
    _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

end SkeinModule

end Canon

end
