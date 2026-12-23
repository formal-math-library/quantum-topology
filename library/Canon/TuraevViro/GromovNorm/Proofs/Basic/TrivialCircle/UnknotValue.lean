/-
The bracket of a coloured round circle with a vertical framing, and a bound for the colours.
-/
import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundVanishing
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured

/-!
# The coloured trivial circle

Threading a polynomial along a horizontal round circle framed upwards gives its value at
`-A² - A⁻²`.  When `|A| = 1` the colour `n` has there a value of norm at most `n + 1`.

## Main results

* `Canon.SkeinModule.spaceBracket_threadEach_roundCircle`
* `Canon.norm_eval_chebyshevS_neg_le`
-/

noncomputable section

open Set Function Polynomial Canon.SkeinModule
open Canon.Skein (vertical threadEach_affine threadEach_scale)
open scoped Manifold ContDiff Polynomial Real

namespace Canon

/-- At a number of norm one the colour `n` of a trivial circle has norm at most `n + 1`. -/
theorem norm_eval_chebyshevS_neg_le {a : ℂˣ} (ha : ‖(a : ℂ)‖ = 1) (n : ℕ) :
    ‖(Chebyshev.S ℂ (n : ℤ)).eval (-((a : ℂ) ^ 2 + ((a⁻¹ : ℂˣ) : ℂ) ^ 2))‖ ≤ n + 1 := by
  set z : ℂ := -(a : ℂ) ^ 2 with hz
  have hx : -((a : ℂ) ^ 2 + ((a⁻¹ : ℂˣ) : ℂ) ^ 2) = z + z⁻¹ := by
    rw [hz, inv_neg, ← inv_pow, Units.val_inv_eq_inv_val]
    ring
  have hz0 : z ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ a.ne_zero)
  have hz1 : ‖z‖ = 1 := by rw [hz, norm_neg, norm_pow, ha, one_pow]
  rw [hx]
  set s : ℕ → ℂ := fun k => (Chebyshev.S ℂ (k : ℤ)).eval (z + z⁻¹) with hs
  have key : ∀ k, s (k + 1) = z ^ (k + 1) + z⁻¹ * s k ∧ ‖s k‖ ≤ k + 1 := fun k => by
    induction k with
    | zero => simp [hs]
    | succ k ih =>
      have hn : ‖s (k + 1)‖ ≤ k + 1 + 1 := by
        rw [ih.1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow, norm_mul, norm_inv, hz1, one_pow, inv_one, one_mul]
        linarith [ih.2]
      refine ⟨?_, by push_cast; exact hn⟩
      have hrec : s (k + 2) = (z + z⁻¹) * s (k + 1) - s k := by
        simp only [hs]
        push_cast
        rw [Chebyshev.S_add_two, eval_sub, eval_mul, eval_X]
      rw [hrec, ih.1, pow_succ z (k + 1)]
      field_simp
      ring
  exact (key n).2

namespace SkeinModule

variable {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}

/-- **The coloured round circle.**  A polynomial threaded along the circle of radius `2` about the
vertical axis, framed upwards, has the value of that polynomial at a trivial circle. -/
theorem spaceBracket_threadEach_roundCircle (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (i : Fin L.numComponents) (hL : ∀ j, j = i) {c : ℝ} (hc : 0 < c)
    (hband : ∀ t, L.band i t = (⟨!₂[2 * Real.cos (2 * π * t), 2 * Real.sin (2 * π * t), 0],
      c • vertical⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
    (P : Fin L.numComponents → R[X]) :
    Skein.SpaceBracket.spaceBracket A (threadEach (standardOrientation 3) A L P) =
      (P i).eval (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) := by
  set v : EuclideanSpace ℝ (Fin 3) := !₂[3, 0, 1 / 2] with hv
  obtain ⟨g₁, g₂, g₃, hg⟩ :=
    threadEach_affine (A := A) L (show (0 : ℝ) < 3 / 4 by norm_num) v P
  let L₁ := L.map g₁ g₂ g₃
  let P₁ : Fin L₁.numComponents → R[X] := P
  have hk : 0 < 3 / 8 * (√2)⁻¹ / (3 / 4 * c) := by positivity
  obtain ⟨L₂, e', he'i, -, hL₂⟩ :=
    threadEach_scale (o := standardOrientation 3) (A := A) L₁ i hk P₁
  obtain ⟨L₀, e, he, hrest⟩ := SolidTorus.exists_outside L₂ (e' i) (τ := RoundTube.tube)
    fun j hj => absurd ((e'.apply_symm_apply j).symm.trans (congrArg e' (hL _))) hj
  have : IsEmpty (Fin L₀.numComponents) := by
    have h1 : Fintype.card (Fin L.numComponents) ≤ 1 :=
      Fintype.card_le_one_iff.2 fun a b => (hL a).trans (hL b).symm
    have h2 := Fintype.card_congr (e.trans e'.symm)
    simp only [Fintype.card_fin] at h1 h2
    have h3 : L₁.numComponents = L.numComponents := rfl
    rw [show L₀.numComponents = 0 by omega]
    exact Fin.isEmpty'
  have hcore : ∀ t, L₂.band (e' i) t = tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) RoundTube.tube
      ((SolidTorus.coreLink 0).band (0 : Fin 1) t) := fun t => by
    rw [RoundTube.tangentMap_tube_coreLink, he'i]
    show (⟨(3 / 4 : ℝ) • (L.band i t).proj + v,
      (3 / 8 * (√2)⁻¹ / (3 / 4 * c)) • mfderiv (𝓡 3) (𝓡 3) (fun q => (3 / 4 : ℝ) • q + v)
        (L.band i t).proj (L.band i t).2⟩ :
          TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = _
    rw [hband t, mfderiv_eq_fderiv]
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · ext k
      fin_cases k <;> simp [hv] <;> ring
    · show (3 / 8 * (√2)⁻¹ / (3 / 4 * c)) • fderiv ℝ (fun q => (3 / 4 : ℝ) • q + v) _
        (c • vertical) = _
      have hf : ∀ x, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => (3 / 4 : ℝ) • q + v)
          ((3 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x := fun x =>
        ((hasFDerivAt_id x).fun_const_smul _).add_const v
      rw [(hf _).fderiv]
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        smul_smul]
      congr 1
      field_simp
  rw [← hg]
  show Skein.SpaceBracket.spaceBracket A (threadEach _ A L₁ P₁) = _
  rw [← hL₂, SolidTorus.threadEach_eq_union₂ RoundTube.contMDiff_tube RoundTube.tube_injective
    RoundTube.isOrientationPreserving_tube he hrest 0 hcore,
    show (P₁ ∘ e'.symm) (e' i) = P i from congrArg P₁ (e'.symm_apply_apply i),
    show SolidTorus.shearedCurve A 0 (1, 0) = Skein.Torus.threaded A 1 0 by
      simp [SolidTorus.shearedCurve]]
  set e₀ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval) :=
    FramedLink.emptyLink _ _
  have hQ : (fun j => (P₁ ∘ e'.symm) (e (Fin.natAdd 1 j))) =
      fun _ : Fin L₀.numComponents => Polynomial.X := _root_.funext fun j => isEmptyElim j
  rw [hQ, threadEach_X]
  erw [mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
    (L' := e₀.map RoundTube.contMDiff_lowerShell RoundTube.lowerShell_injective
      RoundTube.isOrientationPreserving_lowerShell.injective_mfderiv)
    ((iUnion_eq_empty.2 fun j => isEmptyElim j).trans
      (iUnion_eq_empty.2 fun j => j.elim0).symm))]
  erw [RoundTube.union_eq_skein_mul]
  rw [← SkeinAlgebra.one_eq_mk, mul_one,
    RoundTube.map_skein_aeval _ (Skein.SpaceBracket.spaceBracket_empty A)]

end SkeinModule

end Canon

end
