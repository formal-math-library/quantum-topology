import Canon.Other.Proofs.Lemmas.Skein.Slide.ColourVanishing
import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundTube
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.Skein.Torus.Spanning

/-!
# The colour `r - 1` vanishes on round circles and so on every knot

The round tube carries the core to the circle of radius `3 / 2` lifted by `1 / 2`, framed upwards.
So every linear functional that is one on the empty link kills the colour `r - 1` on that circle
at a `4r`-th root of unity, given that threaded curves span the skein algebra of the torus.

## Main results

* `Canon.RoundTube.isRoundVanishing`
* `Canon.Skein.SpaceBracket.spaceBracket_threadEach_colour_eq_zero`
-/

noncomputable section

open Module Real Set Function Canon.SkeinModule
open scoped Manifold ContDiff Topology Polynomial

namespace Canon.RoundTube

variable {R : Type*} [CommRing R] {A : Rˣ}

open SolidTorus (coreLink windingCurve windingFraming coverPoint)
open Skein (threadEach_affine threadEach_scale roundBand vertical)

/-- The tube carries the framed core to the lifted round circle, framed upwards. -/
lemma tangentMap_tube_coreLink (t : ℝ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) tube ((coreLink 0).band (0 : Fin 1) t) =
      (⟨!₂[3 + 3 / 2 * cos (2 * π * t), 3 / 2 * sin (2 * π * t), 1 / 2],
        (3 / 8 * (√2)⁻¹) • vertical⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := by
  show tangentMap _ _ (spin ∘ SolidTorus.tube) _ = _
  rw [tangentMap_comp_at _ (contMDiff_spin.mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_tube.mdifferentiableAt (by simp)),
    SolidTorus.tangentMap_tube_coreLink t (0 : Fin 1), tangentMap_spin_coverPoint,
    fderiv_spinLift]
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show spinLift (windingCurve 1 0 0 t) = _
    simp [spinLift, windingCurve]
  · show !₂[_, _, _] = _
    ext k
    fin_cases k <;> simp [windingCurve, windingFraming, SolidTorus.turn, vertical,
      Real.sqrt_div_self]

/-- At a `4r`-th root of unity a linear functional with value one on the empty link kills the
colour `r - 1` on the round circle beside anything that meets its axis only near it. -/
theorem isRoundVanishing
    (hspan : Submodule.span R (insert (1 : SkeinAlgebra Skein.Torus.orientation R A)
      (range fun v : ℤ × ℤ => Skein.Torus.threaded A v.1 v.2)) = ⊤)
    (ε : SkeinModule (standardOrientation 3) R A →ₗ[R] R)
    (hε : ε (SkeinModule.mk _ R A (FramedLink.emptyLink _ _)) = 1)
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) :
    Skein.IsRoundVanishing ε ((r : ℤ) - 1) := by
  intro L i P c hc hP hband hfar
  set v : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1 / 2] with hv
  obtain ⟨g₁, g₂, g₃, hg⟩ := threadEach_affine (A := A) L one_pos v P
  let L₁ := L.map g₁ g₂ g₃
  let P₁ : Fin L₁.numComponents → R[X] := P
  have hk : 0 < 3 / 8 * (√2)⁻¹ / c := by positivity
  obtain ⟨L₂, e', he'i, he', hL₂⟩ :=
    threadEach_scale (o := standardOrientation 3) (A := A) L₁ i hk P₁
  obtain ⟨L₀, e, he, hrest⟩ := SolidTorus.exists_outside L₂ (e' i) (τ := tube) fun j hj t => by
    obtain ⟨j, rfl⟩ := e'.surjective j
    have hne : j ≠ i := fun h => hj (congrArg e' h)
    show (L₂.band (e' j) t).proj ∉ _
    rw [he' j hne]
    show (1 : ℝ) • L.curve j t + v ∉ _
    rw [closure_range_tube, one_smul]
    rintro ⟨x, hx : ‖x.2‖ ≤ 1, e⟩
    have hax : spin x 0 ≠ 3 ∨ spin x 1 ≠ 0 := (range_spin.le (mem_range_self x) :)
    have h8 : ‖L.curve j t - !₂[3, 0, 0]‖ < 8 := by
      have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hx)
      have him := abs_le.1 ((Complex.abs_im_le_norm _).trans hx)
      have hE : exp (x.2.im / 4) ≤ 3 := by
        refine (exp_le_exp.2 (show x.2.im / 4 ≤ 1 / 4 by linarith)).trans ?_
        exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
          (by norm_num)
      have hu : (x.1 : ℂ).re ^ 2 + (x.1 : ℂ).im ^ 2 = 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
      rw [show L.curve j t = spin x - v from eq_sub_of_add_eq e.symm, EuclideanSpace.norm_eq,
        Real.sqrt_lt' (by norm_num), Fin.sum_univ_three]
      simp [spin, hv, mul_pow]
      nlinarith [mul_self_le_mul_self (exp_pos (x.2.im / 4)).le hE,
        mul_le_mul hre.2 hre.2, hu]
    obtain ⟨h0, h1⟩ := hfar j hne t h8
    rw [e] at hax
    simp [hv, h0, h1] at hax
  have hcore : ∀ t, L₂.band (e' i) t = tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) tube
      ((coreLink 0).band (0 : Fin 1) t) := fun t => by
    rw [tangentMap_tube_coreLink, he'i]
    show (⟨(1 : ℝ) • (L.band i t).proj + v,
      (3 / 8 * (√2)⁻¹ / c) • mfderiv (𝓡 3) (𝓡 3) (fun q => (1 : ℝ) • q + v) (L.band i t).proj
        (L.band i t).2⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = _
    rw [hband t, mfderiv_eq_fderiv]
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show (1 : ℝ) • (roundBand c t).proj + v = _
      ext k
      fin_cases k <;> simp [roundBand, hv]
    · show (3 / 8 * (√2)⁻¹ / c) • fderiv ℝ (fun q => (1 : ℝ) • q + v) (roundBand c t).proj
        (c • vertical) = _
      simp [smul_smul, hc.ne']
  rw [← hg]
  show ε (threadEach _ A L₁ P₁) = 0
  rw [← hL₂, SolidTorus.threadEach_eq_union₂ contMDiff_tube tube_injective
    isOrientationPreserving_tube he hrest 0 hcore,
    show (P₁ ∘ e'.symm) (e' i) = _ from (congrArg P₁ (e'.symm_apply_apply i)).trans hP,
    show SolidTorus.shearedCurve A 0 (1, 0) = Skein.Torus.threaded A 1 0 by
      simp [SolidTorus.shearedCurve]]
  exact colour_union_eq_zero hspan ε hε hreg hr hA _

end Canon.RoundTube

namespace Canon.Skein.SpaceBracket

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- At a `4r`-th root of unity at which `A² - A⁻²` and `r` are regular, a link in space with the
colour `r - 1` on one of its components has bracket zero. -/
theorem spaceBracket_threadEach_colour_eq_zero
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (i : Fin L.numComponents)
    (P : Fin L.numComponents → R[X]) (hP : P i = Polynomial.Chebyshev.S R ((r : ℤ) - 1)) :
    spaceBracket A (threadEach (standardOrientation 3) A L P) = 0 := by
  refine IsRoundVanishing.eq_zero hr hA hrr (RoundTube.isRoundVanishing
    (top_le_iff.1 ((Torus.top_le_span_threadedFamily A).trans (Submodule.span_mono ?_)))
    _ (spaceBracket_empty A) hreg hr hA) L i P hP
  rintro _ ⟨_ | v, rfl⟩
  exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨v.1, rfl⟩]

end Canon.Skein.SpaceBracket
