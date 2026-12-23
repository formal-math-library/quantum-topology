import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CentralFunctional
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Canon.Other.Proofs.QuantumInvariant.WRT.Pair

/-!
# The Kirby colour of level `p` in a filled shell

The Kirby colour of level `p` has all the colours below `r - 1` for `p = 2r` and the even ones
below `p - 2` for odd `p`, with the values of trivial circles as weights. At a primitive `2p`-th
root of unity the bracket beside a framed link in space with this colour on a component satisfies
the two relations of filling the tube of that component along the framing, whatever the other
colours are. At even `p` this is a summation by parts, as both the weights and the bracket vanish
at the colours `-1` and `r - 1`; at odd `p` it is the reflection of the colours.

## Main results

* `Canon.Skein.levelKirbyColour`
* `Canon.ProductToSum.Filling.fullKirbyColour_longitude`
* `Canon.ProductToSum.Filling.fullKirbyColour_turned`
* `Canon.Skein.spaceBracket_spectatorMap_levelKirbyColour_relations`
-/

noncomputable section

open Set Function Polynomial

namespace Canon

namespace Skein

variable {R : Type*} [CommRing R]

/-- The Kirby colour of level `p` as a polynomial in a curve. -/
def levelKirbyColour (A : Rˣ) (p : ℕ) : R[X] :=
  ∑ i ∈ Finset.range ((p - 1) / 2),
    C (ProductToSum.circleWeight A (bhmvColour p i : ℤ)) * Chebyshev.S R (bhmvColour p i : ℤ)

/-- At odd level the Kirby colour is that of the even colours. -/
lemma levelKirbyColour_odd (A : Rˣ) (M : ℕ) :
    levelKirbyColour A (2 * M + 1) = ProductToSum.evenKirbyColour A M := by
  have h : ¬ Even (2 * M + 1) := Nat.not_even_iff_odd.2 ⟨M, rfl⟩
  simp only [levelKirbyColour, ProductToSum.evenKirbyColour, bhmvColour, if_neg h, Nat.cast_mul,
    Nat.cast_ofNat, show (2 * M + 1 - 1) / 2 = M by omega]

/-- At level `2r` the Kirby colour has all the colours below `r - 1`. -/
lemma levelKirbyColour_even (A : Rˣ) (r : ℕ) :
    levelKirbyColour A (2 * r) = ∑ i ∈ Finset.range (r - 1),
      C (ProductToSum.circleWeight A (i : ℤ)) * Chebyshev.S R (i : ℤ) := by
  simp only [levelKirbyColour, bhmvColour, if_pos (even_two_mul r),
    show (2 * r - 1) / 2 = r - 1 by omega]

end Skein

namespace ProductToSum

variable {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S] {N : Type*} [AddCommGroup N]
  [Module R N] {A : Rˣ} {T : ℤ × ℤ → S} {f : S →ₗ[R] N} {U : N →ₗ[R] N}

lemma circleWeight_neg_one (A : Rˣ) : circleWeight A (-1) = 0 := by simp [circleWeight]

/-- At a `4(n + 1)`-th root of unity the colour `n` of a trivial circle has the value zero. -/
lemma circleWeight_top
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {n : ℕ} (hA : A ^ (4 * (n + 1)) = 1) : circleWeight A (n : ℤ) = 0 := by
  refine hreg _ ?_
  rw [circleWeight, mul_eval_chebyshevS]
  have h : A ^ (2 * (n : ℤ) + 2) = A ^ (-(2 * (n : ℤ) + 2)) := by
    rw [zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add,
      show 2 * (n : ℤ) + 2 + (2 * n + 2) = ((4 * (n + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, hA]
  rw [h, sub_self, mul_zero]

/-- Summation by parts of the colours `0, …, n - 1` where the ends vanish. -/
lemma sum_shift_ends {n : ℕ} {w l : ℤ → R} (a b : ℤ → R) (hw0 : w (-1) = 0) (hwn : w n = 0)
    (hl0 : l (-1) = 0) (hln : l n = 0) :
    ∑ i ∈ Finset.range n, w (i : ℤ) * (a i * l ((i : ℤ) + 1) + b i * l ((i : ℤ) - 1)) =
      ∑ i ∈ Finset.range n, l (i : ℤ) *
        (a ((i : ℤ) - 1) * w ((i : ℤ) - 1) + b ((i : ℤ) + 1) * w ((i : ℤ) + 1)) := by
  simp only [mul_add, Finset.sum_add_distrib]
  let F : ℕ → R := fun i => l (i : ℤ) * (a ((i : ℤ) - 1) * w ((i : ℤ) - 1))
  let G : ℕ → R := fun i => w (i : ℤ) * (b i * l ((i : ℤ) - 1))
  have hF : ∑ i ∈ Finset.range n, F (i + 1) = ∑ i ∈ Finset.range n, F i := by
    have := Finset.sum_range_succ F n
    rw [Finset.sum_range_succ'] at this
    simpa [F, hw0, hln] using this
  have hG : ∑ i ∈ Finset.range n, G (i + 1) = ∑ i ∈ Finset.range n, G i := by
    have := Finset.sum_range_succ G n
    rw [Finset.sum_range_succ'] at this
    simpa [G, hl0, hwn] using this
  refine congrArg₂ (· + ·) (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hF)
    (hG.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
  · simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    ring
  · simp only [G, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    ring

namespace Filling

variable (h : Filling A T f U) (Λ : N →ₗ[R] R) {n : ℕ}
  (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
  (hA : A ^ (4 * (n + 1)) = 1) (hl : Λ (coreColour f T (n : ℤ)) = 0)
include h hreg hA hl

/-- Beside all the colours below `n`, weighted by their circles, the longitude has the value of a
trivial circle, where the colour `n` has none. -/
theorem fullKirbyColour_longitude :
    Λ (f (aeval (T (1, 0))
        (∑ i ∈ Finset.range n, C (circleWeight A (i : ℤ)) * Chebyshev.S R (i : ℤ)) * T (1, 0))) =
      (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) *
        Λ (f (aeval (T (1, 0))
          (∑ i ∈ Finset.range n, C (circleWeight A (i : ℤ)) * Chebyshev.S R (i : ℤ)))) := by
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, ← smul_eq_C_mul, map_smul, smul_mul_assoc,
    h.outer, ← coreColour.eq_def, h.map_coreColour, map_add, smul_eq_mul]
  refine ((Finset.sum_congr rfl fun i _ => ?_).trans (sum_shift_ends (w := circleWeight A)
    (l := fun j => Λ (coreColour f T j)) 1 1 (circleWeight_neg_one A) (circleWeight_top hreg hA)
    (by simp [coreColour_neg_one]) hl)).trans (Finset.sum_congr rfl fun i _ => ?_)
  · simp
  · rw [Pi.one_apply, Pi.one_apply, one_mul, one_mul, add_comm (circleWeight A ((i : ℤ) - 1)),
      circleWeight_add_one_add_sub_one]
    ring

/-- Beside all the colours below `n`, weighted by their circles, the curve `(1, -1)` is `-A³`
times the meridian, where the colour `n` has no value. -/
theorem fullKirbyColour_turned :
    Λ (f (aeval (T (1, 0))
        (∑ i ∈ Finset.range n, C (circleWeight A (i : ℤ)) * Chebyshev.S R (i : ℤ)) * T (1, -1))) =
      -((A ^ (3 : ℤ) : Rˣ) : R) * Λ (f (aeval (T (1, 0))
        (∑ i ∈ Finset.range n, C (circleWeight A (i : ℤ)) * Chebyshev.S R (i : ℤ)) *
          T (0, 1))) := by
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, ← smul_eq_C_mul, map_smul, smul_mul_assoc,
    h.mul_turned, h.meridian, map_sub, smul_eq_mul]
  refine ((Finset.sum_congr rfl fun i _ => ?_).trans (sum_shift_ends (w := circleWeight A)
    (l := fun j => Λ (coreColour f T j)) (fun j => -((A ^ (-(2 * j + 3)) : Rˣ) : R))
    (fun j => -((A ^ (2 * j + 1) : Rˣ) : R)) (circleWeight_neg_one A) (circleWeight_top hreg hA)
    (by simp [coreColour_neg_one]) hl)).trans (Finset.sum_congr rfl fun i _ => ?_)
  · ring
  refine sub_eq_zero.1 (hreg _ ?_)
  have w0 := mul_eval_chebyshevS A (i : ℤ)
  have w1 := mul_eval_chebyshevS A ((i : ℤ) + 1)
  have w2 := mul_eval_chebyshevS A ((i : ℤ) - 1)
  simp only [zpow_add_one, zpow_sub_one, inv_neg, inv_one, Units.val_neg, mul_neg,
    mul_one] at w1 w2
  simp only [circleWeight] at *
  rw [show 2 * ((i : ℤ) + 1) + 2 = 2 * i + 4 by ring] at w1
  rw [show 2 * ((i : ℤ) - 1) + 2 = 2 * i by ring] at w2
  rw [show -(2 * ((i : ℤ) - 1) + 3) = -(2 * i + 1) by ring,
    show 2 * ((i : ℤ) + 1) + 1 = 2 * i + 3 by ring]
  have key : ((A ^ (-(2 * (i : ℤ) + 1)) : Rˣ) : R) *
        (((A ^ (2 * (i : ℤ)) : Rˣ) : R) - ((A ^ (-(2 * (i : ℤ))) : Rˣ) : R)) +
      ((A ^ (2 * (i : ℤ) + 3) : Rˣ) : R) *
        (((A ^ (2 * (i : ℤ) + 4) : Rˣ) : R) - ((A ^ (-(2 * (i : ℤ) + 4)) : Rˣ) : R)) -
      ((A ^ (3 : ℤ) : Rˣ) : R) *
        (((A ^ (2 * (i : ℤ) + 2) : Rˣ) : R) + ((A ^ (-(2 * (i : ℤ) + 2)) : Rˣ) : R)) *
        (((A ^ (2 * (i : ℤ) + 2) : Rˣ) : R) - ((A ^ (-(2 * (i : ℤ) + 2)) : Rˣ) : R)) = 0 := by
    simp only [mul_add, add_mul, mul_sub, val_zpow_mul]
    ring_nf
  linear_combination Λ (coreColour f T (i : ℤ)) *
    (-((A ^ (-(2 * (i : ℤ) + 1)) : Rˣ) : R) * w2 - ((A ^ (2 * (i : ℤ) + 3) : Rˣ) : R) * w1 -
      ((A ^ (3 : ℤ) : Rˣ) : R) *
        (((A ^ (2 * (i : ℤ) + 2) : Rˣ) : R) + ((A ^ (-(2 * (i : ℤ) + 2)) : Rˣ) : R)) * w0 +
      (((-1 : Rˣ) ^ (i : ℤ) : Rˣ) : R) * key)

end Filling

end ProductToSum

namespace Skein

open LinkDiagram
open SolidTorus (coreComplement coreUnion coreLink shearedCurve)
open Skein.SpaceBracket (spaceBracket)
open scoped Manifold ContDiff

variable {A : ℂˣ} {p : ℕ}

/-- The Kirby colour of level `p` over the complex numbers, with brackets of circles as weights. -/
lemma levelKirbyColour_eq_sum (A : ℂˣ) (p : ℕ) :
    levelKirbyColour A p = ∑ i ∈ Finset.range ((p - 1) / 2),
      bracketEval A (unknotColourValue (bhmvColour p i)) •
        Chebyshev.S ℂ (bhmvColour p i : ℤ) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_C_mul, bracketEval_unknotColourValue, ProductToSum.circleWeight]
  simp

/-- The difference of `A²` and `A⁻²` is regular at a primitive `2p`-th root of unity. -/
lemma sq_sub_sq_inv_regular_of_isPrimitiveRoot (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (x : ℂ)
    (hx : (((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)) * x = 0) : x = 0 := by
  refine (mul_eq_zero.1 hx).resolve_left fun h => hA.pow_ne_one_of_pos_of_lt (l := 4)
    (by omega) (by omega) ?_
  have hne := A.ne_zero
  simp [zpow_neg, sub_eq_zero] at h
  field_simp at h
  linear_combination h

variable {F : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} {c : Fin F.numComponents}
  {W U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {τ : Circle × ℂ → W}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation ((standardOrientation 3).restrict W) τ)
  (hc : ∀ t, F.band c t = tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → (EuclideanSpace ℝ (Fin 3)))
    (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ ((coreLink 0).band (0 : Fin 1) t)))
  (hW : ∀ j, j ≠ c → ∀ t, F.curve j t ∉ W) (hU : Disjoint (U : Set _) F.image)
  (j : coreComplement τ → U) (hjv : ∀ x, (j x).1 = ((x : W) : EuclideanSpace ℝ (Fin 3)))
  (hjs : ContMDiff (𝓡 3) (𝓡 3) ∞ j) (hji : Injective j)
  (hjo : IsOrientationPreserving (((standardOrientation 3).restrict W).restrict (coreComplement τ))
    ((standardOrientation 3).restrict U) j)
include hc hW hjv

/-- At a component with the Kirby colour of level `p`, whatever the colours of the others, the
bracket of a skein of the torus next to the component satisfies the two relations of filling
it. -/
theorem spaceBracket_spectatorMap_levelKirbyColour_relations (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (P : Fin F.numComponents → ℂ[X])
    (hP : P c = levelKirbyColour A p)
    (x : SkeinModule (((standardOrientation 3).restrict W).restrict (coreComplement τ)) ℂ A) :
    let G := spaceBracket A ∘ₗ spectatorMap (standardOrientation 3) A hU P
    G (SkeinModule.map ℂ A hjs hji hjo (coreUnion hτ hi ho ℂ A (Torus.threaded A 1 0) x)) =
      (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * G (SkeinModule.map ℂ A hjs hji hjo x) ∧
    G (SkeinModule.map ℂ A hjs hji hjo (coreUnion hτ hi ho ℂ A (Torus.threaded A 1 (-1)) x)) =
      -(A : ℂ) ^ 3 * G (SkeinModule.map ℂ A hjs hji hjo
        (coreUnion hτ hi ho ℂ A (Torus.threaded A 0 1) x)) := by
  intro G
  set Ω := levelKirbyColour A p
  obtain ⟨Λ, hΛ⟩ := exists_shellForm hτ hi ho hc hW hU j hjv hjs hji hjo P x
  have hG : ∀ y, G (SkeinModule.map ℂ A hjs hji hjo (coreUnion hτ hi ho ℂ A y x)) =
      Λ (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Ω * y)) := fun y =>
    (congrArg (fun P => spaceBracket A (spectatorMap (standardOrientation 3) A hU P
      (SkeinModule.map ℂ A hjs hji hjo (coreUnion hτ hi ho ℂ A y x))))
        ((update_eq_self c P).symm.trans (congrArg (update P c) hP))).trans (hΛ Ω y)
  have hone : coreUnion hτ hi ho ℂ A 1 x = x :=
    LinearMap.congr_fun (Skein.coreUnion_one (A := A) hτ hi ho) x
  have h1 : G (SkeinModule.map ℂ A hjs hji hjo x) =
      Λ (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Ω)) :=
    ((congrArg (fun z => G (SkeinModule.map ℂ A hjs hji hjo z)) hone.symm).trans (hG 1)).trans
      (congrArg (fun z => Λ (LensSpace.shellMap ℂ A z)) (mul_one _))
  have hone' : ∀ Q, Λ (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Q)) =
      spaceBracket A (spectatorMap (standardOrientation 3) A hU (update P c Q)
        (SkeinModule.map ℂ A hjs hji hjo (coreUnion hτ hi ho ℂ A 1 x))) := fun Q =>
    ((hΛ Q 1).trans (congrArg (fun z => Λ (LensSpace.shellMap ℂ A z)) (mul_one _))).symm
  suffices h : Λ (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Ω *
        Torus.threaded A 1 0)) = (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) *
          Λ (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Ω)) ∧
      Λ (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Ω *
        Torus.threaded A 1 (-1))) = -(A : ℂ) ^ 3 * Λ (LensSpace.shellMap ℂ A
          (aeval (shearedCurve A 0 (1, 0)) Ω * Torus.threaded A 0 1)) from
    ⟨(hG _).trans (h.1.trans (congrArg ((-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * ·) h1.symm)),
      (hG _).trans (h.2.trans (congrArg (-(A : ℂ) ^ 3 * ·) (hG _).symm))⟩
  rcases Nat.even_or_odd' p with ⟨r, rfl | rfl⟩
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have hA4 : A ^ (4 * (n + 1)) = 1 := Units.ext (by
      simpa [show 4 * (n + 1) = 2 * (2 * (n + 1)) by ring] using hA.pow_eq_one)
    have hreg := sq_sub_sq_inv_regular_of_isPrimitiveRoot hp hA
    have h := SolidTorus.filling_shellMap (R := ℂ) (A := A) 0
    have hl : Λ (ProductToSum.coreColour (LensSpace.shellMap ℂ A) (shearedCurve A 0) (n : ℤ)) =
        0 := by
      rw [ProductToSum.coreColour, hone']
      suffices h0 : (spaceBracket A).comp (spectatorMap (standardOrientation 3) A hU
          (update P c (Chebyshev.S ℂ (n : ℤ)))) = 0 from LinearMap.congr_fun h0 _
      refine SkeinModule.hom_ext fun L => ?_
      rw [LinearMap.comp_apply, spectatorMap_mk, spectatorSkein, append_update_natAdd,
        LinearMap.zero_apply, show (n : ℤ) = ((n + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
        ← mul_one (Chebyshev.S ℂ (((n + 1 : ℕ) : ℤ) - 1))]
      exact SpaceBracket.spaceBracket_threadEach_colour_mul_eq_zero hreg (r := n + 1) (by omega)
        hA4 (fun x hx => (mul_eq_zero.1 hx).resolve_left (Nat.cast_ne_zero.2 (by omega)))
        ((L.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
          ((standardOrientation 3).isOrientationPreserving_restrict
            U).injective_mfderiv).union F (disjoint_image_val hU L)) (Fin.natAdd _ c)
        (Fin.append (fun _ => X) P) 1
    simp only [Ω, levelKirbyColour_even, Nat.add_sub_cancel]
    refine ⟨?_, ?_⟩
    · refine Eq.trans ?_ ((h.fullKirbyColour_longitude Λ hreg hA4 hl).trans ?_)
      · simp [shearedCurve]
      · simp [zpow_neg, sq]
    · refine Eq.trans ?_ ((h.fullKirbyColour_turned Λ hreg hA4 hl).trans ?_)
      · simp [shearedCurve]
      · simp [shearedCurve, zpow_ofNat]
  · simp only [Ω, levelKirbyColour_odd]
    exact shellMap_evenKirbyColour_relations hA (by omega) Λ
      (fun Q => (hone' _).trans (spaceBracket_spectatorMap_colour_mul hU hA (by omega) P Q _))
      (fun Q => (hone' _).trans ((congrArg (spaceBracket A) (LinearMap.congr_fun
        (spectatorMap_chebyshev_mul hU hA P Q) _)).trans
          (((congrArg (spaceBracket A) (LinearMap.smul_apply _ _ _)).trans
            ((spaceBracket A).map_smul (-2 : ℂ) _)).trans (congrArg (-2 * ·) (hone' Q).symm))))

end Skein

end Canon

end
