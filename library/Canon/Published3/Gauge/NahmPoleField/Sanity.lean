/-
Tests for the model one-form with a Nahm pole.
-/
import Canon.Gauge.KapustinWitten.Sanity
import Canon.Lemmas.Gauge.NahmPole.HalfSpacePole
import Canon.Published3.Gauge.NahmPoleField

/-!
# Tests for `Published3.KapustinWitten.nahmPole`

* On the flat half-space `A = 0` and the Nahm pole of a triple with `[t₁, t₂] = t₃` and cyclically
  solve the Kapustin–Witten equations; the pole is the one-form of the model solution
  `KapustinWitten.HalfSpace.poleFields`.
* The pole does not change when the coframe and the triple are rotated together.
* A value in a coframe that is not orthogonal.
-/

namespace Published3.KapustinWitten
namespace NahmPoleFieldSanity

open _root_.KapustinWitten
open scoped Topology

section Equations

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Property: on the flat half-space the Nahm pole is the one-form of the model solution. -/
theorem higgsIn_poleFields_eq {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}
    (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (i : (HalfSpace.bundle G).ι) {z : Coord}
    (hz : 0 < z 3) :
    (HalfSpace.poleFields t ht).higgsIn HalfSpace.chart i z = nahmPole t (fun _ => 1) z := by
  funext μ
  rw [HalfSpace.higgsIn_poleFields hz]
  simp [nahmPole, Matrix.one_apply]

/-- Property: on the flat half-space, with the orientation `(x¹, x², x³, y)`, the connection zero
and the Nahm pole of a triple with the commutation relations of `su(2)` solve the Kapustin–Witten
equations. -/
theorem jetEquations_nahmPole {t : Fin 3 → 𝔸} (h0 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h1 : t 1 * t 2 - t 2 * t 1 = t 0) (h2 : t 2 * t 0 - t 0 * t 2 = t 1) {z : Coord}
    (hz : 0 < z 3) :
    jetEquations 1 0 (jet (0 : Coord → Fin 4 → 𝔸) z) (jet (nahmPole t fun _ => 1) z) = 0 := by
  have ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra (⊤ : Submonoid 𝔸)) := fun a =>
    Submodule.subset_span fun _ => trivial
  let i : (HalfSpace.bundle (⊤ : Submonoid 𝔸)).ι := PUnit.unit
  have hev : nahmPole t (fun _ => 1) =ᶠ[𝓝 z]
      (HalfSpace.poleFields t ht).higgsIn HalfSpace.chart i :=
    Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hz)
      fun w hw => (higgsIn_poleFields_eq ht i hw).symm
  have hjet : jet (nahmPole t fun _ => 1) z = KapustinWitten.Sanity.poleJet t (z 3) := by
    have h1 : jet (nahmPole t fun _ => 1) z =
        jet ((HalfSpace.poleFields t ht).higgsIn HalfSpace.chart i) z :=
      Prod.ext hev.eq_of_nhds (funext₂ fun μ ν => congrArg (fun L : Coord →L[ℝ] 𝔸 => L _)
        (Filter.EventuallyEq.fderiv_eq (hev.fun_comp fun p => p ν)))
    rw [h1, HalfSpace.jet_higgsIn_poleFields hz i]
    refine Prod.ext (funext fun ν => ?_) (funext₂ fun μ ν => ?_)
    · fin_cases ν <;> simp [KapustinWitten.Sanity.poleJet, Fin.snoc, Fin.castLT]
    · fin_cases μ <;> fin_cases ν <;> simp [KapustinWitten.Sanity.poleJet, Fin.snoc, Fin.castLT]
  have h0' : jet (0 : Coord → Fin 4 → 𝔸) z = 0 := by
    refine Prod.ext rfl (funext₂ fun μ ν => ?_)
    simp [jet]
  rw [hjet, h0']
  exact Prod.ext (funext₂ fun μ ν => KapustinWitten.Sanity.equations_nahm t h0 h1 h2 (z 3) μ ν)
    (KapustinWitten.Sanity.equations_pole t (z 3)).1

end Equations

/-- Property: the Nahm pole does not change when the triple and the coframe are rotated by the same
orthogonal matrix. -/
theorem nahmPole_rotate {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸] (t : Fin 3 → 𝔸)
    (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R.transpose * R = 1) :
    nahmPole (fun a => ∑ c, R a c • t c) (fun x => R * e x) = nahmPole t e := by
  have h : ∀ c d, ∑ a, R a c * R a d = (1 : Matrix (Fin 3) (Fin 3) ℝ) c d := fun c d => by
    rw [← hR, Matrix.mul_apply]
    rfl
  funext z
  refine congrArg (fun f : Fin 3 → 𝔸 => (z 3)⁻¹ • (Fin.snoc f 0 : Fin 4 → 𝔸)) (funext fun b => ?_)
  calc ∑ a, (R * e (Fin.init z)) a b • ∑ c, R a c • t c
      = ∑ a, ∑ c, (∑ d, R a c * R a d * e (Fin.init z) d b) • t c := by
        simp only [Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        exact congrArg (· • t c) (Finset.sum_congr rfl fun d _ => by ring)
    _ = ∑ c, (∑ d, (1 : Matrix (Fin 3) (Fin 3) ℝ) c d * e (Fin.init z) d b) • t c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_smul, Finset.sum_comm]
        exact congrArg (· • t c) (Finset.sum_congr rfl fun d _ => by rw [← Finset.sum_mul, h])
    _ = ∑ c, e (Fin.init z) c b • t c := by simp [Matrix.one_apply]

/-- Value: at height `2` the pole of the triple `(1, 10, 100)` of real numbers in the coframe
`(dx¹ + 2 dx², dx², dx³)` has the components `1 / 2`, `6`, `50` and `0`. -/
theorem nahmPole_value :
    nahmPole (![1, 10, 100] : Fin 3 → ℝ) (fun _ => !![1, 2, 0; 0, 1, 0; 0, 0, 1]) ![0, 0, 0, 2] =
      ![1 / 2, 6, 50, 0] := by
  funext μ
  fin_cases μ <;>
    simp [nahmPole, Fin.snoc, Fin.castPred, Fin.castLT, Fin.sum_univ_three] <;> norm_num

end NahmPoleFieldSanity
end Published3.KapustinWitten
