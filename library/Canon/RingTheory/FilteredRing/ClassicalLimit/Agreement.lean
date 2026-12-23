import Canon.RingTheory.FilteredRing.ClassicalLimit
import Canon.AlgebraicGeometry.DModule.Transfer

universe u v

namespace Module.End

/-- Agreement: the operators of order `≤ n` in `End_R(A)` are `Algebra.diffOpOrderLT` along
`𝟙 : A → A` at `n + 1`, as `R`-submodules.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§1.1.4.
Catalogue: rt-def-order-filtration-differential-operators. -/
theorem orderFiltration_eq_diffOpOrderLT (R : Type u) (A : Type v) [CommRing R] [CommRing A]
    [Algebra R A] (n : ℕ) :
    orderFiltration R A n = (Algebra.diffOpOrderLT (AlgHom.id R A) (n + 1)).restrictScalars R := by
  have hc : ∀ (T : Module.End R A) (a : A),
      (LinearMap.mulRight R (Algebra.lmul R A a) - LinearMap.mulLeft R (Algebra.lmul R A a)) T =
        Algebra.diffOpCommutator (AlgHom.id R A) T a := fun _ _ => rfl
  induction n with
  | zero =>
    ext T
    simp only [orderFiltration, Submodule.mem_iInf, LinearMap.mem_ker, hc,
      Submodule.restrictScalars_mem, Algebra.mem_diffOpOrderLT_succ, Algebra.diffOpOrderLT_zero,
      Submodule.mem_bot]
  | succ n ih =>
    ext T
    simp only [orderFiltration, Submodule.mem_iInf, Submodule.mem_comap, hc, ih,
      Submodule.restrictScalars_mem]
    rw [Algebra.mem_diffOpOrderLT_succ]

end Module.End
