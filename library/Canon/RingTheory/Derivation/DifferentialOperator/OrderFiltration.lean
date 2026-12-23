import Canon.RingTheory.Derivation.DifferentialOperator
import Canon.AlgebraicGeometry.DModule.OrderFiltration

noncomputable section

namespace Algebra

variable (k R M : Type*) [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M]
  [Module k M] [IsScalarTower k R M]

/-- Grothendieck's differential operators `P : R → M` of order `< n` into an `R`-module `M`:
nothing for `n = 0`, and for `n + 1` the `k`-linear `P` all of whose commutators
`[P, a] = P ∘ a − a • P` (`a ∈ R`) have order `< n`; an `R`-submodule of `Hom_k(R, M)`, `R`
acting on the target. `Diff_i(O_Y, M(Y))` is the case `n = i + 1`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.7.
Catalogue: rt-def-filtration-order-differential-operators. -/
def moduleDiffOpOrderLT : ℕ → Submodule R (R →ₗ[k] M)
  | 0 => ⊥
  | n + 1 =>
    { carrier := {P | ∀ a : R, P ∘ₗ LinearMap.mulLeft k a - a • P ∈ moduleDiffOpOrderLT n}
      add_mem' := fun {P Q} hP hQ a => by
        simpa only [LinearMap.add_comp, smul_add, add_sub_add_comm] using add_mem (hP a) (hQ a)
      zero_mem' := fun a => by
        simpa only [LinearMap.zero_comp, smul_zero, sub_self] using zero_mem _
      smul_mem' := fun r P hP a => by
        simpa only [LinearMap.smul_comp, smul_comm a r P, smul_sub] using
          Submodule.smul_mem _ r (hP a) }

end Algebra

namespace AlgebraicGeometry

namespace IndAffine

variable (k : Type*) {R : Type*} [CommRing k] [CommRing R] [Algebra k R] {ι : Type*}
  (J : ι → Ideal R) (M : Type*) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

/-- The order filtration `D_i(M) = colim_j Diff_i(O_{Y_j}, M(Y_j))` of `D(M) = Diff(O_X, M)` for
the ind-affine `X = lim→ Spec(R/J_j)` and the `O^!`-module `M` (`M(Y_j) = {m | J_j m = 0}`):
the `k`-linear `P : R → M` of order `≤ i` which, for some `j`, kill `J_j` and take values killed
by `J_j` (sums of such, for a directed `J`), i.e. the operators `O_{Y_j} → M(Y_j)` of order `≤ i`;
the left `O`-module structure (through `M`). `D_0(M) = M` (`P ↦ P 1`), and a derivation
`O_{Y_j} → M(Y_j)` lies in `D_1(M)`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.7.
Catalogue: rt-def-filtration-order-differential-operators. -/
def diffOpOrderFiltration (i : ℕ) : Submodule R (R →ₗ[k] M) :=
  Algebra.moduleDiffOpOrderLT k R M (i + 1) ⊓ ⨆ j,
    { carrier := {P | ∀ a ∈ J j, P a = 0 ∧ ∀ x, a • P x = 0}
      add_mem' := fun {P Q} hP hQ a ha =>
        ⟨by rw [LinearMap.add_apply, (hP a ha).1, (hQ a ha).1, add_zero], fun x => by
          rw [LinearMap.add_apply, smul_add, (hP a ha).2, (hQ a ha).2, add_zero]⟩
      zero_mem' := fun a _ =>
        ⟨LinearMap.zero_apply a, fun x => by rw [LinearMap.zero_apply, smul_zero]⟩
      smul_mem' := fun r P hP a ha =>
        ⟨by rw [LinearMap.smul_apply, (hP a ha).1, smul_zero], fun x => by
          rw [LinearMap.smul_apply, smul_comm, (hP a ha).2, smul_zero]⟩ }

end IndAffine

end AlgebraicGeometry
