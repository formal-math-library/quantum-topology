import Canon.Soergel.HochschildTotal
import Canon.Soergel.HomotopyData
import Canon.Lemmas.Soergel.Yified.Operator

/-!
# Functoriality of Hochschild cohomology

A homomorphism between graded bimodules over a polynomial ring induces a map between their
Hochschild cohomologies, which raises the internal degree and the homological degree as the
homomorphism does and keeps the Hochschild degree.

## Main definitions

* `Published3.hochschildCohomologyMap hf ha hb j`: the map between the parts of given degrees.
* `Published3.hochschildTotalMap hf S`: the map between the sums of all degrees.
-/

noncomputable section

namespace Published3

open Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n} {p q : ℤ}
  {f : M.carrier →ₗ[k] N.carrier}

/-- Composition with a map of bimodules commutes with the Koszul differentials. -/
theorem compLeft_koszulD (hf : IsBimodHom M N p q f) (φ : Finset (Fin n) → M.carrier) :
    LinearMap.compLeft f (Finset (Fin n)) (M.koszulD φ) =
      N.koszulD (LinearMap.compLeft f (Finset (Fin n)) φ) := by
  funext I
  simp only [LinearMap.compLeft_apply, Function.comp_apply, koszulD_apply, map_sum, map_zsmul,
    theta_apply, map_sub, hf.xl, hf.xr]

/-- Composition with a map of bimodules of bidegree `(p, q)` raises the degrees of a Koszul
cochain by `(p, 0, q)`. -/
theorem compLeft_mem_hochschildCochain (hf : IsBimodHom M N p q f) {a a' b b' : ℤ}
    (ha : a + p = a') (hb : b + q = b') {j : ℤ} {φ : Finset (Fin n) → M.carrier}
    (hφ : φ ∈ M.hochschildCochain a j b) :
    LinearMap.compLeft f (Finset (Fin n)) φ ∈ N.hochschildCochain a' j b' := by
  subst ha hb
  intro I
  have h := hf.mem _ _ _ (hφ I).1
  rw [add_right_comm] at h
  exact ⟨h, fun hI => by rw [LinearMap.compLeft_apply, Function.comp_apply, (hφ I).2 hI, map_zero]⟩

/-- The map `HH^{a,j}(M^b) → HH^{a',j}(N^b')` **induced on Hochschild cohomology** by a
homomorphism `f` of graded bimodules from `M` to `N` of bidegree `(p, q)`, where `a' = a + p` and
`b' = b + q`: the class of a Koszul cocycle `φ` goes to the class of `f ∘ φ`.

See more: hogancamp-mellit-torus-link-homology p.9
See more: khovanov-triply-graded p.3
Convention: `f` may raise the internal degree by any `p` and the homological degree by any `q`; the source's homomorphisms have degree `0`; no sign is put in for `q`. -/
def hochschildCohomologyMap (hf : IsBimodHom M N p q f) {a a' b b' : ℤ} (ha : a + p = a')
    (hb : b + q = b') (j : ℤ) :
    M.hochschildCohomology a j b →ₗ[k] N.hochschildCohomology a' j b' :=
  Submodule.mapQ _ _
    ((LinearMap.compLeft f (Finset (Fin n))).restrict
      (p := M.hochschildCocycle a j b) (q := N.hochschildCocycle a' j b') fun φ hφ =>
        ⟨compLeft_mem_hochschildCochain hf ha hb hφ.1, by
          rw [SetLike.mem_coe, LinearMap.mem_ker, ← compLeft_koszulD hf, LinearMap.mem_ker.mp hφ.2,
            map_zero]⟩)
    (by
      rintro ⟨_, _⟩ ⟨ψ, hψ, rfl⟩
      exact ⟨_, compLeft_mem_hochschildCochain hf ha hb hψ, (compLeft_koszulD hf ψ).symm⟩)

/-- Composition with a map of bimodules commutes with the Koszul differentials of a set of
variables. -/
theorem compLeft_koszulOn (hf : IsBimodHom M N p q f) (S : Finset (Fin n)) :
    N.koszulOn S ∘ₗ LinearMap.compLeft f {I : Finset (Fin n) // I ⊆ S} =
      LinearMap.compLeft f {I : Finset (Fin n) // I ⊆ S} ∘ₗ M.koszulOn S := by
  refine LinearMap.ext fun φ => funext fun I => ?_
  simp only [koszulOn, LinearMap.comp_apply, LinearMap.sum_apply, Module.End.mul_apply, map_sum,
    Finset.sum_apply, componentwise_apply, exteriorMul_apply, LinearMap.compLeft_apply,
    Function.comp_apply, theta_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [hf.xl, hf.xr]

/-- The map `HH(R, M) → HH(R, N)` **induced on Hochschild cohomology** by a homomorphism `f` of
graded bimodules from `M` to `N`, in all degrees at once and over the polynomial algebra
`R = k[x i | i ∈ S]`: the class of a Koszul cocycle `φ` goes to the class of `f ∘ φ`.

See more: hogancamp-mellit-torus-link-homology p.9
See more: khovanov-triply-graded p.3
Convention: `f` may raise the internal and the homological degree; no sign is put in for the latter; the sources' case is that of all the variables. -/
def hochschildTotalMap (hf : IsBimodHom M N p q f) (S : Finset (Fin n)) :
    M.HochschildTotal S →ₗ[k] N.HochschildTotal S :=
  OperatorHomology.map (LinearMap.compLeft f {I : Finset (Fin n) // I ⊆ S})
    (compLeft_koszulOn hf S)

end Published3
