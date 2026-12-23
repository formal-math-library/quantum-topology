import Canon.Skein.Cluster.QuantumEnsemble.Torus
import Canon.Skein.Cluster.FockGoncharov.FiniteType
import Canon.Skein.Cluster.FockGoncharov.TwistedLocalSystem
import Mathlib.RepresentationTheory.Semisimple
import Canon.Skein.Teichmuller.Higher.Grassmannian
import Mathlib.Algebra.Order.Positive.Field

noncomputable section

namespace LinearMap.BilinForm.QuantumTorus

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ]

/-- The quantum Frobenius map `F_N : Spec T_Λ → Hom(Λ, 𝔾_m)` at `q^N = 1` (FG §3.1), as its
comorphism: the `R`-algebra map `F_N^* : R[Λ] = O(Hom(Λ, 𝔾_m)) → T_Λ = QuantumTorus R q B`,
`Y_v ↦ X_{Nv}`. `X_{Nv}` is `X_v^N` when `(v, v) = 0`. It is multiplicative because
`X_{Nu} X_{Nv} = q^{N²(u,v)} X_{N(u+v)}` and `q^N = 1`. Its image is central; that this image and
the image of the Casimir map `θ_q^*` generate the centre is a characterisation.
See more: fock-goncharov-cluster-ensembles, §3.1, unnumbered.
Catalogue: qt-con-quantum-frobenius-map. -/
def frobeniusMap (q : Rˣ) (B : LinearMap.BilinForm ℤ Λ) (N : ℕ) (hN : q ^ N = 1) :
    AddMonoidAlgebra R Λ →ₐ[R] QuantumTorus R q B :=
  AddMonoidAlgebra.lift R (QuantumTorus R q B) Λ
    { toFun := fun v => monomial R q B (N • v.toAdd)
      map_one' := by
        change monomial R q B (N • (0 : Λ)) = 1
        rw [smul_zero]
        exact Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)
      map_mul' := fun u v => by
        change monomial R q B (N • (u.toAdd + v.toAdd)) =
          monomial R q B (N • u.toAdd) * monomial R q B (N • v.toAdd)
        have hmul : monomial R q B (N • u.toAdd) * monomial R q B (N • v.toAdd) =
            algebraMap R _ ↑(q ^ B (N • u.toAdd) (N • v.toAdd)) *
              monomial R q B (N • u.toAdd + N • v.toAdd) := by
          simp only [monomial]
          rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
          exact RingQuot.mkAlgHom_rel R (Or.inl ⟨_, _, rfl, rfl⟩)
        have hq : q ^ B (N • u.toAdd) (N • v.toAdd) = 1 := by
          simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
          rw [zpow_mul, zpow_natCast, hN, one_zpow]
        rw [hmul, hq, Units.val_one, map_one, one_mul, smul_add] }

variable (R) in
/-- The quantum Frobenius map of the rank-two example (FG p. 33): for `Λ = ℤe₁ ⊕ ℤe₂` with
`(e₁, e₂) = 1` (the form `!![0, 1; -1, 0]`) and `q^N = 1`, the algebra map
`F_N^* : O(𝔾_m × 𝔾_m) = R[ℤ²] → T_Λ`, `Y_i ↦ X_i^N`, dually
`F_N : Spec T_Λ → 𝔾_m × 𝔾_m`. Its image is the centre when `N = ord q²` (`N` odd for `q` a
primitive `N`-th root of unity); for even `N`, `X_i^{N/2}` is already central.
See more: fock-goncharov-cluster-ensembles, p. 33, unnumbered.
See more: fock-goncharov-cluster-ensembles, §3.1, unnumbered.
Catalogue: qt-con-quantum-frobenius-map-3, qt-con-quantum-frobenius-map-4. -/
abbrev rankTwoFrobeniusMap (q : Rˣ) (N : ℕ) (hN : q ^ N = 1) :
    AddMonoidAlgebra R (Fin 2 → ℤ) →ₐ[R] QuantumTorus R q (Matrix.toBilin' !![0, 1; -1, 0]) :=
  frobeniusMap q _ N hN

end LinearMap.BilinForm.QuantumTorus
