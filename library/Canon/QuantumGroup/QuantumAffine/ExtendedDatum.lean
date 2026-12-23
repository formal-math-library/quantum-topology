/-
The extended Cartan matrix of a simple Lie algebra.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.DominantRoot
import Canon.QuantumInvariant.WeightForm

/-!
# The extended Cartan matrix

Let `C` be the Cartan datum of a simple Lie algebra `𝔤` on the index set `I`, with highest root `θ`.
The extended Cartan matrix of `𝔤` has one more node `0`, which carries the root `-θ`.  It is the
Cartan matrix of the untwisted affine Lie algebra `ĝ`.  The type of its nodes is `Option I`, with
`none` for the node `0`.

## Main definitions

* `extendedDatum`: the extended Cartan matrix, with its symmetrizers.
* `nullRoot`: the null root `δ`.
-/

noncomputable section

namespace ComparisonTheorems.DrinfeldJimbo

open QuantumGroup

variable {I : Type} [Fintype I] {C : CartanDatum I}

/-- The extended Cartan datum of a simple Lie algebra `𝔤`: its extended Cartan matrix
`(a_ij)_{i,j ∈ Î}` with the symmetrizers `d_i`, on the nodes `Î = I ⊔ {0}`.  The additional node
carries the root `-θ`, for the highest root `θ`: so `a_i0 = -⟨θ, α_i^∨⟩`, `a_0i = -⟨α_i, θ^∨⟩` and
`d_0 = (θ, θ) / 2`.

See more: chari-a-n-pressley-quantum-affine-algebras p.7
See more: chari-a-n-pressley-quantum-affine-algebras p.6 -/
def extendedDatum (hC : C.IsSimple) : CartanDatum (Option I) where
  cartan := Matrix.of fun
    | none, none => 2
    | none, some i => -C.corootPairing C.highestRoot (C.simpleRoot i)
    | some i, none => -C.toWeight C.highestRoot i
    | some i, some j => C.cartan i j
  d
    | none => (C.rootNorm C.highestRoot / 2).toNat
    | some i => C.d i
  cartan_diag := by
    rintro (_ | i)
    exacts [rfl, C.cartan_diag i]
  cartan_nonpos := by
    classical
    have hθ := CartanDatum.IsFiniteType.toWeight_highestRoot_nonneg C hC.1 hC.2.1
    rintro (_ | i) (_ | j) h
    exacts [absurd rfl h, neg_nonpos.2 (corootPairing_simpleRoot_nonneg C
      (hC.1.isGreatest_highestRoot hC.2.1).1 (hθ j)), neg_nonpos.2 (hθ i),
      C.cartan_nonpos i j fun e => h (congrArg some e)]
  d_pos := by
    rintro (_ | i)
    exacts [halfNorm_pos C (hC.1.isGreatest_highestRoot hC.2.1).1, C.d_pos i]
  symm := by
    have h := halfNorm_mul_corootPairing C (hC.1.isGreatest_highestRoot hC.2.1).1
    rintro (_ | i) (_ | j)
    exacts [rfl, h j, (h i).symm, C.symm i j]

/-- The null root `δ = ∑ a_i α_i`, in the root lattice of the extended Cartan datum: `a_0 = 1`, and
`θ = ∑ a_i α_i`, summed over `I`, is the highest root.

See more: standard notion (Gavarini, Dual affine quantum groups, arXiv:q-alg/9712013, §1.1; Jeong, Kang and
Kashiwara, Crystal bases for quantum generalized Kac-Moody algebras, arXiv:math/0305390)
Convention: for a datum without a highest root, which is not that of a simple Lie algebra, θ is 0 and the value is α_0. -/
def nullRoot (C : CartanDatum I) : Option I →₀ ℤ :=
  Finsupp.single none 1 + ∑ i, Finsupp.single (some i) (C.highestRoot i)

end ComparisonTheorems.DrinfeldJimbo
