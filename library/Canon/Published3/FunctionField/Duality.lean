/-
The pairing of Serre duality for vector bundles on a curve.
-/
import Canon.Published3.FunctionField.Residue
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The duality pairing of a vector bundle on a curve

Let `K` be a function field of one variable over `k`, and let `L` be a vector bundle on its curve
with the generic fibre `V`, given by the space `L x` of the vectors that are regular at the place
`x`, for every place. The bundle `Hom(L, Ω)` of its maps to the differentials is its Serre dual. A
section `φ` of it is paired with an adele `r` of `L` by the sum of the residues of the differentials
`φ (r x)` at the places `x`.

## Main definitions

* `Published3.FunctionField.serreDual L`: the bundle `Hom(L, Ω)`.
* `Published3.FunctionField.dualForms L`: its global sections.
* `Published3.FunctionField.formPairing φ r`: the sum of the residues.
* `Published3.FunctionField.dualityPairing L`: the pairing with the first cohomology of `L`.
-/

namespace Published3.FunctionField

open AlgebraicSet KaehlerDifferential

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V]

/-- The **Serre dual** `Hom(L, Ω)` of a vector bundle `L` on a curve: its generic fibre consists of
the `K`-linear maps from `V` to the differentials of `K` over `k`, and the maps regular at the place
`x` are those that send `L x` into the differentials regular at `x`.

Original citation: Weil, Généralisation des fonctions abéliennes.
See more: standard notion (Montessinos, Algebraic algorithms for vector bundles over curves, arXiv:2403.09449,
Definition 3.1.4, Theorem 3.2.4 and its proof (after Weil, 1938))
Convention: defined for every family `L` of subspaces of `V`, one for each place, and not only for a vector bundle. -/
noncomputable def serreDual (L : Place k K → Submodule k V) (x : Place k K) :
    Submodule k (V →ₗ[K] Ω[K⁄k]) where
  carrier := {φ | ∀ v ∈ L x, φ v ∈ regularForms x}
  add_mem' hφ hψ v hv := add_mem (hφ v hv) (hψ v hv)
  zero_mem' _ _ := zero_mem _
  smul_mem' c _ hφ v hv := (regularForms x).smul_mem c (hφ v hv)

/-- The global sections of the Serre dual `Hom(L, Ω)`: the `K`-linear maps from `V` to the
differentials that send every `L x` into the differentials regular at `x`.

Original citation: Weil, Généralisation des fonctions abéliennes.
See more: standard notion (Montessinos, Algebraic algorithms for vector bundles over curves, arXiv:2403.09449,
Definition 3.1.4, Theorem 3.2.4 and its proof (after Weil, 1938))
Convention: defined for every family `L` of subspaces of `V`, one for each place, and not only for a vector bundle. -/
noncomputable def dualForms (L : Place k K → Submodule k V) : Submodule k (V →ₗ[K] Ω[K⁄k]) :=
  globalSections (serreDual L)

/-- The **residue pairing** of a `K`-linear map `φ` from `V` to the differentials with an adele `r`
of a vector bundle with the generic fibre `V`: the sum over all places `x` of the residue of
`φ (r x)` at `x`.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: standard notion (Takhtajan, Quantum field theories on algebraic curves I. Additive bosons,
arXiv:0812.0169; Montessinos, Algebraic algorithms for vector bundles over curves, arXiv:2403.09449,
Theorem 3.2.4)
Convention: Serre has `V = K` and the differential `φ 1`; the sum is taken to be 0 if infinitely many of the residues are non-zero, which does not happen for an adele of a vector bundle. -/
noncomputable def formPairing (φ : V →ₗ[K] Ω[K⁄k]) (r : Place k K → V) : k :=
  ∑ᶠ x, residue x (φ (r x))

theorem residue_eq_zero_of_mem {x : Place k K} {ω : Ω[K⁄k]} (hω : ω ∈ regularForms x) :
    residue x ω = 0 := by
  by_cases h : IsAlmostStable K (localRing x)
  · have hT (a : K) (ha : a ∈ localRing x) (v : localRing x) :
        (compression (localRing x) a v : K) = a * v := by
      have hav : a * (v : K) ∈ localRing x := mul_mem (S := ValuationSubring K) ha v.2
      exact congrArg Subtype.val (projectionTo_coe (localRing x) ⟨a * v, hav⟩)
    refine (Submodule.span_le (p := LinearMap.ker (residue x))).2 ?_ hω
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have h0 : compression (localRing x) a * compression (localRing x) b -
        compression (localRing x) b * compression (localRing x) a = 0 := by
      ext v
      simp [hT a ha, hT b hb, mul_left_comm]
    rw [SetLike.mem_coe, LinearMap.mem_ker, residue, dif_pos h, tateResidue,
      formOfDerivation_smul_D]
    exact (congrArg LinearMap.finiteRankTrace h0).trans CurveField.finiteRankTrace_zero
  · rw [residue, dif_neg h, LinearMap.zero_apply]

theorem finite_support_residue {L : Place k K → Submodule k V} (r : adeles L) (φ : dualForms L) :
    (Function.support fun x => residue x (φ.1 (r.1 x))).Finite := by
  refine Set.Finite.subset r.2 fun x hx h => hx ?_
  exact residue_eq_zero_of_mem ((Submodule.mem_iInf _).1 φ.2 x _ h)

variable [IsScalarTower k K V]

/-- The residue pairing of the adeles of `L` with the global sections of its Serre dual, as a
bilinear form. -/
noncomputable def adelePairing (L : Place k K → Submodule k V) :
    adeles L →ₗ[k] dualForms L →ₗ[k] k :=
  LinearMap.mk₂ k (fun r φ => formPairing φ.1 r.1)
    (fun r s φ => by
      rw [formPairing, formPairing, formPairing,
        ← finsum_add_distrib (finite_support_residue r φ) (finite_support_residue s φ)]
      exact finsum_congr fun x => by simp)
    (fun c r φ => by
      rw [formPairing, formPairing, smul_finsum' c (finite_support_residue r φ)]
      exact finsum_congr fun x => by simp)
    (fun r φ ψ => by
      rw [formPairing, formPairing, formPairing,
        ← finsum_add_distrib (finite_support_residue r φ) (finite_support_residue r ψ)]
      exact finsum_congr fun x => by simp)
    (fun c r φ => by
      rw [formPairing, formPairing, smul_finsum' c (finite_support_residue r φ)]
      exact finsum_congr fun x => by simp)

open scoped Classical in
/-- The **pairing of Serre duality** for a vector bundle `L` on a curve, between the global sections
of the Serre dual `Hom(L, Ω)` and the first cohomology of `L`: the residue pairing of a section with
an adele in the class.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: standard notion (Montessinos, Algebraic algorithms for vector bundles over curves, arXiv:2403.09449,
Definition 2.5.4, Theorem 3.2.4; Reiten, Van den Bergh, Noetherian hereditary abelian categories
satisfying Serre duality, arXiv:math/9911242, Theorem 3.2.4; Liedtke, Algebraic surfaces in positive
characteristic, arXiv:0912.4291)
Convention: the residue pairing of a section with a constant adele is 0 by the residue theorem, so the value depends on the class alone; for a field extension without a residue theorem the pairing is taken to be 0. It is defined for every family `L` of subspaces of `V`; it is a duality for a vector bundle. -/
noncomputable def dualityPairing (L : Place k K → Submodule k V) :
    dualForms L →ₗ[k] H1 L →ₗ[k] k :=
  LinearMap.flip <|
    if h : trivialAdeles L ≤ LinearMap.ker (adelePairing L) then
      (trivialAdeles L).liftQ (adelePairing L) h
    else 0

end Published3.FunctionField
