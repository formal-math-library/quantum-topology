import Canon.Algebra.Lie.ChevalleyEilenberg
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Wakimoto
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.PowerSeries.Derivative

open scoped PowerSeries TensorProduct
noncomputable section

namespace SymmetricAlgebra
variable {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
/-- The derivation of `Sym M` extending `f : M → M` (via `m ↦ m + ε f(m)`).
See more: beilinson-drinfeld-hitchin, §2.7.1.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
def derivationOfLinearMap (f : M →ₗ[k] M) :
    Derivation k (SymmetricAlgebra k M) (SymmetricAlgebra k M) :=
  let S := SymmetricAlgebra k M
  let φ : S →ₐ[k] TrivSqZeroExt S S := lift
    { toFun m := TrivSqZeroExt.inl (ι k M m) + TrivSqZeroExt.inr (ι k M (f m))
      map_add' m m' := by ext <;> simp [add_add_add_comm]
      map_smul' c m := by ext <;> simp }
  have hfst (a : S) : (φ a).fst = a := congr($(algHom_ext (F := (TrivSqZeroExt.fstHom k S S).comp φ)
    (G := AlgHom.id k S) (LinearMap.ext fun m ↦ by simp [φ]; rfl)) a)
  Derivation.mk' { toFun a := (φ a).snd, map_add' a b := by simp, map_smul' c a := by simp }
    fun a b ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, hfst,
      op_smul_eq_mul, smul_eq_mul]; ring

end SymmetricAlgebra
namespace Algebra
variable (k R : Type*) [CommRing k] [CommRing R] [Algebra k R]
/-- The generic jet `Σₙ x_{r,n} tⁿ` of `r ∈ R`.
See more: beilinson-drinfeld-hitchin, §2.7.1.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
def genericJet (r : R) : (MvPolynomial (R × ℕ) k)⟦X⟧ :=
  PowerSeries.mk fun n ↦ MvPolynomial.X (r, n)
/-- The relations of `J(R)`: `x(r + q) = x(r) + x(q)`, `x(rq) = x(r) x(q)`, `x(c) = c`.
See more: beilinson-drinfeld-hitchin, §2.7.1.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
def jetRelations : Ideal (MvPolynomial (R × ℕ) k) :=
  Ideal.span {p | ∃ (n : ℕ) (r q : R) (c : k),
    p = PowerSeries.coeff n (genericJet k R (r + q) - (genericJet k R r + genericJet k R q)) ∨
    p = PowerSeries.coeff n (genericJet k R (r * q) - genericJet k R r * genericJet k R q) ∨
    p = PowerSeries.coeff n (genericJet k R (algebraMap k R c) - PowerSeries.C (MvPolynomial.C c))}
/-- The jet algebra `J(R)` of BD 2.6.7: functions on the jets `Spf k[[t]] → Spec R`.
See more: beilinson-drinfeld-hitchin, §2.7.1.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
abbrev JetAlgebra : Type _ := MvPolynomial (R × ℕ) k ⧸ jetRelations k R
/-- The universal jet `R → J(R)⟦t⟧`, `r ↦ Σₙ x_{r,n} tⁿ`.
See more: beilinson-drinfeld-hitchin, §2.7.1.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
def jetSeries : R →ₐ[k] (JetAlgebra k R)⟦X⟧ :=
  let π := Ideal.Quotient.mk (jetRelations k R)
  have h {Q : (MvPolynomial (R × ℕ) k)⟦X⟧} (hQ : ∀ n, PowerSeries.coeff n Q ∈ jetRelations k R) :
      PowerSeries.map π Q = 0 := by
    ext n; rw [PowerSeries.coeff_map, map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hQ n)
  have hadd (r q : R) : PowerSeries.map π (genericJet k R (r + q)) =
      PowerSeries.map π (genericJet k R r) + PowerSeries.map π (genericJet k R q) := by
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    exact h fun n ↦ Ideal.subset_span ⟨n, r, q, 0, .inl rfl⟩
  have hc (c : k) : PowerSeries.map π (genericJet k R (algebraMap k R c)) =
      PowerSeries.C (algebraMap k (JetAlgebra k R) c) := by
    rw [show algebraMap k (JetAlgebra k R) c = π (MvPolynomial.C c) from rfl, ← PowerSeries.map_C,
      ← sub_eq_zero, ← map_sub]; exact h fun n ↦ Ideal.subset_span ⟨n, 0, 0, c, .inr (.inr rfl)⟩
  { toFun r := PowerSeries.map π (genericJet k R r)
    map_one' := by simpa using hc 1
    map_mul' r q := by
      rw [← map_mul, ← sub_eq_zero, ← map_sub]
      exact h fun n ↦ Ideal.subset_span ⟨n, r, q, 0, .inr (.inl rfl)⟩
    map_zero' := by simpa using hadd 0 0
    map_add' := hadd
    commutes' c := by rw [PowerSeries.algebraMap_apply]; exact hc c }

variable {k R}
/-- `Der O` acting on `J(R)`, for `A` the infinitesimal `G_m`-action on `R` (via `Aut⁰ O → G_m`):
`ξ = v(t)∂_t` sends the jet `r(t) = Σₙ x_{r,n} tⁿ` to `v'(t)·(A r)(t) - v(t)·∂_t r(t)`.
See more: beilinson-drinfeld-hitchin, §2.7.1.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
def JetAlgebra.derivation (A : Derivation k R R) (ξ : Derivation k k⟦X⟧ k⟦X⟧) :
    Derivation k (JetAlgebra k R) (JetAlgebra k R) :=
  let I := jetRelations k R
  let π := Ideal.Quotient.mk I
  let v := ξ PowerSeries.X
  let a₀ (r : R) : (MvPolynomial (R × ℕ) k)⟦X⟧ :=
    PowerSeries.map MvPolynomial.C (PowerSeries.derivative k v) * genericJet k R (A r) -
      PowerSeries.map MvPolynomial.C v * PowerSeries.derivative _ (genericJet k R r)
  let D₀ : Derivation k (MvPolynomial (R × ℕ) k) (MvPolynomial (R × ℕ) k) :=
    MvPolynomial.mkDerivation k fun p ↦ PowerSeries.coeff p.2 (a₀ p.1)
  let Ds (Q : (MvPolynomial (R × ℕ) k)⟦X⟧) : (JetAlgebra k R)⟦X⟧ :=
    PowerSeries.mk fun n ↦ π (D₀ (PowerSeries.coeff n Q))
  let vJ := PowerSeries.map (π.comp MvPolynomial.C)
  have hj (r : R) : PowerSeries.map π (genericJet k R r) = jetSeries k R r := rfl
  have hS (r : R) : Ds (genericJet k R r) =
      vJ (PowerSeries.derivative k v) * jetSeries k R (A r) -
        vJ v * PowerSeries.derivative _ (jetSeries k R r) := by
    have hd (Q : (MvPolynomial (R × ℕ) k)⟦X⟧) : PowerSeries.map π (PowerSeries.derivative _ Q) =
        PowerSeries.derivative _ (PowerSeries.map π Q) := by
      ext n; simp [PowerSeries.coeff_map, PowerSeries.coeff_derivative]
    have hv (s : k⟦X⟧) : PowerSeries.map π (PowerSeries.map MvPolynomial.C s) = vJ s := by
      ext; simp [vJ]
    have h0 : Ds (genericJet k R r) = PowerSeries.map π (a₀ r) := by ext; simp [Ds, D₀, genericJet]
    rw [h0]; simp only [a₀, map_sub, map_mul, hv, hd, hj]; rfl
  have hDsub (P Q) : Ds (P - Q) = Ds P - Ds Q := by ext; simp [Ds]
  have hDadd (P Q) : Ds (P + Q) = Ds P + Ds Q := by ext; simp [Ds]
  have hDC (c : k) : Ds (PowerSeries.C (MvPolynomial.C c)) = 0 := by
    ext n; simp [Ds, PowerSeries.coeff_C, apply_ite, MvPolynomial.derivation_C]
  have hDmul (P Q) : Ds (P * Q) = Ds P * PowerSeries.map π Q + PowerSeries.map π P * Ds Q := by
    ext n; simp only [Ds, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, Derivation.leibniz,
      smul_eq_mul, map_add, map_mul, PowerSeries.coeff_map]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hzero (Q) (hQ : Ds Q = 0) (n : ℕ) : D₀ (PowerSeries.coeff n Q) ∈ I := by
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [Ds] using congrArg (PowerSeries.coeff n) hQ)
  have hI (x : MvPolynomial (R × ℕ) k) (hx : x ∈ I) : D₀ x ∈ I := by
    refine Submodule.span_induction (p := fun x _ ↦ D₀ x ∈ I) ?_ (by simp) (fun x y _ _ hx hy ↦
      by rw [map_add]; exact I.add_mem hx hy) (fun a x hx' hx ↦ ?_) hx
    · rintro x ⟨n, r, q, c, rfl | rfl | rfl⟩ <;> refine hzero _ ?_ n
      · rw [hDsub, hDadd, hS, hS, hS]; simp only [map_add]; ring
      · rw [hDsub, hDmul, hS, hS, hS, hj, hj]
        simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul]; ring
      · rw [hDsub, hDC, hS]; simp [PowerSeries.algebraMap_apply]
    · rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_right _ hx')
  Derivation.liftOfRightInverse (d := D₀)
    (Function.rightInverse_surjInv (Ideal.Quotient.mkₐ_surjective k I)) fun x hx ↦ by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx ⊢; exact hI x hx

end Algebra
namespace LieAlgebra
variable (k g : Type*) [CommRing k] [LieRing g] [LieAlgebra k g]
/-- `(Sym 𝔤)^𝔤`: the polynomial functions on `𝔤*` killed by every `ad x`.
See more: beilinson-drinfeld-hitchin, §2.7.1.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
def symInvariants : Subalgebra k (SymmetricAlgebra k g) where
  carrier := {P | ∀ x : g, SymmetricAlgebra.derivationOfLinearMap (ad k g x) P = 0}
  mul_mem' {a b} ha hb x := by rw [Derivation.leibniz, ha x, hb x, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb x := by rw [map_add, ha x, hb x, add_zero]
  algebraMap_mem' c x := Derivation.map_algebraMap _ c
/-- The infinitesimal `G_m`-action on `(Sym 𝔤)^𝔤` opposite to the grading: `-n` on `Symⁿ 𝔤`.
See more: beilinson-drinfeld-hitchin, §2.7.1.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
def symInvariantsWeight : Derivation k (symInvariants k g) (symInvariants k g) :=
  let E := SymmetricAlgebra.derivationOfLinearMap (k := k) (M := g) LinearMap.id
  have hc (f : g →ₗ[k] g) (P : SymmetricAlgebra k g) :
      SymmetricAlgebra.derivationOfLinearMap f (E P) =
        E (SymmetricAlgebra.derivationOfLinearMap f P) := by
    rw [← sub_eq_zero, ← Derivation.commutator_apply]
    induction P using SymmetricAlgebra.induction with
    | algebraMap r => exact Derivation.map_algebraMap _ r
    | ι m => simp [Derivation.commutator_apply, E, SymmetricAlgebra.derivationOfLinearMap]
    | mul a b ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  Derivation.mk'
    { toFun P := ⟨-E P.1, fun x ↦ by rw [map_neg, hc, P.2 x, map_zero, neg_zero]⟩
      map_add' P Q := Subtype.ext <| show -E (P.1 + Q.1) = -E P.1 + -E Q.1 by rw [map_add, neg_add]
      map_smul' c P := Subtype.ext <| show -E (c • P.1) = c • -E P.1 by rw [E.map_smul, smul_neg] }
    fun P Q ↦ Subtype.ext <| show -E (P.1 * Q.1) = P.1 * -E Q.1 + Q.1 * -E P.1 by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
/-- The `Aut O`-algebra `z^cl_𝔤(O) = J((Sym 𝔤)^G)`: the jet algebra of the invariant polynomials.
See more: beilinson-drinfeld-hitchin, §2.7.1.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
abbrev ClassicalFeiginFrenkelAlgebra : Type _ := Algebra.JetAlgebra k (symInvariants k g)
/-- The `Aut O`-action on `z^cl_𝔤(O)`, infinitesimally (`Der O`), `G_m` opposite to the grading.
See more: beilinson-drinfeld-hitchin, §2.7.1.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
def classicalFeiginFrenkelDerivation (ξ : Derivation k k⟦X⟧ k⟦X⟧) :
    Derivation k (ClassicalFeiginFrenkelAlgebra k g) (ClassicalFeiginFrenkelAlgebra k g) :=
  Algebra.JetAlgebra.derivation (symInvariantsWeight k g) ξ

end LieAlgebra
namespace ComplementaryLemmas
open LieAlgebra
/-- The local `i`-cochains `Cⁱ_loc(L𝔤, A^𝔤_{0,loc})`, spanned by the `∫ Y(A, z) dz` with `A`
in `M_{𝔤,+} ⊗ ⋀ⁱ(ψ*_{a,n≤0})`, `M_{𝔤,+} = k[a*_{α,n≤0}]`, `α ∈ σ` the positive roots. They are taken
in the form of Lemma 5.6.3 of the source: two such `A` have the same integral when, as cochains of
`L₊𝔤` (`chevalleyCochainMap`), they differ by a value of `T` (`JetSpace.superderivation`) and a
constant.
See more: Frenkel, Langlands correspondence for loop groups, §6.1, unnumbered (after Cor. 6.1.2).
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
abbrev LocalCochain (k g σ : Type*) [CommRing k] [LieRing g] [LieAlgebra k g] (i : ℕ) : Type _ :=
  (JetSpace.coordinateRing k σ ⊗[k] ⋀[k]^i (ℕ →₀ Module.Dual k g)) ⧸
    Submodule.comap (chevalleyCochainMap k g (JetSpace.coordinateRing k σ) i)
      (LinearMap.range (JetSpace.superderivation k σ g i ∘ₗ
          chevalleyCochainMap k g (JetSpace.coordinateRing k σ) i) ⊔
        Submodule.span k {c | i = 0 ∧ ∀ v, c v = 1})

end ComplementaryLemmas
namespace LieAlgebra
variable {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g] (H : LieSubalgebra k g)
/-- The weight gradation of `C•_loc(L𝔤, A^𝔤_{0,loc})` (`wt ∫ Y(A, z) dz = wt A`): the local
`i`-cochains of weight `β` are spanned by the integrals of the
`A = p · ψ*_{φ₁,-n₁} ⋯ ψ*_{φᵢ,-nᵢ}|0⟩` with `p` a polynomial in the `a*_{α,n≤0}` and
`wt p + wt φ₁ + ⋯ + wt φᵢ = β`. Here `wt a*_{α,n} = -α`, and `φ ∈ 𝔤*` has weight `γ` when it lies in
the coadjoint weight space `𝔤*_γ` (`φ ⁅h, x⁆ = -γ(h) φ(x)`), so that `wt ψ*_{a,n} = -wt J^a`.
`rt : σ → 𝔥*` are the positive roots; weights are taken in `𝔥*`, which contains the root lattice.
See more: Frenkel, Langlands correspondence for loop groups, §6.1, unnumbered (after Cor. 6.1.2).
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
def localCochainWeightSpace {σ : Type*} (rt : σ → Module.Dual k H) (i : ℕ)
    (β : Module.Dual k H) : Submodule k (ComplementaryLemmas.LocalCochain k g σ i) :=
  Submodule.span k {x | ∃ (p : JetSpace.coordinateRing k σ) (δ : Module.Dual k H)
    (n : Fin i → ℕ) (φ : Fin i → Module.Dual k g) (γ : Fin i → Module.Dual k H),
    p.IsWeightedHomogeneous (-rt ·.1) δ ∧
    (∀ j, φ j ∈ LieModule.weightSpace (Module.Dual k g) (γ j : H → k)) ∧ δ + ∑ j, γ j = β ∧
    x = Submodule.Quotient.mk (p ⊗ₜ exteriorPower.ιMulti k i fun j ↦ Finsupp.single (n j) (φ j))}

end LieAlgebra
