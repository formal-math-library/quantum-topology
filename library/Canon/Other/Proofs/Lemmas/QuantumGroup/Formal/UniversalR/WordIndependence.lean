import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.Existence

/-!
# The Drinfeld–Jimbo R-matrix does not depend on the word

On a pair of representations the R-matrices of two reduced words of the longest element intertwine
the same two actions of every `E i` and both fix the translates by the first representation of the
vectors that are lowest for the second. So they agree when those vectors generate, hence on every
Kronecker product of two members of a separating family, hence modulo the relations.

## Main results

* `Canon.QuantumGroup.IsCartanFactor.pairR_eq`: on a pair of representations.
* `Canon.FormalQuantumGroup.drinfeldJimboRSeries_sub_mem`: modulo the relations.
-/

open scoped TensorProduct Matrix

noncomputable section

namespace Canon

namespace QuantumGroup

variable {k : Type*} [Field k] {I : Type*} {D : CartanDatum I} {q : kˣ} {M : Type*}
  [AddCommGroup M] [Module k M] {π π' : QuantumGroup D.rootLattice q →ₐ[k] Module.End k M}
  {w w' : List I} {N : ℕ}

/-- The R-matrices of two reduced words of the longest element agree on a space that is generated
under the `E i` of the second representation by vectors that all its `F i` kill. -/
theorem IsCartanFactor.pairR_eq (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)
    (hw : D.IsLongestWord w) (hw' : D.IsLongestWord w') (hc : ∀ x y, Commute (π x) (π' y))
    {C : Module.End k M} (hC : IsCartanFactor π π' C) (hN : 0 < N)
    (hn : IsRootNilpotent π π' N w) (hn' : IsRootNilpotent π π' N w') {S : Set M}
    (hS : ∀ v ∈ S, ∀ i, π' (F i) v = 0)
    (hgen : ∀ W : Submodule k M, S ⊆ W → (∀ i, ∀ v ∈ W, π' (E i) v ∈ W) → W = ⊤) :
    pairR π π' w N C = pairR π π' w' N C := by
  refine eq_of_intertwine π.range S (fun i ↦ π' (E i))
    (fun i ↦ π (K (-D.rootLattice.root i))) (fun i ↦ π (E i))
    (fun i ↦ π' (E i) + π (E i) * π' (K (-D.rootLattice.root i)))
    (fun i ↦ by rintro _ ⟨x, rfl⟩; exact (hc _ _).symm)
    (fun i ↦ ⟨π (Ki i), ⟨_, rfl⟩, (map_Ki_neg_mul π i).1⟩) (fun i ↦ ⟨_, rfl⟩)
    (fun i ↦ ?_) (fun i ↦ ?_) ?_ hgen
  · rw [add_comm]; exact hC.quasiRMatrix_mul_E hq hD hw hc hn i
  · rw [add_comm]; exact hC.quasiRMatrix_mul_E hq hD hw' hc hn' i
  · rintro _ ⟨x, rfl⟩ s hs
    have fix : ∀ v : List I, D.IsReducedWord v → quasiRMatrix π π' N v (C (π x s)) = C (π x s) :=
      fun v hv ↦ by
      refine quasiRMatrix_apply_of_lowest _ _ _ hN
        (hC.rootVectorF_apply_eq_zero hq hD hv hc fun r ↦ ?_)
      rw [← Module.End.mul_apply, ← (hc x _).eq, Module.End.mul_apply,
        rootVectorF_apply_of_singular hq hD hv (hS s hs) r, map_zero]
    exact (fix w hw.1).trans (fix w' hw'.1).symm

end QuantumGroup

namespace FormalQuantumGroup

open PowerSeries

section Pair

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {L : Type*} [Field L] {B : Type*} [Ring B] [Algebra k B] {M : Type*}
  [AddCommGroup M] [Module L M] [FiniteDimensional L M] {q : Lˣ} {σ : PowerSeries k →+* L}
  {ι : PowerSeries B →+* Module.End L M} {φ φ' : Free I k →ₐ[k] PowerSeries B}
  {π π' : QuantumGroup D.rootLattice q →ₐ[L] Module.End L M} {h h' : I → B}

/-- The R-matrices of two reduced words of the longest element have the same value at a pair of
evaluations generated, under the `E i` of the second representation, by vectors that all its `F i`
kill. -/
theorem Evaluates.extend_pairEval_drinfeldJimboRSeries_eq
    (hev : Evaluates D (D.doubledScaling k) q σ ι φ π h)
    (hev' : Evaluates D (D.doubledScaling k) q σ ι φ' π' h') (hc : ∀ x y, Commute (φ x) (φ' y))
    (hr : ∀ r, Rel (D.doubledScaling k) D.a r → HAdic.extend φ r = 0)
    (hr' : ∀ r, Rel (D.doubledScaling k) D.a r → HAdic.extend φ' r = 0)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType) {w w' : List I}
    (hw : D.IsLongestWord w) (hw' : D.IsLongestWord w') (hι : Function.Injective ι) {S : Set M}
    (hS : ∀ v ∈ S, ∀ i, π' (QuantumGroup.F i) v = 0)
    (hgen : ∀ W : Submodule L M, S ⊆ W → (∀ i, ∀ v ∈ W, π' (QuantumGroup.E i) v ∈ W) → W = ⊤) :
    HAdic.extend (pairEval φ φ' hc) (drinfeldJimboRSeries k D w) =
      HAdic.extend (pairEval φ φ' hc) (drinfeldJimboRSeries k D w') := by
  set N := Module.finrank L (Module.End L M) + 1 with hNdef
  have nil : ∀ v, D.IsReducedWord v → QuantumGroup.IsRootNilpotent π π' N v :=
    fun v hv ↦ QuantumGroup.isRootNilpotent_of_finiteDimensional hq hD hv (Nat.lt_succ_self _)
  have c := hev.commute_image hev' hc
  refine hι ?_
  rw [hev.map_drinfeldJimboRSeries hev' hq hc hι (nil w hw.1) c,
    hev.map_drinfeldJimboRSeries hev' hq hc hι (nil w' hw'.1) c]
  exact (hev.isCartanFactor hD hc hev' hr hr').pairR_eq hq hD hw hw' c (Nat.succ_pos _)
    (nil w hw.1) (nil w' hw'.1) hS hgen

end Pair

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {D : CartanDatum I}

/-- Over a field of characteristic zero the Drinfeld–Jimbo R-matrices of any two reduced words of
the longest element agree modulo the relations. -/
theorem drinfeldJimboRSeries_sub_mem (hD : D.IsFiniteType) {w w' : List I}
    (hw : D.IsLongestWord w) (hw' : D.IsLongestWord w') :
    drinfeldJimboRSeries k D w - drinfeldJimboRSeries k D w' ∈
      relationIdeal (D.doubledScaling k) D.a 2 := by
  have := algebraRat.charZero k
  obtain ⟨Λ, size, φ, π, h, hev, hind, hlow, -⟩ := exists_separatingFamily (k := k) hD hw
  refine mem_relationIdeal_of_separates
    (span_coeff_pbwLift_sup_eq_top D (D.doubledScaling k) w hD hw.2) φ hind fun l ↦ ?_
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hK : kroneckerRep (fun l ↦ (φ l).action) l =
      pairEval (legRep φ l 0) (legRep φ l 1) (commute_legRep φ l h01) :=
    PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun y ↦ by
      simp only [AlgHom.comp_apply, kroneckerRep, tensorPowerLift_single, pairEval_single]
      match i with
      | 0 => rfl
      | 1 => rfl
  rw [hK, map_sub, sub_eq_zero]
  refine (Evaluates.leg hev l 0).toEnd.extend_pairEval_drinfeldJimboRSeries_eq
    (Evaluates.leg hev l 1).toEnd _ (fun r ↦ extend_legRep_eq_zero l 0)
    (fun r ↦ extend_legRep_eq_zero l 1) (laurentParam_pow_ne_one two_ne_zero) hD hw hw'
    (laurentEnd_injective _) (S := {v | ∀ i, legPi π l 1 (QuantumGroup.F i) *ᵥ v = 0})
    (fun v hv i ↦ by simpa [Matrix.toLinAlgEquiv'_apply] using hv i) fun W hS hst ↦ ?_
  exact eq_top_of_legMatrix_stable (m := fun j ↦ Fin (size (l j))) (1 : Fin 2)
    (fun i ↦ π (l 1) (QuantumGroup.F i)) (fun i ↦ π (l 1) (QuantumGroup.E i)) (hlow (l 1)) W hS
    fun i v hv ↦ by simpa [Matrix.toLinAlgEquiv'_apply, legPi] using hst i v hv

end FormalQuantumGroup

end Canon

end
