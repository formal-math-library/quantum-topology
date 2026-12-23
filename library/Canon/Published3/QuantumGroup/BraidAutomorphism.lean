/-
Lusztig's braid group automorphisms of the quantized enveloping algebra of finite type.
-/
import Canon.Lemmas.QuantumGroup.PBW.Braid
import Canon.Lemmas.QuantumGroup.PBW.BraidCompat

/-!
# Lusztig's braid automorphisms `T_i` of `U_q(𝔤)`

Let `C` be a Cartan datum of finite type, `k` a field and `q` a unit of `k` that is not a root of
unity, and let `U = QuantumGroup.Uq k q (RootDatum.rootLattice C)` be the quantized enveloping
algebra with torus part the root lattice.  For every index `i` there is exactly one automorphism
`T_i` of the algebra `U` with Lusztig's values on the generators.  It sends `K_γ` to `K_{s_i γ}`,
`E_i` to `-F_i K_i`, `F_i` to `-K_i⁻¹ E_i`, and the other generators `E_j`, `F_j` to sums of
products of divided powers.  To a word in the index set belongs the composite `T_{i_1} ⋯ T_{i_r}`.

## Main definitions

* `Published3.QuantumGroup.IsBraidAut i T`: the automorphism `T` of `U` has Lusztig's values for
  the index `i` on the generators.
* `Published3.QuantumGroup.braidAut k q hC hq i`: the braid automorphism `T_i` of `U`.
* `Published3.QuantumGroup.braidWordAut k q hC hq w`: the composite of the braid automorphisms of
  the letters of the word `w`.

## Main result

* `Published3.QuantumGroup.existsUnique_isBraidAut`: exactly one automorphism has these values.
-/

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- Lusztig's values on the generators of `U = U_q(𝔤)`, for an automorphism `T` of the algebra
`U` and an index `i`: with `q_i = q ^ d i`, the divided powers `x^(n) = x^n / [n]_{q_i}!` and
`r = -a i j`,

* `T (K_γ) = K_{s_i γ}` for all `γ` in the root lattice;
* `T (E_i) = -F_i K_i` and `T (F_i) = -K_i⁻¹ E_i`;
* `T (E_j) = ∑_{s=0}^{r} (-1)^s q_i^(-s) E_i^(r-s) E_j E_i^(s)` for `j ≠ i`;
* `T (F_j) = ∑_{s=0}^{r} (-1)^s q_i^s F_i^(s) F_j F_i^(r-s)` for `j ≠ i`. -/
def IsBraidAut (i : I)
    (T : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C)) : Prop :=
  (∀ γ : I →₀ ℤ, T (Uq.K k q _ γ) = Uq.K k q _ (C.rootLatticeReflection i γ)) ∧
    T (Uq.E k q _ i) = -(Uq.F k q _ i * Uq.K k q _ (Finsupp.single i 1)) ∧
    T (Uq.F k q _ i) = -(Uq.K k q _ (Finsupp.single i (-1)) * Uq.E k q _ i) ∧
    (∀ j, j ≠ i → T (Uq.E k q _ j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k) ^ s * (((q ^ C.d i) ^ (-(s : ℤ)) : kˣ) : k)) •
          (dividedPowerB (q ^ C.d i) (Uq.E k q _ i) ((-C.cartan i j).toNat - s) *
            Uq.E k q _ j * dividedPowerB (q ^ C.d i) (Uq.E k q _ i) s)) ∧
    ∀ j, j ≠ i → T (Uq.F k q _ j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k) ^ s * (((q ^ C.d i) ^ (s : ℤ) : kˣ) : k)) •
          (dividedPowerB (q ^ C.d i) (Uq.F k q _ i) s * Uq.F k q _ j *
            dividedPowerB (q ^ C.d i) (Uq.F k q _ i) ((-C.cartan i j).toNat - s))

/-- For a Cartan datum of finite type and `q` not a root of unity, exactly one automorphism of
`U_q(𝔤)` has Lusztig's values for the index `i` on the generators: these values satisfy the
defining relations and the resulting endomorphism is bijective, and two algebra maps out of
`U_q(𝔤)` that agree on the generators are equal. -/
theorem existsUnique_isBraidAut [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    ∃! T : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C),
      IsBraidAut i T := by
  classical
  refine ⟨Uq.braid k q hC hq i, ⟨Uq.braid_K hC hq i, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩,
    fun T hT => ?_⟩
  · rw [Uq.braid_E, Uq.braidE, if_pos rfl]
  · rw [Uq.braid_F, Uq.braidF, if_pos rfl]
  · rw [Uq.braid_E, Uq.braidE_eq_sum hq hj]
  · rw [Uq.braid_F, Uq.braidF_eq_sum hq hj]
  · have h : (T : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) =
        Uq.braid k q hC hq i := by
      refine Uq.hom_ext (fun j => ?_) (fun j => ?_) fun μ => ?_
      · refine Eq.trans ?_ (Uq.braid_E hC hq i j).symm
        by_cases hj : j = i
        · subst hj
          rw [Uq.braidE, if_pos rfl]
          exact hT.2.1
        · rw [Uq.braidE_eq_sum hq hj]
          exact hT.2.2.2.1 j hj
      · refine Eq.trans ?_ (Uq.braid_F hC hq i j).symm
        by_cases hj : j = i
        · subst hj
          rw [Uq.braidF, if_pos rfl]
          exact hT.2.2.1
        · rw [Uq.braidF_eq_sum hq hj]
          exact hT.2.2.2.2 j hj
      · exact (hT.1 μ).trans (Uq.braid_K hC hq i μ).symm
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

variable (k q)

/-- Lusztig's braid automorphism `T_i` of the quantized enveloping algebra `U = U_q(𝔤)` with torus
part the root lattice, for a Cartan datum of finite type, an index `i` and a unit `q` of a field
`k` that is not a root of unity: the automorphism of the `k`-algebra `U` with

* `T_i (K_γ) = K_{s_i γ}` for all `γ` in the root lattice, where `s_i` is the simple reflection;
* `T_i (E_i) = -F_i K_i` and `T_i (F_i) = -K_i⁻¹ E_i`;
* `T_i (E_j) = ∑_{s=0}^{r} (-1)^s q_i^(-s) E_i^(r-s) E_j E_i^(s)` and
  `T_i (F_j) = ∑_{s=0}^{r} (-1)^s q_i^s F_i^(s) F_j F_i^(r-s)` for `j ≠ i`, with `r = -a i j`,

where `q_i = q ^ d i` and the divided powers are `x^(n) = x^n / [n]_{q_i}!`.  Exactly one
automorphism has these values (`existsUnique_isBraidAut`).  The inverse automorphism is
`(braidAut k q hC hq i).symm`.

See more: habiro-le-unified-simple-lie p.41
See more: kolb-quantum-symmetric-kac p.17
Convention: `T_i` is Lusztig's `T''_{i,1}`, the `T_α` of Jantzen; `q` is the source's `v`, an indeterminate there and here any unit of a field that is not a root of unity. -/
noncomputable def braidAut [Fintype I] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (i : I) : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C) :=
  (existsUnique_isBraidAut hC hq i).choose

/-- The automorphism `T_{i_1} ⋯ T_{i_r}` of `U_q(𝔤)` attached to a word `[i_1, …, i_r]` in the
index set: the composite of the braid automorphisms of its letters, in which that of the last
letter acts first.  For a reduced word of an element `w` of the Weyl group it is Lusztig's `T_w`.

See more: habiro-le-unified-simple-lie p.41
See more: kolb-quantum-symmetric-kac p.17
Convention: any word is allowed, where the source takes a reduced expression of an element of the Weyl group; the datum is of finite type and `q` is not a root of unity. -/
noncomputable def braidWordAut [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I) :
    Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C) :=
  (w.map (braidAut k q hC hq)).prod

end Published3.QuantumGroup
