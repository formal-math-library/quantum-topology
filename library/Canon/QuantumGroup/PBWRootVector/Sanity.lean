/-
Tests for the PBW root vectors of the quantum group over the field of rational functions.
-/
import Canon.QuantumGroup.PBWRootVector
import Canon.QuantumGroup.RootVector.Sanity
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.SimpleRootVector.Generic

/-!
# The PBW root vectors `e_r(w)`, `f_r(w)`: tests

Throughout `v` is the quantum parameter, a unit of `ℚ(v)`, and `U` is the quantum group of a
Cartan datum `C` over `ℚ(v)` at `v`, with torus part indexed by the root lattice.

* The pair is made of the two root vectors of `U` (`pbwRootVectors_eq`); at the first position it
  is `(E_{i_1}, F_{i_1})` (`pbwRootVectors_zero`).
* Values: `T_i (E_j)`, `T_i (F_j)` for `a i j = -1` and for `a i j = -2`, where divided powers
  enter (`pbwRootVectors_one`, `pbwRootVectors_one_fst_of_cartan_eq_neg_two`,
  `pbwRootVectors_one_snd_of_cartan_eq_neg_two`); the pair
  `(-F_i K_i, -K_i⁻¹ E_i)` of the word `i, i`, which is not reduced (`pbwRootVectors_self`).
* The source's own form: in finite type the automorphisms `T_i` of `U` with Lusztig's values on
  the generators exist, and for every family of automorphisms with these values the pair at
  position `r` of `w` is `(T_{w_0} ⋯ T_{w_{r-1}} (E_{w_r}), T_{w_0} ⋯ T_{w_{r-1}} (F_{w_r}))`
  (`exists_isLusztigFamily_pbwRootVectors_eq`, `pbwRootVectors_eq_of_isLusztigFamily`).
* Weights: `e_r(w)` has degree the root `γ_r` of the position and `f_r(w)` degree `-γ_r`
  (`pbwRootVectors_mem_gradedPart`).
* For a reduced word in finite type `e_r(w)` is a nonzero element of `U⁺` and `f_r(w)` a nonzero
  element of `U⁻` (`pbwRootVectors_mem_posPart_negPart`); for the word `i, i` the first component
  at the second position is not in `U⁺` (`pbwRootVectors_self_fst_notMem_posPart`).
* The root vectors of a simple root are the generators: if `γ_r = α_j` for a reduced word in
  finite type, the pair is `(E_j, F_j)` (`pbwRootVectors_eq_of_wordRoot_eq_single`).
* The longest words `0, 1, 0` of type `A₂` and `0, 1, 0, 1` of type `B₂`: all root vectors of the
  first (`pbwRootVectors_typeA_two_zero`, `pbwRootVectors_typeA_two_one`,
  `pbwRootVectors_typeA_two_two`), the second and the last of the other
  (`pbwRootVectors_typeB2_one_fst`, `pbwRootVectors_typeB2_one_snd`,
  `pbwRootVectors_typeB2_three`).
-/

namespace QuantumGroup

namespace PBWRootVectorSanity

open Finsupp

/-- The quantum parameter `v`, as a unit of the field `ℚ(v)` of rational functions. -/
noncomputable abbrev v : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The parameter `v` is not a root of unity. -/
theorem v_pow_ne_one (n : ℕ) (hn : n ≠ 0) : v ^ n ≠ 1 :=
  IntegrableModule.mk0_X_pow_ne_one n hn

/-- The bar involution of `ℚ(v)` sends `v⁻¹` to `v`. -/
theorem map_ratFuncBar_vParameter :
    Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) LusztigFree.vParameter = v := by
  apply Units.ext
  rw [Units.coe_map]
  show ratFuncBar ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ : (RatFunc ℚ)ˣ) =
    (RatFunc.X : RatFunc ℚ)
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀, ratFuncBar_X, inv_inv]

section general

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- The pair is made of the root vectors `E_γ` and `F_γ` of the quantum group over `ℚ(v)` at
the parameter `v`. -/
theorem pbwRootVectors_eq (w : List I) (r : Fin w.length) :
    Uq.pbwRootVectors C w r =
      (Uq.posRootVector (RatFunc ℚ) v C w r, Uq.negRootVector (RatFunc ℚ) v C w r) :=
  rfl

/-- At the first position the composite of automorphisms is empty: `e_1(w) = E_{i_1}` and
`f_1(w) = F_{i_1}`. -/
theorem pbwRootVectors_zero (i : I) (w : List I) :
    Uq.pbwRootVectors C (i :: w) ⟨0, Nat.succ_pos _⟩ =
      (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i,
        Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i) :=
  Prod.ext (RootVectorSanity.uq_posRootVector_zero (RatFunc ℚ) v C i w)
    (RootVectorSanity.uq_negRootVector_zero (RatFunc ℚ) v C i w)

/-- For a word beginning with `i`, `j` with `a i j = -1`, the second pair is
`(T_i (E_j), T_i (F_j)) = (E_i E_j - v_i⁻¹ E_j E_i, F_j F_i - v_i F_i F_j)` with
`v_i = v ^ d i`. -/
theorem pbwRootVectors_one {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (w : List I) :
    Uq.pbwRootVectors C (i :: j :: w) ⟨1, by simp⟩ =
      (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i *
            Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) j -
          (((v ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
            (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) j *
              Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i),
        Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) j *
            Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i -
          ((v ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
            (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i *
              Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) j)) :=
  Prod.ext (RootVectorSanity.uq_posRootVector_one (RatFunc ℚ) v C hij h w)
    (RootVectorSanity.uq_negRootVector_one (RatFunc ℚ) v C hij h w)

/-- For a word beginning with `i`, `j` with `a i j = -2`, the first component of the second pair
is `T_i (E_j) = E_i^(2) E_j - v_i⁻¹ E_i E_j E_i + v_i⁻² E_j E_i^(2)`, with the divided squares
formed with `v_i = v ^ d i`. -/
theorem pbwRootVectors_one_fst_of_cartan_eq_neg_two {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -2) (w : List I) :
    (Uq.pbwRootVectors C (i :: j :: w) ⟨1, by simp⟩).1 =
      dividedPowerB (v ^ C.d i) (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i) 2 *
          Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) j -
        (((v ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i *
            Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) j *
            Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i) +
        ((((v ^ C.d i)⁻¹) ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) j *
            dividedPowerB (v ^ C.d i) (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i) 2) :=
  RootVectorSanity.uq_posRootVector_one_of_cartan_eq_neg_two (RatFunc ℚ) v C hij h w

/-- For a word beginning with `i`, `j` with `a i j = -2`, the second component of the second
pair is `T_i (F_j) = F_j F_i^(2) - v_i F_i F_j F_i + v_i² F_i^(2) F_j`. -/
theorem pbwRootVectors_one_snd_of_cartan_eq_neg_two {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -2) (w : List I) :
    (Uq.pbwRootVectors C (i :: j :: w) ⟨1, by simp⟩).2 =
      Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) j *
          dividedPowerB (v ^ C.d i) (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i) 2 -
        ((v ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i *
            Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) j *
            Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i) +
        (((v ^ C.d i) ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          (dividedPowerB (v ^ C.d i) (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i) 2 *
            Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) j) :=
  RootVectorSanity.uq_negRootVector_one_of_cartan_eq_neg_two (RatFunc ℚ) v C hij h w

/-- For the word `i, i`, which is not reduced, the second pair is
`(T_i (E_i), T_i (F_i)) = (-F_i K_i, -K_i⁻¹ E_i)`. -/
theorem pbwRootVectors_self (i : I) :
    Uq.pbwRootVectors C [i, i] ⟨1, by simp⟩ =
      (-(Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i *
          Uq.K (RatFunc ℚ) v (RootDatum.rootLattice C) (single i 1)),
        -(Uq.K (RatFunc ℚ) v (RootDatum.rootLattice C) (single i (-1)) *
          Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i)) :=
  Prod.ext (RootVectorSanity.uq_posRootVector_self (RatFunc ℚ) v C i)
    (RootVectorSanity.uq_negRootVector_self (RatFunc ℚ) v C i)

/-- The values on the generators of `U` that normalise Lusztig's braid automorphisms `T_i`:
`T_i (K_μ) = K_{s_i μ}`, `T_i (E_i) = -F_i K_i`, `T_i (F_i) = -K_i⁻¹ E_i` and, for `j ≠ i` and
`m = -a i j`, `T_i (E_j) = ∑_{s=0}^{m} (-1)^s v_i^{-s} E_i^(m-s) E_j E_i^(s)` and
`T_i (F_j) = ∑_{s=0}^{m} (-1)^s v_i^{s} F_i^(s) F_j F_i^(m-s)`, with `v_i = v ^ d i`. -/
def IsLusztigFamily (T : I → Uq (RatFunc ℚ) v (RootDatum.rootLattice C) ≃ₐ[RatFunc ℚ]
    Uq (RatFunc ℚ) v (RootDatum.rootLattice C)) : Prop :=
  (∀ i μ, T i (Uq.K (RatFunc ℚ) v (RootDatum.rootLattice C) μ) =
      Uq.K (RatFunc ℚ) v (RootDatum.rootLattice C) (C.rootLatticeReflection i μ)) ∧
    (∀ i, T i (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i) =
      -(Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i *
        Uq.K (RatFunc ℚ) v (RootDatum.rootLattice C) (single i 1))) ∧
    (∀ i, T i (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i) =
      -(Uq.K (RatFunc ℚ) v (RootDatum.rootLattice C) (single i (-1)) *
        Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i)) ∧
    (∀ i j, j ≠ i → T i (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : RatFunc ℚ) ^ s * (((v ^ C.d i) ^ (-(s : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
          (dividedPowerB (v ^ C.d i) (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i)
              ((-C.cartan i j).toNat - s) *
            Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) j *
            dividedPowerB (v ^ C.d i) (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) i) s)) ∧
    ∀ i j, j ≠ i → T i (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : RatFunc ℚ) ^ s * (((v ^ C.d i) ^ (s : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
          (dividedPowerB (v ^ C.d i) (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i) s *
            Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) j *
            dividedPowerB (v ^ C.d i) (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) i)
              ((-C.cartan i j).toNat - s))

/-- **The source's form, for every family of automorphisms.**  For every family of algebra
automorphisms `T_i` of `U` with Lusztig's values on the generators, the pair at position `r` of
a word `w` is `(T_{w_0} ⋯ T_{w_{r-1}} (E_{w_r}), T_{w_0} ⋯ T_{w_{r-1}} (F_{w_r}))`. -/
theorem pbwRootVectors_eq_of_isLusztigFamily
    (T : I → Uq (RatFunc ℚ) v (RootDatum.rootLattice C) ≃ₐ[RatFunc ℚ]
      Uq (RatFunc ℚ) v (RootDatum.rootLattice C))
    (hT : IsLusztigFamily C T) (w : List I) (r : Fin w.length) :
    Uq.pbwRootVectors C w r =
      ((w.take r).foldr (fun i x => T i x)
          (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) (w.get r)),
        (w.take r).foldr (fun i x => T i x)
          (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) (w.get r))) :=
  Prod.ext
    (RootVectorSanity.uq_rootVector_eq_foldr_of_isBraidFamily (RatFunc ℚ) v C v_pow_ne_one T hT
      w r).1
    (RootVectorSanity.uq_rootVector_eq_foldr_of_isBraidFamily (RatFunc ℚ) v C v_pow_ne_one T hT
      w r).2

/-- **The source's form.**  For a Cartan datum of finite type the automorphisms `T_i` of `U`
with Lusztig's values on the generators exist, and the pair at position `r` of every word `w`
is made of their iterated images `T_{w_0} ⋯ T_{w_{r-1}} (E_{w_r})` and
`T_{w_0} ⋯ T_{w_{r-1}} (F_{w_r})` of the generators. -/
theorem exists_isLusztigFamily_pbwRootVectors_eq [Fintype I] (hC : C.IsFiniteType) :
    ∃ T : I → Uq (RatFunc ℚ) v (RootDatum.rootLattice C) ≃ₐ[RatFunc ℚ]
        Uq (RatFunc ℚ) v (RootDatum.rootLattice C),
      IsLusztigFamily C T ∧
      ∀ (w : List I) (r : Fin w.length),
        Uq.pbwRootVectors C w r =
          ((w.take r).foldr (fun i x => T i x)
              (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) (w.get r)),
            (w.take r).foldr (fun i x => T i x)
              (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) (w.get r))) := by
  obtain ⟨T, hT, -⟩ := RootVectorSanity.exists_isBraidFamily_uq_rootVector_eq_foldr
    (RatFunc ℚ) v C hC v_pow_ne_one
  exact ⟨T, hT, pbwRootVectors_eq_of_isLusztigFamily C T hT⟩

/-- Weights: `e_r(w)` is homogeneous of degree the root `γ_r = s_{w_0} ⋯ s_{w_{r-1}} (α_{w_r})`
of its position, for the grading of `U` by the root lattice, and `f_r(w)` of degree `-γ_r`. -/
theorem pbwRootVectors_mem_gradedPart (w : List I) (r : Fin w.length) :
    (Uq.pbwRootVectors C w r).1 ∈
        Uq.gradedPart (RatFunc ℚ) v (RootDatum.rootLattice C) (C.wordRoot w r) ∧
      (Uq.pbwRootVectors C w r).2 ∈
        Uq.gradedPart (RatFunc ℚ) v (RootDatum.rootLattice C) (-C.wordRoot w r) :=
  ⟨RootVectorSanity.uq_posRootVector_mem_gradedPart (RatFunc ℚ) v C w r,
    RootVectorSanity.uq_negRootVector_mem_gradedPart (RatFunc ℚ) v C w r⟩

/-- **The root vectors of a reduced word lie in `U⁺` and `U⁻`.**  For a Cartan datum of finite
type and a reduced word `w`, in particular a longest one, `e_r(w)` is a nonzero element of the
subalgebra `U⁺` generated by the `E_i` and `f_r(w)` a nonzero element of the subalgebra `U⁻`
generated by the `F_i`. -/
theorem pbwRootVectors_mem_posPart_negPart [Fintype I] (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsReducedWord w) (r : Fin w.length) :
    ((Uq.pbwRootVectors C w r).1 ∈ Uq.posPart (RatFunc ℚ) v (RootDatum.rootLattice C) ∧
        (Uq.pbwRootVectors C w r).1 ≠ 0) ∧
      (Uq.pbwRootVectors C w r).2 ∈ Uq.negPart (RatFunc ℚ) v (RootDatum.rootLattice C) ∧
        (Uq.pbwRootVectors C w r).2 ≠ 0 :=
  ⟨RootVectorSanity.uq_posRootVector_mem_posPart (RatFunc ℚ) v C hC v_pow_ne_one hw r,
    RootVectorSanity.uq_negRootVector_mem_negPart (RatFunc ℚ) v C hC v_pow_ne_one hw r⟩

/-- The word must be reduced for that: in finite type the first component of the pair at the
second position of the word `i, i`, the element `-F_i K_i`, is not in `U⁺`. -/
theorem pbwRootVectors_self_fst_notMem_posPart [Fintype I] (hC : C.IsFiniteType) (i : I) :
    (Uq.pbwRootVectors C [i, i] ⟨1, by simp⟩).1 ∉
      Uq.posPart (RatFunc ℚ) v (RootDatum.rootLattice C) :=
  RootVectorSanity.uq_posRootVector_self_notMem_posPart (RatFunc ℚ) v C hC v_pow_ne_one i

/-- **The root vectors of a simple root are the generators.**  For a Cartan datum of finite type
and a reduced word `w`, if the root `γ_r` of a position `r` is the simple root `α_j`, then
`e_r(w) = E_j` and `f_r(w) = F_j`. -/
theorem pbwRootVectors_eq_of_wordRoot_eq_single [Fintype I] (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsReducedWord w) (r : Fin w.length) {j : I} (hj : C.wordRoot w r = single j 1) :
    Uq.pbwRootVectors C w r =
      (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice C) j,
        Uq.F (RatFunc ℚ) v (RootDatum.rootLattice C) j) :=
  Prod.ext
    (Uq.posRootVector_eq_E_of_ringHom ratFuncBar map_ratFuncBar_vParameter hC hw r hj)
    (Uq.negRootVector_eq_F_of_ringHom ratFuncBar map_ratFuncBar_vParameter hC hw r hj)

end general

section examples

/-- Type `A₂`, longest word `0, 1, 0`, first position: the pair is `(E_0, F_0)`. -/
theorem pbwRootVectors_typeA_two_zero :
    Uq.pbwRootVectors (CartanDatum.typeA 2) [0, 1, 0] ⟨0, by decide⟩ =
      (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 2)) 0,
        Uq.F (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) :=
  pbwRootVectors_zero _ 0 [1, 0]

/-- Type `A₂`, longest word `0, 1, 0`, second position: the pair is
`(E_0 E_1 - v⁻¹ E_1 E_0, F_1 F_0 - v F_0 F_1)`, the root vectors of the root `α_0 + α_1`. -/
theorem pbwRootVectors_typeA_two_one :
    Uq.pbwRootVectors (CartanDatum.typeA 2) [0, 1, 0] ⟨1, by decide⟩ =
      (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 2)) 0 *
            Uq.E (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 2)) 1 -
          (RatFunc.X : RatFunc ℚ)⁻¹ •
            (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 2)) 1 *
              Uq.E (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 2)) 0),
        Uq.F (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 2)) 1 *
            Uq.F (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 2)) 0 -
          (RatFunc.X : RatFunc ℚ) •
            (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 2)) 0 *
              Uq.F (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 2)) 1)) := by
  have h := pbwRootVectors_one (CartanDatum.typeA 2) (i := 0) (j := 1) (by decide) (by decide)
    [0]
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  rw [hd, pow_one, Units.val_inv_eq_inv_val] at h
  exact h

/-- Type `A₂`, longest word `0, 1, 0`, last position: the root is `s_0 s_1 (α_0) = α_1` and the
pair is `(E_1, F_1)`. -/
theorem pbwRootVectors_typeA_two_two :
    Uq.pbwRootVectors (CartanDatum.typeA 2) [0, 1, 0] ⟨2, by decide⟩ =
      (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 2)) 1,
        Uq.F (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 2)) 1) := by
  refine pbwRootVectors_eq_of_wordRoot_eq_single _
    (CartanDatum.IsLongestWord.isFiniteType _ CartanDatum.isLongestWord_typeA_two)
    CartanDatum.isLongestWord_typeA_two.1 _ ?_
  simp only [CartanDatum.wordRoot, CartanDatum.wordProd]
  ext i
  fin_cases i <;>
    simp [CartanDatum.rootLatticeReflection, CartanDatum.typeA, CartanDatum.ofSymm,
      CartanMatrix.A]

/-- Type `B₂`, longest word `0, 1, 0, 1`, second position: the first component of the pair is
`T_0 (E_1) = E_0^(2) E_1 - v⁻¹ E_0 E_1 E_0 + v⁻² E_1 E_0^(2)`, the divided squares being formed
with `v_0 = v`, as the first simple root is short. -/
theorem pbwRootVectors_typeB2_one_fst :
    (Uq.pbwRootVectors CartanDatum.typeB2 [0, 1, 0, 1] ⟨1, by decide⟩).1 =
      dividedPowerB v (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 0) 2 *
          Uq.E (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 1 -
        (RatFunc.X : RatFunc ℚ)⁻¹ •
          (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 0 *
            Uq.E (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 1 *
            Uq.E (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 0) +
        ((RatFunc.X : RatFunc ℚ)⁻¹) ^ 2 •
          (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 1 *
            dividedPowerB v (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 0)
              2) := by
  have h := pbwRootVectors_one_fst_of_cartan_eq_neg_two CartanDatum.typeB2 (i := 0) (j := 1)
    (by decide) (by decide) [0, 1]
  have hd : CartanDatum.typeB2.d 0 = 1 := rfl
  rw [hd, pow_one, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at h
  exact h

/-- Type `B₂`, longest word `0, 1, 0, 1`, second position: the second component of the pair is
`T_0 (F_1) = F_1 F_0^(2) - v F_0 F_1 F_0 + v² F_0^(2) F_1`. -/
theorem pbwRootVectors_typeB2_one_snd :
    (Uq.pbwRootVectors CartanDatum.typeB2 [0, 1, 0, 1] ⟨1, by decide⟩).2 =
      Uq.F (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 1 *
          dividedPowerB v (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 0) 2 -
        (RatFunc.X : RatFunc ℚ) •
          (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 0 *
            Uq.F (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 1 *
            Uq.F (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 0) +
        (RatFunc.X : RatFunc ℚ) ^ 2 •
          (dividedPowerB v (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 0)
              2 *
            Uq.F (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 1) := by
  have h := pbwRootVectors_one_snd_of_cartan_eq_neg_two CartanDatum.typeB2 (i := 0) (j := 1)
    (by decide) (by decide) [0, 1]
  have hd : CartanDatum.typeB2.d 0 = 1 := rfl
  rw [hd, pow_one, Units.val_pow_eq_pow_val] at h
  exact h

/-- Type `B₂`, longest word `0, 1, 0, 1`, last position: the root is
`s_0 s_1 s_0 (α_1) = α_1` and the pair is `(E_1, F_1)`. -/
theorem pbwRootVectors_typeB2_three :
    Uq.pbwRootVectors CartanDatum.typeB2 [0, 1, 0, 1] ⟨3, by decide⟩ =
      (Uq.E (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 1,
        Uq.F (RatFunc ℚ) v (RootDatum.rootLattice CartanDatum.typeB2) 1) :=
  pbwRootVectors_eq_of_wordRoot_eq_single _
    (CartanDatum.IsLongestWord.isFiniteType _ CartanDatum.isLongestWord_typeB2)
    CartanDatum.isLongestWord_typeB2.1 _ RootVectorSanity.wordRoot_typeB2_0101_3

end examples

end PBWRootVectorSanity

end QuantumGroup
