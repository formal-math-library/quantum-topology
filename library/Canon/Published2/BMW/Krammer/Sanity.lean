/-
Tests for Krammer's representation of the Birman–Wenzl–Murakami algebra.
-/
import Canon.Published2.BMW.Krammer
import Canon.BMW.Braid
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Garside
import Mathlib.Data.ZMod.Basic

/-!
# Tests for Krammer's representation of the Birman–Wenzl–Murakami algebra

The five formulas by which Krammer describes the action of the braid generators, the values on the
other generators and on braids, and the cases of two and of three strands.
-/

namespace Published2.BMW.KrammerSanity

open LawrenceKrammer

open scoped Matrix

variable {R : Type*} [CommRing R] {κ q t l m : Rˣ} {n : ℕ}

variable (h : KrammerParameters κ q t l m)

/-- Value. The crossing `g i` acts by `κ` times Bigelow's matrix of `σ i` for `q` and `-t`, with the
strands counted from the other end. -/
theorem krammerRep_g (i : Fin (n - 1)) :
    krammerRep h n (BMWAlgebraB.g l m i) =
      (κ : R) • (genMatrix (q : R) (-t) n i.rev).submatrix (revPair n) (revPair n) := by
  refine (congrArg (Matrix.reindexAlgEquiv R R (revPair n))
    (BMWAlgebraB.liftCrossings_g ..)).trans ?_
  rfl

/-- The column of a pair in the matrix of a crossing. -/
theorem krammerRep_single (i : Fin (n - 1)) (a b : {p : Fin n × Fin n // p.1 < p.2}) :
    (krammerRep h n (BMWAlgebraB.g l m i) *ᵥ Pi.single b 1) a =
      κ * coeff (q : R) (-t) i.rev b.1.2.rev b.1.1.rev a.1.2.rev a.1.1.rev := by
  rw [Matrix.mulVec_single_one, krammerRep_g]
  rfl

section Formulas

variable (i : Fin n) {j k : Fin (n + 1)}

/-- **Krammer's formulas**: `σ i` multiplies the vector of the pair `(i, i + 1)` by `t q²`. -/
theorem krammerRep_self :
    krammerRep h (n + 1) (BMWAlgebraB.g l m (n := n + 1) i) *ᵥ
        Pi.single ⟨(i.castSucc, i.succ), i.castSucc_lt_succ⟩ 1 =
      (κ * (t * q ^ 2) : R) • Pi.single ⟨(i.castSucc, i.succ), i.castSucc_lt_succ⟩ 1 := by
  ext ⟨⟨x, y⟩, hxy⟩
  have := i.2
  have := x.2
  have := y.2
  rw [krammerRep_single, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_assoc]
  congr 1
  simp only [coeff, Fin.val_rev, Prod.mk.injEq, Subtype.mk.injEq, Fin.ext_iff, Fin.val_succ,
    Fin.val_castSucc]
  split_ifs <;> first | omega | ring

/-- It fixes the vectors of the pairs which do not meet `{i, i + 1}`. -/
theorem krammerRep_disjoint (hjk : j < k) (hj : j ≠ i.castSucc ∧ j ≠ i.succ)
    (hk : k ≠ i.castSucc ∧ k ≠ i.succ) :
    krammerRep h (n + 1) (BMWAlgebraB.g l m (n := n + 1) i) *ᵥ Pi.single ⟨(j, k), hjk⟩ 1 =
      (κ : R) • Pi.single ⟨(j, k), hjk⟩ 1 := by
  ext ⟨⟨x, y⟩, hxy⟩
  have := i.2
  have := x.2
  have := y.2
  have := j.2
  have := k.2
  rw [krammerRep_single, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  simp only [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at hj hk
  have hjk : j.val < k.val := hjk
  congr 1
  simp only [coeff, Fin.val_rev, Prod.mk.injEq, Subtype.mk.injEq, Fin.ext_iff]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  exact if_congr (by omega) rfl rfl

/-- It takes the vector of `(i + 1, k)` to that of `(i, k)`. -/
theorem krammerRep_succ (hk : i.succ < k) :
    krammerRep h (n + 1) (BMWAlgebraB.g l m (n := n + 1) i) *ᵥ Pi.single ⟨(i.succ, k), hk⟩ 1 =
      (κ : R) • Pi.single ⟨(i.castSucc, k), i.castSucc_lt_succ.trans hk⟩ 1 := by
  ext ⟨⟨x, y⟩, hxy⟩
  have := i.2
  have := x.2
  have := y.2
  have := k.2
  rw [krammerRep_single, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hk : i.val + 1 < k.val := hk
  congr 1
  simp only [coeff, Fin.val_rev, Prod.mk.injEq, Subtype.mk.injEq, Fin.ext_iff, Fin.val_succ,
    Fin.val_castSucc]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  exact if_congr (by omega) rfl rfl

/-- It takes the vector of `(j, i + 1)` to that of `(j, i)`. -/
theorem krammerRep_succ' (hj : j < i.castSucc) :
    krammerRep h (n + 1) (BMWAlgebraB.g l m (n := n + 1) i) *ᵥ
        Pi.single ⟨(j, i.succ), hj.trans i.castSucc_lt_succ⟩ 1 =
      (κ : R) • Pi.single ⟨(j, i.castSucc), hj⟩ 1 := by
  ext ⟨⟨x, y⟩, hxy⟩
  have := i.2
  have := x.2
  have := y.2
  rw [krammerRep_single, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hj : j.val < i.val := hj
  congr 1
  simp only [coeff, Fin.val_rev, Prod.mk.injEq, Subtype.mk.injEq, Fin.ext_iff, Fin.val_succ,
    Fin.val_castSucc]
  rw [if_neg (by omega), if_pos (by omega)]
  exact if_congr (by omega) rfl rfl

/-- It takes the vector `v` of `(i, k)` to `t q (q - 1)` times that of `(i, i + 1)`, plus `1 - q`
times `v`, plus `q` times that of `(i + 1, k)`. -/
theorem krammerRep_left (hk : i.succ < k) :
    krammerRep h (n + 1) (BMWAlgebraB.g l m (n := n + 1) i) *ᵥ
        Pi.single ⟨(i.castSucc, k), i.castSucc_lt_succ.trans hk⟩ 1 =
      (κ : R) • ((t * q * (q - 1) : R) • Pi.single ⟨(i.castSucc, i.succ), i.castSucc_lt_succ⟩ 1 +
        (1 - q : R) • Pi.single ⟨(i.castSucc, k), i.castSucc_lt_succ.trans hk⟩ 1 +
        (q : R) • Pi.single ⟨(i.succ, k), hk⟩ 1) := by
  ext ⟨⟨x, y⟩, hxy⟩
  have := i.2
  have := x.2
  have := y.2
  have := k.2
  simp only [krammerRep_single, Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
  have hk : i.val + 1 < k.val := hk
  congr 1
  simp only [coeff, Fin.val_rev, Prod.mk.injEq, Subtype.mk.injEq, Fin.ext_iff, Fin.val_succ,
    Fin.val_castSucc]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  split_ifs <;> first | omega | ring

/-- It takes the vector `v` of `(j, i)` to `1 - q` times `v`, plus `q` times the vector of
`(j, i + 1)`, plus `q (q - 1)` times that of `(i, i + 1)`. -/
theorem krammerRep_right (hj : j < i.castSucc) :
    krammerRep h (n + 1) (BMWAlgebraB.g l m (n := n + 1) i) *ᵥ Pi.single ⟨(j, i.castSucc), hj⟩ 1 =
      (κ : R) • ((1 - q : R) • Pi.single ⟨(j, i.castSucc), hj⟩ 1 +
        (q : R) • Pi.single ⟨(j, i.succ), hj.trans i.castSucc_lt_succ⟩ 1 +
        (q * (q - 1) : R) • Pi.single ⟨(i.castSucc, i.succ), i.castSucc_lt_succ⟩ 1) := by
  ext ⟨⟨x, y⟩, hxy⟩
  have := i.2
  have := x.2
  have := y.2
  simp only [krammerRep_single, Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
  have hj : j.val < i.val := hj
  congr 1
  simp only [coeff, Fin.val_rev, Prod.mk.injEq, Subtype.mk.injEq, Fin.ext_iff, Fin.val_succ,
    Fin.val_castSucc]
  rw [if_pos (by omega)]
  split_ifs <;> first | omega | ring

end Formulas

/-- Value. The element `e i` takes every vector to a multiple of the basis vector of the pair
`(i, i + 1)`. -/
theorem krammerRep_e (i : Fin (n - 1)) (a b : {p : Fin n × Fin n // p.1 < p.2})
    (ha : ¬ (a.1.1.val = i.val ∧ a.1.2.val = i.val + 1)) :
    krammerRep h n (BMWAlgebraB.e l m i) a b = 0 := by
  have he : krammerRep h n (BMWAlgebraB.e l m i) = Matrix.reindexAlgEquiv R R (revPair n)
      (BMWAlgebraB.cupCap m (κ • genUnit q (-t) n i.rev)) :=
    congrArg (Matrix.reindexAlgEquiv R R (revPair n)) (BMWAlgebraB.liftCrossings_e ..)
  rw [he, Krammer.cupCap_smul_genUnit h.q_eq h.m_eq]
  have h1 : ¬((i.rev : ℕ), (i.rev : ℕ) + 1) = ((a.1.2.rev : ℕ), (a.1.1.rev : ℕ)) := by
    have := i.2
    have := a.1.1.2
    have := a.1.2.2
    simp only [Fin.val_rev, Prod.mk.injEq]
    omega
  show _ * (if ((i.rev : ℕ), (i.rev : ℕ) + 1) = ((a.1.2.rev : ℕ), (a.1.1.rev : ℕ)) then _ else 0) =
    (0 : R)
  rw [if_neg h1, mul_zero]

/-- Property. A representation of the algebra in which the crossings act by `κ` times Krammer's
matrices is this one. -/
theorem eq_krammerRep
    (f : BMWAlgebraB R l m n →ₐ[R]
      Matrix {p : Fin n × Fin n // p.1 < p.2} {p : Fin n × Fin n // p.1 < p.2} R)
    (hf : ∀ i : Fin (n - 1), f (BMWAlgebraB.g l m i) =
      (κ : R) • (genMatrix (q : R) (-t) n i.rev).submatrix (revPair n) (revPair n)) :
    f = krammerRep h n :=
  BMWAlgebraB.algHom_ext_g l m fun i => (hf i).trans (krammerRep_g h i).symm

/-- Property. The restriction to the braid group is the Lawrence–Krammer representation for `q` and
`-t`, up to the factor `κ` for each crossing. Conjugation with the half twist counts the strands
from the other end. -/
theorem krammerRep_ofBraid (b : Braid.BraidGroup n) :
    krammerRep h n (BMWAlgebraB.ofBraid l m n b) =
      ((κ ^ (Braid.BraidGroup.exponentSum n b).toAdd : Rˣ) : R) •
        (rep q (-t) n ((Braid.garside n)⁻¹ * b * Braid.garside n)).val.submatrix (revPair n)
          (revPair n) := by
  let A := Matrix {p : Fin n × Fin n // p.1 < p.2} {p : Fin n × Fin n // p.1 < p.2} R
  let c : Rˣ →* Aˣ := Units.map (algebraMap R A)
  let φ : Aˣ →* Aˣ := Units.map (Matrix.reindexAlgEquiv R R (revPair n)).toAlgHom.toRingHom
  let r : Braid.BraidGroup n →* Aˣ :=
    φ.comp ((rep q (-t) n).comp (MulAut.conj (Braid.garside n)⁻¹).toMonoidHom)
  let ψ : Braid.BraidGroup n →* Aˣ :=
    .mk' (fun b => c (κ ^ (Braid.BraidGroup.exponentSum n b).toAdd) * r b)
      fun b b' => by
        have hc : Commute (r b) (c (κ ^ (Braid.BraidGroup.exponentSum n b').toAdd)) :=
          Units.ext (Algebra.commutes _ _).symm
        rw [Braid.BraidGroup.toAdd_exponentSum_mul, zpow_add, map_mul, map_mul, mul_assoc,
          mul_assoc, ← mul_assoc (r b), hc.eq, mul_assoc]
  have key : (Units.map (krammerRep h n).toRingHom.toMonoidHom).comp
      (BMWAlgebraB.ofBraid l m n) = ψ := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    have hi : MulAut.conj (Braid.garside n)⁻¹ (Braid.BraidGroup.σ i) =
        Braid.BraidGroup.σ i.rev := by
      rw [MulAut.conj_apply, inv_inv, mul_assoc, Braid.σ_mul_garside, inv_mul_cancel_left]
    show krammerRep h n (BMWAlgebraB.ofBraid l m n (.σ i)).val =
      algebraMap R A (κ ^ (Braid.BraidGroup.exponentSum n (.σ i)).toAdd : Rˣ) *
        (φ (rep q (-t) n (MulAut.conj (Braid.garside n)⁻¹ (Braid.BraidGroup.σ i)))).val
    rw [Braid.BraidGroup.toAdd_exponentSum_σ, zpow_one, ← Algebra.smul_def, BMWAlgebraB.ofBraid, hi,
      rep, Braid.BraidGroup.lift_σ, Braid.BraidGroup.lift_σ, krammerRep_g]
    rfl
  refine (congrArg (fun f : Braid.BraidGroup n →* Aˣ => (f b).1) key).trans ?_
  have hr : (r b).val = (rep q (-t) n ((Braid.garside n)⁻¹ * b * Braid.garside n)).val.submatrix
      (revPair n) (revPair n) := by
    show (φ (rep q (-t) n (MulAut.conj (Braid.garside n)⁻¹ b))).val = _
    rw [MulAut.conj_apply, inv_inv]
    rfl
  rw [← hr]
  exact (Algebra.smul_def _ _).symm

/-- Value. On two strands the representation has rank one, and the crossing acts by `l⁻¹`. -/
theorem krammerRep_two : krammerRep h 2 (BMWAlgebraB.g l m 0).val = ((l⁻¹ : Rˣ) : R) • 1 := by
  rw [krammerRep_g]
  have key : ∀ p : {p : Fin 2 × Fin 2 // p.1 < p.2}, p = ⟨(0, 1), by decide⟩ := by decide
  ext a b
  rw [key a, key b, h.l_inv_eq, Matrix.smul_apply, Matrix.submatrix_apply, key (revPair 2 _)]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, genMatrix, Matrix.of_apply, coeff]
  push_cast
  simp
  ring

/-- Value. For `κ = 1` and `t = 1` modulo five, on three strands, the first crossing fixes the basis
vector of the pair `(0, 1)`, and the second one takes that of `(0, 2)` to it. -/
theorem krammerRep_three {l m : (ZMod 5)ˣ} (h : KrammerParameters 1 (-1) 1 l m) :
    krammerRep h 3 (BMWAlgebraB.g l m 0).val ⟨(0, 1), by decide⟩ ⟨(0, 1), by decide⟩ = 1 ∧
      krammerRep h 3 (BMWAlgebraB.g l m 1).val ⟨(0, 1), by decide⟩ ⟨(0, 2), by decide⟩ = 1 := by
  rw [krammerRep_g, krammerRep_g]
  decide

end Published2.BMW.KrammerSanity
