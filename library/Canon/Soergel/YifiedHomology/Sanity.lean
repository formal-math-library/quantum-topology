import Canon.Lemmas.FurtherTheory.Soergel.BasicObject
import Canon.Lemmas.FurtherTheory.Soergel.FullTwistValue
import Canon.Lemmas.FurtherTheory.Soergel.PoincareSeries
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Yified.ActionUniqueness
import Canon.Lemmas.Soergel.Yified.BasepointChange
import Canon.Lemmas.Soergel.Yified.CrossingUnknot
import Canon.Lemmas.Soergel.Yified.FullTwistHomotopy
import Canon.Lemmas.Soergel.Yified.LinkDegree
import Canon.Lemmas.Soergel.Yified.LinkTautological
import Canon.Lemmas.Soergel.Yified.Structure
import Canon.Lemmas.Soergel.Yified.TautologicalConjugation
import Canon.Lemmas.Soergel.Yified.TautologicalHomology
import Canon.Lemmas.Soergel.Yified.ThreeCycle
import Canon.Soergel.YifiedHomology
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Tests for y-ified homology

The differential is computed on pure tensors and squares to zero, and the variables of strands in
one cycle act alike on the homology. On the polynomial ring, where the differential vanishes, the
unit, the actions of `x`, `y`, `θ` and of the tautological operators, and their degrees are
computed; the odd homological degrees are empty, and the tautological operators differentiate in
`y`, one term for each component, and do not depend on the strands chosen on the cycles. The
complex is the quotient of `k[y 1, …, y n] ⊗ HH` by the differences `y i - y (σ i)`, and for the
unlink the homology is `k[x, y, θ]` with its multiplication. The pieces decompose the complex and
the homology. A crossing of two strands has a differential that does not vanish and, with the
tridegree shifted, the homology of the unknot with its actions and tautological operators; two
crossings have a differential with a part linear in `y`. For links the tautological operators
commute with one another and with `x`, and the first one is `∑ ∂/∂y`, and their tridegree is
`(2 l, 0, -2)`. Along a cycle of three strands the second one takes the unit to twice a non-zero
class, `u 2` and its correction contributing one each. The y-ified complexes of
the words of one braid are homotopy equivalent, with their tautological operators. The differential
is the strict y-ification applied to every Koszul cochain with the variables of a cycle identified,
and the y-ification of a tensor product is the tensor product of the y-ifications. For the basic
object of two strands and one handle the homology is `k[x, y, η₁, η₂]` with the exterior
generators, one `y` for both components, and the values of all tautological operators. A crossing
of either sign, closing to the unknot, has the reduced Poincaré series `1`.
-/

namespace Soergel.YifiedHomologySanity

noncomputable section

open Soergel BimoduleComplex TwistedAction
open scoped TensorProduct

variable {k : Type} [CommRing k] {n : ℕ}

section General

variable {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ)

/-- The class of a cycle of the y-ified Hochschild complex. -/
def cls : ↥(LinearMap.ker T.yifiedDifferential) →ₗ[k] T.YifiedHomology :=
  ((LinearMap.range T.yifiedDifferential).submoduleOf
    (LinearMap.ker T.yifiedDifferential)).mkQ

/-- The element `p ⊗ z` of the y-ified Hochschild complex. -/
def elem (p : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k)
    (z : M.HochschildTotal Finset.univ) : T.YifiedComplex :=
  p ⊗ₜ[k] z

/-- The differential is `HH(d) + ∑ y [i] ξ i`. -/
theorem yifiedDifferential_elem (p : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k)
    (z : M.HochschildTotal Finset.univ) :
    T.yifiedDifferential (elem T p z) = elem T p (M.hochschildDifferential Finset.univ z) +
      ∑ i, elem T (MvPolynomial.X (Quotient.mk _ i) * p) (T.hochschildXi Finset.univ i z) := by
  change T.yifiedD (p ⊗ₜ[k] z) = _
  simp only [yifiedD, extensionDifferential, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, scalarEnd_tmul, coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply]
  rfl

/-- At `y = 0` the differential is the one of Hochschild cohomology. -/
theorem constantPart_yifiedDifferential (z : M.HochschildTotal Finset.univ) :
    constantPart _ _ (T.yifiedDifferential ((1 : MvPolynomial _ k) ⊗ₜ[k] z)) =
      M.hochschildDifferential Finset.univ z := by
  change constantPart _ _ (T.yifiedD _) = _
  rw [yifiedD, extensionDifferential, LinearMap.add_apply, map_add, scalarEnd_tmul,
    constantPart_tmul, map_one, one_smul, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_zero fun i _ => by rw [Module.End.mul_apply, constantPart_coeffMulX], add_zero]

/-- The differential squares to zero. -/
theorem yifiedDifferential_sq : T.yifiedDifferential * T.yifiedDifferential = 0 :=
  T.yifiedD_mul_self

theorem yifiedD_xi (i : Fin n) :
    T.yifiedD * scalarEnd _ (T.hochschildXi Finset.univ i) +
        scalarEnd _ (T.hochschildXi Finset.univ i) * T.yifiedD =
      scalarEnd _ (hochschildX M Finset.univ i) -
        scalarEnd _ (hochschildX M Finset.univ (σ i)) := by
  have h := T.isTwistedAction_hochschild Finset.univ (r := i) (Finset.erase_subset _ _)
  refine TensorProduct.ext' fun p z => ?_
  have hd := LinearMap.congr_fun (h.d_ξ i) z
  simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply] at hd
  simp only [yifiedD, extensionDifferential, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, Module.End.mul_apply, scalarEnd_tmul, coeffMulX, coeffEnd_tmul,
    LinearMap.mulLeft_apply, map_add, map_sum]
  have hsum : ∀ j, (MvPolynomial.X (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) j) * p) ⊗ₜ[k]
      T.hochschildXi Finset.univ j (T.hochschildXi Finset.univ i z) =
      -((MvPolynomial.X (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) j) * p) ⊗ₜ[k]
        T.hochschildXi Finset.univ i (T.hochschildXi Finset.univ j z)) := fun j => by
    have hx := LinearMap.congr_fun (h.ξ_ξ j i) z
    rw [Module.End.mul_apply, LinearMap.neg_apply, Module.End.mul_apply] at hx
    rw [hx, TensorProduct.tmul_neg]
  rw [← TensorProduct.tmul_sub, ← hd, TensorProduct.tmul_add]
  simp only [hsum, Finset.sum_neg_distrib]
  abel

/-- The variables of two strands in one cycle act alike on the homology. -/
theorem xAct_perm (i : Fin n) : T.xAct i = T.xAct (σ i) := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change cls T ⟨scalarEnd _ (hochschildX M Finset.univ i) v.1, _⟩ =
    cls T ⟨scalarEnd _ (hochschildX M Finset.univ (σ i)) v.1, _⟩
  refine (Submodule.Quotient.eq _).mpr ⟨scalarEnd _ (T.hochschildXi Finset.univ i) v.1, ?_⟩
  have key : ∀ t : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
      M.HochschildTotal Finset.univ, T.yifiedD t = 0 →
      T.yifiedD (scalarEnd _ (T.hochschildXi Finset.univ i) t) =
        scalarEnd _ (hochschildX M Finset.univ i) t -
          scalarEnd _ (hochschildX M Finset.univ (σ i)) t := fun t ht => by
    have h := LinearMap.congr_fun (yifiedD_xi T i) t
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, ht, map_zero, add_zero,
      LinearMap.sub_apply] at h
    exact h
  exact key v.1 (LinearMap.mem_ker.mp v.2)

/-- A variable times an element is zero only for the zero element. -/
theorem eq_zero_of_X_tmul {ι V : Type} [AddCommGroup V] [Module k V] (c : ι) (v : V)
    (h : (MvPolynomial.X c : MvPolynomial ι k) ⊗ₜ[k] v = 0) : v = 0 := by
  have h1 := congrArg (fun t => constantPart ι V (coeffDeriv V c t)) h
  simpa [coeffDeriv, coeffEnd_tmul, constantPart_tmul] using h1

/-- The tautological operator takes `y [r] ⊗ z` to `1 ⊗ l x_r ^ (l - 1) z` plus the term of the
corrected `u l`. -/
theorem yifiedClass_X_tmul (r : Fin n) (l : ℕ) (z : M.HochschildTotal Finset.univ) :
    T.yifiedClass r l ((MvPolynomial.X (Quotient.mk _ r)) ⊗ₜ[k] z) =
      1 ⊗ₜ[k] ((l : Module.End k (M.HochschildTotal Finset.univ)) *
          hochschildX M Finset.univ r ^ (l - 1) :
            Module.End k (M.HochschildTotal Finset.univ)) z +
        MvPolynomial.X (Quotient.mk _ r) ⊗ₜ[k] T.hochschildClass Finset.univ r l z := by
  rw [yifiedClass, LinearMap.add_apply, Module.End.mul_apply, scalarEnd_tmul, scalarEnd_tmul,
    coeffDeriv, coeffEnd_tmul, Derivation.coeFn_coe, MvPolynomial.pderiv_X_self]

/-- `[F l, y c] = l x_c ^ (l - 1)` on the homology for every cycle `c`. -/
theorem tautological_yAct_commutator_cycle (R : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n)
    (hR : ∀ c, Quotient.mk _ (R c) = c) (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) (l : ℕ) :
    T.tautologicalHomology R hR l * T.yAct c - T.yAct c * T.tautologicalHomology R hR l =
      (l : Module.End k T.YifiedHomology) * T.xAct (R c) ^ (l - 1) := by
  classical
  rw [tautologicalHomology, yAct, xAct, ← map_pow, ← map_mul, ← map_mul, ← map_sub,
    ← map_natCast T.homologyEnd l, ← map_mul]
  congr 1
  refine Subtype.ext ?_
  set A := fun e : Module.End k (M.HochschildTotal Finset.univ) =>
    scalarEnd (Quotient (Equiv.Perm.SameCycle.setoid σ)) e with hA
  change T.linkClass R hR l * coeffMulX (M.HochschildTotal Finset.univ) c -
      coeffMulX (M.HochschildTotal Finset.univ) c * T.linkClass R hR l =
    (l : Module.End k (MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
      M.HochschildTotal Finset.univ)) * A (hochschildX M Finset.univ (R c)) ^ (l - 1)
  rw [hA, ← map_pow, ← map_natCast (scalarEnd _) l, ← map_mul]
  refine TensorProduct.ext' fun p z => ?_
  change T.linkClass R hR l (coeffMulX _ c (p ⊗ₜ[k] z)) -
    coeffMulX _ c (T.linkClass R hR l (p ⊗ₜ[k] z)) = _
  simp only [linkClass, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, coeffMulX,
    coeffDeriv, coeffEnd_tmul, scalarEnd_tmul, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
    Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_sum,
    TensorProduct.add_tmul, Finset.sum_add_distrib]
  conv_lhs => arg 1; arg 1; arg 2; rw [Fintype.sum_eq_single c fun d hd => by
    rw [Pi.single_eq_of_ne (Ne.symm hd), mul_zero, TensorProduct.zero_tmul]]
  rw [Pi.single_eq_same, mul_one]
  abel

/-- For one cycle `[F l, y] = l x ^ (l - 1)` on the homology. -/
theorem tautological_yAct_commutator (r : Fin n) (hσ : ∀ i, σ.SameCycle r i) (l : ℕ) :
    T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l *
          T.yAct (Quotient.mk _ r) -
        T.yAct (Quotient.mk _ r) *
          T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l =
      (l : Module.End k T.YifiedHomology) * T.xAct r ^ (l - 1) :=
  tautological_yAct_commutator_cycle T _ _ _ l

/-- For one cycle the operator is `l x_r ^ (l - 1) ∂/∂y + u l`, with `u l` corrected from `r`. -/
theorem tautological_one_cycle (r : Fin n) (hσ : ∀ i, σ.SameCycle r i) (l : ℕ) :
    T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l =
      T.homologyEnd ⟨T.yifiedClass r l,
        T.mem_centralizer_of_commute (T.commute_yifiedClass_yifiedD hσ l)⟩ :=
  T.tautologicalHomology_eq_homologyEnd hσ l

/-- The operators do not depend on the strands chosen on the cycles. -/
theorem tautological_choice_irrelevant {R R' : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n}
    (hR : ∀ c, Quotient.mk _ (R c) = c) (hR' : ∀ c, Quotient.mk _ (R' c) = c) (l : ℕ) :
    T.tautologicalHomology R hR l = T.tautologicalHomology R' hR' l :=
  T.tautologicalHomology_eq_tautologicalHomology hR hR' l

/-- Renaming each variable to the cycle of its strand kills just the ideal generated by the
differences `y i - y (σ i)`. -/
theorem ker_rename_cycle :
    RingHom.ker (MvPolynomial.rename (R := k) (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))) =
      Ideal.span (Set.range fun i => MvPolynomial.X i - MvPolynomial.X (σ i)) := by
  refine le_antisymm (fun p hp => ?_) (Ideal.span_le.mpr ?_)
  · set I := Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial (Fin n) k) -
      MvPolynomial.X (σ i))
    have hX : ∀ i j, σ.SameCycle i j →
        Ideal.Quotient.mkₐ k I (MvPolynomial.X i) = Ideal.Quotient.mkₐ k I (MvPolynomial.X j) := by
      intro i j h
      obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [ih, pow_succ', Equiv.Perm.mul_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
        exact Ideal.subset_span ⟨_, rfl⟩
    have hs : ((Ideal.Quotient.mkₐ k I).comp (MvPolynomial.rename Quotient.out)).comp
        (MvPolynomial.rename (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))) =
          Ideal.Quotient.mkₐ k I := MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.rename_X]
      exact hX _ _ (Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i)))
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, ← hs, AlgHom.comp_apply,
      RingHom.mem_ker.mp hp, map_zero]
  · rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X,
      sub_eq_zero, Quotient.sound (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl σ i))]

/-- A multiple of an element of the ideal of the differences, times a vector, is in the span of
the differences of the multiplications by the variables. -/
theorem mul_tmul_mem_of_mem_span {σ : Equiv.Perm (Fin n)} {V : Type} [AddCommGroup V] [Module k V]
    (z : V) {p : MvPolynomial (Fin n) k}
    (hp : p ∈ Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial (Fin n) k) -
      MvPolynomial.X (σ i))) :
    ∀ q : MvPolynomial (Fin n) k, (q * p) ⊗ₜ[k] z ∈
      ⨆ i, LinearMap.range (coeffMulX (k := k) V i - coeffMulX V (σ i)) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    refine fun q => Submodule.mem_iSup_of_mem i ⟨q ⊗ₜ[k] z, ?_⟩
    rw [LinearMap.sub_apply, coeffMulX, coeffMulX, coeffEnd_tmul, coeffEnd_tmul,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← TensorProduct.sub_tmul,
      ← sub_mul, mul_comm]
  | zero => intro q; rw [mul_zero, TensorProduct.zero_tmul]; exact zero_mem _
  | add a b _ _ ha hb =>
    intro q; rw [mul_add, TensorProduct.add_tmul]; exact add_mem (ha q) (hb q)
  | smul c a _ ha => intro q; rw [smul_eq_mul, ← mul_assoc]; exact ha (q * c)

/-- The map from the Hochschild cohomology of the strict y-ification to the y-ified complex that
identifies the variables of each cycle. -/
def identifyCycles (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) k ⊗[k] M.HochschildTotal Finset.univ →ₗ[k]
      MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
        M.HochschildTotal Finset.univ :=
  LinearMap.rTensor _ (MvPolynomial.rename (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))).toLinearMap

/-- The complex is the quotient of `k[y 1, …, y n] ⊗ HH` by the differences `y i - y (σ i)`. -/
theorem identifyCycles_surjective_and_ker :
    Function.Surjective (identifyCycles (M := M) σ) ∧
      LinearMap.ker (identifyCycles (M := M) σ) = ⨆ i, LinearMap.range
        (coeffMulX (M.HochschildTotal Finset.univ) i -
          coeffMulX (M.HochschildTotal Finset.univ) (σ i)) := by
  set f : MvPolynomial (Fin n) k →ₗ[k] _ := (MvPolynomial.rename
    (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))).toLinearMap
  have hf : Function.Surjective f := MvPolynomial.rename_surjective _ Quotient.mk_surjective
  refine ⟨LinearMap.rTensor_surjective _ hf, le_antisymm (fun t ht => ?_) (iSup_le ?_)⟩
  · obtain ⟨w, rfl⟩ :=
      (rTensor_exact (M.HochschildTotal Finset.univ) f.exact_subtype_ker_map hf t).mp ht
    clear ht
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul p z =>
      obtain ⟨p, hp⟩ := p
      rw [LinearMap.rTensor_tmul]
      change p ⊗ₜ[k] z ∈ _
      have hp' : p ∈ Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial (Fin n) k) -
          MvPolynomial.X (σ i)) :=
        ker_rename_cycle (k := k) (σ := σ) ▸ (RingHom.mem_ker.mpr (LinearMap.mem_ker.mp hp))
      simpa using mul_tmul_mem_of_mem_span (σ := σ) z hp' 1
  · rintro i _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul p z =>
      simp only [identifyCycles, coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_mul, MvPolynomial.rename_X,
        Quotient.sound (s := Equiv.Perm.SameCycle.setoid σ)
          (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl σ i))]

/-- The differential is the one that `d + ∑ i, y i ξ i` in the variables of all strands induces
on the quotient by the differences `y i - y (σ i)`. -/
theorem identifyCycles_differential {N : ℕ∞} (T : TwistedAction M σ N)
    (t : MvPolynomial (Fin n) k ⊗[k] M.HochschildTotal Finset.univ) :
    T.yifiedDifferential
        (LinearMap.rTensor (M.HochschildTotal Finset.univ)
          (MvPolynomial.rename (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))).toLinearMap t) =
      LinearMap.rTensor (M.HochschildTotal Finset.univ)
        (MvPolynomial.rename (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))).toLinearMap
        (extensionDifferential id (M.hochschildDifferential Finset.univ)
          (T.hochschildXi Finset.univ) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact map_zero _
  | add x y hx hy =>
    simp only [map_add, ← hx, ← hy]
    exact map_add T.yifiedDifferential _ _
  | tmul p z =>
    change T.yifiedD (_ ⊗ₜ[k] z) = _
    simp [yifiedD, extensionDifferential, coeffMulX, coeffEnd_tmul, scalarEnd_tmul, map_sum]

/-- The differential has tridegree `(0, 0, 1)`. -/
theorem yifiedDifferential_degree {a j b : ℤ} {z : T.YifiedComplex}
    (hz : z ∈ T.yifiedComplexPiece a j b) :
    T.yifiedDifferential z ∈ T.yifiedComplexPiece a j (b + 1) :=
  T.yifiedDifferential_mem hz

/-- The variables `θ` anticommute, square to zero, commute with `x` and have tridegree
`(-2, 1, 0)`, while `x` has tridegree `(2, 0, 0)` and `y` tridegree `(-2, 0, 2)`. -/
theorem act_relations (i i' : Fin n) (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    T.thetaAct i * T.thetaAct i = 0 ∧
      T.thetaAct i * T.thetaAct i' = -(T.thetaAct i' * T.thetaAct i) ∧
      Commute (T.xAct i) (T.thetaAct i') ∧
      ∀ a j b : ℤ, ∀ z ∈ T.homologyPiece a j b,
        T.thetaAct i z ∈ T.homologyPiece (a - 2) (j + 1) b ∧
        T.xAct i z ∈ T.homologyPiece (a + 2) j b ∧
        T.yAct c z ∈ T.homologyPiece (a - 2) j (b + 2) :=
  let h := T.homology_relations i i' c c
  ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.1, fun a j b z hz =>
    let d := h.2.2.2.2.2.2.2 a j b z hz
    ⟨d.2.2, d.1, d.2.1⟩⟩

/-- The tautological operators commute with `x`. -/
theorem tautological_xAct (r : Fin n) (hσ : ∀ i, σ.SameCycle r i) (l : ℕ) (i : Fin n) :
    T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l ∘ₗ T.xAct i = T.xAct i ∘ₗ
        T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l := by
  rw [T.xAct_eq_of_sameCycle (hσ i)]
  exact T.tautologicalHomology_comp_xAct hσ l

/-- On the homology the coefficient `h_{l-1} (x i) (x' (σ i))` of `∂/∂y i` acts as
`l x i ^ (l - 1)`. -/
theorem hTwo_xAct (i : Fin n) (l : ℕ) :
    hTwo l (T.xAct i) (T.xAct (σ i)) = (l : Module.End k T.YifiedHomology) * T.xAct i ^ (l - 1) := by
  rw [← xAct_perm T i, hTwo_self]

/-- The correction is the one of the source: the commutator of `d` with the corrected `u l` is
`l x r ^ (l - 1) ∑ i, ξ i`, so that of `∂/∂y` cancels it. -/
theorem hochschildClass_commutator (r : Fin n) (hσ : ∀ i, σ.SameCycle r i) (l : ℕ) :
    M.hochschildDifferential Finset.univ * T.hochschildClass Finset.univ r l -
        T.hochschildClass Finset.univ r l * M.hochschildDifferential Finset.univ =
      ((l : Module.End k (M.HochschildTotal Finset.univ)) *
        hochschildX M Finset.univ r ^ (l - 1)) * ∑ i, T.hochschildXi Finset.univ i :=
  (T.isTwistedAction_hochschild Finset.univ
    (Finset.erase_subset r Finset.univ)).d_add_cycleCorrection hσ l

/-- Setting all `y` to zero gives back the Hochschild complex: an element is its constant part
modulo the multiples of the variables. -/
theorem sub_constantPart_mem {ι V : Type} [AddCommGroup V] [Module k V]
    (t : MvPolynomial ι k ⊗[k] V) :
    t - (1 : MvPolynomial ι k) ⊗ₜ[k] constantPart ι V t ∈
      ⨆ c, LinearMap.range (coeffMulX V c) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, TensorProduct.tmul_add, add_sub_add_comm]
    exact add_mem ha hb
  | tmul p z =>
    rw [constantPart_tmul]
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        ← TensorProduct.smul_tmul, MvPolynomial.smul_eq_C_mul, mul_one, sub_self]
      exact zero_mem _
    | add p q hp hq =>
      rw [TensorProduct.add_tmul, map_add, add_smul, TensorProduct.tmul_add, add_sub_add_comm]
      exact add_mem hp hq
    | mul_X p c _ =>
      rw [map_mul, MvPolynomial.aeval_X, mul_zero, zero_smul, TensorProduct.tmul_zero, sub_zero]
      exact Submodule.mem_iSup_of_mem c ⟨p ⊗ₜ[k] z, by
        rw [coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply, mul_comm]⟩

/-- The grading and the differential of the complex are the pieces and the differential used for
the homology. -/
theorem yifiedComplex_piece_d (a j b : ℤ) :
    T.YifiedComplex.piece a j b = T.yifiedComplexPiece a j b ∧
      T.YifiedComplex.d = T.yifiedDifferential :=
  ⟨rfl, rfl⟩

/-- The differential on a pure tensor, whatever the bound on the higher homotopies. -/
theorem yifiedDifferential_tmul {N : ℕ∞} (T : TwistedAction M σ N)
    (p : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k)
    (z : M.HochschildTotal Finset.univ) :
    T.yifiedDifferential (p ⊗ₜ[k] z) = p ⊗ₜ[k] M.hochschildDifferential Finset.univ z +
      ∑ i, (MvPolynomial.X (Quotient.mk _ i) * p) ⊗ₜ[k] T.hochschildXi Finset.univ i z := by
  change T.yifiedD (p ⊗ₜ[k] z) = _
  simp only [yifiedD, extensionDifferential, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, scalarEnd_tmul, coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply]
  rfl

/-- The differential of the complex on a pure tensor: besides the Hochschild differential it has
the part linear in the variables of the cycles. -/
theorem yifiedComplex_d_tmul {N : ℕ∞} (T : TwistedAction M σ N)
    (p : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k)
    (z : M.HochschildTotal Finset.univ) :
    T.YifiedComplex.d (p ⊗ₜ[k] z) = p ⊗ₜ[k] M.hochschildDifferential Finset.univ z +
      ∑ i, (MvPolynomial.X (Quotient.mk _ i) * p) ⊗ₜ[k] T.hochschildXi Finset.univ i z :=
  yifiedDifferential_tmul T p z

/-- The pieces decompose the complex. -/
theorem isInternal_yifiedComplexPiece :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ => T.yifiedComplexPiece d.1 d.2.1 d.2.2 :=
  T.isInternal_yifiedPiece

/-- Different Hochschild degrees have only zero in common. -/
theorem yifiedComplexPiece_disjoint {a j j' b : ℤ} (hj : j ≠ j') :
    Disjoint (T.yifiedComplexPiece a j b) (T.yifiedComplexPiece a j' b) :=
  (isInternal_yifiedComplexPiece T).submodule_iSupIndep.pairwiseDisjoint
    (i := (a, j, b)) (j := (a, j', b))
    fun h => hj (congrArg (fun d : ℤ × ℤ × ℤ => d.2.1) h)

/-- The pieces decompose the homology. -/
theorem isInternal_homology :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ => T.homologyPiece d.1 d.2.1 d.2.2 :=
  T.isInternal_homologyPiece

/-- Nothing has negative Hochschild degree, so `θ` cannot lower it. -/
theorem homologyPiece_eq_bot_of_neg {a j b : ℤ} (hj : j < 0) : T.homologyPiece a j b = ⊥ := by
  have hP : ∀ a b : ℤ, M.hochschildPiece Finset.univ a j b = ⊥ := fun a b => by
    rw [eq_bot_iff]
    rintro _ ⟨w, hw, rfl⟩
    have h0 : w = 0 := Subtype.ext (funext fun I => ((mem_koszulPiece _ _).mp hw I).2 (by omega))
    rw [h0]
    exact (Submodule.mem_bot k).mpr (map_zero _)
  have h1 : T.yifiedComplexPiece a j b = ⊥ := Submodule.span_eq_bot.mpr <| by
    rintro _ ⟨m, w, hw, rfl⟩
    rw [(Submodule.mem_bot k).mp ((hP _ _).le hw), TensorProduct.tmul_zero]
  rw [eq_bot_iff]
  rintro _ ⟨v, hv, rfl⟩
  rw [show v = 0 from Subtype.ext ((Submodule.mem_bot k).mp (h1.le hv))]
  exact (Submodule.mem_bot k).mpr (map_zero _)

/-- For a cycle of two strands the correction of `u 2` is the product of the two homotopies. -/
theorem hochschildClass_two {M : BimoduleComplex k 2} {σ : Equiv.Perm (Fin 2)}
    (T : TwistedAction M σ) (r : Fin 2) :
    T.hochschildClass Finset.univ r 2 = T.hochschildU Finset.univ 2 +
      T.hochschildXi Finset.univ r * T.hochschildXi Finset.univ (σ r) := by
  rw [TwistedAction.hochschildClass, cycleCorrection, Fintype.card_fin, Finset.sum_range_one,
    Finset.sum_Ico_eq_sum_range, Finset.sum_range_one, hThree_two, one_mul]
  simp

/-- The tautological operators of a link commute with one another and with every `x i`. -/
theorem tautological_link_comm (R : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n)
    (hR : ∀ c, Quotient.mk _ (R c) = c) (l m : ℕ) (i : Fin n) :
    T.tautologicalHomology R hR l * T.tautologicalHomology R hR m =
        T.tautologicalHomology R hR m * T.tautologicalHomology R hR l ∧
      T.tautologicalHomology R hR l * T.xAct i = T.xAct i * T.tautologicalHomology R hR l :=
  ⟨T.tautologicalHomology_link_comm R hR l m, T.tautologicalHomology_link_comp_xAct R hR l i⟩

/-- For one cycle `F l` has tridegree `(2 l, 0, -2)`. -/
theorem tautological_degree (r : Fin n) (hσ : ∀ i, σ.SameCycle r i) (l : ℕ) {a j b : ℤ}
    {z : T.YifiedHomology} (hz : z ∈ T.homologyPiece a j b) :
    T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l z ∈
      T.homologyPiece (a + 2 * l) j (b - 2) :=
  T.tautologicalHomology_mem_homologyPiece hσ l hz

open scoped Classical in
/-- On the homology of the complex of any braid word `F 1` is the sum of the derivatives
`∂/∂y c`. -/
theorem word_tautological_one (w : List (Fin (n - 1) × Bool))
    (R : Quotient (Equiv.Perm.SameCycle.setoid
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹) → Fin n)
    (hR : ∀ c, Quotient.mk _ (R c) = c)
    (v : ↥(LinearMap.ker (rouquierAction k n w).yifiedDifferential)) :
    ∃ h, (rouquierAction k n w).tautologicalHomology R hR 1 (cls _ v) =
      cls _ ⟨(∑ c, coeffDeriv ((rouquierEH k n w).HochschildTotal Finset.univ) c :
        Module.End k (rouquierAction k n w).YifiedComplex) v.1, h⟩ := by
  have h1 := (rouquierAction k n w).linkClass_one R hR (rouquierAction_u_one w)
  obtain ⟨hw, h⟩ := (rouquierAction k n w).homologyEnd_mk
    ⟨(rouquierAction k n w).linkClass R hR 1, (rouquierAction k n w).mem_centralizer_of_commute
      ((rouquierAction k n w).commute_linkClass_yifiedD R hR 1)⟩ v
  exact ⟨h1 ▸ hw, h.trans (congrArg (cls _) (Subtype.ext (LinearMap.congr_fun h1 v.1)))⟩

/-- The curved complex before the variables of a cycle are identified: the square of its
differential is `∑ i, y i (x i - x' (σ i))`. -/
theorem strict_curvature :
    T.yification.D * T.yification.D =
      ∑ i, coeffMulX M.carrier i * scalarEnd (Fin n) (M.xl i - M.xr (σ i)) :=
  T.yification.D_mul_D

/-- With one variable for each strand the differential of Hochschild cohomology has curvature
`∑ i, y i (x i - x (σ i))`. -/
theorem hochschild_curvature (r : Fin n) :
    extensionDifferential id (M.hochschildDifferential Finset.univ)
        (T.hochschildXi Finset.univ) *
      extensionDifferential id (M.hochschildDifferential Finset.univ)
        (T.hochschildXi Finset.univ) =
      ∑ i, coeffMulX (M.HochschildTotal Finset.univ) i *
        scalarEnd (Fin n) (hochschildX M Finset.univ i - hochschildX M Finset.univ (σ i)) :=
  extensionDifferential_mul_self
    (T.isTwistedAction_hochschild Finset.univ (Finset.erase_subset r _)) id

/-- For any number of cycles `F l` has tridegree `(2 l, 0, -2)`. -/
theorem tautological_link_degree (R : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n)
    (hR : ∀ c, Quotient.mk _ (R c) = c) (l : ℕ) {a j b : ℤ} {z : T.YifiedHomology}
    (hz : z ∈ T.homologyPiece a j b) :
    T.tautologicalHomology R hR l z ∈ T.homologyPiece (a + 2 * l) j (b - 2) :=
  T.tautologicalHomology_link_mem_homologyPiece R hR l hz


/-- On the homology of a braid word closing to a knot the exterior variables act by components:
those of any two strands act alike. -/
theorem word_theta_knot (w : List (Fin (n - 1) × Bool)) {r : Fin n}
    (hσ : ∀ i, (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i)
    (i j : Fin n) :
    (rouquierAction k n w).thetaAct i = (rouquierAction k n w).thetaAct j :=
  (thetaAct_rouquierAction_eq w hσ i).trans (thetaAct_rouquierAction_eq w hσ j).symm

end General

section Regular

/-- The action on the polynomial ring. -/
abbrev T₀ (k : Type) [CommRing k] (n : ℕ) : TwistedAction (Soergel.regular k n) 1 :=
  TwistedAction.regular k n

/-- On the polynomial ring the differential vanishes. -/
theorem yifiedDifferential_regular : (T₀ k n).yifiedDifferential = 0 := by
  change (T₀ k n).yifiedD = 0
  have hd : (Soergel.regular k n).hochschildDifferential Finset.univ = 0 := by
    rw [hochschildDifferential]
    convert map_zero ((Soergel.regular k n).hochschildEnd Finset.univ)
    exact Subtype.ext rfl
  have hξ : ∀ i, (T₀ k n).hochschildXi Finset.univ i = 0 := fun i => by
    rw [hochschildXi]
    convert map_zero ((Soergel.regular k n).hochschildEnd Finset.univ)
    rfl
  rw [yifiedD, extensionDifferential, hd, map_zero, zero_add]
  exact Finset.sum_eq_zero fun i _ => by rw [hξ, map_zero, mul_zero]

theorem mem_ker_regular (t : (T₀ k n).YifiedComplex) :
    t ∈ LinearMap.ker (T₀ k n).yifiedDifferential := by
  rw [LinearMap.mem_ker, yifiedDifferential_regular, LinearMap.zero_apply]

/-- The class of `p ⊗ z`. -/
def hcls (p : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n)))) k)
    (z : (Soergel.regular k n).HochschildTotal Finset.univ) : (T₀ k n).YifiedHomology :=
  cls (T₀ k n) ⟨elem (T₀ k n) p z, mem_ker_regular _⟩

theorem hcls_eq_zero_iff
    (p : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n)))) k)
    (z : (Soergel.regular k n).HochschildTotal Finset.univ) :
    hcls p z = 0 ↔ elem (T₀ k n) p z = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    exact ht.symm.trans (LinearMap.congr_fun yifiedDifferential_regular t)
  · exact (congrArg (cls (T₀ k n)) (Subtype.ext h)).trans (map_zero _)

theorem koszulOn_regular (S : Finset (Fin n)) : (Soergel.regular k n).koszulOn S = 0 := by
  rw [koszulOn]
  exact Finset.sum_eq_zero fun i _ => by
    rw [show (Soergel.regular k n).theta i = 0 from sub_self _, map_zero, zero_mul]

/-- The cochain of a class, on the polynomial ring. -/
def cochain : (Soergel.regular k n).HochschildTotal Finset.univ →ₗ[k]
    (Soergel.regular k n).KoszulCochains Finset.univ :=
  Submodule.liftQ _ (LinearMap.ker ((Soergel.regular k n).koszulOn Finset.univ)).subtype
    fun _ hv => by
      obtain ⟨t, ht⟩ := hv
      exact ht.symm.trans (LinearMap.congr_fun (koszulOn_regular _) t)

/-- The unit class. -/
def one₀ : (Soergel.regular k n).HochschildTotal Finset.univ :=
  Submodule.Quotient.mk ⟨fun I => if I.1 = ∅ then (1 : MvPolynomial (Fin n) k)
      else (0 : MvPolynomial (Fin n) k),
    LinearMap.mem_ker.mpr (LinearMap.congr_fun (koszulOn_regular _) _)⟩

theorem one₀_mem : one₀ (k := k) (n := n) ∈
    (Soergel.regular k n).hochschildPiece Finset.univ 0 0 0 := by
  refine ⟨_, (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩
  change (if I.1 = ∅ then (1 : MvPolynomial (Fin n) k) else 0) ∈ polyPiece k n (0 + 2 * 0) ∧ _
  split
  · refine ⟨by simpa using one_mem_polyPiece k n, fun h => absurd ?_ h⟩
    simp [*]
  · exact ⟨zero_mem _, fun _ => if_neg ‹_›⟩

theorem one₀_ne_zero [Nontrivial k] : one₀ (k := k) (n := n) ≠ 0 := fun h => by
  have h1 : (1 : MvPolynomial (Fin n) k) = 0 :=
    congrFun ((congrArg cochain h).trans (map_zero _)) ⟨∅, Finset.empty_subset _⟩
  exact one_ne_zero h1

theorem wedge_one₀_ne_zero [Nontrivial k] (i : Fin n) :
    (Soergel.regular k n).hochschildWedge Finset.univ i one₀ ≠ 0 := fun h => by
  have h1 : (Soergel.regular k n).exteriorMul Finset.univ i _ ⟨{i}, Finset.subset_univ _⟩ = 0 :=
    congrFun ((congrArg cochain h).trans (map_zero _)) ⟨{i}, Finset.subset_univ _⟩
  rw [exteriorMul_apply, if_pos (Finset.mem_singleton_self i)] at h1
  have hs : koszulSign ({i} : Finset (Fin n)) i = 1 := by simp [koszulSign, Finset.filter_singleton]
  rw [hs, one_smul] at h1
  exact one_ne_zero (α := MvPolynomial (Fin n) k) (Eq.trans (by simp) h1)

theorem X_one₀_ne_zero [Nontrivial k] (i : Fin n) :
    hochschildX (Soergel.regular k n) Finset.univ i one₀ ≠ 0 := fun h => by
  have h1 : MvPolynomial.X i * (1 : MvPolynomial (Fin n) k) = 0 :=
    congrFun ((congrArg cochain h).trans (map_zero _)) ⟨∅, Finset.empty_subset _⟩
  rw [mul_one] at h1
  exact MvPolynomial.X_ne_zero i h1

theorem elem_one_ne_zero {z : (Soergel.regular k n).HochschildTotal Finset.univ} (hz : z ≠ 0) :
    elem (T₀ k n) 1 z ≠ 0 := fun h => hz (by
  have h1 : constantPart _ ((Soergel.regular k n).HochschildTotal Finset.univ)
      ((1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n)))) k)
        ⊗ₜ[k] z) = 0 :=
    (congrArg (constantPart _ _) h).trans (map_zero _)
  rw [constantPart_tmul, map_one, one_smul] at h1
  exact h1)

/-- The unit, and `θ`, `x` and `y` times the unit, are not zero. -/
theorem regular_ne_zero [Nontrivial k] (i : Fin n) :
    hcls (k := k) (n := n) 1 one₀ ≠ 0 ∧ (T₀ k n).thetaAct i (hcls 1 one₀) ≠ 0 ∧
      (T₀ k n).xAct i (hcls 1 one₀) ≠ 0 ∧
      (T₀ k n).yAct (Quotient.mk _ i) (hcls 1 one₀) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ne, hcls_eq_zero_iff]
    exact elem_one_ne_zero one₀_ne_zero
  · change hcls 1 ((Soergel.regular k n).hochschildWedge Finset.univ i one₀) ≠ 0
    rw [Ne, hcls_eq_zero_iff]
    exact elem_one_ne_zero (wedge_one₀_ne_zero i)
  · change hcls 1 (hochschildX (Soergel.regular k n) Finset.univ i one₀) ≠ 0
    rw [Ne, hcls_eq_zero_iff]
    exact elem_one_ne_zero (X_one₀_ne_zero i)
  · change hcls (MvPolynomial.X (Quotient.mk _ i) * 1) one₀ ≠ 0
    rw [Ne, hcls_eq_zero_iff, mul_one]
    exact fun h => one₀_ne_zero (eq_zero_of_X_tmul (k := k) _ _ h)

theorem sameCycle_one (j : Fin 1) : (1 : Equiv.Perm (Fin 1)).SameCycle 0 j := by
  rw [Subsingleton.elim 0 j]

theorem hochschildClass_one_strand (l : ℕ) :
    (T₀ k 1).hochschildClass Finset.univ 0 l = 0 := by
  rw [TwistedAction.hochschildClass, cycleCorrection, Fintype.card_fin, Nat.sub_self, Finset.range_zero,
    Finset.sum_empty, add_zero, hochschildU]
  convert map_zero ((Soergel.regular k 1).hochschildEnd Finset.univ)
  rfl

/-- For the unknot the operator `F l` takes `y` times the unit to `l x ^ (l - 1)` times the
unit. -/
theorem unknot_tautological (l : ℕ) :
    (T₀ k 1).tautologicalHomology (fun _ => 0) (mk_eq_of_forall_sameCycle sameCycle_one) l
        (hcls (MvPolynomial.X (Quotient.mk _ 0)) one₀) =
      hcls 1 (((l : Module.End k ((Soergel.regular k 1).HochschildTotal Finset.univ)) *
        hochschildX (Soergel.regular k 1) Finset.univ 0 ^ (l - 1) :
          Module.End k ((Soergel.regular k 1).HochschildTotal Finset.univ)) one₀) := by
  rw [tautologicalHomology_eq_homologyEnd _ sameCycle_one]
  refine congrArg (cls (T₀ k 1)) (Subtype.ext ((yifiedClass_X_tmul (T₀ k 1) 0 l one₀).trans ?_))
  rw [hochschildClass_one_strand, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero]
  rfl

/-- For the unknot `F 1` takes `y` times the unit to the unit. -/
theorem unknot_tautological_one :
    (T₀ k 1).tautologicalHomology (fun _ => 0) (mk_eq_of_forall_sameCycle sameCycle_one) 1
        (hcls (MvPolynomial.X (Quotient.mk _ 0)) one₀) = hcls 1 one₀ := by
  rw [unknot_tautological, pow_zero, Nat.cast_one, one_mul, Module.End.one_apply]

/-- For the unlink every cycle has one strand, so that nothing is added to `u l = 0`. -/
theorem hochschildU_add_linkCorrection_regular
    (R : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n))) → Fin n)
    (hR : ∀ c, Quotient.mk _ (R c) = c) (l : ℕ) :
    (T₀ k n).hochschildU Finset.univ l +
      linkCorrection 1 (hochschildX (Soergel.regular k n) Finset.univ)
        ((T₀ k n).hochschildXi Finset.univ) R hR l = 0 := by
  classical
  rw [linkCorrection, Finset.sum_eq_zero fun c _ => ?_, add_zero, hochschildU]
  · convert map_zero ((Soergel.regular k n).hochschildEnd Finset.univ)
    rfl
  · have : Subsingleton {i : Fin n //
        Quotient.mk (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n))) i = c} :=
      ⟨fun i j => Subtype.ext
        (Equiv.Perm.sameCycle_one.mp (Quotient.exact (i.2.trans j.2.symm)))⟩
    rw [cycleCorrection, Nat.sub_eq_zero_of_le (Fintype.card_le_one_iff_subsingleton.mpr this),
      Finset.range_zero, Finset.sum_empty]

/-- For the unlink the operator `F l` takes `y c` times the unit to `l x_c ^ (l - 1)` times the
unit, for every component `c`. -/
theorem unlink_tautological
    (R : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n))) → Fin n)
    (hR : ∀ c, Quotient.mk _ (R c) = c) (c) (l : ℕ) :
    (T₀ k n).tautologicalHomology R hR l (hcls (MvPolynomial.X c) one₀) =
      hcls 1 (((l : Module.End k ((Soergel.regular k n).HochschildTotal Finset.univ)) *
        hochschildX (Soergel.regular k n) Finset.univ (R c) ^ (l - 1) :
          Module.End k ((Soergel.regular k n).HochschildTotal Finset.univ)) one₀) := by
  classical
  refine congrArg (cls (T₀ k n)) (Subtype.ext ?_)
  change (T₀ k n).linkClass R hR l (MvPolynomial.X c ⊗ₜ[k] one₀) = _
  rw [linkClass, hochschildU_add_linkCorrection_regular, map_zero, add_zero, LinearMap.sum_apply,
    Fintype.sum_eq_single c fun d hd => ?_]
  · rw [Module.End.mul_apply, scalarEnd_tmul, coeffDeriv, coeffEnd_tmul, Derivation.coeFn_coe,
      MvPolynomial.pderiv_X_self]
    rfl
  · rw [Module.End.mul_apply, scalarEnd_tmul, coeffDeriv, coeffEnd_tmul, Derivation.coeFn_coe,
      MvPolynomial.pderiv_X_of_ne (Ne.symm hd), TensorProduct.zero_tmul]

/-- For the unlink `F 1` takes `y c` times the unit to the unit, which is not zero, for every
component `c`: each cycle has its term. -/
theorem unlink_tautological_one [Nontrivial k]
    (R : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n))) → Fin n)
    (hR : ∀ c, Quotient.mk _ (R c) = c) (c) :
    (T₀ k n).tautologicalHomology R hR 1 (hcls (MvPolynomial.X c) one₀) = hcls 1 one₀ ∧
      hcls (k := k) (n := n) 1 one₀ ≠ 0 := by
  refine ⟨?_, (regular_ne_zero (k := k) (R c)).1⟩
  rw [unlink_tautological, pow_zero, Nat.cast_one, one_mul, Module.End.one_apply]

/-- The unit has degree `(0, 0, 0)`, and `y`, `x` have degrees `(-2, 0, 2)` and `(2, 0, 0)`. -/
theorem regular_degrees (i : Fin n) :
    hcls (k := k) 1 one₀ ∈ (T₀ k n).homologyPiece 0 0 0 ∧
      hcls (k := k) (MvPolynomial.X (Quotient.mk _ i)) one₀ ∈ (T₀ k n).homologyPiece (-2) 0 2 := by
  refine ⟨⟨⟨_, mem_ker_regular _⟩, ?_, rfl⟩, ⟨⟨_, mem_ker_regular _⟩, ?_, rfl⟩⟩
  · exact Submodule.subset_span ⟨0, one₀, by simpa using one₀_mem, rfl⟩
  · exact Submodule.subset_span ⟨Finsupp.single (Quotient.mk _ i) 1, one₀,
      by simpa using one₀_mem, rfl⟩

/-- The odd homological degrees of the y-ified complex and homology of the polynomial ring are
empty. -/
theorem regular_odd (a j b : ℤ) (hb : Odd b) :
    (T₀ k n).yifiedComplexPiece a j b = ⊥ ∧ (T₀ k n).homologyPiece a j b = ⊥ := by
  have hP : ∀ a' b' : ℤ, b' ≠ 0 →
      (Soergel.regular k n).hochschildPiece Finset.univ a' j b' = ⊥ := by
    intro a' b' hb'
    rw [eq_bot_iff]
    rintro _ ⟨v, hv, rfl⟩
    have h0 : v.1 = 0 := funext fun I =>
      (Submodule.mem_bot k).mp ((if_neg hb' :
        (if b' = 0 then polyPiece k n (a' + 2 * j) else ⊥) = ⊥) ▸ ((mem_koszulPiece _ _).mp hv I).1)
    rw [show v = 0 from Subtype.ext h0]
    exact (Submodule.mem_bot k).mpr (map_zero _)
  have h1 : (T₀ k n).yifiedComplexPiece a j b = ⊥ := by
    refine Submodule.span_eq_bot.mpr ?_
    rintro _ ⟨m, v, hv, rfl⟩
    obtain ⟨c, rfl⟩ := hb
    have hne : 2 * c + 1 - 2 * (m.degree : ℤ) ≠ 0 := by omega
    have hv0 : v = 0 := (Submodule.mem_bot k).mp ((hP _ _ hne).le hv)
    rw [hv0, TensorProduct.tmul_zero]
  refine ⟨h1, eq_bot_iff.mpr ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv0 : v.1 = 0 := (Submodule.mem_bot k).mp (h1.le hv)
  rw [show v = 0 from Subtype.ext hv0]
  exact (Submodule.mem_bot k).mpr (map_zero _)

/-- The homology of the unknot is not zero in degree `(0, 0, 0)`. -/
theorem unknot_piece_ne_bot :
    (TwistedAction.regular ℚ 1).homologyPiece 0 0 0 ≠ ⊥ := fun h =>
  (regular_ne_zero (k := ℚ) (n := 1) 0).1
    ((Submodule.mem_bot ℚ).mp (h.le (regular_degrees (k := ℚ) (n := 1) 0).1))

/-- On the homology of the unknot `θ` is not zero. -/
theorem unknot_theta_ne_zero : (TwistedAction.regular ℚ 1).thetaAct 0 ≠ 0 := fun h =>
  (regular_ne_zero (k := ℚ) (n := 1) 0).2.1
    ((LinearMap.congr_fun h (hcls 1 one₀)).trans rfl)

/-- On the homology of the unknot `F 1` is not zero. -/
theorem unknot_tautological_ne_zero (hσ : ∀ i, (1 : Equiv.Perm (Fin 1)).SameCycle 0 i) :
    (TwistedAction.regular ℚ 1).tautologicalHomology (fun _ => 0)
        (mk_eq_of_forall_sameCycle hσ) 1 ≠ 0 := fun h =>
  (regular_ne_zero (k := ℚ) (n := 1) 0).1 ((unknot_tautological_one (k := ℚ)).symm.trans
    ((LinearMap.congr_fun h (hcls (MvPolynomial.X (Quotient.mk _ 0)) one₀)).trans rfl))

/-- On the homology of the unknot `x` is not zero. -/
theorem unknot_x_ne_zero : (TwistedAction.regular ℚ 1).xAct 0 ≠ 0 := fun h =>
  (regular_ne_zero (k := ℚ) (n := 1) 0).2.2.1
    ((LinearMap.congr_fun h (hcls 1 one₀)).trans rfl)

/-- On the homology of the unknot `y` is not zero. -/
theorem unknot_y_ne_zero : (TwistedAction.regular ℚ 1).yAct (Quotient.mk _ 0) ≠ 0 := fun h =>
  (regular_ne_zero (k := ℚ) (n := 1) 0).2.2.2
    ((LinearMap.congr_fun h (hcls 1 one₀)).trans rfl)

theorem regular_complex_piece_y_ne_bot [Nontrivial k] (i : Fin n) :
    (T₀ k n).yifiedComplexPiece (-2) 0 2 ≠ ⊥ := fun h => by
  have hm : (MvPolynomial.X (Quotient.mk (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n))) i) :
      MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n)))) k) ⊗ₜ[k]
        one₀ (k := k) (n := n) ∈ extensionPiece
      (fun a b => (Soergel.regular k n).hochschildPiece Finset.univ a 0 b) (-2) 2 :=
    Submodule.subset_span ⟨Finsupp.single (Quotient.mk _ i) 1, one₀,
      by simpa using one₀_mem, rfl⟩
  exact one₀_ne_zero (eq_zero_of_X_tmul (k := k) _ _ ((Submodule.mem_bot k).mp (h.le hm)))

/-- The complex of the unknot is not zero in degree `(-2, 0, 2)`, that of `y`. -/
theorem unknot_complex_piece_y_ne_bot :
    (TwistedAction.regular ℚ 1).yifiedComplexPiece (-2) 0 2 ≠ ⊥ :=
  regular_complex_piece_y_ne_bot (k := ℚ) (n := 1) 0

/-- `x`, `θ` and `y` have degrees `(2, 0, 0)`, `(-2, 1, 0)` and `(-2, 0, 2)`. -/
theorem regular_act_degrees (i : Fin n) :
    (T₀ k n).xAct i (hcls 1 one₀) ∈ (T₀ k n).homologyPiece 2 0 0 ∧
      (T₀ k n).thetaAct i (hcls 1 one₀) ∈ (T₀ k n).homologyPiece (-2) 1 0 ∧
      (T₀ k n).yAct (Quotient.mk _ i) (hcls 1 one₀) ∈ (T₀ k n).homologyPiece (-2) 0 2 := by
  have hx : hochschildX (Soergel.regular k n) Finset.univ i one₀ ∈
      (Soergel.regular k n).hochschildPiece Finset.univ 2 0 0 := by
    refine ⟨_, (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩
    change MvPolynomial.X i * (if I.1 = ∅ then (1 : MvPolynomial (Fin n) k) else 0) ∈
      polyPiece k n (2 + 2 * 0) ∧ _
    split
    · refine ⟨by simpa using X_mem_polyPiece k n i, fun h => absurd ?_ h⟩
      simp [*]
    · refine ⟨(mul_zero (MvPolynomial.X i : MvPolynomial (Fin n) k)).symm ▸
        (polyPiece k n (2 + 2 * 0)).zero_mem, fun _ => ?_⟩
      change MvPolynomial.X i * (if I.1 = ∅ then (1 : MvPolynomial (Fin n) k) else 0) = 0
      rw [if_neg ‹_›, mul_zero]
  have hθ : (Soergel.regular k n).hochschildWedge Finset.univ i one₀ ∈
      (Soergel.regular k n).hochschildPiece Finset.univ (-2) 1 0 := by
    refine ⟨_, (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩
    let v : {I : Finset (Fin n) // I ⊆ Finset.univ} → MvPolynomial (Fin n) k := fun J =>
      if J.1 = ∅ then 1 else 0
    let w : MvPolynomial (Fin n) k := if i ∈ I.1 then
      koszulSign I.1 i • v ⟨I.1.erase i, Finset.subset_univ _⟩ else 0
    have hw : (Soergel.regular k n).exteriorMul Finset.univ i v I = w := exteriorMul_apply _ _ _ _ _
    change (Soergel.regular k n).exteriorMul Finset.univ i v I ∈ polyPiece k n (-2 + 2 * 1) ∧
      (¬(I.1.card : ℤ) = 1 → (Soergel.regular k n).exteriorMul Finset.univ i v I = 0)
    suffices h : w ∈ polyPiece k n (-2 + 2 * 1) ∧ (¬(I.1.card : ℤ) = 1 → w = 0) from
      ⟨hw.symm ▸ h.1, fun hI => hw.trans (h.2 hI)⟩
    by_cases hi : i ∈ I.1
    · by_cases he : I.1.erase i = ∅
      · have hI : I.1.card = 1 := by
          rw [← Finset.card_erase_add_one hi, he, Finset.card_empty]
        refine ⟨?_, fun h => absurd (by omega) h⟩
        simp only [w, v, if_pos hi, if_pos he]
        exact zsmul_mem (by simpa using one_mem_polyPiece k n) _
      · simp only [w, v, if_pos hi, if_neg he, smul_zero]
        exact ⟨zero_mem _, fun _ => trivial⟩
    · simp only [w, if_neg hi]
      exact ⟨zero_mem _, fun _ => trivial⟩
  refine ⟨⟨⟨_, mem_ker_regular _⟩, ?_, rfl⟩, ⟨⟨_, mem_ker_regular _⟩, ?_, rfl⟩,
    ⟨⟨_, mem_ker_regular _⟩, ?_, rfl⟩⟩
  · exact Submodule.subset_span ⟨0, _, by simpa using hx, rfl⟩
  · exact Submodule.subset_span ⟨0, _, by simpa using hθ, rfl⟩
  · refine Submodule.subset_span ⟨Finsupp.single (Quotient.mk _ i) 1, one₀,
      by simpa using one₀_mem, ?_⟩
    exact congrArg (fun p => p ⊗ₜ[k] one₀) (mul_one (MvPolynomial.X (R := k) _)).symm

/-- On the polynomial ring every cochain is a class. -/
def cochainEquiv : (Soergel.regular k n).HochschildTotal Finset.univ ≃ₗ[k]
    (Soergel.regular k n).KoszulCochains Finset.univ :=
  LinearEquiv.ofLinearMap cochain
    ((Submodule.mkQ _).comp (LinearMap.codRestrict _ LinearMap.id fun _ =>
      LinearMap.mem_ker.mpr (LinearMap.congr_fun (koszulOn_regular _) _)))
    (LinearMap.ext fun _ => rfl)
    (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))

/-- The unlink: the homology is `k[y] ⊗ (k[x] ⊗ ∧θ)`, a cochain being a family of polynomials in
`x` indexed by the monomials in `θ`. -/
def unlinkEquiv : (T₀ k n).YifiedHomology ≃ₗ[k]
    MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n)))) k ⊗[k]
      (Soergel.regular k n).KoszulCochains Finset.univ :=
  let D := (T₀ k n).yifiedDifferential
  ((Submodule.quotEquivOfEqBot ((LinearMap.range D).submoduleOf (LinearMap.ker D))
      (eq_bot_iff.mpr fun _ hv => (Submodule.mem_bot k).mpr (Subtype.ext
        (hv.choose_spec.symm.trans
          (LinearMap.congr_fun yifiedDifferential_regular hv.choose))))).trans
    (LinearEquiv.ofTop _ (eq_top_iff.mpr fun t _ => mem_ker_regular t))).trans
    (TensorProduct.congr (LinearEquiv.refl k _) cochainEquiv)

/-- For the unlink the homology is `k[x, y, θ]` as a module: `y` and `x` multiply the coefficients
and `θ i` the monomials in `θ`. -/
theorem unlinkEquiv_act (i : Fin n) (t : (T₀ k n).YifiedHomology) :
    unlinkEquiv ((T₀ k n).yAct (Quotient.mk _ i) t) =
        coeffMulX _ (Quotient.mk _ i) (unlinkEquiv t) ∧
      unlinkEquiv ((T₀ k n).xAct i t) =
        scalarEnd _ ((Soergel.regular k n).componentwise Finset.univ
          ((Soergel.regular k n).xl i)) (unlinkEquiv t) ∧
      unlinkEquiv ((T₀ k n).thetaAct i t) =
        scalarEnd _ ((Soergel.regular k n).exteriorMul Finset.univ i) (unlinkEquiv t) := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ t
  let E := (TensorProduct.congr
    (LinearEquiv.refl k (MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid
      (1 : Equiv.Perm (Fin n)))) k)) (cochainEquiv (k := k) (n := n))).toLinearMap
  refine ⟨?_, ?_, ?_⟩
  · change E (coeffMulX _ _ v.1) = coeffMulX _ _ (E v.1)
    exact LinearMap.congr_fun (TensorProduct.ext' (g := E ∘ₗ coeffMulX _ (Quotient.mk _ i))
      (h := coeffMulX _ (Quotient.mk _ i) ∘ₗ E) fun _ _ => rfl) v.1
  · change E (scalarEnd _ (hochschildX (Soergel.regular k n) Finset.univ i) v.1) =
      scalarEnd _ _ (E v.1)
    exact LinearMap.congr_fun (TensorProduct.ext'
      (g := E ∘ₗ scalarEnd _ (hochschildX (Soergel.regular k n) Finset.univ i))
      (h := scalarEnd _ ((Soergel.regular k n).componentwise Finset.univ
        ((Soergel.regular k n).xl i)) ∘ₗ E) fun p z => by
          obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ z
          rfl) v.1
  · change E (scalarEnd _ ((Soergel.regular k n).hochschildWedge Finset.univ i) v.1) =
      scalarEnd _ _ (E v.1)
    exact LinearMap.congr_fun (TensorProduct.ext'
      (g := E ∘ₗ scalarEnd _ ((Soergel.regular k n).hochschildWedge Finset.univ i))
      (h := scalarEnd _ ((Soergel.regular k n).exteriorMul Finset.univ i) ∘ₗ E) fun p z => by
          obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ z
          rfl) v.1

/-- On the unlink `x i` takes the unit to `x i`: the cochain `X i` in exterior degree zero. -/
theorem unlink_x_value (i : Fin n) (hφ) (hψ) (hv) (hw) :
    (T₀ k n).xAct i (Submodule.Quotient.mk
      (⟨(1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n)))) k)
        ⊗ₜ[k] (Submodule.Quotient.mk ⟨Pi.single ⟨∅, Finset.empty_subset _⟩ (ofPoly 1), hφ⟩ :
          (Soergel.regular k n).HochschildTotal Finset.univ), hv⟩ :
        ↥(LinearMap.ker (T₀ k n).yifiedDifferential))) =
    Submodule.Quotient.mk
      (⟨(1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n)))) k)
        ⊗ₜ[k] (Submodule.Quotient.mk
          ⟨Pi.single ⟨∅, Finset.empty_subset _⟩ (ofPoly (MvPolynomial.X i)), hψ⟩ :
          (Soergel.regular k n).HochschildTotal Finset.univ), hw⟩ :
        ↥(LinearMap.ker (T₀ k n).yifiedDifferential)) := by
  classical
  refine congrArg (cls (T₀ k n)) (Subtype.ext (congrArg ((1 : MvPolynomial _ k) ⊗ₜ[k] ·)
    (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_)))))
  change (Soergel.regular k n).xl i ((Pi.single _ (ofPoly 1) :
    {I : Finset (Fin n) // I ⊆ Finset.univ} → (Soergel.regular k n).carrier) I) = _
  by_cases h : I = ⟨∅, Finset.empty_subset _⟩
  · subst h
    simp only [Pi.single_eq_same]
    exact mul_one (MvPolynomial.X i : MvPolynomial (Fin n) k)
  · simp only [Pi.single_eq_of_ne h]
    exact map_zero _

/-- On the unlink `θ i` takes the unit to `θ i`: the cochain `1` on the strand `i` alone, with
coefficient plus one. -/
theorem unlink_theta_value (i : Fin n) (hφ) (hψ) (hv) (hw) :
    (T₀ k n).thetaAct i (Submodule.Quotient.mk
      (⟨(1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n)))) k)
        ⊗ₜ[k] (Submodule.Quotient.mk ⟨Pi.single ⟨∅, Finset.empty_subset _⟩ (ofPoly 1), hφ⟩ :
          (Soergel.regular k n).HochschildTotal Finset.univ), hv⟩ :
        ↥(LinearMap.ker (T₀ k n).yifiedDifferential))) =
    Submodule.Quotient.mk
      (⟨(1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n)))) k)
        ⊗ₜ[k] (Submodule.Quotient.mk
          ⟨Pi.single ⟨{i}, Finset.subset_univ _⟩ (ofPoly 1), hψ⟩ :
          (Soergel.regular k n).HochschildTotal Finset.univ), hw⟩ :
        ↥(LinearMap.ker (T₀ k n).yifiedDifferential)) := by
  classical
  refine congrArg (cls (T₀ k n)) (Subtype.ext (congrArg ((1 : MvPolynomial _ k) ⊗ₜ[k] ·)
    (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_)))))
  change (Soergel.regular k n).exteriorMul Finset.univ i (Pi.single _ (ofPoly 1) :
    {I : Finset (Fin n) // I ⊆ Finset.univ} → (Soergel.regular k n).carrier) I =
      (Pi.single _ (ofPoly 1) : {I : Finset (Fin n) // I ⊆ Finset.univ} →
        (Soergel.regular k n).carrier) I
  rw [exteriorMul_apply]
  by_cases hi : i ∈ I.1
  · rw [if_pos hi]
    by_cases he : I.1.erase i = ∅
    · have hI : I = ⟨{i}, Finset.subset_univ _⟩ := Subtype.ext
        ((Finset.insert_erase hi).symm.trans (by rw [he]; rfl))
      subst hI
      rw [show koszulSign ({i} : Finset (Fin n)) i = 1 by
        simp [koszulSign, Finset.filter_singleton], one_smul]
      simp
    · rw [Pi.single_eq_of_ne fun e => he (congrArg Subtype.val e), smul_zero,
        Pi.single_eq_of_ne fun e => he (by rw [e, Finset.erase_singleton])]
  · rw [if_neg hi, Pi.single_eq_of_ne fun e => hi (by rw [e]; exact Finset.mem_singleton_self i)]

/-- On the unlink every `F l` kills the unit, as `u l` is zero. -/
theorem unlink_tautological_unit
    (R : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n))) → Fin n)
    (hR : ∀ c, Quotient.mk _ (R c) = c) (l : ℕ) (hφ) (hv) :
    (T₀ k n).tautologicalHomology R hR l (Submodule.Quotient.mk
      (⟨(1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n)))) k)
        ⊗ₜ[k] (Submodule.Quotient.mk ⟨Pi.single ⟨∅, Finset.empty_subset _⟩ (ofPoly 1), hφ⟩ :
          (Soergel.regular k n).HochschildTotal Finset.univ), hv⟩ :
        ↥(LinearMap.ker (T₀ k n).yifiedDifferential))) = 0 := by
  classical
  refine (congrArg (cls (T₀ k n)) (Subtype.ext (a2 := (0 : ↥(LinearMap.ker
    (T₀ k n).yifiedDifferential))) ?_)).trans (map_zero _)
  suffices h : ∀ z : (Soergel.regular k n).HochschildTotal Finset.univ,
      (T₀ k n).linkClass R hR l (1 ⊗ₜ[k] z) = 0 from
    h (Submodule.Quotient.mk ⟨Pi.single ⟨∅, Finset.empty_subset _⟩ (ofPoly 1), hφ⟩)
  intro z
  rw [linkClass, hochschildU_add_linkCorrection_regular, map_zero, add_zero, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Module.End.mul_apply, scalarEnd_tmul, coeffDeriv, coeffEnd_tmul, Derivation.coeFn_coe,
    MvPolynomial.pderiv_one, TensorProduct.zero_tmul]

/-- For the unlink `θ` times the unit is not zero in degree `(-2, 1, 0)`, and the degree
`(2, -1, 0)` is empty. -/
theorem unlink_theta_degree [Nontrivial k] (i : Fin n) :
    (T₀ k n).homologyPiece (-2) 1 0 ≠ ⊥ ∧ (T₀ k n).homologyPiece 2 (-1) 0 = ⊥ :=
  ⟨fun h => (regular_ne_zero (k := k) i).2.1
      ((Submodule.mem_bot k).mp (h.le (regular_act_degrees i).2.1)),
    homologyPiece_eq_bot_of_neg _ (by decide)⟩

/-- For the unlink `θ` times the unit does not lie in Hochschild degree zero. -/
theorem unlink_theta_not_mem_zero [Nontrivial k] (i : Fin n) :
    (T₀ k n).thetaAct i (hcls 1 one₀) ∉ (T₀ k n).homologyPiece (-2) 0 0 := fun h =>
  (regular_ne_zero (k := k) i).2.1 <| Submodule.disjoint_def.mp
    ((isInternal_homology (T₀ k n)).submodule_iSupIndep.pairwiseDisjoint
      (i := ((-2 : ℤ), (0 : ℤ), (0 : ℤ))) (j := ((-2 : ℤ), (1 : ℤ), (0 : ℤ))) (by decide))
    _ h (regular_act_degrees i).2.1

/-- In the trigraded complex of the unlink `θ` sits in Hochschild degree `1`. -/
theorem unknot_complex_theta_piece_ne_bot :
    (TwistedAction.regular ℚ 1).YifiedComplex.piece (-2) 1 0 ≠ ⊥ := fun h => by
  obtain ⟨v, hv, hveq⟩ := (regular_act_degrees (k := ℚ) (n := 1) 0).2.1
  refine (regular_ne_zero (k := ℚ) (n := 1) 0).2.1 (hveq.symm.trans ?_)
  rw [show v = 0 from Subtype.ext ((Submodule.mem_bot ℚ).mp (h.le hv))]
  exact map_zero _

end Regular

section Crossing

/-- The differential of the complex of a crossing of two strands is not zero. -/
theorem crossing_differential_ne_zero [Nontrivial k] (b : Bool) :
    (rouquierAction k 2 [(0, b)]).yifiedDifferential ≠ 0 :=
  yifiedDifferential_crossing_ne_zero b

/-- For two crossings the differential has a part linear in `y`: it is not `d` alone. -/
theorem fullTwist_differential_ne [Nontrivial k] :
    ∃ z : (rouquierEH k 2 [(0, true), (0, true)]).HochschildTotal Finset.univ,
      (rouquierAction k 2 [(0, true), (0, true)]).yifiedDifferential
          ((1 : MvPolynomial _ k) ⊗ₜ[k] z) ≠
        (1 : MvPolynomial _ k) ⊗ₜ[k]
          (rouquierEH k 2 [(0, true), (0, true)]).hochschildDifferential Finset.univ z :=
  exists_yifiedDifferential_fullTwist_ne

/-- The y-ified homology of a crossing is that of the unknot with the tridegree shifted by
`(1, 0, -1)`, respectively `(3, -1, 0)`. -/
theorem crossing_unknot (b : Bool) :
    let T := rouquierAction k 2 [(0, b)]
    let U := T₀ k 1
    ∃ e : T.YifiedHomology ≃ₗ[k] U.YifiedHomology,
      (∀ a j c : ℤ, (T.homologyPiece a j c).map e.toLinearMap = U.homologyPiece
        (a + if b then 1 else 3) (j + if b then 0 else -1) (c + if b then -1 else 0)) ∧
      (∀ i, e.toLinearMap ∘ₗ T.xAct i = U.xAct 0 ∘ₗ e.toLinearMap) ∧
      (∀ c, e.toLinearMap ∘ₗ T.yAct c = U.yAct (Quotient.mk _ 0) ∘ₗ e.toLinearMap) ∧
      ∀ i, e.toLinearMap ∘ₗ T.thetaAct i = U.thetaAct 0 ∘ₗ e.toLinearMap :=
  exists_crossingEquiv_unknot b

/-- So it is `k[x, y, θ]`, free of rank one, as for every knot with trivial reduced homology. -/
theorem crossing_free (b : Bool) :
    let T := rouquierAction k 2 [(0, b)]
    ∃ e : T.YifiedHomology ≃ₗ[k]
        MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin 1)))) k ⊗[k]
          (Soergel.regular k 1).KoszulCochains Finset.univ,
      (∀ i z, e (T.xAct i z) = scalarEnd _ ((Soergel.regular k 1).componentwise Finset.univ
          ((Soergel.regular k 1).xl 0)) (e z)) ∧
      (∀ c z, e (T.yAct c z) = coeffMulX _ (Quotient.mk _ 0) (e z)) ∧
      ∀ i z, e (T.thetaAct i z) =
        scalarEnd _ ((Soergel.regular k 1).exteriorMul Finset.univ 0) (e z) := by
  intro T
  obtain ⟨e₁, -, hx, hy, hθ⟩ := exists_crossingEquiv_unknot (k := k) b
  obtain ⟨e₂, he⟩ := exists_yifiedHomologyEquiv_regular (k := k) (n := 1)
  refine ⟨e₁.trans e₂, fun i z => ?_, fun c z => ?_, fun i z => ?_⟩
  · exact (congrArg e₂ (LinearMap.congr_fun (hx i) z)).trans
      (he 0 (Quotient.mk _ 0) (e₁ z)).1
  · exact (congrArg e₂ (LinearMap.congr_fun (hy c) z)).trans
      (he 0 (Quotient.mk _ 0) (e₁ z)).2.1
  · exact (congrArg e₂ (LinearMap.congr_fun (hθ i) z)).trans
      (he 0 (Quotient.mk _ 0) (e₁ z)).2.2

/-- The homology of a crossing is not zero in the degree of the unit. -/
theorem crossing_piece_ne_bot [Nontrivial k] (b : Bool) :
    (rouquierAction k 2 [(0, b)]).homologyPiece (if b then -1 else -3) (if b then 0 else 1)
      (if b then 1 else 0) ≠ ⊥ :=
  crossing_homologyPiece_ne_bot b

/-- The complex of a crossing has a part of that degree. -/
theorem crossing_complex_piece_ne_bot [Nontrivial k] (b : Bool) :
    (rouquierAction k 2 [(0, b)]).yifiedComplexPiece (if b then -1 else -3) (if b then 0 else 1)
      (if b then 1 else 0) ≠ ⊥ := fun h => by
  refine crossing_piece_ne_bot (k := k) b (eq_bot_iff.mpr ?_)
  rintro _ ⟨v, hv, rfl⟩
  rw [show v = 0 from Subtype.ext ((Submodule.mem_bot k).mp (h.le hv))]
  exact (Submodule.mem_bot k).mpr (map_zero _)

/-- The tautological operators of a crossing are those of the unknot, the homotopies `ξ` of the
crossing included. -/
theorem crossing_tautological (b : Bool)
    (hσ : ∀ i, (Braid.BraidGroup.toPerm (0 + 1) (Braid.BraidGroup.mk (0 + 1)
      (FreeGroup.mk ([] : List (Fin (0 + 1 - 1) × Bool)))))⁻¹.SameCycle
      ((Braid.BraidGroup.toPerm (0 + 1) (Braid.BraidGroup.mk (0 + 1)
        (FreeGroup.mk ([] : List (Fin (0 + 1 - 1) × Bool)))))⁻¹ (Fin.last 0)) i)
    (hσ' : ∀ i, (Braid.BraidGroup.toPerm (0 + 1 + 1) (Braid.BraidGroup.mk (0 + 1 + 1)
      (FreeGroup.mk (stabilisedWord 0 b []))))⁻¹.SameCycle
      ((Braid.BraidGroup.toPerm (0 + 1) (Braid.BraidGroup.mk (0 + 1)
        (FreeGroup.mk ([] : List (Fin (0 + 1 - 1) × Bool)))))⁻¹ (Fin.last 0)).castSucc i) :
    ∃ e : (rouquierAction k (0 + 1 + 1) (stabilisedWord 0 b [])).YifiedHomology ≃ₗ[k]
        (rouquierAction k (0 + 1) []).YifiedHomology,
      ∀ l : ℕ, e.toLinearMap ∘ₗ (rouquierAction k (0 + 1 + 1)
          (stabilisedWord 0 b [])).tautologicalHomology _ (mk_eq_of_forall_sameCycle hσ') l =
        (rouquierAction k (0 + 1) []).tautologicalHomology _ (mk_eq_of_forall_sameCycle hσ) l ∘ₗ
          e.toLinearMap := by
  obtain ⟨e, -, -, -, -, hl⟩ :=
    exists_tautologicalEquiv_stabilisedWord (k := k) (m := 0) b [] hσ hσ'
  exact ⟨e, hl⟩

/-- The higher homotopy `u 2` of two crossings, which enters `F 2` of the Hopf link, is not
zero. -/
theorem fullTwist_u_two_ne_zero [IsDomain k] (h2 : (2 : k) ≠ 0) :
    (rouquierAction k 2 [(0, true), (0, true)]).u 2 ≠ 0 :=
  rouquierAction_u_two_fullTwist_ne_zero h2

end Crossing

section ThreeCycle

/-- The homotopies of the cycle sum to zero, and so the differential vanishes. -/
theorem yifiedDifferential_threeCycle : TwistedAction.threeCycle.yifiedDifferential = 0 :=
  yifiedD_threeCycle

/-- On the exterior algebra in `a`, `b` with `ξ = -(a + b), a, b` along a cycle of three strands
and `u 2 = a b`, the operator `F 2` takes the unit to `2 a b`: one `a b` from `u 2`, one from the
correction along the cycle. -/
theorem threeCycle_tautological_value (hR) (hv) (hw) :
    TwistedAction.threeCycle.tautologicalHomology (fun _ => 0) hR 2 (Submodule.Quotient.mk
      (⟨(1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (finRotate 3))) ℚ) ⊗ₜ[ℚ]
        threeCycleClass ![1, 0, 0, 0], hv⟩ :
        ↥(LinearMap.ker TwistedAction.threeCycle.yifiedDifferential))) =
    Submodule.Quotient.mk
      (⟨(1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (finRotate 3))) ℚ) ⊗ₜ[ℚ]
        threeCycleClass ![0, 0, 0, 2], hw⟩ :
        ↥(LinearMap.ker TwistedAction.threeCycle.yifiedDifferential)) := by
  classical
  refine congrArg (cls TwistedAction.threeCycle) (Subtype.ext ?_)
  change TwistedAction.threeCycle.linkClass (fun _ => 0) hR 2 _ = _
  suffices h : TwistedAction.threeCycle.linkClass (fun _ => 0) hR 2
      ((1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (finRotate 3))) ℚ) ⊗ₜ[ℚ]
        threeCycleClass ![1, 0, 0, 0]) =
      (1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (finRotate 3))) ℚ) ⊗ₜ[ℚ]
        threeCycleClass ![0, 0, 0, 2] from h
  rw [linkClass_eq_yifiedClass, yifiedClass, LinearMap.add_apply, Module.End.mul_apply,
    scalarEnd_tmul, scalarEnd_tmul, coeffDeriv, coeffEnd_tmul, Derivation.coeFn_coe,
    MvPolynomial.pderiv_one, TensorProduct.zero_tmul, zero_add,
    hochschildClass_eq_hochschildEnd]
  refine congrArg ((1 : MvPolynomial _ ℚ) ⊗ₜ[ℚ] ·)
    (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_)))
  change ((⟨TwistedAction.threeCycle.u 2, _⟩ + cycleCorrection (finRotate 3) _ _ 0 2 :
    threeCycleComplex.biCentralizer) : Module.End ℚ threeCycleComplex.carrier) _ = _
  rw [Subalgebra.coe_add, ← Subalgebra.coe_val, ← AlgHom.coe_toRingHom,
    IsTwistedAction.map_cycleCorrection]
  obtain ⟨hA, hB, hBA⟩ := threeCycle_products
  have hval : TwistedAction.threeCycle.u 2 +
      cycleCorrection (finRotate 3) (fun i => threeCycleComplex.xl i)
        TwistedAction.threeCycle.ξ 0 2 = threeCycleA * threeCycleB + threeCycleA * threeCycleB := by
    simp [cycleCorrection, hThree_two, Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range,
      TwistedAction.threeCycle, threeCycleXi, pow_succ, add_mul, mul_add, hA, hB, hBA]
  refine (LinearMap.congr_fun hval _).trans (funext fun (j : Fin 4) => ?_)
  change (threeCycleA (threeCycleB ![1, 0, 0, 0]) : Fin 4 → ℚ) j +
    (threeCycleA (threeCycleB ![1, 0, 0, 0]) : Fin 4 → ℚ) j = ![0, 0, 0, 2] j
  rw [threeCycleB_apply, threeCycleA_apply]
  fin_cases j <;> simp [one_add_one_eq_two]

/-- That class is not zero. -/
theorem threeCycle_value_ne_zero (hw) :
    (Submodule.Quotient.mk
      (⟨(1 : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (finRotate 3))) ℚ) ⊗ₜ[ℚ]
        threeCycleClass ![0, 0, 0, 2], hw⟩ :
        ↥(LinearMap.ker TwistedAction.threeCycle.yifiedDifferential)) :
      TwistedAction.threeCycle.YifiedHomology) ≠ 0 := by
  intro h
  obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  have h0 := ht.symm.trans (LinearMap.congr_fun yifiedDifferential_threeCycle t)
  have h1 := (congrArg (constantPart _ (threeCycleComplex.HochschildTotal Finset.univ)) h0).trans
    (map_zero _)
  have h2 : threeCycleClass ![0, 0, 0, 2] = 0 :=
    ((one_smul ℚ _).symm.trans
      (congrArg (· • threeCycleClass ![0, 0, 0, 2])
        (map_one (MvPolynomial.aeval fun _ : Quotient (Equiv.Perm.SameCycle.setoid (finRotate 3)) =>
          (0 : ℚ))).symm)).trans h1
  have h3 : (2 : ℚ) = 0 :=
    congrFun (threeCycleClass_injective (h2.trans (map_zero (Submodule.mkQ _)).symm)
      : (![0, 0, 0, 2] : Fin 4 → ℚ) = 0) (3 : Fin 4)
  norm_num at h3

end ThreeCycle

section Termwise

variable {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}

/-- The component of a family of Koszul cocycles, with polynomial coefficients, at a set. -/
def cocycleAt (M : BimoduleComplex k n)
    (I : {I : Finset (Fin n) // I ⊆ (Finset.univ : Finset (Fin n))}) :
    MvPolynomial (Fin n) k ⊗[k] ↥(LinearMap.ker (M.koszulOn Finset.univ)) →ₗ[k]
      MvPolynomial (Fin n) k ⊗[k] M.carrier :=
  LinearMap.lTensor _ ((LinearMap.proj I).comp (LinearMap.ker (M.koszulOn Finset.univ)).subtype)

/-- The class of a family of cocycles with the variables of every cycle identified. -/
def cocycleClass (σ : Equiv.Perm (Fin n)) (M : BimoduleComplex k n) :
    MvPolynomial (Fin n) k ⊗[k] ↥(LinearMap.ker (M.koszulOn Finset.univ)) →ₗ[k]
      MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
        M.HochschildTotal Finset.univ :=
  TensorProduct.map (MvPolynomial.rename (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))).toLinearMap
    ((M.koszulBoundaries Finset.univ).submoduleOf (LinearMap.ker (M.koszulOn Finset.univ))).mkQ

/-- The differential is `HH` applied termwise to the strict y-ification, with the variables of
each cycle identified: on every component of a Koszul cocycle it is the curved differential. -/
theorem yifiedDifferential_termwise (T : TwistedAction M σ)
    (u : MvPolynomial (Fin n) k ⊗[k] ↥(LinearMap.ker (M.koszulOn Finset.univ))) :
    ∃ u', (∀ I, cocycleAt M I u' = T.yification.D (cocycleAt M I u)) ∧
      T.yifiedDifferential (cocycleClass σ M u) = cocycleClass σ M u' := by
  have hf : ∀ f : M.biCentralizer, ∀ v ∈ LinearMap.ker (M.koszulOn Finset.univ),
      M.componentwise Finset.univ f.1 v ∈ LinearMap.ker (M.koszulOn Finset.univ) := fun f =>
    mem_stabilizer_ker (M.commute_componentwise_koszulOn Finset.univ f.2).eq.symm
  let dK : Module.End k ↥(LinearMap.ker (M.koszulOn Finset.univ)) :=
    (M.componentwise Finset.univ M.d).restrict
      (hf ⟨M.d, d_mem_biCentralizer M⟩)
  let ξK : Fin n → Module.End k ↥(LinearMap.ker (M.koszulOn Finset.univ)) := fun i =>
    (M.componentwise Finset.univ (T.ξ i)).restrict (hf ⟨T.ξ i, T.xi_mem_biCentralizer i⟩)
  refine ⟨extensionDifferential id dK ξK u, fun I => ?_, ?_⟩
  · change cocycleAt M I _ = extensionDifferential id M.d T.ξ _
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul p v =>
      simp only [extensionDifferential, cocycleAt, LinearMap.lTensor_tmul, LinearMap.add_apply,
        scalarEnd_tmul, LinearMap.sum_apply, Module.End.mul_apply, coeffMulX, coeffEnd_tmul,
        map_add, map_sum, id_eq]
      rfl
  · induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact map_zero T.yifiedDifferential
    | add a b ha hb =>
      simp only [map_add, ← ha, ← hb]
      exact map_add T.yifiedDifferential _ _
    | tmul p v =>
      change T.yifiedD (_ ⊗ₜ[k] _) = _
      simp only [yifiedD, extensionDifferential, cocycleClass,
        LinearMap.add_apply, scalarEnd_tmul, LinearMap.sum_apply, Module.End.mul_apply, coeffMulX,
        coeffEnd_tmul, LinearMap.mulLeft_apply, map_add, map_sum, AlgHom.toLinearMap_apply,
        id_eq]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
      change _ = MvPolynomial.rename _ (MvPolynomial.X i * p) ⊗ₜ[k] _
      rw [map_mul, MvPolynomial.rename_X]
      rfl

/-- The product of elements of two y-ified modules: the variable of a middle strand `σ i` is that
of the left strand `i`. -/
def yTmul (σ : Equiv.Perm (Fin n)) (u : MvPolynomial (Fin n) k ⊗[k] M.carrier)
    (v : MvPolynomial (Fin n) k ⊗[k] N.carrier) :
    MvPolynomial (Fin n) k ⊗[k] (M.tensor N).carrier :=
  TensorProduct.map
    (LinearMap.mul' k (MvPolynomial (Fin n) k) ∘ₗ
      LinearMap.lTensor _ (MvPolynomial.rename σ.symm).toLinearMap)
    (TensorProduct.lift (tmulₗ M N))
    (TensorProduct.tensorTensorTensorComm k (MvPolynomial (Fin n) k) M.carrier
      (MvPolynomial (Fin n) k) N.carrier (u ⊗ₜ[k] v))

theorem yTmul_tmul (p q : MvPolynomial (Fin n) k) (a : M.carrier) (b : N.carrier) :
    yTmul σ (p ⊗ₜ[k] a) (q ⊗ₜ[k] b) =
      (p * MvPolynomial.rename σ.symm q) ⊗ₜ[k] tmulₗ M N a b :=
  rfl

theorem yTmul_add_left (u u' : MvPolynomial (Fin n) k ⊗[k] M.carrier)
    (v : MvPolynomial (Fin n) k ⊗[k] N.carrier) :
    yTmul σ (u + u') v = yTmul σ u v + yTmul σ u' v := by
  simp only [yTmul, TensorProduct.add_tmul, map_add]

theorem yTmul_add_right (u : MvPolynomial (Fin n) k ⊗[k] M.carrier)
    (v v' : MvPolynomial (Fin n) k ⊗[k] N.carrier) :
    yTmul σ u (v + v') = yTmul σ u v + yTmul σ u v' := by
  simp only [yTmul, TensorProduct.tmul_add, map_add]

/-- The y-ification of a tensor product of twisted actions is the tensor product of their
y-ifications. -/
theorem yification_tensor (S : TwistedAction M σ) (T : TwistedAction N τ)
    (u : MvPolynomial (Fin n) k ⊗[k] M.carrier) (v : MvPolynomial (Fin n) k ⊗[k] N.carrier) :
    (S.tensor T).yification.D (yTmul σ u v) =
      yTmul σ (S.yification.D u) v +
        yTmul σ (scalarEnd (Fin n) M.sign u) (T.yification.D v) := by
  have hz : ∀ (w : MvPolynomial (Fin n) k ⊗[k] M.carrier)
      (w' : MvPolynomial (Fin n) k ⊗[k] N.carrier), yTmul (M := M) σ 0 w' = 0 ∧
        yTmul (N := N) σ w 0 = 0 :=
    fun w w' => by simp [yTmul]
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, (hz 0 _).1, add_zero]
  | add a b ha hb => simp only [map_add, yTmul_add_left, ha, hb]; abel
  | tmul p a =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero, (hz _ 0).2, add_zero]
    | add c d hc hd => simp only [map_add, yTmul_add_right, hc, hd]; abel
    | tmul q b =>
      have hL : ∀ f : Fin n → MvPolynomial (Fin n) k ⊗[k] M.carrier,
          yTmul σ (∑ i, f i) (q ⊗ₜ[k] b) = ∑ i, yTmul σ (f i) (q ⊗ₜ[k] b) := fun f => by
        simp only [yTmul, TensorProduct.sum_tmul, map_sum]
      have hR : ∀ f : Fin n → MvPolynomial (Fin n) k ⊗[k] N.carrier,
          yTmul σ (p ⊗ₜ[k] M.sign a) (∑ i, f i) = ∑ i, yTmul σ (p ⊗ₜ[k] M.sign a) (f i) :=
        fun f => by
        simp only [yTmul, TensorProduct.tmul_sum, map_sum]
      change extensionDifferential id (M.tensor N).d (S.tensor T).ξ _ =
        yTmul σ (extensionDifferential id M.d S.ξ _) _ +
          yTmul σ _ (extensionDifferential id N.d T.ξ _)
      simp only [extensionDifferential, LinearMap.add_apply, LinearMap.sum_apply, yTmul_add_left,
        yTmul_add_right, hL, hR, Module.End.mul_apply, scalarEnd_tmul, coeffMulX, coeffEnd_tmul,
        yTmul_tmul, LinearMap.mulLeft_apply, id_eq]
      rw [← Equiv.sum_comp σ fun i => (p * MvPolynomial.rename σ.symm (MvPolynomial.X i * q)) ⊗ₜ[k]
        tmulₗ M N (M.sign a) (T.ξ i b)]
      simp only [map_mul, MvPolynomial.rename_X, Equiv.symm_apply_apply]
      have hd : (M.tensor N).d (tmulₗ M N a b) =
          tmulₗ M N (M.d a) b + tmulₗ M N (M.sign a) (N.d b) := rfl
      have hξ : ∀ i, (S.tensor T).ξ i (tmulₗ M N a b) =
          tmulₗ M N (S.ξ i a) b + tmulₗ M N (M.sign a) (T.ξ (σ i) b) := fun i => rfl
      simp only [hd, hξ, TensorProduct.tmul_add, Finset.sum_add_distrib, mul_assoc, mul_left_comm]
      abel

/-- So the differential of a tensor product of twisted actions is, on each component, that of
the tensor product of the two y-ifications, with the variables of each cycle identified. -/
theorem yifiedDifferential_tensor (S : TwistedAction M σ) (T : TwistedAction N τ)
    (u : MvPolynomial (Fin n) k ⊗[k] ↥(LinearMap.ker ((M.tensor N).koszulOn Finset.univ)))
    (a : {I : Finset (Fin n) // I ⊆ (Finset.univ : Finset (Fin n))} →
      MvPolynomial (Fin n) k ⊗[k] M.carrier)
    (b : {I : Finset (Fin n) // I ⊆ (Finset.univ : Finset (Fin n))} →
      MvPolynomial (Fin n) k ⊗[k] N.carrier)
    (hu : ∀ I, cocycleAt (M.tensor N) I u = yTmul σ (a I) (b I)) :
    ∃ u', (∀ I, cocycleAt (M.tensor N) I u' = yTmul σ (S.yification.D (a I)) (b I) +
        yTmul σ (scalarEnd (Fin n) M.sign (a I)) (T.yification.D (b I))) ∧
      (S.tensor T).yifiedDifferential (cocycleClass (τ * σ) (M.tensor N) u) =
        cocycleClass (τ * σ) (M.tensor N) u' := by
  obtain ⟨u', h, h'⟩ := yifiedDifferential_termwise (S.tensor T) u
  exact ⟨u', fun I => by rw [h, hu, yification_tensor], h'⟩

end Termwise

section BasicObject

/-- On the positive full twist, whose closure has two components, the differential takes `1 ⊗ z`
to `d z + (y 0 - y 1) ξ 0 z` with `ξ 0 z ≠ 0`: each component has its own variable. -/
theorem fullTwist_differential_value :
    ∃ z : (rouquierEH ℚ 2 [(0, true), (0, true)]).HochschildTotal Finset.univ,
      (rouquierAction ℚ 2 [(0, true), (0, true)]).hochschildXi Finset.univ 0 z ≠ 0 ∧
      (rouquierAction ℚ 2 [(0, true), (0, true)]).yifiedDifferential
          ((1 : MvPolynomial _ ℚ) ⊗ₜ[ℚ] z) =
        (1 : MvPolynomial _ ℚ) ⊗ₜ[ℚ]
            (rouquierEH ℚ 2 [(0, true), (0, true)]).hochschildDifferential Finset.univ z +
          (MvPolynomial.X (Quotient.mk _ 0) - MvPolynomial.X (Quotient.mk _ 1)) ⊗ₜ[ℚ]
            (rouquierAction ℚ 2 [(0, true), (0, true)]).hochschildXi Finset.univ 0 z :=
  FurtherTheory.exists_yifiedD_fullTwist

/-- The differential of the complex of the full twist has the same value. -/
theorem fullTwist_complex_value :
    ∃ z : (rouquierEH ℚ 2 [(0, true), (0, true)]).HochschildTotal Finset.univ,
      (rouquierAction ℚ 2 [(0, true), (0, true)]).hochschildXi Finset.univ 0 z ≠ 0 ∧
      (rouquierAction ℚ 2 [(0, true), (0, true)]).YifiedComplex.d
          ((1 : MvPolynomial _ ℚ) ⊗ₜ[ℚ] z) =
        (1 : MvPolynomial _ ℚ) ⊗ₜ[ℚ]
            (rouquierEH ℚ 2 [(0, true), (0, true)]).hochschildDifferential Finset.univ z +
          (MvPolynomial.X (Quotient.mk _ 0) - MvPolynomial.X (Quotient.mk _ 1)) ⊗ₜ[ℚ]
            (rouquierAction ℚ 2 [(0, true), (0, true)]).hochschildXi Finset.univ 0 z :=
  FurtherTheory.exists_yifiedD_fullTwist

/-- The y-ified homology of the basic object of two strands and one handle is
`k[x, y, η₁, η₂]` with the exterior generators of Hochschild cohomology: both strands act by the
one `x`, both variables by the one `y`, and `F l` is
`l x^(l-1) ∂/∂y + l (l - 1) x^(l-2) η₁ η₂`. -/
theorem basicObject_homology :
    let T := FurtherTheory.basicPairAction k
    ∃ e : T.YifiedHomology ≃ₗ[k]
        MvPolynomial (Fin 1) k ⊗[k] FurtherTheory.BasicPairValue k,
      (∀ i z, e (T.xAct i z) = scalarEnd _ (FurtherTheory.valueX k) (e z)) ∧
      (∀ c z, e (T.yAct c z) = coeffMulX _ 0 (e z)) ∧
      ∀ R hR l z, e (T.tautologicalHomology R hR l z) =
        (coeffDeriv _ (0 : Fin 1) * scalarEnd (Fin 1)
            ((l : Module.End k (FurtherTheory.BasicPairValue k)) *
              FurtherTheory.valueX k ^ (l - 1)) +
          scalarEnd (Fin 1) (FurtherTheory.valueHigher k l) :
          Module.End k (MvPolynomial (Fin 1) k ⊗[k] FurtherTheory.BasicPairValue k)) (e z) := by
  intro T
  let F := (FurtherTheory.basicPairCollapse k).comp
    (LinearMap.ker T.yifiedDifferential).subtype
  have hle : T.yifiedBoundaries.submoduleOf (LinearMap.ker T.yifiedDifferential) ≤
      LinearMap.ker F := fun v hv => (FurtherTheory.basicPairCollapse_eq_zero_iff k v.2).mpr hv
  let e : T.YifiedHomology ≃ₗ[k] MvPolynomial (Fin 1) k ⊗[k] FurtherTheory.BasicPairValue k :=
    (Submodule.quotEquivOfEq _ _ (le_antisymm hle fun v hv =>
      (FurtherTheory.basicPairCollapse_eq_zero_iff k v.2).mp hv)).trans
      (F.quotKerEquivOfSurjective fun w => by
        obtain ⟨t, ht, hw⟩ := FurtherTheory.exists_cycle_basicPairCollapse k w
        exact ⟨⟨t, ht⟩, hw⟩)
  refine ⟨e, fun i z => ?_, fun c z => ?_, fun R hR l z => ?_⟩ <;>
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  · exact FurtherTheory.basicPairCollapse_scalarEnd k _ _
      (FurtherTheory.xiClass_hochschildX k i) v.1
  · exact FurtherTheory.basicPairCollapse_coeffMulX k c v.1
  · exact FurtherTheory.basicPairCollapse_linkClass k R hR l v.1

/-- The two strands of the basic object are different components, and their variables `y` act
alike on the homology, without vanishing. -/
theorem basicObject_yAct :
    let T := FurtherTheory.basicPairAction ℚ
    FurtherTheory.pairCycle 0 ≠ FurtherTheory.pairCycle 1 ∧
      T.yAct (FurtherTheory.pairCycle 0) = T.yAct (FurtherTheory.pairCycle 1) ∧
      T.yAct (FurtherTheory.pairCycle 0) ≠ 0 := by
  intro T
  obtain ⟨e, -, hy, -⟩ := basicObject_homology (k := ℚ)
  refine ⟨FurtherTheory.pairCycle_zero_ne_one,
    LinearMap.ext fun z => e.injective ((hy _ z).trans (hy _ z).symm), fun h => ?_⟩
  let one : FurtherTheory.BasicPairValue ℚ := fun _ _ => ofPoly 1
  have h1 := hy (FurtherTheory.pairCycle 0) (e.symm ((1 : MvPolynomial (Fin 1) ℚ) ⊗ₜ[ℚ] one))
  rw [h, LinearMap.zero_apply, map_zero, LinearEquiv.apply_symm_apply, coeffMulX, coeffEnd_tmul,
    LinearMap.mulLeft_apply, mul_one] at h1
  exact one_ne_zero (α := MvPolynomial (Fin 1) ℚ)
    (congrFun (congrFun (eq_zero_of_X_tmul (k := ℚ) _ _ h1.symm) ⟨∅, Finset.empty_subset _⟩)
      ⟨∅, Finset.empty_subset _⟩)

end BasicObject

/-- A crossing of either sign on two strands closes to the unknot, and its reduced Poincaré series
is `1`. -/
theorem crossing_reducedPoincareSeries (b : Bool) :
    reducedPoincareSeries ℚ 2 [(0, b)] 0 = 1 :=
  (FurtherTheory.reducedPoincareSeries_crossing b).trans FurtherTheory.reducedPoincareSeries_unknot

/-- The y-ified complexes of two words of one braid are homotopy equivalent over the variables,
by an equivalence that intertwines every tautological operator up to homotopy. -/
theorem rouquierAction_word_invariant {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    let T := rouquierAction k n w
    let T' := rouquierAction k n w'
    ∃ F ∈ yMaps ∅ (Fin n) (rouquierEH k n w) (rouquierEH k n w') 0 0 0,
      ∃ G ∈ yMaps ∅ (Fin n) (rouquierEH k n w') (rouquierEH k n w) 0 0 0,
        ∃ H ∈ yMaps ∅ (Fin n) (rouquierEH k n w) (rouquierEH k n w) 0 (-1) 0,
          yComp ∅ (T'.strictLift ∅ id) F = yComp ∅ F (T.strictLift ∅ id) ∧
            yComp ∅ G F - yId ∅ (Fin n) (rouquierEH k n w) =
              yComp ∅ (T.strictLift ∅ id) H + yComp ∅ H (T.strictLift ∅ id) ∧
            ∀ l : ℕ, ∃ Q : MvPolynomial (Fin n) k ⊗[k] (rouquierEH k n w).carrier →ₗ[k]
                MvPolynomial (Fin n) k ⊗[k] (rouquierEH k n w').carrier,
              T'.tautological l ∘ₗ F.1 - F.1 ∘ₗ T.tautological l =
                (T'.strictLift ∅ id).1 ∘ₗ Q + Q ∘ₗ (T.strictLift ∅ id).1 := by
  intro T T'
  obtain ⟨-, F, hF, G, hG, H, hH, -, -, -, hFD, -, hGF, -, hl⟩ :=
    exists_rouquierAction_equiv_of_mk_eq (k := k) h
  exact ⟨F, hF, G, hG, H, hH, hFD, hGF, hl⟩

end

end Soergel.YifiedHomologySanity
