import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalSymmetry
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.SkewStable
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The half of the quantum group at parameter one

At `q = 1` the algebra on the `θ i` with Serre's relations carries the action of the classical
limit of the quantum group as the Verma module of weight zero. So it maps injectively to the
classical limit, and in finite type its part of degree `η` has at most as many dimensions as there
are exponents of degree `η` for the roots of a longest word.

## Main definitions

* `Canon.RootDatum.TriangularModel.Pos.vermaZero`: the action of the classical limit.

## Main results

* `Canon.RootDatum.TriangularModel.Pos.finrank_degreePart_one_le`
-/

noncomputable section

open Finsupp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I) {k : Type*} [CommRing k] {A : Type*} [Ring A]
  [Algebra k A]

open ExpAdjoint

/-- At parameter one the quantum Serre element is an iterated commutator. -/
theorem quantumSerre_one (x : I → A) (i j : I) :
    D.quantumSerre (1 : kˣ) x i j = (adjoint k (x i) ^ (1 - D.a i j).toNat) (x j) := by
  simp [quantumSerre, adjoint_pow_apply, qBinom_unit_one]

/-- The upper triangular matrix with both diagonal entries `a` and corner `b`. -/
def triangular (a b : A) : Matrix (Fin 2) (Fin 2) A := !![a, b; 0, a]

omit [Algebra k A] in
theorem triangular_mul (a b c d : A) :
    triangular a b * triangular c d = triangular (a * c) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triangular, Matrix.mul_apply, Fin.sum_univ_two]

theorem adjoint_triangular (a b c d : A) :
    adjoint k (triangular a b) (triangular c d) =
      triangular (adjoint k a c) (adjoint k a d + adjoint k b c) := by
  rw [adjoint_apply, triangular_mul, triangular_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triangular, adjoint_apply]; abel

/-- If `h` scales the `f m` as `h l` does, then attaching the corner `h` to `f l` does not change
the Serre element: this is the computation that makes `[e l, ·]` vanish on it. -/
theorem adjoint_pow_triangular [DecidableEq I] {f : I → A} {h : A} {l i j : I} (hij : i ≠ j)
    (hh : ∀ m, adjoint k h (f m) = -(D.a l m : k) • f m) :
    (adjoint k (triangular (f i) (if i = l then h else 0)) ^ (1 - D.a i j).toNat)
        (triangular (f j) (if j = l then h else 0)) =
      triangular ((adjoint k (f i) ^ (1 - D.a i j).toNat) (f j)) 0 := by
  set U : ℕ → A := fun m => (adjoint k (f i) ^ m) (f j) with hU
  have hUs : ∀ m, adjoint k (f i) (U m) = U (m + 1) := fun m => by
    simp only [hU, pow_succ', Module.End.mul_apply]
  have hder : ∀ x y, adjoint k h (adjoint k x y) =
      adjoint k (adjoint k h x) y + adjoint k x (adjoint k h y) := fun x y => by
    simp only [adjoint_apply, mul_sub, sub_mul, mul_assoc]
    abel
  have hhU : ∀ m, adjoint k h (U m) = (-(D.a l j + m * D.a l i : ℤ) : k) • U m := by
    intro m
    induction m with
    | zero => simpa [hU] using hh j
    | succ m ih =>
      rw [← hUs, hder, ih, hh i, map_smul, show adjoint k (-(D.a l i : k) • f i) (U m) =
        -(D.a l i : k) • adjoint k (f i) (U m) by simp [smul_sub], hUs, ← add_smul]
      congr 1
      push_cast
      ring
  have hstep : ∀ m Z, (adjoint k (triangular (f i) (if i = l then h else 0)) ^ m)
      (triangular (f j) (if j = l then h else 0)) = triangular (U m) Z →
      (adjoint k (triangular (f i) (if i = l then h else 0)) ^ (m + 1))
        (triangular (f j) (if j = l then h else 0)) = triangular (U (m + 1))
          (adjoint k (f i) Z + adjoint k (if i = l then h else 0) (U m)) := fun m Z e => by
    rw [pow_succ', Module.End.mul_apply, e, adjoint_triangular, hUs]
  have ha : D.a i j ≤ 0 := D.a_nonpos hij
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, (1 - D.a i j).toNat = n + 1 ∧ D.a i j = -(n : ℤ) :=
    ⟨(-D.a i j).toNat, by omega, by omega⟩
  rw [hn]
  change _ = triangular (U (n + 1)) 0
  by_cases hil : i = l
  · subst hil
    suffices key : ∀ m, (adjoint k (triangular (f i) (if i = i then h else 0)) ^ (m + 1))
        (triangular (f j) (if j = i then h else 0)) = triangular (U (m + 1))
          ((-((m + 1 : ℤ) * (D.a i j + m)) : k) • U m) by
      rw [key, hn']
      push_cast
      simp
    intro m
    induction m with
    | zero =>
      rw [hstep 0 0 (by simp [hU, hij.symm]), if_pos rfl, hhU]
      simp
    | succ m ih =>
      rw [hstep _ _ ih, if_pos rfl, map_smul, hUs, hhU, ← add_smul, D.a_self]
      congr 2
      push_cast
      ring
  · by_cases hjl : j = l
    · subst hjl
      have h1 : (adjoint k (triangular (f i) (if i = j then h else 0)) ^ 1)
          (triangular (f j) (if j = j then h else 0)) =
            triangular (U 1) ((D.a j i : k) • f i) := by
        rw [hstep 0 h (by simp [hU]), if_neg hil, show adjoint k (f i) h = -adjoint k h (f i) by
          simp [adjoint_apply], hh]
        simp
      obtain _ | n := n
      · have : D.a j i = 0 := (mul_eq_zero.1 (by
          rw [← D.symmetrizable i j, hn']; simp : (D.d j : ℤ) * D.a j i = 0)).resolve_left
            (by exact_mod_cast (D.d_pos j).ne')
        simpa [this] using h1
      · have h2 : ∀ m, (adjoint k (triangular (f i) (if i = j then h else 0)) ^ (m + 2))
            (triangular (f j) (if j = j then h else 0)) = triangular (U (m + 2)) 0 := by
          intro m
          induction m with
          | zero => rw [hstep 1 _ h1, if_neg hil]; simp
          | succ m ih => rw [hstep _ _ ih, if_neg hil]; simp
        exact h2 n
    · suffices key : ∀ m, (adjoint k (triangular (f i) (if i = l then h else 0)) ^ m)
          (triangular (f j) (if j = l then h else 0)) = triangular (U m) 0 from key (n + 1)
      intro m
      induction m with
      | zero => simp [hU, hjl]
      | succ m ih => rw [hstep _ _ ih, if_neg hil]; simp

end Canon.CartanDatum

namespace Canon.RootDatum.TriangularModel.Pos

open ExpAdjoint CartanDatum

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k]

variable (D k) in
/-- The operator of `H i` on the half: minus the coroot of the degree. -/
def cartanOp (i : I) : Module.End k (Pos D (1 : kˣ)) :=
  (Finsupp.lsum k fun ν => (-(D.rootLattice.coroot i ν : k)) • LinearMap.id) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ (degreeHom D (1 : kˣ)).toLinearMap

theorem cartanOp_of_mem (i : I) {ν : I →₀ ℤ} {y : Pos D (1 : kˣ)}
    (hy : y ∈ degreePart D (1 : kˣ) ν) :
    cartanOp D k i y = (-(D.rootLattice.coroot i ν : k)) • y := by
  simp [cartanOp, degreeHom_of_mem hy]

theorem cartanOp_one (i : I) : cartanOp D k i 1 = 0 := by
  simp [cartanOp_of_mem i one_mem_degreePart]

theorem adjoint_cartanOp (i j : I) :
    adjoint k (cartanOp D k i) (LinearMap.mulLeft k (theta D (1 : kˣ) j)) =
      -(D.a i j : k) • LinearMap.mulLeft k (theta D (1 : kˣ) j) := by
  refine linearMap_ext_degree fun ν y hy => ?_
  have h := mul_mem_degreePart (theta_mem_degreePart j) hy
  simp only [adjoint_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    LinearMap.smul_apply, cartanOp_of_mem i hy, cartanOp_of_mem i h, mul_smul_comm, ← sub_smul,
    map_add, D.rootLattice_coroot_single]
  congr 1
  push_cast
  ring

open Classical in
variable (D k) in
/-- The derivation of the left multiplications with value `H i` at `θ i`, in block form. -/
def derivation (i : I) : Pos D (1 : kˣ) →ₐ[k] Matrix (Fin 2) (Fin 2) (Module.End k
    (Pos D (1 : kˣ))) :=
  lift (fun j => triangular (LinearMap.mulLeft k (theta D (1 : kˣ) j))
      (if j = i then cartanOp D k i else 0)) fun a b hab => by
    rw [quantumSerre_one, D.adjoint_pow_triangular (l := i) hab fun m => adjoint_cartanOp i m,
      ← D.quantumSerre_one (fun j => LinearMap.mulLeft k (theta D (1 : kˣ) j)),
      show (fun j => LinearMap.mulLeft k (theta D (1 : kˣ) j)) =
        fun j => Algebra.lmul k (Pos D (1 : kˣ)) (theta D (1 : kˣ) j) from rfl,
      ← D.map_quantumSerre, quantumSerre_theta _ hab, map_zero]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [triangular]

variable (D k) in
/-- The operator of `E i`. -/
def raiseOp (i : I) : Module.End k (Pos D (1 : kˣ)) where
  toFun y := derivation D k i y 0 1 1
  map_add' x y := by simp
  map_smul' r y := by simp

theorem derivation_zero_zero (i : I) (y : Pos D (1 : kˣ)) :
    derivation D k i y 0 0 = LinearMap.mulLeft k y ∧
      derivation D k i y 1 1 = LinearMap.mulLeft k y ∧ derivation D k i y 1 0 = 0 := by
  induction y using Pos.induction with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
    exact LinearMap.ext fun x => by simp
  | theta j => simp [derivation, triangular]
  | mul a b ha hb =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2,
      LinearMap.mulLeft_mul, Module.End.mul_eq_comp]
  | add a b ha hb =>
    simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
    exact LinearMap.ext fun x => by simp [add_mul]

theorem raiseOp_one (i : I) : raiseOp D k i 1 = 0 := by simp [raiseOp]

open Classical in
theorem adjoint_raiseOp (i j : I) :
    adjoint k (raiseOp D k i) (LinearMap.mulLeft k (theta D (1 : kˣ) j)) =
      if i = j then cartanOp D k i else 0 := by
  refine LinearMap.ext fun y => ?_
  have e : raiseOp D k i (theta D (1 : kˣ) j * y) = theta D (1 : kˣ) j * raiseOp D k i y +
      (if j = i then cartanOp D k i else 0) y := by
    simp [raiseOp, Matrix.mul_apply, Fin.sum_univ_two, derivation, triangular]
    erw [(derivation_zero_zero i y).2.1]
    split_ifs <;> simp
  simp only [adjoint_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply, e,
    add_sub_cancel_left, eq_comm]

/-- An operator that commutes with the generators and kills `1` is zero. -/
theorem eq_zero_of_commute {T : Module.End k (Pos D (1 : kˣ))}
    (h : ∀ j, adjoint k T (LinearMap.mulLeft k (theta D (1 : kˣ) j)) = 0) (h1 : T 1 = 0) :
    T = 0 := by
  refine LinearMap.ext fun x => ?_
  suffices H : ∀ y, T y = 0 → T (x * y) = 0 by simpa using H 1 h1
  induction x using Pos.induction with
  | algebraMap r => intro y hy; simp [← Algebra.smul_def, hy]
  | theta j =>
    intro y hy
    have := LinearMap.congr_fun (h j) y
    simpa [adjoint_apply, hy] using this
  | mul a b ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb _ hy)
  | add a b ha hb => intro y hy; simp [add_mul, ha _ hy, hb _ hy]

/-- The weight of the operators of the `E j`. -/
theorem adjoint_cartanOp_raiseOp (i j : I) :
    adjoint k (cartanOp D k i) (raiseOp D k j) = (D.a i j : k) • raiseOp D k j := by
  classical
  refine sub_eq_zero.1 (eq_zero_of_commute (fun m => ?_) (by
    simp [adjoint_apply, cartanOp_one, raiseOp_one]))
  have jac : ∀ a b c : Module.End k (Pos D (1 : kˣ)), adjoint k (adjoint k a b) c =
      adjoint k a (adjoint k b c) - adjoint k b (adjoint k a c) := fun a b c => by
    simp only [adjoint_apply, mul_sub, sub_mul, mul_assoc]
    abel
  have hlin : ∀ (r : k) (a b c : Module.End k (Pos D (1 : kˣ))),
      adjoint k (a - r • b) c = adjoint k a c - r • adjoint k b c := fun r a b c => by
    simp only [adjoint_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  rw [hlin, jac, adjoint_cartanOp, map_smul, adjoint_raiseOp]
  rcases eq_or_ne j m with rfl | h
  · have hc : adjoint k (cartanOp D k i) (cartanOp D k j) = 0 :=
      linearMap_ext_degree fun ν y hy => by
        simp [cartanOp_of_mem i hy, cartanOp_of_mem j hy, smul_smul, mul_comm]
    simp [hc]
  · simp [h]

open Classical in
variable (D k) in
/-- The action of the classical limit on the half: the Verma module of weight zero. -/
def vermaZero : FormalQuantumGroup.Classical D.a k →ₐ[k] Module.End k (Pos D (1 : kˣ)) :=
  FormalQuantumGroup.Classical.lift
    (FreeAlgebra.lift k (Sum.elim (cartanOp D k)
      (Sum.elim (raiseOp D k) fun j => LinearMap.mulLeft k (theta D (1 : kˣ) j)))) fun x y h => by
    cases h with
    | H_H i j =>
      refine linearMap_ext_degree fun ν z hz => ?_
      simp [FormalQuantumGroup.freeH, cartanOp_of_mem i hz, cartanOp_of_mem j hz, smul_smul,
        mul_comm]
    | H_E i j =>
      simpa [FormalQuantumGroup.freeH, FormalQuantumGroup.freeE] using adjoint_cartanOp_raiseOp i j
    | H_F i j =>
      simpa [FormalQuantumGroup.freeH, FormalQuantumGroup.freeF] using
        adjoint_cartanOp (D := D) (k := k) i j
    | E_F_self i =>
      simpa [FormalQuantumGroup.freeE, FormalQuantumGroup.freeF, FormalQuantumGroup.freeH] using
        adjoint_raiseOp (D := D) (k := k) i i
    | E_F_ne i j h =>
      simpa [FormalQuantumGroup.freeE, FormalQuantumGroup.freeF, h, sub_eq_zero] using
        adjoint_raiseOp (D := D) (k := k) i j
    | serre_F i j h =>
      rw [map_adjoint_pow, map_zero]
      simp only [FormalQuantumGroup.freeF, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
      rw [← D.quantumSerre_one (fun j => LinearMap.mulLeft k (theta D (1 : kˣ) j)),
        show (fun j => LinearMap.mulLeft k (theta D (1 : kˣ) j)) =
        fun j => Algebra.lmul k (Pos D (1 : kˣ)) (theta D (1 : kˣ) j) from rfl,
        ← D.map_quantumSerre, quantumSerre_theta _ h, map_zero]
    | serre_E i j h =>
      rw [map_adjoint_pow, map_zero]
      simp only [FormalQuantumGroup.freeE, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl]
      refine eq_zero_of_commute (fun m => ?_) ?_
      · set L := LinearMap.mulLeft k (theta D (1 : kˣ) m)
        let φ : Module.End k (Pos D (1 : kˣ)) →ₐ[k]
            Matrix (Fin 2) (Fin 2) (Module.End k (Pos D (1 : kˣ))) :=
          AlgHom.ofLinearMap
            { toFun := fun a => triangular a (adjoint k L a)
              map_add' := fun a b => by
                ext u v
                fin_cases u <;> fin_cases v <;> simp [triangular, mul_add, add_mul] ; abel
              map_smul' := fun r a => by
                ext u v
                fin_cases u <;> fin_cases v <;> simp [triangular, smul_sub] }
            (by
              ext u v
              fin_cases u <;> fin_cases v <;> simp [triangular])
            (fun a b => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, triangular_mul]
              congr 1
              simp only [adjoint_apply, mul_sub, sub_mul, mul_assoc]
              abel)
        have hx : ∀ p, φ (raiseOp D k p) =
            triangular (raiseOp D k p) (if p = m then -cartanOp D k m else 0) := fun p => by
          have : adjoint k L (raiseOp D k p) = -(if p = m then cartanOp D k p else 0) := by
            rw [← adjoint_raiseOp]
            simp [adjoint_apply, L]
          change triangular _ (adjoint k L (raiseOp D k p)) = _
          rw [this]
          split_ifs with hp <;> simp [hp]
        have key := map_adjoint_pow φ (raiseOp D k i) (raiseOp D k j) (1 - D.a i j).toNat
        rw [hx, hx, D.adjoint_pow_triangular h fun p => by
          rw [adjoint_neg, LinearMap.neg_apply, adjoint_cartanOp_raiseOp, neg_smul]] at key
        have k01 := congrArg (fun M => M 0 1) key
        simp only [φ, AlgHom.ofLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk] at k01
        simp [triangular] at k01
        rw [adjoint_apply, ← neg_sub, neg_eq_zero]
        exact k01
      · suffices ∀ n, ((adjoint k (raiseOp D k i) ^ n) (raiseOp D k j)) 1 = 0 from this _
        intro n
        induction n with
        | zero => simpa using raiseOp_one j
        | succ n ih =>
          rw [pow_succ', Module.End.mul_apply, adjoint_apply, LinearMap.sub_apply,
            Module.End.mul_apply, Module.End.mul_apply, ih, raiseOp_one, map_zero, map_zero,
            sub_self]

open FormalQuantumGroup in
theorem vermaZero_gen (i : I) :
    vermaZero D k (Classical.H D.a k i) = cartanOp D k i ∧
      vermaZero D k (Classical.E D.a k i) = raiseOp D k i ∧
      vermaZero D k (Classical.F D.a k i) = LinearMap.mulLeft k (theta D (1 : kˣ) i) := by
  simp [vermaZero, Classical.H, Classical.E, Classical.F, freeH, freeE, freeF]

variable (D k) in
/-- The half as the subalgebra generated by the `F i` in the classical limit. -/
def negClassical : Pos D (1 : kˣ) →ₐ[k] FormalQuantumGroup.Classical D.a k :=
  lift (FormalQuantumGroup.Classical.F D.a k) fun i j h => by
    rw [quantumSerre_one]
    exact FormalQuantumGroup.Classical.serre_F h

theorem negClassical_theta (i : I) :
    negClassical D k (theta D (1 : kˣ) i) = FormalQuantumGroup.Classical.F D.a k i :=
  lift_theta _ _ i

theorem vermaZero_negClassical (y : Pos D (1 : kˣ)) :
    vermaZero D k (negClassical D k y) 1 = y := by
  have : (vermaZero D k).comp (negClassical D k) = Algebra.lmul k (Pos D (1 : kˣ)) :=
    hom_ext fun i => by
      rw [AlgHom.comp_apply, negClassical_theta, (vermaZero_gen i).2.2]
      rfl
  rw [← AlgHom.comp_apply, this]
  simp

variable [CharZero k]

/-- A vector on which the `H i` take the values of one degree lies in that degree. -/
theorem mem_degreePart_of_eigen (hD : D.IsFiniteType) {ν : I →₀ ℤ} {z : Pos D (1 : kˣ)}
    (hz : ∀ i, cartanOp D k i z = (-(D.rootLattice.coroot i ν : k)) • z) :
    z ∈ degreePart D (1 : kˣ) ν := by
  obtain ⟨s, hs⟩ := exists_sum_degreeProj z
  rw [← hs]
  refine Submodule.sum_mem _ fun μ _ => ?_
  by_cases e : μ = ν
  · exact e ▸ degreeProj_mem μ z
  suffices degreeProj D (1 : kˣ) μ z = 0 by simp [this]
  obtain ⟨i, hi⟩ : ∃ i, D.rootLattice.coroot i μ ≠ D.rootLattice.coroot i ν := by
    by_contra! hc
    exact e (hD.rootHom_injective (funext fun i => by
      rw [CartanDatum.weightLattice_rootHom_apply, CartanDatum.weightLattice_rootHom_apply, hc i]))
  have hc : degreeProj D (1 : kˣ) μ ∘ₗ cartanOp D k i =
      (-(D.rootLattice.coroot i μ : k)) • degreeProj D (1 : kˣ) μ :=
    linearMap_ext_degree fun ρ y hy => by
      rcases eq_or_ne ρ μ with rfl | hne
      · simp [cartanOp_of_mem i hy, degreeProj_of_mem hy]
      · simp [cartanOp_of_mem i hy, degreeProj_of_mem_ne hy hne]
  have h := LinearMap.congr_fun hc z
  rw [LinearMap.comp_apply, hz, map_smul, LinearMap.smul_apply, ← sub_eq_zero, ← sub_smul,
    smul_eq_zero] at h
  exact h.resolve_left (sub_ne_zero.2 fun e' => hi (Int.cast_injective (neg_injective e').symm))

open FormalQuantumGroup CartanDatum.ChevalleyRelations in
/-- In finite type the part of degree `η` has at most as many dimensions as there are exponents
of degree `η` for a longest word. -/
theorem finrank_degreePart_one_le (hD : D.IsFiniteType) {w : List I} (hw : D.IsLongestWord w)
    (η : I →₀ ℤ) :
    Module.finrank k (degreePart D (1 : kˣ) η) ≤
      Nat.card {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η} := by
  classical
  have := hD.1
  cases nonempty_fintype I
  let eV := vermaZero D k
  let rE := fun r : Fin w.length => wordApply (Classical.symmetry D k) (w.take r)
    (Classical.E D.a k (w.get r))
  let rF := fun r : Fin w.length => wordApply (Classical.symmetry D k) (w.take r)
    (Classical.F D.a k (w.get r))
  let S : (I →₀ ℤ) → Set (Classical D.a k) := fun β =>
    {x | ∀ ν, ∀ y ∈ degreePart D (1 : kˣ) ν, eV x y ∈ degreePart D (1 : kˣ) (ν + β)}
  have hS1 : (1 : Classical D.a k) ∈ S 0 := fun ν y hy => by simpa [eV] using hy
  have hSmul : ∀ {x x' β β'}, x ∈ S β → x' ∈ S β' → x * x' ∈ S (β + β') :=
    fun {x x' β β'} hx hx' ν y hy => by
      rw [map_mul, Module.End.mul_apply, ← add_assoc, add_right_comm]
      exact hx _ _ (hx' ν y hy)
  have hSpow : ∀ {x β} (n : ℕ), x ∈ S β → x ^ n ∈ S (n • β) := by
    intro x β n hx
    induction n with
    | zero => simpa using hS1
    | succ n ih => rw [pow_succ', succ_nsmul']; exact hSmul hx ih
  have hSprod : ∀ {ι : Type} (l : List ι) (x : ι → Classical D.a k) (β : ι → I →₀ ℤ),
      (∀ a, x a ∈ S (β a)) → (l.map x).prod ∈ S (l.map β).sum := by
    intro ι l x β h
    induction l with
    | nil => simpa using hS1
    | cons a l ih => simpa using hSmul (h a) ih
  have hSweight : ∀ {x : Classical D.a k} {β : I →₀ ℤ},
      (∀ i, Classical.H D.a k i * x - x * Classical.H D.a k i =
        (-(D.rootLattice.coroot i β : k)) • x) → x ∈ S β := by
    intro x β h ν y hy
    refine mem_degreePart_of_eigen hD fun i => ?_
    have e := congrArg (fun z => eV z y) (h i)
    simp only [map_sub, map_mul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.mul_apply, sub_eq_iff_eq_add, eV, (vermaZero_gen i).1] at e
    rw [e, cartanOp_of_mem i hy, map_smul, ← add_smul, map_add]
    push_cast
    congr 1
    ring
  have hH : ∀ i, Classical.H D.a k i ∈ S 0 := fun i => hSweight fun j => by
    simp [Classical.H_mul_H]
  have hch := D.chevalleyRelations_classical k
  have hE : ∀ r, rE r ∈ S (-D.wordRoot w r) := fun r => hSweight fun i => by
    simpa [rE] using H_mul_wordApply_E hch Classical.symmetry_H w r i
  have hF : ∀ r, rF r ∈ S (D.wordRoot w r) := fun r => hSweight fun i => by
    simpa [rF] using H_mul_wordApply_F hch Classical.symmetry_H w r i
  let u : (Fin w.length → ℕ) → Pos D (1 : kˣ) := fun m =>
    eV ((List.finRange w.length).map fun r => rF r ^ m r).prod 1
  have hu : ∀ m, u m ∈ degreePart D (1 : kˣ) (∑ r, m r • D.wordRoot w r) := fun m => by
    have := hSprod (List.finRange w.length) (fun r => rF r ^ m r)
      (fun r => m r • D.wordRoot w r) (fun r => hSpow _ (hF r)) 0 1 one_mem_degreePart
    rwa [zero_add, ← List.ofFn_eq_map, List.sum_ofFn] at this
  have hone : ∀ {γ : I →₀ ℤ}, 0 ≤ γ → ∀ y ∈ degreePart D (1 : kˣ) (-γ),
      y ∈ Submodule.span k {(1 : Pos D (1 : kˣ))} := fun {γ} hγ y hy => by
    by_cases h0 : γ = 0
    · rw [← degreePart_zero]; simpa [h0] using hy
    · rw [degreePart_eq_bot (fun h => h0 (le_antisymm (neg_nonneg.1 h) hγ)), Submodule.mem_bot]
        at hy
      simp [hy]
  have hspan : ∀ y, y ∈ Submodule.span k (Set.range u) := by
    intro y
    rw [← vermaZero_negClassical y]
    have key := span_pbw_eq_top hD hch (D.adjoin_classical k) Classical.symmetry_H
      (fun i x hx => Classical.symmetry_mem_lieSpan D k i x hx) w hw.2 (List.finRange w.length)
      (List.finRange w.length) Finset.univ.toList (List.nodup_finRange _) (by simp)
      (List.nodup_finRange _) (by simp) (Finset.nodup_toList _) (by simp)
    have hmem : negClassical D k y ∈ _ := key ▸ (Submodule.mem_top : negClassical D k y ∈ ⊤)
    revert hmem
    generalize negClassical D k y = z₀
    intro hmem
    induction hmem using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, rfl⟩ := hz
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
      have h1 := hSprod (List.finRange w.length) (fun r => rE r ^ p.2.2 r)
        (fun r => p.2.2 r • -D.wordRoot w r) (fun r => hSpow _ (hE r)) 0 1 one_mem_degreePart
      have h2 : Submodule.span k {(1 : Pos D (1 : kˣ))} ≤ (Submodule.span k {1}).comap
          (eV (Finset.univ.toList.map fun i => Classical.H D.a k i ^ p.2.1 i).prod) := by
        rw [← degreePart_zero]
        intro z hz
        have := List.prod_induction (· ∈ S 0) (fun a b ha hb => by simpa using hSmul ha hb) hS1
          (l := Finset.univ.toList.map fun i => Classical.H D.a k i ^ p.2.1 i) (by
            intro a ha
            obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
            simpa using hSpow (p.2.1 i) (hH i)) 0 z hz
        simpa using this
      rw [zero_add, ← List.ofFn_eq_map, List.sum_ofFn] at h1
      simp only [smul_neg, Finset.sum_neg_distrib] at h1
      have h3 := h2 (hone (Finset.sum_nonneg fun r _ => nsmul_nonneg (hw.1.wordRoot_nonneg hD r) _)
        _ h1)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h3
      change eV _ (eV _ (eV _ 1)) ∈ _
      rw [← hc, map_smul]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨p.1, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | smul c a _ ha => simpa using Submodule.smul_mem _ c ha
  have := finite_exponents_of_degree hD hw.1 η
  have := Fintype.ofFinite {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η}
  let v : {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η} → Pos D (1 : kˣ) := fun m => u m.1
  have hle : degreePart D (1 : kˣ) η ≤ Submodule.span k (Set.range v) := by
    intro y hy
    rw [← degreeProj_of_mem hy]
    refine (Submodule.span_le.2 ?_ : Submodule.span k (Set.range u) ≤
      (Submodule.span k (Set.range v)).comap (degreeProj D (1 : kˣ) η)) (hspan y)
    rintro - ⟨m, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    by_cases e : ∑ r, m r • D.wordRoot w r = η
    · rw [degreeProj_of_mem (e ▸ hu m)]
      exact Submodule.subset_span ⟨⟨m, e⟩, rfl⟩
    · rw [degreeProj_of_mem_ne (hu m) e]
      exact zero_mem _
  have : FiniteDimensional k (Submodule.span k (Set.range v)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range v)
  rw [Nat.card_eq_fintype_card]
  exact (Submodule.finrank_mono hle).trans (finrank_range_le_card v)

end Canon.RootDatum.TriangularModel.Pos

end
