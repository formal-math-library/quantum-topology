import Canon.Other.Proofs.Lemmas.Algebra.Adic.Sum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Comultiplication
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.CoreSubalgebra
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.TensorPower
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.UniversalInvariant

/-!
# The rescaled lattice in the completed tensor powers of `U_ℏ`

The monomials `ℏ ^ ‖J‖ e(J₁) ⊗ ⋯ ⊗ e(Jₙ)` of a word tend to zero with the degree, so their
combinations with arbitrary coefficients converge. These sums form the rescaled lattice; the core
subalgebra is its counterpart in `U_√ℏ`.

## Main definitions

* `Canon.FormalQuantumGroup.tensorLeg`: an element of `U_ℏ` in one leg of a completed power.
* `Canon.FormalQuantumGroup.tensorToRoot`: the substitution `ℏ ↦ (√ℏ) ^ 2` on `TensorPower`.
* `Canon.FormalQuantumGroup.pbwTensor`: the tensor products of PBW monomials.
* `Canon.FormalQuantumGroup.rescaledLattice`: the rescaled lattice.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

section Legs

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}

/-- A series in one leg respects the relations. -/
theorem legSeries_mem_relationIdeal (i : Fin n) {x : PowerSeries (Free I k)}
    (hx : x ∈ definingIdeal a d) : legSeries (k := k) i x ∈ relationIdeal d a n :=
  HAdic.map_mem_closedSpan (S := {r | Rel d a r})
    (T := {z | ∃ (i : Fin n) (r : _), Rel d a r ∧ legSeries (k := k) i r = z})
    (legSeries (k := k) i).toRingHom
    (by simp [legSeries, mapAlgHom_apply, PowerSeries.map_X])
    (fun r hr ↦ HAdic.subset_closedSpan _ ⟨i, r, hr, rfl⟩) hx

variable (a d) in
/-- An element of `U_ℏ` in the `i`-th leg of a completed tensor power, with `1` elsewhere. -/
def tensorLeg (i : Fin n) : FormalQuantumGroup a d →ₐ[PowerSeries k] TensorPower a d n :=
  let f : FormalQuantumGroup a d →ₐ[k] TensorPower a d n :=
    (definingIdeal a d).ringCon.liftₐ ((tensorMk a d).comp (legSeries (k := k) i))
      fun x y hxy ↦ by
        refine tensorMk_eq_tensorMk_iff.2 ?_
        simp only [RingHom.coe_coe]
        rw [← map_sub]
        exact legSeries_mem_relationIdeal i ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)
  { f.toRingHom with
    commutes' := fun r ↦ by
      change tensorMk a d (legSeries (k := k) i (scalarSeries r)) = tensorMk a d (scalarSeries r)
      rw [legSeries, mapAlgHom_scalarSeries] }

theorem tensorLeg_mk (i : Fin n) (u : PowerSeries (Free I k)) :
    tensorLeg a d i (mk a d u) = tensorMk a d (legSeries (k := k) i u) :=
  rfl

variable (a d n) in
/-- The substitution `ℏ ↦ (√ℏ) ^ 2` from the completed tensor power of `U_ℏ` into that of `U_√ℏ`,
`toRootPower` on the type `TensorPower`. -/
def tensorToRoot : TensorPower a d n →+* RootPower a d n := toRootPower a d n

/-- The substitution into `U_√ℏ` on the class of a series. -/
theorem tensorToRoot_tensorMk (u : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    tensorToRoot a d n (tensorMk a d u) = rootMk a d n (HAdic.squareParameter (k := k) u) :=
  rfl

/-- The substitution into `U_√ℏ` respects the legs. -/
theorem tensorToRoot_tensorLeg (i : Fin n) (x : FormalQuantumGroup a d) :
    tensorToRoot a d n (tensorLeg a d i x) = rootLeg a d i x := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) x
  rfl

/-- The substitution into `U_√ℏ` is semilinear for `ℏ ↦ (√ℏ) ^ 2`. -/
theorem tensorToRoot_smul (r : PowerSeries k) (x : TensorPower a d n) :
    tensorToRoot a d n (r • x) = HAdic.squareParameter (k := k) r • tensorToRoot a d n x := by
  obtain ⟨u, rfl⟩ := tensorMk_surjective (a := a) (d := d) x
  have e : HAdic.squareParameter (k := k) (scalarSeries (A := ⨂[k] _ : Fin n, Free I k) r) =
      scalarSeries (HAdic.squareParameter (k := k) r) := by
    ext m : 1
    by_cases h : Even m <;> simp [HAdic.coeff_squareParameter, scalarSeries, h]
  rw [Algebra.smul_def (HAdic.squareParameter (k := k) r), algebraMap_rootPower,
    tensorToRoot_tensorMk, ← map_mul, ← e, ← map_mul, ← tensorToRoot_tensorMk]
  rfl

end Legs

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  (D : CartanDatum I) (d : I → kˣ) (w : List I) {n : ℕ}

/-- The monomial `e(J₁) ⊗ ⋯ ⊗ e(Jₙ)` of the completed tensor power of `U_ℏ`. -/
def pbwTensor (J : Fin n → PBWIndex w) : TensorPower D.a d n :=
  (List.ofFn fun i ↦ tensorLeg D.a d i (pbwMonomial D d w (J i).1 (J i).2.1 (J i).2.2)).prod

/-- The rescaled lattice in the `n`-th completed tensor power of `U_ℏ`: the sums
`∑ c_J ℏ ^ ‖J‖ e(J)` with arbitrary coefficients. For `n = 1` these are the elements with the
coordinate at `e(J)` divisible by `ℏ ^ ‖J‖`. -/
@[nolint unusedArguments]
def rescaledLattice (_h : IsStandardData D d w) (n : ℕ) :
    Submodule (PowerSeries k) (TensorPower D.a d n) where
  carrier := {x | ∃ c : (Fin n → PBWIndex w) → PowerSeries k, HasAdicSum (X : PowerSeries k)
    (fun J ↦ (c J * X ^ ∑ i, (J i).degree) • pbwTensor D d w J) x}
  add_mem' := by
    rintro x y ⟨c, hx⟩ ⟨e, hy⟩
    exact ⟨c + e, by simpa [Pi.add_def, add_mul, add_smul] using hx.add hy⟩
  zero_mem' := ⟨0, by simpa [Pi.zero_def] using HasAdicSum.zero⟩
  smul_mem' := by
    rintro r x ⟨c, hx⟩
    exact ⟨r • c, by simpa [Pi.smul_def, smul_smul, mul_assoc] using hx.smul r⟩

variable {D d w}

theorem mem_rescaledLattice_iff (h : IsStandardData D d w) {x : TensorPower D.a d n} :
    x ∈ rescaledLattice D d w h n ↔
      ∃ c : (Fin n → PBWIndex w) → PowerSeries k, HasAdicSum (X : PowerSeries k)
        (fun J ↦ (c J * X ^ ∑ i, (J i).degree) • pbwTensor D d w J) x :=
  Iff.rfl

/-- Each rescaled monomial lies in the rescaled lattice. -/
theorem X_pow_smul_pbwTensor_mem (h : IsStandardData D d w) (J : Fin n → PBWIndex w) :
    (X : PowerSeries k) ^ (∑ i, (J i).degree) • pbwTensor D d w J ∈
      rescaledLattice D d w h n := by
  classical
  refine ⟨Pi.single J 1, ?_⟩
  convert hasAdicSum_single (t := (X : PowerSeries k)) J
    ((X : PowerSeries k) ^ (∑ i, (J i).degree) • pbwTensor D d w J) using 1
  funext K
  rcases eq_or_ne K J with rfl | hK <;> simp [*]

omit [DecidableEq I] in
/-- Only finitely many indices have degree below a bound. -/
theorem finite_degree_lt (N : ℕ) :
    {J : Fin n → PBWIndex w | ∑ i, (J i).degree < N}.Finite := by
  classical
  refine (Fintype.piFinset fun _ : Fin n ↦ Fintype.piFinset (fun _ : Fin w.length ↦ Finset.range N)
    ×ˢ (Fintype.piFinset (fun _ : I ↦ Finset.range N) ×ˢ
      Fintype.piFinset fun _ : Fin w.length ↦ Finset.range N)).finite_toSet.subset fun J hJ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hJ
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_range]
  intro i
  have hi : PBWIndex.degree (J i) < N :=
    (Finset.single_le_sum (f := fun j ↦ PBWIndex.degree (J j)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans_lt hJ
  unfold PBWIndex.degree at hi
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · have := Finset.single_le_sum (f := (J i).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    omega
  · have := Finset.single_le_sum (f := (J i).2.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    omega
  · have := Finset.single_le_sum (f := (J i).2.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    omega

/-- The substitution into `U_√ℏ` takes a monomial to the product of its factors in the legs. -/
theorem tensorToRoot_pbwTensor (J : Fin n → PBWIndex w) :
    tensorToRoot D.a d n (pbwTensor D d w J) =
      (List.ofFn fun i ↦ rootLeg D.a d i (pbwMonomial D d w (J i).1 (J i).2.1 (J i).2.2)).prod := by
  rw [pbwTensor, map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ tensorToRoot_tensorLeg i _))

end Canon.FormalQuantumGroup

end
