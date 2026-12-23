import Canon.Other.Proofs.Algebra.TopologicalBasis
import Canon.Other.Proofs.Lemmas.Algebra.Adic.Sum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Representation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps

/-!
# Representations of the extension to series in a square root

A representation of `U_ℏ` by series of matrices extends to `U_√ℏ`, and a topological basis of
`U_ℏ` gives expansions of the elements of `U_√ℏ`.

## Main definitions

* `Canon.FormalQuantumGroup.MatrixRep.rootHom`: the representation of `U_√ℏ`.
* `Canon.FormalQuantumGroup.MatrixRep.rootEntry`: its entries.

## Main statements

* `Canon.FormalQuantumGroup.exists_rootExpansion`: expansions in a basis of `U_ℏ`.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

namespace MatrixRep

variable {n : ℕ} (φ : MatrixRep a d n)

/-- The representation of `U_√ℏ` that a representation of `U_ℏ` gives, with `ℏ = t ^ 2`. -/
def rootHom : RootPower a d 1 →ₐ[k] PowerSeries (Matrix (Fin n) (Fin n) k) :=
  let leg : (⨂[k] _ : Fin 1, Free I k) →ₐ[k] Free I k :=
    tensorPowerLift (fun _ ↦ AlgHom.id k (Free I k))
      fun i j hij _ _ ↦ absurd (Subsingleton.elim i j) hij
  let ψ : (⨂[k] _ : Fin 1, Free I k) →ₐ[k] PowerSeries (Matrix (Fin n) (Fin n) k) :=
    (HAdic.squareParameter (k := k)).comp (φ.action.comp leg)
  (rootRelationIdeal a d 1).ringCon.liftₐ (HAdic.extend ψ) fun x y hxy ↦ by
    change HAdic.extend ψ x = HAdic.extend ψ y
    rw [← sub_eq_zero, ← map_sub]
    refine HAdic.map_eq_zero_of_mem_closedSpan (HAdic.extend ψ).toRingHom ?_ (fun N m hm ↦ ?_)
      ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)
    · rintro _ ⟨_, ⟨i, r, hr, rfl⟩, rfl⟩
      change HAdic.extend ψ (HAdic.squareParameter (k := k) (legSeries (k := k) i r)) = 0
      rw [HAdic.extend_squareParameter, ← HAdic.extend_map_right, Subsingleton.elim i 0,
        show mapAlgHom leg (legSeries (k := k) 0 r) = r from oneLeg_legSeries r, φ.rel r hr,
        map_zero]
    · rw [map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, HAdic.extend_X, coeff_X_pow,
        if_neg (by omega)]

/-- The representation of `U_√ℏ` restricts to that of `U_ℏ`. -/
theorem rootHom_rootLeg (x : FormalQuantumGroup a d) :
    φ.rootHom (rootLeg a d 0 x) = HAdic.squareParameter (k := k) (φ.toHom x) := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) x
  change HAdic.extend _ (HAdic.squareParameter (k := k) (legSeries (k := k) 0 u)) =
    HAdic.squareParameter (k := k) (HAdic.extend φ.action u)
  rw [HAdic.extend_squareParameter, ← HAdic.extend_map_right]
  exact congrArg _ (congrArg _ (oneLeg_legSeries u))

/-- Scalar series act by scalars. -/
theorem rootHom_smul (r : PowerSeries k) (x : RootPower a d 1) :
    φ.rootHom (r • x) = scalarSeries r * φ.rootHom x := by
  rw [Algebra.smul_def, map_mul]
  congr 1
  exact HAdic.extend_scalarSeries _ r

/-- An entry of the representation of `U_√ℏ`, as a functional. -/
def rootEntry (i j : Fin n) : RootPower a d 1 →ₗ[PowerSeries k] PowerSeries k where
  toFun x := matrixEntry i j (φ.rootHom x)
  map_add' x y := PowerSeries.ext fun m ↦ by simp
  map_smul' r x := by
    refine PowerSeries.ext fun m ↦ ?_
    rw [φ.rootHom_smul, coeff_matrixEntry, coeff_scalarSeries_mul, RingHom.id_apply, smul_eq_mul,
      coeff_mul, Matrix.sum_apply]
    simp

theorem rootEntry_apply (i j : Fin n) (x : RootPower a d 1) :
    φ.rootEntry i j x = matrixEntry i j (φ.rootHom x) :=
  rfl

/-- The entries of an element of `U_ℏ`. -/
theorem rootEntry_rootLeg (i j : Fin n) (x : FormalQuantumGroup a d) :
    φ.rootEntry i j (rootLeg a d 0 x) =
      HAdic.squareParameter (k := k) (matrixEntry i j (φ.toHom x)) := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [rootEntry_apply, rootHom_rootLeg, coeff_matrixEntry, HAdic.coeff_squareParameter,
    HAdic.coeff_squareParameter]
  split_ifs <;> simp

end MatrixRep

/-- Every element of `U_√ℏ` is the sum of two elements of `U_ℏ`, the second times `t`. -/
theorem exists_rootLeg_add_X_smul (x : RootPower a d 1) :
    ∃ u v : FormalQuantumGroup a d,
      x = rootLeg a d 0 u + (X : PowerSeries k) • rootLeg a d 0 v := by
  obtain ⟨z, rfl⟩ := rootMk_surjective (a := a) (d := d) x
  refine ⟨FormalQuantumGroup.mk a d (oneLeg (HAdic.evenPart z)),
    FormalQuantumGroup.mk a d (oneLeg (HAdic.oddPart z)), ?_⟩
  have hleg : ∀ u : PowerSeries (⨂[k] _ : Fin 1, Free I k),
      legSeries (k := k) 0 (oneLeg u) = u := fun u ↦ by
    refine PowerSeries.ext fun m ↦ ?_
    simp only [legSeries, oneLeg, mapAlgHom_apply, coeff_map, RingHom.coe_coe]
    generalize coeff m u = y
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      have hf : Pi.mulSingle (0 : Fin 1) (f 0) = f := funext fun i ↦ by
        rw [Subsingleton.elim i 0, Pi.mulSingle_eq_same]
      simp [tensorPowerLift, List.ofFn_succ, hf]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
  rw [rootLeg_mk, rootLeg_mk, hleg, hleg]
  conv_lhs => rw [← HAdic.parts_add (k := k) z, map_add]
  congr 1
  simpa only [pow_one] using
    (X_pow_smul_rootMk 1 (HAdic.squareParameter (k := k) (HAdic.oddPart z))).symm

/-- In a family with coefficients tending to zero every element of `U_√ℏ` expands along a
topological basis of `U_ℏ`. -/
theorem exists_rootExpansion {ι : Type*} {b : ι → FormalQuantumGroup a d}
    (hb : IsTopologicalBasis (k := k) b) (x : RootPower a d 1) :
    ∃ c : ι → PowerSeries k, IsAdicNull (X : PowerSeries k) c ∧
      HasAdicSum (X : PowerSeries k) (fun σ ↦ c σ • rootLeg a d 0 (b σ)) x := by
  classical
  have key : ∀ u : FormalQuantumGroup a d, ∃ c : ι → PowerSeries k,
      IsAdicNull (X : PowerSeries k) c ∧
        HasAdicSum (X : PowerSeries k) (fun σ ↦ c σ • rootLeg a d (0 : Fin 1) (b σ))
          (rootLeg a d (0 : Fin 1) u) := by
    intro u
    obtain ⟨c, hc⟩ := (hb.existsUnique u).exists
    choose s hs y hy using hc
    have hdvd : ∀ N, ∀ σ ∉ s N,
        (X : PowerSeries k) ^ (2 * N) ∣ HAdic.squareParameter (k := k) (c σ) := fun N σ hσ ↦ by
      rw [← HAdic.squareParameter_X_pow (k := k)]
      exact map_dvd _ (hs N σ hσ)
    refine ⟨fun σ ↦ HAdic.squareParameter (k := k) (c σ), fun N ↦ ?_, fun N ↦ ⟨s N, fun t ht ↦ ?_⟩⟩
    · refine (s N).finite_toSet.subset fun σ hσ ↦ by_contra fun h ↦ hσ ?_
      obtain ⟨e, he⟩ := (pow_dvd_pow X (show N ≤ 2 * N by omega)).trans (hdvd N σ h)
      exact ⟨e, by simpa using he⟩
    · choose e he using fun σ (hσ : σ ∉ s N) ↦ hdvd N σ hσ
      refine ⟨(X : PowerSeries k) ^ N • (rootLeg a d 0 (y N) -
        ∑ σ ∈ t \ s N, (if hσ : σ ∉ s N then e σ hσ else 0) • rootLeg a d 0 (b σ)), ?_⟩
      simp_rw [← rootLeg_smul]
      rw [← map_sum, ← Finset.sum_sdiff ht, add_comm, ← map_sub, ← sub_sub, map_sub, hy N,
        rootLeg_smul, HAdic.squareParameter_X_pow, smul_smul, ← pow_add, ← two_mul, smul_sub,
        Finset.smul_sum, map_sum]
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun σ hσ ↦ ?_)
      rw [rootLeg_smul, dif_pos (Finset.mem_sdiff.1 hσ).2, smul_smul, ← he]
  obtain ⟨u, v, rfl⟩ := exists_rootLeg_add_X_smul x
  obtain ⟨c, hc, hu⟩ := key u
  obtain ⟨e, he, hv⟩ := key v
  refine ⟨c + (X : PowerSeries k) • e, hc.add (he.smul _), ?_⟩
  simpa [Pi.add_def, Pi.smul_def, add_smul, smul_smul] using hu.add (hv.smul X)

end Canon.FormalQuantumGroup

end
