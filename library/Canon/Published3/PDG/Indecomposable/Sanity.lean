import Canon.Lemmas.PDG.Derived.ModCategory
import Canon.Published3.PDG.Indecomposable

/-!
# Tests for the indecomposable p-complexes

* The vector `v_0` of degree `0` generates `V_i`: the `∂ˡ v_0` for `l ≤ i` are the basis, and
  `∂^(i+1) v_0 = 0`.
* The morphisms from `V_i` to a p-complex `M` correspond to the vectors of degree `0` of `M` that
  are killed by `∂^(i+1)`.
* For `δ ≠ 0` the endomorphisms of `V_i` are the scalars, so that it is indecomposable over a field.
-/

namespace Published3.PDG.IndecomposableSanity

open CategoryTheory

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] {δ : ℤ}

/-- Property. The vector `v_l` is `∂ˡ v_0`. -/
theorem d_pow_basisVector (i : Fin p) (l : Fin (i + 1)) :
    ((indecomposable k δ i).d ^ (l : ℕ)) (basisVector k δ 0) = basisVector k δ l := by
  refine funext fun m => (nextVector_pow_apply i l _ m).trans ?_
  show _ = (Pi.single l 1 : Fin (i + 1) → k) m
  rcases lt_trichotomy l m with h | rfl | h
  · rw [dif_pos (Fin.le_def.1 h.le), Pi.single_eq_of_ne h.ne']
    exact Pi.single_eq_of_ne (Fin.ne_of_gt (Nat.sub_pos_of_lt h)) _
  · rw [dif_pos le_rfl, Pi.single_eq_same, ← Pi.single_eq_same (M := fun _ : Fin (i + 1) => k) 0 1]
    exact congrArg (Pi.single 0 1 : Fin (i + 1) → k) (Fin.ext (Nat.sub_self _))
  · rw [dif_neg (Nat.not_le.2 h), Pi.single_eq_of_ne h.ne]

/-- Property. The power `∂^(i+1)` is zero on `V_i`. -/
theorem d_pow_succ (i : Fin p) : (indecomposable k δ i).d ^ (i + 1 : ℕ) = 0 :=
  LinearMap.ext fun x => funext fun m =>
    (nextVector_pow_apply i (i + 1) x m).trans (dif_neg (by omega))

/-- The scalars act on a p-complex in one way. -/
theorem ground_smul (M : PDG.Mod (ground k p δ)) (a : k) (m : M.carrier) :
    HSMul.hSMul (α := (ground k p δ).carrier) a m = a • m := by
  have h := smul_assoc a (1 : (ground k p δ).carrier) m
  rw [one_smul] at h
  rw [← h]
  exact congrArg (fun b : (ground k p δ).carrier => b • m) (mul_one a).symm

/-- The iterates of the differential of a vector of degree `0`. -/
theorem d_pow_mem {M : PDG.Mod (ground k p δ)} {m : M.carrier} (h0 : m ∈ M.grading 0) (l : ℕ) :
    (M.d ^ l) m ∈ M.grading (l * δ) := by
  induction l with
  | zero => simpa using h0
  | succ l ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_one_mul]
    exact M.map_mem _ _ ih

/-- Morphisms out of `V_i` that agree on `v_0` are equal. -/
theorem hom_ext {i : Fin p} {M : PDG.Mod (ground k p δ)} {f g : indecomposable k δ i ⟶ M}
    (h : f.toLinearMap (basisVector k δ 0) = g.toLinearMap (basisVector k δ 0)) : f = g := by
  refine PDG.Mod.hom_ext fun x => ?_
  refine LinearMap.congr_fun (f := (PDG.Mod.Hom.base f : (Fin (i + 1) → k) →ₗ[k] M.carrier))
    (g := PDG.Mod.Hom.base g) (LinearMap.pi_ext' fun l => LinearMap.ext_ring ?_) x
  show f.toLinearMap (basisVector k δ l) = g.toLinearMap (basisVector k δ l)
  rw [← d_pow_basisVector, f.map_pow, g.map_pow, h]

/-- Property. A morphism from `V_i` to a p-complex `M` is a vector of degree `0` of `M` that is
killed by `∂^(i+1)`. -/
theorem existsUnique_hom (i : Fin p) (M : PDG.Mod (ground k p δ)) (m : M.carrier)
    (h0 : m ∈ M.grading 0) (hm : (M.d ^ (i + 1 : ℕ)) m = 0) :
    ∃! f : indecomposable k δ i ⟶ M, f.toLinearMap (basisVector k δ 0) = m := by
  let F : (Fin (i + 1) → k) →ₗ[k] M.carrier :=
    Fintype.linearCombination k fun l : Fin (i + 1) => (M.d ^ (l : ℕ)) m
  have hF : ∀ x, F x = ∑ l, x l • (M.d ^ (l : ℕ)) m := fun x => rfl
  have h1 : F (Pi.single 0 1) = m := by
    rw [hF, Finset.sum_eq_single 0 (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul]
    rfl
  have h2 : ∀ (e : ℤ) (x : Fin (i + 1) → k), x ∈ vectorGrading k δ i e → F x ∈ M.grading e := by
    intro e x hx
    rw [hF]
    refine Submodule.sum_mem _ fun l _ => ?_
    by_cases h : (l : ℤ) * δ = e
    · exact h ▸ Submodule.smul_mem _ _ (d_pow_mem h0 l)
    · rw [mem_vectorGrading.1 hx l h, zero_smul]
      exact zero_mem _
  have h3 : ∀ x : Fin (i + 1) → k, F (nextVector k i x) = M.d (F x) := fun x => by
    rw [hF, hF, map_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc, map_smul,
      ← Module.End.mul_apply, ← pow_succ', Fin.val_last, hm, smul_zero, add_zero,
      show nextVector k i x 0 = 0 from rfl, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, ← Module.End.mul_apply, ← pow_succ']
    rfl
  exact ⟨⟨⟨F.toAddHom, fun a x => (F.map_smul a x).trans (ground_smul M a _).symm⟩, h2, h3⟩, h1,
    fun g hg => hom_ext (hg.trans h1.symm)⟩

/-- Property. For `δ ≠ 0` every endomorphism of `V_i` is a scalar. -/
theorem exists_eq_smul (hδ : δ ≠ 0) (i : Fin p) (f : indecomposable k δ i ⟶ indecomposable k δ i) :
    ∃ c : k, ∀ x, f.toLinearMap x = c • x := by
  let y : Fin (i + 1) → k := f.toLinearMap (basisVector k δ 0)
  have h0 : basisVector k δ (0 : Fin (i + 1)) ∈ (indecomposable k δ i).grading 0 :=
    mem_vectorGrading.2 fun l hl => Pi.single_eq_of_ne (fun h => hl (by simp [h])) _
  have hy : y = y 0 • (Pi.single 0 1 : Fin (i + 1) → k) := funext fun l => by
    rcases eq_or_ne l 0 with rfl | hl
    · simp
    · have : y l = 0 := mem_vectorGrading.1 (f.map_mem 0 _ h0) l fun h =>
        hl (Fin.ext (by simpa [hδ] using h))
      simp [this, hl]
  refine ⟨y 0, fun x => ?_⟩
  refine LinearMap.congr_fun (f := (PDG.Mod.Hom.base f : (Fin (i + 1) → k) →ₗ[k] Fin (i + 1) → k))
    (g := y 0 • LinearMap.id) (LinearMap.pi_ext' fun l => LinearMap.ext_ring ?_) x
  show f.toLinearMap (basisVector k δ l) = y 0 • basisVector k δ l
  rw [← d_pow_basisVector, f.map_pow, ← map_smul]
  exact congrArg _ hy

end Published3.PDG.IndecomposableSanity
