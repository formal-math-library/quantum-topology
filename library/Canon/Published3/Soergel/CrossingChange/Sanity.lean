import Canon.Published3.Soergel.CrossingChange

/-!
# Tests for the crossing change between Rouquier complexes

* The crossing change: its value on the generator `1 ⊗ 1` of `B_i`, its kernel, and its degree.
* Its cone: the differential on the generators, and the two homological degrees in which it lives.
* The Koszul complex of `x_i - x_(i+1)`: the differential of the generator, the cycles and the
  boundaries.
-/

namespace Published3.Soergel

open TensorProduct _root_.Soergel _root_.Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (i : Fin (n - 1))

/-- The generator `1 ⊗ 1` of the bimodule `B_i`. -/
noncomputable def generator (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    (soergel k n i).carrier :=
  (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)

/-- The crossing change sends the generator of `B_i` to the generator of `B_i`. -/
theorem crossingChange_generator (f : (regular k n).carrier) :
    crossingChange k n i (generator k n i, f) = ((0 : (regular k n).carrier), generator k n i) :=
  rfl

/-- The kernel of the crossing change is `R(1)`. -/
theorem crossingChange_eq_zero_iff (m : (positiveEH k n i).carrier) :
    crossingChange k n i m = 0 ↔ m.1 = 0 :=
  ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩

/-- The Rouquier complex `F(σ_i)` is generated as a bimodule by the generators of `B_i` and
`R(1)`: a submodule that contains them and is closed under both actions is everything. -/
theorem positiveEH_induction (K : Submodule k (positiveEH k n i).carrier)
    (hl : ∀ j, ∀ m ∈ K, (positiveEH k n i).xl j m ∈ K)
    (hr : ∀ j, ∀ m ∈ K, (positiveEH k n i).xr j m ∈ K)
    (h1 : ((generator k n i, (0 : MvPolynomial (Fin n) k)) :) ∈ K)
    (h2 : (((0 : (soergel k n i).carrier), (1 : MvPolynomial (Fin n) k)) :) ∈ K) (m) : m ∈ K := by
  have of_eq {a b : (positiveEH k n i).carrier} (ha : a ∈ K) (h : a = b) : b ∈ K := h ▸ ha
  have hR (f : MvPolynomial (Fin n) k) : ((0 : (soergel k n i).carrier), f) ∈ K := by
    induction f using MvPolynomial.induction_on with
    | C c => exact of_eq (K.smul_mem c h2) (Prod.ext (smul_zero c) MvPolynomial.C_eq_smul_one.symm)
    | add f g hf hg => exact of_eq (K.add_mem hf hg) (Prod.ext (add_zero 0) rfl)
    | mul_X f j hf =>
      exact of_eq (hl j _ hf) (Prod.ext (map_zero ((soergel k n i).xl j)) (mul_comm _ f))
  have hB (f g : MvPolynomial (Fin n) k) :
      ((f ⊗ₜ[invariants k n i] g :), (0 : (regular k n).carrier)) ∈ K := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      induction g using MvPolynomial.induction_on with
      | C c' =>
        refine of_eq (K.smul_mem c (K.smul_mem c' h1)) (Prod.ext ?_ ?_)
        · change c • c' • ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
              (1 : MvPolynomial (Fin n) k)) =
            (MvPolynomial.C c) ⊗ₜ[invariants k n i] (MvPolynomial.C c')
          rw [MvPolynomial.C_eq_smul_one, MvPolynomial.C_eq_smul_one, tmul_smul, ← smul_tmul',
            smul_comm]
        · exact (congrArg (fun f : MvPolynomial (Fin n) k => c • f) (smul_zero c')).trans
            (smul_zero c)
      | add g g' hg hg' =>
        exact of_eq (K.add_mem hg hg') (Prod.ext (tmul_add _ _ _).symm (add_zero 0))
      | mul_X g j hg =>
        refine of_eq (hr j _ hg) (Prod.ext ?_ (map_zero ((regular k n).xr j)))
        change ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] MvPolynomial.X j) *
          (MvPolynomial.C c ⊗ₜ[invariants k n i] g) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm g]
    | add f f' hf hf' =>
      exact of_eq (K.add_mem hf hf') (Prod.ext (add_tmul _ _ _).symm (add_zero 0))
    | mul_X f j hf =>
      refine of_eq (hl j _ hf) (Prod.ext ?_ (map_zero ((regular k n).xl j)))
      change (MvPolynomial.X j ⊗ₜ[invariants k n i] 1) * (f ⊗ₜ g) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm f]
  have hB' (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
      ((t, (0 : (regular k n).carrier)) :) ∈ K := by
    induction t using TensorProduct.induction_on with
    | zero => exact K.zero_mem
    | tmul f g => exact hB f g
    | add t t' ht ht' => exact of_eq (K.add_mem ht ht') (Prod.ext rfl (add_zero 0))
  exact of_eq (K.add_mem (hB' m.1) (hR m.2)) (Prod.ext (add_zero m.1) (zero_add m.2))

/-- The crossing change is the only homomorphism of bimodules from `F(σ_i)` to `F(σ_i⁻¹)` that
preserves both degrees and sends the generator of `B_i` to the generator of `B_i`. -/
theorem eq_crossingChange (φ : (positiveEH k n i).carrier →ₗ[k] (negativeEH k n i).carrier)
    (hφ : (positiveEH k n i).IsHom (negativeEH k n i) 0 φ)
    (h : φ ((generator k n i, (0 : MvPolynomial (Fin n) k)) :) =
      ((0 : (regular k n).carrier), generator k n i)) :
    φ = crossingChange k n i := by
  have hψ := isHom_crossingChange k n i
  refine LinearMap.ext fun m => positiveEH_induction i (LinearMap.eqLocus φ (crossingChange k n i))
    (fun j m hm => ?_) (fun j m hm => ?_) h ?_ m
  · exact (LinearMap.congr_fun (hφ.1 j) m).trans ((congrArg ((negativeEH k n i).xl j) hm).trans
      (LinearMap.congr_fun (hψ.1 j) m).symm)
  · exact (LinearMap.congr_fun (hφ.2.1 j) m).trans ((congrArg ((negativeEH k n i).xr j) hm).trans
      (LinearMap.congr_fun (hψ.2.1 j) m).symm)
  · -- `F(σ_i⁻¹)` is zero in homological degree one
    have h1 : (1 : MvPolynomial (Fin n) k) ∈
        (if (1 - 1 : ℤ) = 0 then polyPiece k n (-1 - -1) else ⊥) := by
      rw [if_pos (by norm_num), show (-1 - -1 : ℤ) = 0 by norm_num]
      exact one_mem_polyPiece k n
    have h2 := hφ.2.2 (-1) 1 ((0 : (soergel k n i).carrier), (1 : MvPolynomial (Fin n) k))
      ⟨zero_mem _, h1⟩
    exact Prod.ext h2.1 h2.2

/-- In the cone of the crossing change the differential sends the generator of the first `B_i` to
the difference of the generators of the second `B_i` and of `R(1)`. -/
theorem crossingCone_d_generator :
    (crossingCone k n i).d ((generator k n i, (0 : MvPolynomial (Fin n) k)), 0) =
      (((0 : (soergel k n i).carrier), (-1 : MvPolynomial (Fin n) k)),
        ((0 : (regular k n).carrier), generator k n i)) := by
  have h1 : mulMap k n i ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
      (1 : MvPolynomial (Fin n) k)) = 1 := by rw [mulMap_tmul, one_mul]
  refine Prod.ext (Prod.ext (smul_zero _) ?_) ?_
  · change (((-1 : ℤ).negOnePow : ℤ) : k) • (mulMap k n i ((1 : MvPolynomial (Fin n) k)
      ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) +
        (((1 : ℤ).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin n) k)) = -1
    rw [h1, smul_zero, add_zero]
    simp
  · exact (congrArg (((0 : (regular k n).carrier), generator k n i) + ·)
      (map_zero (negativeEH k n i).d)).trans (add_zero _)

/-- The differential of the Koszul complex is the multiplication by `x_i - x_(i+1)`. -/
theorem koszulDifference_d (m : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    (koszulDifference k n i).d m = ((0 : MvPolynomial (Fin n) k),
      (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i)) * m.1) := by
  refine Prod.ext ?_ ?_
  · change (((-1 : ℤ).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin n) k) = 0
    rw [smul_zero]
  change MvPolynomial.X (lo n i) * m.1 - MvPolynomial.X (hi n i) * m.1 +
    (((0 : ℤ).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin n) k) =
      (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i)) * m.1
  rw [smul_zero, add_zero, sub_mul]

/-- The generator of the term `R(-1)` of the Koszul complex has internal degree `1` and homological
degree `-1`, and that of `R(1)` has internal degree `-1` and homological degree `0`. -/
theorem one_mem_koszulDifference :
    ((1 : MvPolynomial (Fin n) k), (0 : MvPolynomial (Fin n) k)) ∈
        (koszulDifference k n i).piece 1 (-1) ∧
      ((0 : MvPolynomial (Fin n) k), (1 : MvPolynomial (Fin n) k)) ∈
        (koszulDifference k n i).piece (-1) 0 := by
  have h (a b : ℤ) (ha : a = 0) (hb : b = 0) :
      (1 : MvPolynomial (Fin n) k) ∈ (if b = 0 then polyPiece k n a else ⊥) := by
    rw [if_pos hb, ha]
    exact one_mem_polyPiece k n
  exact ⟨⟨h (1 - 1) (-1 - -1) (by norm_num) (by norm_num), zero_mem _⟩,
    zero_mem _, h (-1 - -1) (0 - 0) (by norm_num) (by norm_num)⟩

/-- Over a domain the homology of the Koszul complex is concentrated in the term `R(1)`. -/
theorem koszulDifference_d_eq_zero_iff [IsDomain k]
    (m : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    (koszulDifference k n i).d m = 0 ↔ m.1 = 0 := by
  have hx : (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k) ≠ 0 :=
    sub_ne_zero.mpr fun h =>
      absurd (congrArg Fin.val (MvPolynomial.X_injective h)) (by simp [lo, hi])
  have h := koszulDifference_d i m
  refine ⟨fun h' => ?_, fun h' => h.trans (Prod.ext rfl ?_)⟩
  · exact (mul_eq_zero.mp (congrArg Prod.snd (h.symm.trans h'))).resolve_left hx
  · exact mul_eq_zero_of_right (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i)) h'

end Published3.Soergel
