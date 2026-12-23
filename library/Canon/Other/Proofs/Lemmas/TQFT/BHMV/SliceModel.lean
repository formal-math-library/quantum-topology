import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalOffsets
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalParallel
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableIdempotent
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableNegligible
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableTurns
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.TwistedPetals
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalNegligible
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalSlice
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalSlideVector
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalVector

/-!
# The petal vectors of a coloured point

In genus `g + 1` the first petal, of colour `j / 2`, with the idempotent of colour `j` on its two
bundles stands for a handle of colour `j` before the row of the other `g` petals. Closing a stable
tangle to a morphism into the row gives the vectors of a petal model in the state space.

## Main definitions

* `Canon.BHMVPlanar.rowVector`: the vector of a stable tangle into a row of petals;
* `Canon.BHMVPlanar.sliceVector`: that of a stable tangle into a handle and a row of petals;
* `Canon.BHMVPlanar.slicePetalModel`: the petal model of these vectors.

## Main results

* `Canon.BHMVPlanar.sliceVector_projection_mul`: the idempotent of the handle is invisible;
* `Canon.BHMVPlanar.sliceVector_negligible_projection_eq_zero`: the idempotent of the colour one
  below the order kills.
-/

noncomputable section

open Function
open Canon.PlanarMatching (petalSize)
open Canon.StrandShift (rowOffset)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {K : Type*} [Field K] (A : Kˣ) {δ : K} {g : ℕ}

/-- The vector in the state space of a stable tangle into a row of petals. -/
def rowVector (hδ : δ ≠ 0) (a : Fin g → ℕ) :
    TL.StableTangle δ →ₗ[K] bhmvStateSpace K A [g] :=
  (Submodule.mkQ _).comp ((petalVector A δ a).comp (TL.stableClose hδ (petalSize a)))

/-- A cup on a bundle of a row slides over the hole to a cap on the other bundle. -/
theorem rowVector_slide (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    {a : Fin g → ℕ} {i : Fin g} {c k : ℕ} (hai : a i = c + 2) (hk : k ≤ c) (s : Bool)
    (x : TL.StableTangle δ) :
    rowVector A hδ a ((TL.stableStrands δ).sh
        (rowOffset a i + (if s then c + 2 else 0) + k) (TL.stableStrands δ).cup * x) =
      rowVector A hδ (update a i c) ((TL.stableStrands δ).sh
        (rowOffset a i + (if s then 0 else c) + (c - k)) (TL.stableStrands δ).cap * x) := by
  have hle : rowOffset a i + 2 * a i ≤ rowOffset a g := StrandShift.rowOffset_add_two_mul_le a i
  have hu : rowOffset (update a i c) g + 2 * a i = rowOffset a g + 2 * c :=
    StrandShift.rowOffset_update_of_lt a i c i.isLt
  obtain ⟨n, hn'⟩ : ∃ n, n = petalSize (update a i c) := ⟨_, rfl⟩
  have hn : n + 2 + 2 = petalSize a := by
    rw [hn', StrandShift.petalSize_eq_rowOffset, StrandShift.petalSize_eq_rowOffset]
    omega
  have hp : rowOffset a i + (if s then c + 2 else 0) + k < n + 2 + 1 := by
    rw [hn', StrandShift.petalSize_eq_rowOffset]; split <;> omega
  have hp' : rowOffset a i + (if s then 0 else c) + (c - k) < n + 1 := by
    rw [hn', StrandShift.petalSize_eq_rowOffset]; split <;> omega
  have hL : ∀ {N M : ℕ} (e : N = M) (z : TL.StableTangle δ),
      TL.stableClose hδ M z = TL.castHom rfl e (TL.stableClose hδ N z) := by
    rintro N M rfl z
    rw [TL.castHom_rfl]
  simp only [rowVector, LinearMap.comp_apply, hL hn, hL hn', TL.stableClose_sh_cup_mul hδ hp,
    TL.stableClose_sh_cap_mul hδ hp']
  exact congrArg _ (petalVector_slide hδA hai hk hn.symm hn'.symm (p := ⟨_, hp⟩) (q := ⟨_, hp'⟩)
    (s := s) rfl rfl _)

/-- The vector of a stable tangle into the strands of a handle of colour `j` and the petals `a`:
the idempotent of colour `j` on the first petal, of colour `j / 2`, after its morphism. -/
def sliceVector (hδ : δ ≠ 0) (j : ℕ) (a : Fin g → ℕ) :
    TL.StableTangle δ →ₗ[K] bhmvStateSpace K A [g + 1] :=
  (rowVector A hδ (Fin.cons (j / 2) a)).comp
    (LinearMap.mulLeft K ((TL.stableStrands δ).projection (A ^ 2) j))

theorem sliceVector_apply (hδ : δ ≠ 0) (j : ℕ) (a : Fin g → ℕ) (x : TL.StableTangle δ) :
    sliceVector A hδ j a x = Submodule.mkQ _ (petalVector A δ (Fin.cons (j / 2) a)
      (TL.stableClose hδ _ ((TL.stableStrands δ).projection (A ^ 2) j * x))) :=
  rfl

/-- The row of the slice starts with the strands of the handle. -/
theorem petalSize_cons_half {j : ℕ} (hj : Even j) (a : Fin g → ℕ) :
    petalSize (Fin.cons (j / 2) a) = j + rowOffset a g := by
  rw [StrandShift.petalSize_eq_rowOffset]
  simp only [rowOffset, Fin.is_lt, Finset.filter_true, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  obtain ⟨h, rfl⟩ := hj
  omega

/-- A change of the other petals changes the row of the slice in the same petal. -/
theorem update_cons_half (j : ℕ) (a : Fin g → ℕ) (i : Fin g) (c : ℕ) :
    update (Fin.cons (j / 2) a : Fin (g + 1) → ℕ) i.succ c = Fin.cons (j / 2) (update a i c) :=
  (Fin.cons_update (α := fun _ => ℕ) (j / 2) a i c).symm

/-- The offset of a petal in the row of the slice. -/
theorem rowOffset_cons_half_succ {j : ℕ} (hj : Even j) (a : Fin g → ℕ) (i : Fin g) :
    rowOffset (Fin.cons (j / 2) a : Fin (g + 1) → ℕ) i.succ = j + rowOffset a i := by
  simp only [rowOffset, Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_succ, Fin.val_zero, add_lt_add_iff_right]
  obtain ⟨h, rfl⟩ := hj
  rw [if_pos (Nat.succ_pos _)]
  omega

variable {A}

/-- A vector vanishes on a stable tangle whose morphism into the row is negligible. -/
theorem rowVector_eq_zero_of_isNegligible {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r)
    (hrK : (r : K) ≠ 0) (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    (a : Fin g → ℕ) {x : TL.StableTangle δ}
    (hx : TL.IsNegligible (TL.stableClose hδ (petalSize a) x)) : rowVector A hδ a x = 0 := by
  obtain ⟨z, hz, e⟩ :=
    TL.exists_eq_diagram_comp_of_isNegligible hδ (PlanarMatching.petalNest a) hx
  show Submodule.mkQ _ (petalVector A δ a (TL.stableClose hδ (petalSize a) x)) = 0
  rw [← e]
  exact mkQ_petalVector_comp_eq_zero hr hA hrK hδA hδ a _ hz

/-- The idempotent of the handle is invisible in the vectors of the slice. -/
theorem sliceVector_projection_mul {r j : ℕ} (hδq : δ = -qInt (A ^ 2) 2)
    (hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0) (hj : j < r) (hδ : δ ≠ 0) (a : Fin g → ℕ)
    (x : TL.StableTangle δ) :
    sliceVector A hδ j a ((TL.stableStrands δ).projection (A ^ 2) j * x) =
      sliceVector A hδ j a x := by
  simp only [sliceVector, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc,
    StrandShift.projection_mul_self (TL.stableStrands δ) hδq hq hj]

/-- The petal model of a coloured point: cups and caps slide over the holes of the petals behind
the handle. -/
def slicePetalModel (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) {j : ℕ}
    (hj : Even j) : (TL.stableStrands δ).PetalModel j g (bhmvStateSpace K A [g + 1]) where
  v := sliceVector A hδ j
  slideLeft a i c k x ha hk _ := by
    simp only [sliceVector, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc]
    rw [StrandShift.projection_comm _ _ _ (show j ≤ j + rowOffset a i + k by omega),
      StrandShift.projection_comm _ _ _ (show j ≤ j + rowOffset a i + c + (c - k) by omega),
      mul_assoc, mul_assoc, ← update_cons_half, ← rowOffset_cons_half_succ hj a i]
    exact rowVector_slide A hδA hδ (by rw [Fin.cons_succ]; exact ha) hk false _
  slideRight a i c k x ha hk _ := by
    simp only [sliceVector, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc]
    rw [StrandShift.projection_comm _ _ _ (show j ≤ j + rowOffset a i + (c + 2) + k by omega),
      StrandShift.projection_comm _ _ _ (show j ≤ j + rowOffset a i + (c - k) by omega),
      mul_assoc, mul_assoc, ← update_cons_half, ← rowOffset_cons_half_succ hj a i]
    exact rowVector_slide A hδA hδ (by rw [Fin.cons_succ]; exact ha) hk true _

/-- The loop value is minus the quantum two. -/
theorem loop_eq_neg_qInt_two (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) :
    δ = -qInt (A ^ 2) 2 := by
  rw [hδA]
  simp [qInt, qNat, Finset.sum_range_succ, inv_pow]
  ring

/-- The idempotent of the colour one below the order kills in the vectors of the slice, wherever
it stands. -/
theorem sliceVector_negligible_projection_eq_zero {r n j : ℕ} (hr : 2 ≤ r) (hn : n + 1 = r)
    (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) (a : Fin g → ℕ) (k : ℕ)
    (x y : TL.StableTangle δ) :
    sliceVector A hδ j a
      (x * (TL.stableStrands δ).sh k ((TL.stableStrands δ).projection (A ^ 2) n) * y) = 0 := by
  obtain rfl : n = r - 1 := by omega
  simp only [sliceVector, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc]
  refine rowVector_eq_zero_of_isNegligible hr hA hrK hδA hδ _ ?_
  rw [TL.projection_stableStrands (n := r - 1) _ (loop_eq_neg_qInt_two hδA), TL.sh_stableOf]
  refine TL.isNegligible_stableClose_mul_mul hδ _ (TL.IsNegligible.id_tensorHom k ?_) _ _
  refine TL.isNegligible_jonesWenzl
    (fun i _ hi => Skein.BoxAlgebra.eval_S_ne_zero hA hδA (by omega)) ?_
  have h := chebyshevS_eq_zero_of_isPrimitiveRoot_sq hr
    (Skein.BoxAlgebra.isPrimitiveRoot_sq_neg_sq hA)
  rwa [show ((-A ^ 2 : Kˣ) : K) + (((-A ^ 2)⁻¹ : Kˣ) : K) = δ by
    rw [hδA]; simp [inv_pow, sub_eq_add_neg]] at h

end Canon.BHMVPlanar

end
