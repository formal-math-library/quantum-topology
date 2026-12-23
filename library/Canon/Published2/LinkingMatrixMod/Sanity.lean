/-
Tests for the linking matrix modulo an integer and its kernel.
-/
import Canon.Knot.LinkingNumber.Sanity
import Canon.Published2.LinkingMatrixMod

/-!
# Tests for linking matrices modulo `d`

The matrix of the Hopf link; the kernel of trivial links, of the Hopf link and of the unknot, where
the surgered manifolds are known; over a field the kernel is zero exactly if the characteristic does
not divide the determinant of the linking matrix.
-/

namespace Published2.LinkingMatrixModSanity

open Knot LinkingMatrixMod
open scoped Manifold

variable {n : ℕ}

/-- Value. The Hopf link with framings `a` and `b`, modulo `2`. -/
theorem linkingMatrix_hopfLink (a b : ℤ) :
    linkingMatrix 2 hopfLink.toSphere ![a, b] = !![(a : ZMod 2), 1; 1, (b : ZMod 2)] := by
  rw [linkingMatrix, LinkingNumberSanity.linkingMatrix_hopfLink]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Value. The kernel as the set of solutions of a system of linear congruences. -/
theorem mem_kernel_iff (d : ℕ) (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (f : Fin n → ℤ) (c : Fin n → ZMod d) :
    c ∈ kernel d L f ↔ ∀ i, f i * c i + ∑ j, L.sphereLinkingNumber i j * c j = 0 := by
  rw [kernel, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (L.sphereLinkingNumber i j : ZMod d) * c j)
      (Finset.mem_univ i), LinkingNumberSanity.sphereLinkingNumber_self]
  simp only [linkingMatrix, Matrix.map_apply, Link.linkingMatrix, Matrix.of_apply, if_true,
    Int.cast_zero, zero_mul, zero_add]
  rw [Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj).symm]]

/-- Example. For the unknot with framing `p`, whose surgery makes the lens space `L(p, 1)`, the
kernel modulo `d` is zero exactly if `p` and `d` are coprime. -/
theorem kernel_unknot_eq_bot_iff (d : ℕ) [NeZero d] (p : ℤ) :
    kernel d (unlink 1).toSphere ![p] = ⊥ ↔ IsCoprime (d : ℤ) p := by
  have h (c : Fin 1 → ZMod d) : c ∈ kernel d (unlink 1).toSphere ![p] ↔ c 0 * p = 0 := by
    simp [mem_kernel_iff, LinkingNumberSanity.sphereLinkingNumber_unlink, mul_comm]
  rw [← ZMod.coe_int_isUnit_iff_isCoprime, isUnit_iff_mem_nonZeroDivisors_of_finite,
    mem_nonZeroDivisors_iff_right, Submodule.eq_bot_iff]
  refine ⟨fun h0 x hx => congrFun (h0 (fun _ => x) ((h _).2 hx)) 0, fun h0 c hc => ?_⟩
  ext i
  rw [Subsingleton.elim i 0, h0 _ ((h c).1 hc), Pi.zero_apply]

/-- Example. For the trivial link with framings `0`, whose surgery makes a connected sum of copies
of `S¹ × S²`, the kernel is everything. -/
theorem kernel_unlink_zero (d n : ℕ) : kernel d (unlink n).toSphere 0 = ⊤ := by
  rw [eq_top_iff]
  intro c _
  simp [mem_kernel_iff, LinkingNumberSanity.sphereLinkingNumber_unlink]

/-- Non-example. The Hopf link with framings `0`, whose surgery makes the 3-sphere, has kernel zero
modulo every `d`. -/
theorem kernel_hopfLink_zero (d : ℕ) : kernel d hopfLink.toSphere ![0, 0] = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro c hc
  rw [kernel, LinearMap.mem_ker, linkingMatrix, LinkingNumberSanity.linkingMatrix_hopfLink,
    funext_iff] at hc
  have h0 := hc 0
  have h1 := hc 1
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0

/-- Property. Modulo a prime `p` the kernel is nonzero exactly if `p` divides the determinant of the
linking matrix, which is up to sign the order of the first homology of the surgered manifold if it
is finite. -/
theorem kernel_ne_bot_iff (p : ℕ) [Fact p.Prime]
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin n → ℤ) :
    kernel p L f ≠ ⊥ ↔ (p : ℤ) ∣ (L.linkingMatrix f).det := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_det, Submodule.ne_bot_iff,
    ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨fun ⟨v, hv, h0⟩ => ⟨v, h0, hv⟩, fun ⟨v, h0, hv⟩ => ⟨v, hv, h0⟩⟩

/-- Property. Only the framings modulo `d` matter. -/
theorem kernel_congr (d : ℕ) (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {f g : Fin n → ℤ} (h : ∀ i, f i ≡ g i [ZMOD d]) : kernel d L f = kernel d L g := by
  ext c
  simp only [mem_kernel_iff, (ZMod.intCast_eq_intCast_iff _ _ _).2 (h _)]

end Published2.LinkingMatrixModSanity
