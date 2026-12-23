import Canon.Published.GroupTheory.MappingTorus.Sanity
import Canon.Published.TorusBundle.Group
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the group of a torus bundle

* Conjugation by the generator `t = (0, 1)` carries a lattice vector `v` to `v A`.
* The group is the universal one with three elements `t`, `a` and `b` that satisfy the relations
  `a b = b a`, `t a t⁻¹ = a ^ α₁₁ b ^ α₁₂` and `t b t⁻¹ = a ^ α₂₁ b ^ α₂₂`, for the matrix `A` with
  the rows `(α₁₁, α₁₂)` and `(α₂₁, α₂₂)`.
* The group is isomorphic to the mapping torus of the automorphism `v ↦ A v` of column vectors.
* Example and non-example: the group is commutative exactly when `A` is the identity.
-/

namespace Published.TorusBundle.GroupSanity

open Matrix BundleGroup
open scoped MatrixGroups

variable (A : SL(2, ℤ))

/-- Elements with different parts are different. -/
theorem mk_inj {v w : Fin 2 → ℤ} {n m : ℤ} :
    (mk v n : BundleGroup A) = mk w m ↔ v = w ∧ n = m :=
  ⟨fun h => ⟨congrArg vec h, congrArg deg h⟩, fun ⟨hv, hn⟩ => by rw [hv, hn]⟩

/-- Value. Conjugation by the generator `t = (0, 1)` carries a lattice vector `v` to `v A`. -/
theorem conj_lattice (v : Fin 2 → ℤ) : (mk 0 1 * mk v 0 * (mk 0 1)⁻¹ : BundleGroup A) =
    mk (v ᵥ* (A : Matrix (Fin 2) (Fin 2) ℤ)) 0 := by
  rw [← mulVec_transpose]
  exact GroupTheory.MappingTorusSanity.conj_fibre (latticeAction A.transpose) (.ofAdd v)

/-- The inclusion of the lattice. -/
def incl : Multiplicative (Fin 2 → ℤ) →* BundleGroup A :=
  GroupTheory.MappingTorusSanity.incl (latticeAction A.transpose)

/-- The lattice vectors in terms of the standard basis. -/
theorem mk_eq (v : Fin 2 → ℤ) :
    (mk v 0 : BundleGroup A) = mk ![1, 0] 0 ^ v 0 * mk ![0, 1] 0 ^ v 1 := by
  change incl A (.ofAdd v) = incl A (.ofAdd ![1, 0]) ^ v 0 * incl A (.ofAdd ![0, 1]) ^ v 1
  rw [← map_zpow (incl A), ← map_zpow (incl A), ← map_mul (incl A), ← ofAdd_zsmul, ← ofAdd_zsmul,
    ← ofAdd_add]
  congr 2
  funext i
  fin_cases i <;> simp

/-- The relations `a b = b a`, `t a t⁻¹ = a ^ α₁₁ b ^ α₁₂` and `t b t⁻¹ = a ^ α₂₁ b ^ α₂₂` between
three elements of a group, for the matrix with the rows `(α₁₁, α₁₂)` and `(α₂₁, α₂₂)`. -/
structure Relations {G : Type*} [Group G] (t a b : G) : Prop where
  /-- The last two elements commute. -/
  commute : Commute a b
  /-- The conjugate of the second element has the exponents of the first row. -/
  conj_a : t * a * t⁻¹ = a ^ A 0 0 * b ^ A 0 1
  /-- The conjugate of the third element has the exponents of the second row. -/
  conj_b : t * b * t⁻¹ = a ^ A 1 0 * b ^ A 1 1

/-- Property. The generator and the standard basis of the lattice satisfy the relations. -/
theorem relations : Relations A (mk 0 1 : BundleGroup A) (mk ![1, 0] 0) (mk ![0, 1] 0) := by
  have h0 : ![1, 0] ᵥ* (A : Matrix (Fin 2) (Fin 2) ℤ) = (A : Matrix (Fin 2) (Fin 2) ℤ) 0 := by
    funext j
    simp [vecMul, dotProduct]
  have h1 : ![0, 1] ᵥ* (A : Matrix (Fin 2) (Fin 2) ℤ) = (A : Matrix (Fin 2) (Fin 2) ℤ) 1 := by
    funext j
    simp [vecMul, dotProduct]
  refine ⟨(Commute.all _ _).map (incl A), ?_, ?_⟩
  · rw [conj_lattice, h0]
    exact mk_eq A _
  · rw [conj_lattice, h1]
    exact mk_eq A _

/-- Property. Three elements of any group that satisfy the relations are the images of these three
elements under exactly one homomorphism.  So the group is presented by three generators with these
relations. -/
theorem existsUnique_hom {G : Type*} [Group G] {t a b : G} (h : Relations A t a b) :
    ∃! f : BundleGroup A →* G, f (mk 0 1) = t ∧ f (mk ![1, 0] 0) = a ∧ f (mk ![0, 1] 0) = b := by
  have hc := h.commute
  let F : Multiplicative (Fin 2 → ℤ) →* G :=
    MonoidHom.mk' (fun v => a ^ v.toAdd 0 * b ^ v.toAdd 1) fun v w => by
      have h1 := (hc.symm.zpow_zpow (v.toAdd 1) (w.toAdd 0)).eq
      simp only [toAdd_mul, Pi.add_apply, zpow_add]
      rw [mul_assoc, mul_assoc, ← mul_assoc (b ^ _) (a ^ _) (b ^ _), h1]
      simp only [mul_assoc]
  have hF : ∀ v, t * F v * t⁻¹ = F (latticeAction A.transpose v) := fun v => by
    change t * (a ^ v.toAdd 0 * b ^ v.toAdd 1) * t⁻¹ =
      a ^ ((A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *ᵥ v.toAdd) 0 *
        b ^ ((A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *ᵥ v.toAdd) 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]
    rw [← conj_mul, ← conj_zpow, ← conj_zpow, h.conj_a, h.conj_b, (hc.zpow_zpow _ _).mul_zpow,
      (hc.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_assoc,
      ← mul_assoc (b ^ _), (hc.symm.zpow_zpow _ _).eq, mul_assoc, ← zpow_add, ← mul_assoc,
      ← zpow_add]
  obtain ⟨f, ⟨hf1, hf2⟩, hf3⟩ :=
    GroupTheory.MappingTorusSanity.existsUnique_hom (latticeAction A.transpose) F t hF
  have hf4 : ∀ v, f (mk v 0) = F (.ofAdd v) := fun v => hf1 (.ofAdd v)
  refine ⟨f, ⟨hf2, ?_, ?_⟩, fun g ⟨hg1, hg2, hg3⟩ => hf3 g ⟨fun v => ?_, hg1⟩⟩
  · exact (hf4 _).trans (by simp [F])
  · exact (hf4 _).trans (by simp [F])
  · change g (mk v.toAdd 0) = _
    rw [mk_eq, map_mul, map_zpow, map_zpow, hg2, hg3]
    rfl

/-- Example and non-example. The group is commutative for the identity matrix, where it is `ℤ³`, and
for no other matrix. -/
theorem commutative_iff : (∀ g h : BundleGroup A, g * h = h * g) ↔ A = 1 := by
  have h1 : latticeAction A.transpose = 1 ↔ A = 1 := by
    refine ⟨fun h => Subtype.ext (transpose_injective (ext_of_mulVec_single fun i => ?_)), ?_⟩
    · rw [SpecialLinearGroup.coe_one, transpose_one, one_mulVec]
      exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h (.ofAdd (Pi.single i 1)))
    · rintro rfl
      exact (congrArg latticeAction (Subtype.ext transpose_one)).trans (map_one _)
  rw [← h1]
  exact (GroupTheory.MappingTorusSanity.commutative_iff _).trans (and_iff_right mul_comm)

/-- Comparison. The group is isomorphic to the mapping torus of the automorphism `v ↦ A v` of the
lattice of column vectors: a quarter turn of the lattice exchanges the transposed matrix with the
inverse matrix. -/
theorem nonempty_mulEquiv :
    Nonempty (BundleGroup A ≃* GroupTheory.MappingTorus (latticeAction A)) := by
  let J : SL(2, ℤ) := ⟨!![0, 1; -1, 0], by simp⟩
  have hJ : SemiconjBy J A.transpose A⁻¹ := by
    refine Subtype.ext ?_
    change (J : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ =
      adjugate (A : Matrix (Fin 2) (Fin 2) ℤ) * (J : Matrix (Fin 2) (Fin 2) ℤ)
    rw [adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, mul_apply]
  have h1 : ∀ (n : ℤ) (v : Multiplicative (Fin 2 → ℤ)),
      latticeAction J ((latticeAction A.transpose ^ n) v) =
        (latticeAction A ^ (-n)) (latticeAction J v) := fun n v => by
    have h2 := congrArg (latticeAction · v) (hJ.zpow_right n).eq
    simpa using h2
  exact ⟨{
    toFun := fun g => .mk (latticeAction J (GroupTheory.MappingTorus.fibre g)) (-g.deg)
    invFun := fun g => GroupTheory.MappingTorus.mk (latticeAction J⁻¹ g.fibre) (-g.deg)
    left_inv := fun g => GroupTheory.MappingTorus.ext (by simp) (by simp [deg])
    right_inv := fun g => GroupTheory.MappingTorus.ext (by simp) (by simp [deg])
    map_mul' := fun g h => GroupTheory.MappingTorus.ext
      ((map_mul (latticeAction J) _ _).trans (congrArg _ (h1 g.deg _))) (neg_add g.deg h.deg) }⟩

end Published.TorusBundle.GroupSanity
