import Canon.Lemmas.FurtherTheory.RotationGroupComponent
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Lemmas.Topology.SignDiagonal
import Canon.Topology.RotationGroup
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Index

/-!
# Tests for the rotation group

* A matrix of `O(n)` lies in `SO(n)` exactly when its determinant is one; the matrices of
  `SO(n)` are exactly those of Mathlib's special orthogonal group, and the two are
  isomorphic as topological groups by the map that keeps the matrix.
* The reflection that changes the sign of one coordinate is orthogonal and no rotation; the
  half turn that changes the signs of two coordinates is a rotation other than the identity.
  So `SO(n)` is not all of `O(n)` for `n ≥ 1` and not trivial for `n ≥ 2`, while `SO(1)` is
  trivial and `SO(0)` is all of `O(0)`.
* `SO(n)` is a normal and closed subgroup of `O(n)`; an orthogonal matrix is a rotation or
  has determinant minus one, and the product of two orthogonal matrices that are no
  rotations is a rotation.
* The inclusion sends a rotation to itself, the quarter turn of the plane to the quarter
  turn and the half turn of space about the last axis to itself, is a topological embedding
  with image `SO(n)`, and is not onto `O(n)` for `n ≥ 1`.
* In the plane the counterclockwise rotation by an angle is included as the orthogonal map
  that turns the first basis vector by that angle and the second one along with it. For
  `n ≥ 1` the image of the inclusion has index two in `O(n)`.
* Orientations, which are what the inclusion stands for as a structure: two orthonormal frames
  have the same orientation exactly when an included rotation takes one to the other; the image
  of the inclusion is the stabiliser of the standard orientation, and `O(n)` reaches the other
  orientation too.
* In space, about every axis the half turn is included as itself, and so is the rotation about
  the last axis by any angle, with the counterclockwise sense.
* An orthogonal matrix is an included rotation exactly when it lies in the identity component
  of `O(n)`; the included rotations form a compact subgroup. In the plane they are exactly the
  turns by an angle, and in space two unit vectors give the same included half turn only if
  they are equal or opposite, so that the projective plane sits inside the included `SO(3)`.
-/

namespace Matrix

namespace rotationGroup

open orthogonalGroup (signDiagonal)

/-- A matrix of `O(n)` is a rotation exactly when its determinant is one. -/
theorem mem_iff {n : ℕ} (g : orthogonalGroup (Fin n) ℝ) :
    g ∈ rotationGroup n ↔ (g : Matrix (Fin n) (Fin n) ℝ).det = 1 :=
  MonoidHom.mem_ker

/-- The matrices of the rotation group are those of Mathlib's special orthogonal group. -/
theorem coe_mem_specialOrthogonalGroup_iff {n : ℕ} (g : orthogonalGroup (Fin n) ℝ) :
    (g : Matrix (Fin n) (Fin n) ℝ) ∈ specialOrthogonalGroup (Fin n) ℝ ↔ g ∈ rotationGroup n := by
  rw [mem_specialOrthogonalGroup_iff, mem_iff]
  exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩

/-- A matrix lies in Mathlib's special orthogonal group exactly when it is the matrix of an
element of the rotation group. -/
theorem mem_specialOrthogonalGroup_iff_exists {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ specialOrthogonalGroup (Fin n) ℝ ↔
      ∃ g : orthogonalGroup (Fin n) ℝ, g ∈ rotationGroup n ∧
        (g : Matrix (Fin n) (Fin n) ℝ) = M := by
  constructor
  · intro h
    exact ⟨⟨M, (mem_specialOrthogonalGroup_iff.1 h).1⟩,
      (coe_mem_specialOrthogonalGroup_iff _).1 h, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact (coe_mem_specialOrthogonalGroup_iff g).2 hg

/-- The rotation group is Mathlib's special orthogonal group as a topological group: the
map that keeps the matrix of a rotation is an isomorphism of groups and a homeomorphism. -/
theorem exists_continuousMulEquiv_specialOrthogonalGroup (n : ℕ) :
    ∃ e : rotationGroup n ≃ₜ* specialOrthogonalGroup (Fin n) ℝ,
      ∀ g : rotationGroup n,
        (e g : Matrix (Fin n) (Fin n) ℝ) = ((g : orthogonalGroup (Fin n) ℝ) : Matrix _ _ ℝ) :=
  ⟨{ toFun := fun g => ⟨g.1.1, (coe_mem_specialOrthogonalGroup_iff g.1).2 g.2⟩
     invFun := fun M => ⟨⟨M.1, (mem_specialOrthogonalGroup_iff.1 M.2).1⟩,
       (mem_iff _).2 (mem_specialOrthogonalGroup_iff.1 M.2).2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl
     continuous_toFun :=
       (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
     continuous_invFun :=
       (continuous_subtype_val.subtype_mk _).subtype_mk _ }, fun _ => rfl⟩

/-- The reflection that changes the sign of one coordinate is no rotation. -/
theorem signDiagonal_update_not_mem {n : ℕ} (i : Fin n) :
    signDiagonal (Function.update 1 i (-1)) ∉ rotationGroup n := by
  rw [mem_iff, orthogonalGroup.det_signDiagonal_update]
  norm_num

/-- The half turn that changes the signs of two distinct coordinates is a rotation. -/
theorem signDiagonal_update_update_mem {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    signDiagonal (Function.update (Function.update 1 i (-1)) j (-1)) ∈ rotationGroup n :=
  (mem_iff _).2 (orthogonalGroup.det_signDiagonal_update_update h)

/-- In every positive dimension the rotation group is not the whole orthogonal group. -/
theorem ne_top (n : ℕ) : rotationGroup (n + 1) ≠ ⊤ := fun h =>
  signDiagonal_update_not_mem (0 : Fin (n + 1)) (h ▸ Subgroup.mem_top _)

/-- From dimension two on the rotation group is not trivial. -/
theorem ne_bot (n : ℕ) : rotationGroup (n + 2) ≠ ⊥ := by
  intro h
  have h1 := signDiagonal_update_update_mem (n := n + 2) (i := 0) (j := 1) (by simp)
  rw [h, Subgroup.mem_bot, ← orthogonalGroup.signDiagonal_one] at h1
  have h2 := congrFun (orthogonalGroup.signDiagonal_injective h1) 1
  simp at h2

/-- The rotation group of the line is trivial. -/
theorem one_eq_bot : rotationGroup 1 = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  rw [mem_iff, det_unique] at hg
  apply Subtype.ext
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default, hg]
  rfl

/-- In dimension zero every orthogonal matrix is a rotation. -/
theorem zero_eq_top : rotationGroup 0 = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun g => ?_
  rw [mem_iff]
  exact Matrix.det_isEmpty

/-- The rotation group is a normal subgroup of the orthogonal group. -/
theorem normal (n : ℕ) : (rotationGroup n).Normal :=
  MonoidHom.normal_ker _

/-- The rotation group is closed in the orthogonal group. -/
theorem isClosed (n : ℕ) : IsClosed (rotationGroup n : Set (orthogonalGroup (Fin n) ℝ)) := by
  have h : (rotationGroup n : Set (orthogonalGroup (Fin n) ℝ)) =
      (fun g : orthogonalGroup (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ).det) ⁻¹' {1} := by
    ext g
    exact mem_iff g
  rw [h]
  exact isClosed_singleton.preimage (continuous_id.matrix_det.comp continuous_subtype_val)

/-- An orthogonal matrix is a rotation or has determinant minus one. -/
theorem mem_or_det_eq_neg_one {n : ℕ} (g : orthogonalGroup (Fin n) ℝ) :
    g ∈ rotationGroup n ∨ (g : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  rw [mem_iff]
  have h := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin n) ℝ).1 g.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- The product of two orthogonal matrices that are no rotations is a rotation: the rotation
group has at most two cosets. -/
theorem mul_mem_of_not_mem {n : ℕ} {g h : orthogonalGroup (Fin n) ℝ}
    (hg : g ∉ rotationGroup n) (hh : h ∉ rotationGroup n) : g * h ∈ rotationGroup n := by
  have hg' := (mem_or_det_eq_neg_one g).resolve_left hg
  have hh' := (mem_or_det_eq_neg_one h).resolve_left hh
  rw [mem_iff, Submonoid.coe_mul, Matrix.det_mul, hg', hh']
  norm_num

/-- The inclusion sends a rotation to itself. -/
theorem inclusion_apply {n : ℕ} (g : rotationGroup n) :
    rotationGroup.inclusion n g = (g : orthogonalGroup (Fin n) ℝ) :=
  rfl

/-- The quarter turn of the plane is a rotation, and the inclusion sends it to the
orthogonal matrix with the rows `(0, -1)` and `(1, 0)`. -/
theorem exists_inclusion_eq_quarterTurn :
    ∃ g : rotationGroup 2,
      ((g : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] ∧
        ((rotationGroup.inclusion 2 g : orthogonalGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
  have h1 : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (⟨_, h1⟩ : orthogonalGroup (Fin 2) ℝ) ∈ rotationGroup 2 := by
    refine MonoidHom.mem_ker.2 ?_
    change (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 1
    rw [Matrix.det_fin_two_of]
    norm_num
  exact ⟨⟨_, h2⟩, rfl, rfl⟩

/-- In space, the half turn about the last axis changes the signs of the first two coordinates;
the inclusion sends it to itself, not to a half turn about another axis. -/
theorem exists_inclusion_eq_axisHalfTurn :
    ∃ g : rotationGroup 3,
      (g : orthogonalGroup (Fin 3) ℝ) =
          signDiagonal (Function.update (Function.update 1 (0 : Fin 3) (-1)) 1 (-1)) ∧
        rotationGroup.inclusion 3 g =
          signDiagonal (Function.update (Function.update 1 (0 : Fin 3) (-1)) 1 (-1)) :=
  ⟨⟨_, signDiagonal_update_update_mem (by decide)⟩, rfl, rfl⟩

/-- The inclusion is a topological embedding; in particular it is injective. -/
theorem isEmbedding_inclusion (n : ℕ) : Topology.IsEmbedding (rotationGroup.inclusion n) :=
  Topology.IsEmbedding.subtypeVal

/-- The image of the inclusion is the rotation group. -/
theorem range_inclusion (n : ℕ) :
    (rotationGroup.inclusion n : rotationGroup n →* orthogonalGroup (Fin n) ℝ).range =
      rotationGroup n :=
  Subgroup.range_subtype _

/-- The matrices in the image of the inclusion have determinant one. -/
theorem det_inclusion {n : ℕ} (g : rotationGroup n) :
    ((rotationGroup.inclusion n g : orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ).det = 1 :=
  (mem_iff _).1 g.2

/-- In every positive dimension the inclusion is not onto the orthogonal group. -/
theorem not_surjective_inclusion (n : ℕ) :
    ¬ Function.Surjective (rotationGroup.inclusion (n + 1)) := by
  intro h
  obtain ⟨g, hg⟩ := h (signDiagonal (Function.update 1 0 (-1)))
  exact signDiagonal_update_not_mem (0 : Fin (n + 1)) (hg ▸ g.2)

/-- For every angle there is a rotation of the plane with the usual matrix, and its image under
the inclusion turns both standard basis vectors counterclockwise by that angle. -/
theorem exists_inclusion_mulVec_eq_cos_sin (θ : ℝ) :
    ∃ g : rotationGroup 2,
      ((g : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] ∧
        ((rotationGroup.inclusion 2 g : orthogonalGroup (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![Real.cos θ, Real.sin θ] ∧
        ((rotationGroup.inclusion 2 g : orthogonalGroup (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1] = ![-Real.sin θ, Real.cos θ] := by
  have hs : Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ = 1 := by
    rw [← sq, ← sq]
    exact Real.sin_sq_add_cos_sq θ
  have h1 : (!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] : Matrix (Fin 2) (Fin 2) ℝ) ∈
      orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have h2 : (⟨_, h1⟩ : orthogonalGroup (Fin 2) ℝ) ∈ rotationGroup 2 := by
    rw [mem_iff]
    change (!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] :
      Matrix (Fin 2) (Fin 2) ℝ).det = 1
    rw [Matrix.det_fin_two_of]
    linarith
  refine ⟨⟨_, h2⟩, rfl, ?_, ?_⟩ <;> rw [inclusion_apply] <;> ext i <;>
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- In every positive dimension the image of the inclusion has index two in the orthogonal
group: every orthogonal matrix is a rotation or a rotation times one fixed reflection. -/
theorem index_range_inclusion (n : ℕ) :
    (rotationGroup.inclusion (n + 1) :
      rotationGroup (n + 1) →* orthogonalGroup (Fin (n + 1)) ℝ).range.index = 2 := by
  rw [range_inclusion, Subgroup.index_eq_two_iff]
  refine ⟨signDiagonal (Function.update 1 0 (-1)), fun g => ?_⟩
  by_cases hg : g ∈ rotationGroup (n + 1)
  · refine Or.inr ⟨hg, fun h => ?_⟩
    exact signDiagonal_update_not_mem (0 : Fin (n + 1)) (((rotationGroup _).mul_mem_cancel_left hg).1 h)
  · exact Or.inl ⟨mul_mem_of_not_mem hg (signDiagonal_update_not_mem 0), hg⟩

/-- Two orthonormal frames of a real inner product space have the same orientation exactly when
the second is obtained from the first by an included rotation: what the inclusion allows as
changes of frame is what preserves an orientation. -/
theorem orientation_eq_iff_exists_inclusion {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b b' : OrthonormalBasis (Fin n) ℝ V) :
    b.toBasis.orientation = b'.toBasis.orientation ↔
      ∃ g : rotationGroup n, ∀ j,
        b' j = ∑ i, ((rotationGroup.inclusion n g : orthogonalGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) i j • b i := by
  constructor
  · intro h
    have h1 := b.toMatrix_orthonormalBasis_mem_orthogonal b'
    have h2 : (⟨_, h1⟩ : orthogonalGroup (Fin n) ℝ) ∈ rotationGroup n := by
      rw [mem_iff]
      exact b.det_to_matrix_orthonormalBasis_of_same_orientation b' h
    exact ⟨⟨_, h2⟩, fun j => (b.toBasis.sum_toMatrix_smul_self b' j).symm⟩
  · rintro ⟨g, hg⟩
    have hM : b.toBasis.toMatrix b'.toBasis =
        ((rotationGroup.inclusion n g : orthogonalGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis, hg]
      simp only [← OrthonormalBasis.coe_toBasis, Module.Basis.repr_sum_self]
    rw [Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_apply, hM, det_inclusion]
    exact one_pos

/-- The image of the inclusion is the stabiliser in `O(n)` of the standard orientation of
`ℝⁿ`. -/
theorem map_orientation_eq_iff_mem_range {n : ℕ} (h : orthogonalGroup (Fin n) ℝ) :
    Orientation.map (Fin n) (UnitaryGroup.toLinearEquiv h)
        (Pi.basisFun ℝ (Fin n)).orientation = (Pi.basisFun ℝ (Fin n)).orientation ↔
      ∃ g, rotationGroup.inclusion n g = h := by
  rw [Orientation.map_eq_iff_det_pos _ _ (by simp)]
  have hd : LinearMap.det (UnitaryGroup.toLinearEquiv h : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) =
      (h : Matrix (Fin n) (Fin n) ℝ).det := LinearMap.det_toLin' _
  rw [hd]
  constructor
  · intro hp
    rcases mem_or_det_eq_neg_one h with hm | hm
    · exact ⟨⟨h, hm⟩, rfl⟩
    · rw [hm] at hp
      linarith
  · rintro ⟨g, rfl⟩
    rw [det_inclusion]
    exact one_pos

/-- In every positive dimension `O(n)` takes the standard orientation to the opposite one too,
so the orientations of `ℝⁿ` are the cosets of the image of the inclusion. -/
theorem exists_map_orientation_eq_neg (n : ℕ) :
    ∃ h : orthogonalGroup (Fin (n + 1)) ℝ,
      Orientation.map (Fin (n + 1)) (UnitaryGroup.toLinearEquiv h)
          (Pi.basisFun ℝ (Fin (n + 1))).orientation =
        -(Pi.basisFun ℝ (Fin (n + 1))).orientation := by
  refine ⟨signDiagonal (Function.update 1 0 (-1)), ?_⟩
  rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp)]
  refine (LinearMap.det_toLin' _).trans_lt ?_
  rw [orthogonalGroup.det_signDiagonal_update]
  norm_num

/-- The half turn of space about the axis of a unit vector `v`, a point of the projective plane
in `SO(3)`, is included as the map that fixes `v` and negates the vectors orthogonal to it. -/
theorem exists_inclusion_halfTurn {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    ∃ g : rotationGroup 3,
      ((g : orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
          (2 : ℝ) • vecMulVec v v - 1 ∧
        ((rotationGroup.inclusion 3 g : orthogonalGroup (Fin 3) ℝ) :
            Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v = v ∧
        ∀ w : Fin 3 → ℝ, v ⬝ᵥ w = 0 →
          ((rotationGroup.inclusion 3 g : orthogonalGroup (Fin 3) ℝ) :
            Matrix (Fin 3) (Fin 3) ℝ) *ᵥ w = -w := by
  simp only [dotProduct, Fin.sum_univ_three] at hv
  have h1 : (2 : ℝ) • vecMulVec v v - 1 ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.sub_apply,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> grind
  have h2 : (⟨_, h1⟩ : orthogonalGroup (Fin 3) ℝ) ∈ rotationGroup 3 := by
    rw [mem_iff]
    simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul]
    simp
    grind
  refine ⟨⟨_, h2⟩, rfl, ?_, fun w hw => ?_⟩ <;> rw [inclusion_apply] <;> ext i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.neg_apply] at *
  · fin_cases i <;> simp [Matrix.one_apply] <;> grind
  · fin_cases i <;> simp [Matrix.one_apply] <;> grind

/-- The rotation of space about the last axis by an angle is included as the map that turns the
first two axes counterclockwise by that angle and fixes the last: on the plane it is the
included rotation of the plane. -/
theorem exists_inclusion_axisRotation (θ : ℝ) :
    ∃ g : rotationGroup 3,
      ((g : orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
          !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] ∧
        ∀ x y z : ℝ, ((rotationGroup.inclusion 3 g : orthogonalGroup (Fin 3) ℝ) :
            Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![x, y, z] =
          ![x * Real.cos θ - y * Real.sin θ, x * Real.sin θ + y * Real.cos θ, z] := by
  have hs : Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ = 1 := by
    rw [← sq, ← sq]
    exact Real.sin_sq_add_cos_sq θ
  have h1 : (!![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) ℝ) ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have h2 : (⟨_, h1⟩ : orthogonalGroup (Fin 3) ℝ) ∈ rotationGroup 3 := by
    rw [mem_iff, Matrix.det_fin_three]
    simp
    linarith
  refine ⟨⟨_, h2⟩, rfl, fun x y z => ?_⟩
  rw [inclusion_apply]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- An orthogonal matrix is an included rotation exactly when it lies in the connected component
of the unit of `O(n)`. -/
theorem exists_inclusion_eq_iff_mem_connectedComponent {n : ℕ} (h : orthogonalGroup (Fin n) ℝ) :
    (∃ g, rotationGroup.inclusion n g = h) ↔
      h ∈ connectedComponent (1 : orthogonalGroup (Fin n) ℝ) := by
  rw [FurtherTheory.mem_connectedComponent_one_iff_det_eq_one]
  exact ⟨fun ⟨g, hg⟩ => hg ▸ det_inclusion g, fun hd => ⟨⟨h, (mem_iff h).2 hd⟩, rfl⟩⟩

/-- The included rotations form a compact subset of `O(n)`. -/
theorem isCompact_range_inclusion (n : ℕ) : IsCompact (Set.range (rotationGroup.inclusion n)) := by
  have := Matrix.compactSpace_orthogonalGroup n
  have h : Set.range (rotationGroup.inclusion n) = connectedComponent 1 :=
    Set.ext exists_inclusion_eq_iff_mem_connectedComponent
  rw [h]
  exact isClosed_connectedComponent.isCompact

/-- In the plane the included rotations are exactly the turns by an angle: the inclusion makes
`SO(2)` the circle in `O(2)`. -/
theorem exists_inclusion_eq_iff_exists_angle (h : orthogonalGroup (Fin 2) ℝ) :
    (∃ g, rotationGroup.inclusion 2 g = h) ↔
      ∃ θ : ℝ, (h : Matrix (Fin 2) (Fin 2) ℝ) =
        !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
  constructor
  · rintro ⟨g, rfl⟩
    have hd := det_inclusion g
    generalize rotationGroup.inclusion 2 g = k at hd ⊢
    have hk := (mem_orthogonalGroup_iff' (Fin 2) ℝ).1 k.2
    have h00 := congrFun (congrFun hk 0) 0
    have h01 := congrFun (congrFun hk 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne] at h00 h01
    rw [Matrix.det_fin_two] at hd
    generalize (k : Matrix (Fin 2) (Fin 2) ℝ) = M at hd h00 h01 ⊢
    have hle : M 0 0 * M 0 0 ≤ 1 := by nlinarith [mul_self_nonneg (M 1 0)]
    have hbound : -1 ≤ M 0 0 ∧ M 0 0 ≤ 1 := by constructor <;> nlinarith
    have hsq : Real.sin (Real.arccos (M 0 0)) = |M 1 0| := by
      rw [Real.sin_arccos, ← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
    have e11 : M 1 1 = M 0 0 := by linear_combination M 0 0 * hd - M 1 1 * h00 + M 1 0 * h01
    have e01 : M 0 1 = -M 1 0 := by linear_combination -(M 1 0) * hd - M 0 1 * h00 + M 0 0 * h01
    rcases le_total 0 (M 1 0) with hs | hs
    · refine ⟨Real.arccos (M 0 0), ?_⟩
      rw [Real.cos_arccos hbound.1 hbound.2, hsq, abs_of_nonneg hs]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e11, e01]
    · refine ⟨-Real.arccos (M 0 0), ?_⟩
      rw [Real.cos_neg, Real.sin_neg, Real.cos_arccos hbound.1 hbound.2, hsq, abs_of_nonpos hs]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e11, e01]
  · rintro ⟨θ, hθ⟩
    obtain ⟨g, hg, -⟩ := exists_inclusion_mulVec_eq_cos_sin θ
    exact ⟨g, Subtype.ext (hg.trans hθ.symm)⟩

/-- The included half turn about a unit vector is that of another vector only if the two are equal
or opposite: the half turns embed the projective plane in the included `SO(3)`. -/
theorem eq_or_eq_neg_of_inclusion_halfTurn_eq {v w : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    {g g' : rotationGroup 3}
    (hg : ((g : orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (2 : ℝ) • vecMulVec v v - 1)
    (hg' : ((g' : orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (2 : ℝ) • vecMulVec w w - 1)
    (h : rotationGroup.inclusion 3 g = rotationGroup.inclusion 3 g') : v = w ∨ v = -w := by
  have h1 : (2 : ℝ) • vecMulVec v v - 1 = (2 : ℝ) • vecMulVec w w - 1 := by
    rw [← hg, ← hg']
    exact congrArg Subtype.val h
  have h2 : vecMulVec v v = vecMulVec w w :=
    smul_right_injective _ two_ne_zero (sub_left_injective h1)
  have h3 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M *ᵥ v) h2
  simp only [vecMulVec_mulVec, hv, MulOpposite.op_one, one_smul, op_smul_eq_smul] at h3
  have h4 : (w ⬝ᵥ v) * (w ⬝ᵥ v) = 1 := by
    have h5 := congrArg (fun u => v ⬝ᵥ u) h3
    simp only [hv, dotProduct_smul, smul_eq_mul, dotProduct_comm v w] at h5
    linarith
  rcases mul_self_eq_one_iff.1 h4 with e | e <;> rw [e] at h3
  · exact Or.inl (by simpa using h3)
  · exact Or.inr (by simpa using h3)

/-- On Mathlib's special orthogonal group the inclusion is the homomorphism to `O(n)` that
keeps the matrix, and the two have the same image. -/
theorem exists_inclusion_eq_iff_exists_toOrthogonalGroup {n : ℕ}
    (h : orthogonalGroup (Fin n) ℝ) :
    (∃ g, rotationGroup.inclusion n g = h) ↔
      ∃ M, specialOrthogonalGroup.toOrthogonalGroup n M = h := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨g.1.1, (coe_mem_specialOrthogonalGroup_iff g.1).2 g.2⟩, rfl⟩
  · rintro ⟨M, rfl⟩
    exact ⟨⟨_, (mem_iff _).2 (mem_specialOrthogonalGroup_iff.1 M.2).2⟩, rfl⟩

end rotationGroup

end Matrix
