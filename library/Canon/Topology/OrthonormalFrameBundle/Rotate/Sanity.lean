import Canon.Topology.OrthonormalFrameBundle.Rotate
import Canon.Lemmas.Topology.OrthonormalFrameTrivial

/-!
# Tests for the action of the orthogonal group on orthonormal frames

Values: the quarter turn of the plane sends a frame `(b₀, b₁)` to `(b₁, -b₀)`, and `-1`
negates every vector of a frame. Properties: the unit and multiplication laws of a right
action, the isometry of the new frame is the old one composed with the matrix, the coordinates
of a vector in the new frame, the orbits are the fibres and the action is free, the matrices
keeping the first vector of a frame are those fixing the first vector of `ℝⁿ`, continuity, the
frames of a trivial bundle are the orthogonal matrices with the frame vectors as columns, on
which the action is right multiplication, and the frame bundle of a Riemannian vector bundle of
rank `n` is locally so: a principal bundle for `O(n)`. Non-example: the quarter turn does not
act on the standard frame of the plane as its inverse does.
-/

namespace Bundle.FrameRotateSanity

open Bundle OrthonormalFrameB

section Laws

variable {B : Type*} {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- Rotating a frame keeps its base point. -/
theorem proj_rotate (h : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E) :
    (rotate h p).proj = p.proj := rfl

/-- The vectors of the new frame are the combinations of the old ones with the columns of the
matrix as coefficients. -/
theorem frame_rotate (h : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E)
    (j : Fin n) :
    (rotate h p).basis j = ∑ i, (h : Matrix (Fin n) (Fin n) ℝ) i j • p.basis i :=
  precompBasis_apply h p.basis j

/-- The identity matrix fixes every frame. -/
theorem rotate_one (p : OrthonormalFrameB n E) : rotate 1 p = p :=
  one_rotate p

/-- Rotating by a product is rotating by the left factor first: a right action. -/
theorem rotate_mul (g h : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E) :
    rotate (g * h) p = rotate h (rotate g p) :=
  mul_rotate g h p

/-- The combination of the new frame with coefficients `c` is the combination of the old frame
with coefficients `h c`. -/
theorem sum_smul_frame_rotate (h : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : OrthonormalFrameB n E) (c : Fin n → ℝ) :
    ∑ j, c j • (rotate h p).basis j =
      ∑ i, (h : Matrix (Fin n) (Fin n) ℝ).mulVec c i • p.basis i := by
  obtain ⟨x, b⟩ := p
  change ∑ j, c j • precompBasis h b j = ∑ i, (h : Matrix (Fin n) (Fin n) ℝ).mulVec c i • b i
  simp only [precompBasis_apply, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [mul_comm]

/-- The isometry from `ℝⁿ` onto the fibre given by the new frame is the old one composed with
the matrix: the action is the precomposition `u ↦ u ∘ h`. -/
theorem repr_symm_rotate (h : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E)
    (c : EuclideanSpace ℝ (Fin n)) :
    (rotate h p).basis.repr.symm c =
      p.basis.repr.symm (Matrix.toEuclideanLin (h : Matrix (Fin n) (Fin n) ℝ) c) := by
  rw [← OrthonormalBasis.sum_repr_symm, ← OrthonormalBasis.sum_repr_symm]
  exact sum_smul_frame_rotate h p c

/-- The coordinates of a vector in the new frame are obtained from its coordinates in the old
frame by multiplying with the transposed matrix, the inverse of the matrix. -/
theorem repr_rotate (h : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E)
    (v : E p.proj) (j : Fin n) :
    (rotate h p).basis.repr v j =
      ∑ i, (h : Matrix (Fin n) (Fin n) ℝ) i j * p.basis.repr v i := by
  change (precompBasis h p.basis).repr v j = _
  rw [OrthonormalBasis.repr_apply_apply, precompBasis_apply, sum_inner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [real_inner_smul_left, OrthonormalBasis.repr_apply_apply]

/-- The left action of the orthogonal group on frames, for which the frames form a principal
bundle, is this right action of the inverse matrix. -/
theorem smul_eq_rotate_inv (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E) :
    g • p = rotate g⁻¹ p := rfl

/-- Two frames are related by an orthogonal matrix exactly when they lie over the same point:
the orbits of the action are the fibres of the projection. -/
theorem exists_rotate_eq_iff (p q : OrthonormalFrameB n E) :
    (∃ h : Matrix.orthogonalGroup (Fin n) ℝ, rotate h p = q) ↔ p.proj = q.proj := by
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · obtain ⟨x, b⟩ := p
    obtain ⟨y, b'⟩ := q
    intro hxy
    change x = y at hxy
    subst hxy
    refine ⟨(frameMatrix b b')⁻¹, ?_⟩
    refine (rotate_eq_mk _ _).trans ?_
    rw [inv_inv]
    exact congrArg (OrthonormalFrameB.mk x) (rotateBasis_frameMatrix b b')

/-- The action is free: a matrix is determined by what it does to one frame. -/
theorem rotate_left_injective (p : OrthonormalFrameB n E) :
    Function.Injective (fun h : Matrix.orthogonalGroup (Fin n) ℝ => rotate h p) :=
  OrthonormalFrameB.rotate_left_injective p

/-- The matrix `-1` negates every vector of a frame. -/
theorem frame_rotate_neg_one (p : OrthonormalFrameB n E) (j : Fin n) :
    (rotate (-1) p).basis j = -p.basis j := by
  rw [frame_rotate]
  have h : ∀ i, ((-1 : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j =
      if j = i then -1 else 0 := by
    intro i
    change (-(1 : Matrix (Fin n) (Fin n) ℝ)) i j = _
    rw [Matrix.neg_apply, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact neg_zero
  simp only [h, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact neg_one_smul ℝ _

/-- A matrix keeps the first vector of a frame exactly when its first column is the first
standard basis vector, that is, when it fixes the first vector of `ℝⁿ⁺¹`: the frames with a
given first vector form one orbit of the orthogonal matrices that fix that vector. -/
theorem frame_zero_rotate_eq_iff (h : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (p : OrthonormalFrameB (n + 1) E) :
    (rotate h p).basis 0 = p.basis 0 ↔
      ∀ i, (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i 0 = if i = 0 then 1 else 0 := by
  obtain ⟨x, b⟩ := p
  change precompBasis h b 0 = b 0 ↔ _
  rw [precompBasis_apply]
  have hb : b 0 = ∑ i, (if i = 0 then (1 : ℝ) else 0) • b i := by
    simp [ite_smul]
  constructor
  · intro h0 i
    rw [hb] at h0
    exact congrFun (eq_of_sum_smul_eq b h0) i
  · intro h0
    rw [hb]
    exact Finset.sum_congr rfl (fun i _ => by rw [h0 i])

end Laws

section QuarterTurn

/-- The rotation of the plane by a quarter turn, as an orthogonal matrix: it sends the first
standard basis vector to the second, and the second to the opposite of the first. -/
noncomputable def quarterTurn : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![0, -1; 1, 0], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

variable {B : Type*} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- The quarter turn sends the frame `(b₀, b₁)` to a frame whose first vector is `b₁`. -/
theorem frame_rotate_quarterTurn_zero (p : OrthonormalFrameB 2 E) :
    (rotate quarterTurn p).basis 0 = p.basis 1 := by
  rw [frame_rotate, Fin.sum_univ_two]
  change (0 : ℝ) • p.basis 0 + (1 : ℝ) • p.basis 1 = p.basis 1
  rw [zero_smul, zero_add, one_smul]

/-- The quarter turn sends the frame `(b₀, b₁)` to a frame whose second vector is `-b₀`. -/
theorem frame_rotate_quarterTurn_one (p : OrthonormalFrameB 2 E) :
    (rotate quarterTurn p).basis 1 = -p.basis 0 := by
  rw [frame_rotate, Fin.sum_univ_two]
  change (-1 : ℝ) • p.basis 0 + (0 : ℝ) • p.basis 1 = -p.basis 0
  rw [zero_smul, add_zero, neg_one_smul]

/-- The quarter turn sends the standard frame `(e₀, e₁)` of the plane over a point to a frame
with first vector `e₁`, the image of `e₀` under the quarter turn. -/
theorem frame_rotate_quarterTurn_basisFun :
    (rotate quarterTurn (OrthonormalFrameB.mk () (EuclideanSpace.basisFun (Fin 2) ℝ) :
      OrthonormalFrameB 2 (fun _ : Unit => EuclideanSpace ℝ (Fin 2)))).basis 0 =
      EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
  frame_rotate_quarterTurn_zero _

/-- The quarter turn does not send the standard frame `(e₀, e₁)` of the plane to a frame with
first vector `-e₁`, as its inverse does. -/
theorem frame_rotate_quarterTurn_basisFun_ne :
    (rotate quarterTurn (OrthonormalFrameB.mk () (EuclideanSpace.basisFun (Fin 2) ℝ) :
      OrthonormalFrameB 2 (fun _ : Unit => EuclideanSpace ℝ (Fin 2)))).basis 0 ≠
      -EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  rw [frame_rotate_quarterTurn_basisFun]
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp at h1
  linarith

end QuarterTurn

section Trivial

variable {B : Type*} [TopologicalSpace B] {n : ℕ}

/-- For the trivial bundle with fibre `ℝⁿ`, where the frame bundle is `B × O(n)`, a frame is the
orthogonal matrix whose columns are the vectors of the frame: the matrix of the isometry from
`ℝⁿ` that the frame gives. -/
theorem trivialHomeomorph_snd_inv_apply
    (p : OrthonormalFrameB n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))) (i j : Fin n) :
    (((trivialHomeomorph B n p).2⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) i j = (p.basis j : EuclideanSpace ℝ (Fin n)) i :=
  trivialHomeomorph_snd_apply p j i

/-- For the trivial bundle with fibre `ℝⁿ` the action is right multiplication on the matrix
whose columns are the vectors of the frame. -/
theorem trivialHomeomorph_rotate (h : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : OrthonormalFrameB n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))) :
    (trivialHomeomorph B n (rotate h p)).2⁻¹ = (trivialHomeomorph B n p).2⁻¹ * h := by
  rw [rotate_eq_smul, trivialHomeomorph_smul, mul_inv_rev, inv_inv]

end Trivial

section Continuity

variable {B : Type*} {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace B] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- For a vector bundle the action is jointly continuous. -/
theorem continuous_rotate :
    Continuous (fun q : Matrix.orthogonalGroup (Fin n) ℝ × OrthonormalFrameB n E =>
      rotate q.1 q.2) := by
  have h : Continuous (fun q : Matrix.orthogonalGroup (Fin n) ℝ × OrthonormalFrameB n E =>
      q.1⁻¹ • q.2) := (continuous_inv.comp continuous_fst).smul continuous_snd
  exact h.congr (fun q => (rotate_eq_smul q.1 q.2).symm)

end Continuity

section Principal

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The frame bundle of a Riemannian vector bundle of rank `n` is a principal bundle for the
orthogonal group: every point of the base lies in the domain of a local trivialisation with
fibre `O(n)` that carries the action on frames to right multiplication on the second factor. -/
theorem exists_trivialization_rotate (x₀ : B) :
    ∃ e : Trivialization (Matrix.orthogonalGroup (Fin n) ℝ)
      (proj : OrthonormalFrameB n E → B), x₀ ∈ e.baseSet ∧
      ∀ p ∈ e.source, ∀ h : Matrix.orthogonalGroup (Fin n) ℝ,
        rotate h p ∈ e.source ∧ e (rotate h p) = ((e p).1, (e p).2 * h) := by
  obtain ⟨e, hx, he⟩ := isPrincipalBundle_proj (n := n) (E := E) x₀
  refine ⟨e, hx, fun p hp h => ?_⟩
  obtain ⟨h1, h2⟩ := he p hp h⁻¹
  rw [rotate_eq_smul]
  exact ⟨h1, by rw [h2, inv_inv]⟩

end Principal

end Bundle.FrameRotateSanity
