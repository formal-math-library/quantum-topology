import Canon.Published3.Manifold.ProjectiveBundle

/-!
# The tautological line bundle

Over the projective bundle of a vector bundle each point is a line, and these lines are the fibres
of a line bundle.

## Main definition

* `Published3.tautologicalBundle 𝕜 r E`: the tautological line bundle `𝒪(-1)` on the projective
  bundle of `E`.
-/

open Bundle Set
open scoped Manifold ContDiff LinearAlgebra.Projectivization

noncomputable section

namespace Published3

namespace ProjectiveBundle

section Line

variable {𝕜 B : Type*} [Field 𝕜] {r : ℕ} {E : B → Type*} [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)]

/-- The line that a point of the projective bundle is, as a subspace of the fibre of `E`. -/
def tautologicalLine (p : ProjectiveBundle 𝕜 r E) : Submodule 𝕜 (E p.proj) := p.line.submodule

theorem mem_tautologicalLine {p : ProjectiveBundle 𝕜 r E} {v : E p.proj} :
    v ∈ tautologicalLine p ↔ ∃ a : 𝕜, a • p.line.rep = v := by
  rw [tautologicalLine, Projectivization.submodule_eq, Submodule.mem_span_singleton]

end Line

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {r : ℕ} {B : Type*} [TopologicalSpace B]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace (Fin (r + 1) → 𝕜) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (Fin (r + 1) → 𝕜) E] [VectorBundle 𝕜 (Fin (r + 1) → 𝕜) E]
  (e e' : Trivialization (Fin (r + 1) → 𝕜) (π (Fin (r + 1) → 𝕜) E)) [MemTrivializationAtlas e]
  [MemTrivializationAtlas e'] (j j' : Fin (r + 1))

/-- The `j`-th coordinate, in the trivialisation `e`, of the vectors of the line `p`. -/
def lineCoord (p : ProjectiveBundle 𝕜 r E) : tautologicalLine p →ₗ[𝕜] 𝕜 :=
  LinearMap.proj j ∘ₗ (fibreEquiv e p.proj).toLinearMap ∘ₗ (tautologicalLine p).subtype

/-- The vector of the line `p` whose `j`-th coordinate in the trivialisation `e` is `1`. -/
def frame (p : ProjectiveBundle 𝕜 r E) : tautologicalLine p :=
  ⟨(vector e p j)⁻¹ • p.line.rep, mem_tautologicalLine.2 ⟨_, rfl⟩⟩

variable {e j} in
theorem lineCoord_frame {p : ProjectiveBundle 𝕜 r E} (hp : vector e p j ≠ 0) :
    lineCoord e j p (frame e j p) = 1 := by
  have h : lineCoord e j p (frame e j p) = (vector e p j)⁻¹ * vector e p j :=
    congrFun (map_smul (fibreEquiv e p.proj) _ _) j
  rw [h, inv_mul_cancel₀ hp]

variable {e j} in
theorem lineCoord_smul_frame {p : ProjectiveBundle 𝕜 r E} (hp : vector e p j ≠ 0)
    (v : tautologicalLine p) : lineCoord e j p v • frame e j p = v := by
  obtain ⟨_, hv⟩ := v
  obtain ⟨a, rfl⟩ := mem_tautologicalLine.1 hv
  have h : lineCoord e j p ⟨a • p.line.rep, hv⟩ = a * vector e p j :=
    congrFun (map_smul (fibreEquiv e p.proj) _ _) j
  refine Subtype.ext ?_
  rw [h]
  exact (smul_smul _ _ _).trans (by rw [mul_assoc, mul_inv_cancel₀ hp, mul_one])

variable {e e' j} in
theorem lineCoord_frame_change {p : ProjectiveBundle 𝕜 r E} (hp : p.proj ∈ e.baseSet)
    (hp' : p.proj ∈ e'.baseSet) (h0 : vector e p j ≠ 0) :
    lineCoord e' j' p (frame e j p) = changeVector e e' j (chart e j p) j' := by
  have h : lineCoord e' j' p (frame e j p) = (vector e p j)⁻¹ * vector e' p j' :=
    congrFun (map_smul (fibreEquiv e' p.proj) _ _) j'
  have h1 : e.coordChangeL 𝕜 e' p.proj (fibreEquiv e p.proj p.line.rep) =
      fibreEquiv e' p.proj p.line.rep := by
    rw [Trivialization.coe_coordChangeL e e' ⟨hp, hp'⟩, fibreEquiv, dif_pos hp, fibreEquiv,
      dif_pos hp']
    exact congrArg (e'.linearEquivAt 𝕜 p.proj hp')
      ((e.linearEquivAt 𝕜 p.proj hp).symm_apply_apply _)
  have h2 : changeVector e e' j (chart e j p) = (vector e p j)⁻¹ • vector e' p :=
    (congrArg (e.coordChangeL 𝕜 e' p.proj) (affineVector_affineCoord h0)).trans
      ((map_smul _ _ _).trans (congrArg _ h1))
  rw [h, h2, Pi.smul_apply, smul_eq_mul]

theorem continuousOn_chart : ContinuousOn (chart e j) (chart e j).source :=
  ((chartedSpaceCore 𝕜 r E).openPartialHomeomorph _ ⟨e, inferInstance, j, rfl⟩).continuousOn

/-- The trivialisation of the tautological lines by the `j`-th coordinate in the trivialisation `e`
of the vector bundle. -/
def lineTriv : Pretrivialization 𝕜 (π 𝕜 fun p : ProjectiveBundle 𝕜 r E => tautologicalLine p) where
  toFun v := (v.proj, lineCoord e j v.proj v.2)
  invFun y := ⟨y.1, y.2 • frame e j y.1⟩
  source := {v | v.proj ∈ (chart e j).source}
  target := (chart e j).source ×ˢ univ
  map_source' _ hv := ⟨hv, trivial⟩
  map_target' _ hy := hy.1
  left_inv' v hv := congrArg (TotalSpace.mk v.proj) (lineCoord_smul_frame hv.2 v.2)
  right_inv' y hy := Prod.ext rfl (by
    show lineCoord e j y.1 (y.2 • frame e j y.1) = y.2
    rw [map_smul, lineCoord_frame hy.1.2, smul_eq_mul, mul_one])
  open_target := (isOpen_chart_source e j).prod isOpen_univ
  baseSet := (chart e j).source
  open_baseSet := isOpen_chart_source e j
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

variable {e e' j j'} in
/-- The change between two trivialisations of the tautological lines. -/
theorem smul_id_eq_lineTriv {p : ProjectiveBundle 𝕜 r E}
    (hp : p ∈ (chart e j).source ∩ (chart e' j').source) (t : 𝕜) :
    (changeVector e e' j (chart e j p) j' • ContinuousLinearMap.id 𝕜 𝕜) t =
      (lineTriv e' j' ⟨p, (lineTriv e j).symm p t⟩).2 := by
  have h : (lineTriv e j).symm p t = t • frame e j p :=
    (Pretrivialization.symm_apply _ hp.1 t).trans (cast_eq _ _)
  rw [h]
  refine Eq.trans ?_ (map_smul (lineCoord e' j' p) t (frame e j p)).symm
  rw [lineCoord_frame_change j' hp.1.1 hp.2.1 hp.1.2]
  exact mul_comm _ _

end ProjectiveBundle

open ProjectiveBundle

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (r : ℕ) {B : Type*} [TopologicalSpace B]
  (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace (Fin (r + 1) → 𝕜) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (Fin (r + 1) → 𝕜) E] [VectorBundle 𝕜 (Fin (r + 1) → 𝕜) E]

/-- The **tautological line bundle** `𝒪(-1)` on the projective bundle of a vector bundle `E` of rank
`r + 1`. The fibre over a line in a fibre of `E` is this line. For a local trivialisation of `E` and
an index `j`, the `j`-th coordinate of vectors trivialises it over the lines on which this
coordinate is not zero.

See more: Randal-Williams, Characteristic classes and K-theory, Section 2.2; Wikipedia, Projective
bundle; Nicolaescu, Lectures on the Geometry of Manifolds, Example 2.1.35
Convention: the bundle is given by local trivialisations of its fibres, whose changes are continuous, and of class `C^n` if `E` is; the base field is any field with a norm. -/
def tautologicalBundle :
    VectorPrebundle 𝕜 𝕜 fun p : ProjectiveBundle 𝕜 r E => tautologicalLine p where
  pretrivializationAtlas := {τ | ∃ (e : Trivialization (Fin (r + 1) → 𝕜) (π (Fin (r + 1) → 𝕜) E))
    (_ : MemTrivializationAtlas e) (j : Fin (r + 1)), τ = lineTriv e j}
  pretrivialization_linear' := by
    rintro _ ⟨e, _, j, rfl⟩
    exact ⟨fun p _ => (lineCoord e j p).isLinear⟩
  pretrivializationAt p := lineTriv (trivializationAt (Fin (r + 1) → 𝕜) E p.proj)
    (exists_vector_ne_zero (trivializationAt (Fin (r + 1) → 𝕜) E p.proj) p).choose
  mem_base_pretrivializationAt p := ⟨mem_baseSet_trivializationAt _ _ _,
    (exists_vector_ne_zero (trivializationAt (Fin (r + 1) → 𝕜) E p.proj) p).choose_spec⟩
  pretrivialization_mem_atlas p := ⟨_, inferInstance, _, rfl⟩
  exists_coordChange := by
    rintro _ ⟨e, _, j, rfl⟩ _ ⟨e', _, j', rfl⟩
    exact ⟨fun p => changeVector e e' j (chart e j p) j' • ContinuousLinearMap.id 𝕜 𝕜,
      ((continuousOn_pi.1 (continuousOn_changeVector e e' j) j').comp
        ((continuousOn_chart e j).mono inter_subset_left)
          fun p hp => ⟨⟨hp.1.1, hp.2.1⟩, trivial⟩).smul continuousOn_const,
      fun p hp t => smul_id_eq_lineTriv hp t⟩
  totalSpaceMk_isInducing p := by
    set e := trivializationAt (Fin (r + 1) → 𝕜) E p.proj
    have hp : p.proj ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    set j := (exists_vector_ne_zero e p).choose
    have hj : vector e p j ≠ 0 := (exists_vector_ne_zero e p).choose_spec
    set A := e.continuousLinearEquivAt 𝕜 p.proj hp
    have hA (v : E p.proj) : fibreEquiv e p.proj v = A v := by
      rw [fibreEquiv, dif_pos hp]
      rfl
    refine (Function.LeftInverse.isEmbedding (f := fun y : ProjectiveBundle 𝕜 r E × 𝕜 =>
      y.2 • frame e j p) (g := fun v => (p, lineCoord e j p v)) (lineCoord_smul_frame hj)
        ?_ ?_).isInducing
    · have h (y : ProjectiveBundle 𝕜 r E × 𝕜) :
          ((y.2 • frame e j p : tautologicalLine p) : E p.proj) =
            A.symm (y.2 • A (frame e j p)) := by
        rw [map_smul, A.symm_apply_apply]
        rfl
      exact continuous_induced_rng.2 ((A.symm.continuous.comp
        (continuous_snd.smul continuous_const)).congr fun y => (h y).symm)
    · exact continuous_const.prodMk (((continuous_apply j).comp
        (A.continuous.comp continuous_subtype_val)).congr fun v => congrFun (hA v).symm j)

end Published3
