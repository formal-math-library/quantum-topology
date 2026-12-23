import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# The projective bundle of a vector bundle

The lines in the fibres of a vector bundle `E` over a manifold `B` form a manifold `P(E)`, a bundle
of projective spaces over `B`.

## Main definitions

* `Published3.ProjectiveBundle 𝕜 r E`: the set of the lines in the fibres of a vector bundle `E` of
  rank `r + 1`.
* `Published3.ProjectiveBundle.chartedSpace`: the projective bundle as a manifold.
-/

open Bundle Set
open scoped Manifold ContDiff LinearAlgebra.Projectivization

noncomputable section

namespace Published3

/-- The points of the projective bundle of a vector bundle `E` of rank `r + 1`: the lines through
the origin in the fibres of `E`. The number `r` serves to find the charts. -/
@[nolint unusedArguments]
def ProjectiveBundle (𝕜 : Type*) [Field 𝕜] (_r : ℕ) {B : Type*} (E : B → Type*)
    [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] : Type _ :=
  Σ x, ℙ 𝕜 (E x)

namespace ProjectiveBundle

section Points

variable {𝕜 : Type*} [Field 𝕜] {r : ℕ} {B : Type*} {E : B → Type*} [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)]

/-- The point of the base over which a line lies. -/
def proj (p : ProjectiveBundle 𝕜 r E) : B := p.1

/-- The line of a point as a point of the projective space of the fibre. -/
def line (p : ProjectiveBundle 𝕜 r E) : ℙ 𝕜 (E p.proj) := p.2

/-- The point given by a line in the fibre over `x`. -/
def mk (x : B) (l : ℙ 𝕜 (E x)) : ProjectiveBundle 𝕜 r E := ⟨x, l⟩

end Points

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {r : ℕ}

/-- The affine coordinates of the line through `w`: the quotients of the coordinates by the `j`-th
one. -/
def affineCoord (j : Fin (r + 1)) (w : Fin (r + 1) → 𝕜) : Fin r → 𝕜 :=
  fun i => w (j.succAbove i) / w j

/-- The vector with the `j`-th coordinate `1` and the affine coordinates `t`. -/
def affineVector (j : Fin (r + 1)) (t : Fin r → 𝕜) : Fin (r + 1) → 𝕜 :=
  j.insertNth (α := fun _ => 𝕜) 1 t

theorem affineVector_same (j : Fin (r + 1)) (t : Fin r → 𝕜) : affineVector j t j = 1 :=
  Fin.insertNth_apply_same (α := fun _ => 𝕜) j 1 t

theorem affineVector_ne_zero (j : Fin (r + 1)) (t : Fin r → 𝕜) : affineVector j t ≠ 0 := fun h =>
  one_ne_zero ((affineVector_same j t).symm.trans (congrFun h j))

theorem affineCoord_affineVector (j : Fin (r + 1)) (t : Fin r → 𝕜) :
    affineCoord j (affineVector j t) = t := funext fun i => by
  rw [affineCoord, affineVector_same, div_one]
  exact Fin.insertNth_apply_succAbove (α := fun _ => 𝕜) j 1 t i

theorem affineVector_affineCoord {j : Fin (r + 1)} {w : Fin (r + 1) → 𝕜} (hw : w j ≠ 0) :
    affineVector j (affineCoord j w) = (w j)⁻¹ • w := funext fun i => by
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
  · rw [affineVector_same, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hw]
  · rw [affineVector, Fin.insertNth_apply_succAbove, affineCoord, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul]

theorem affineCoord_smul (j : Fin (r + 1)) {a : 𝕜} (ha : a ≠ 0) (w : Fin (r + 1) → 𝕜) :
    affineCoord j (a • w) = affineCoord j w := funext fun _ => mul_div_mul_left _ _ ha

theorem contDiff_affineVector (n : ℕ∞ω) (j : Fin (r + 1)) :
    ContDiff 𝕜 n (affineVector j : (Fin r → 𝕜) → Fin (r + 1) → 𝕜) := contDiff_pi.2 fun i => by
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
  · simpa only [affineVector_same] using contDiff_const
  · simpa only [affineVector, Fin.insertNth_apply_succAbove] using contDiff_apply 𝕜 𝕜 i

theorem contDiffOn_affineCoord (n : ℕ∞ω) (j : Fin (r + 1)) :
    ContDiffOn 𝕜 n (affineCoord j : (Fin (r + 1) → 𝕜) → Fin r → 𝕜) {w | w j ≠ 0} :=
  contDiffOn_pi.2 fun i => (contDiff_apply 𝕜 𝕜 (j.succAbove i)).contDiffOn.div
    (contDiff_apply 𝕜 𝕜 j).contDiffOn fun _ hw => hw

variable {B : Type*} [TopologicalSpace B] {E : B → Type*} [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)] [TopologicalSpace (TotalSpace (Fin (r + 1) → 𝕜) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (Fin (r + 1) → 𝕜) E]
  [VectorBundle 𝕜 (Fin (r + 1) → 𝕜) E]
  (e e' : Trivialization (Fin (r + 1) → 𝕜) (π (Fin (r + 1) → 𝕜) E)) [MemTrivializationAtlas e]
  [MemTrivializationAtlas e'] (j j' : Fin (r + 1))

open Classical in
/-- The fibre over `x` in the trivialisation `e`. Outside the domain of `e` it is replaced by the
preferred trivialisation at `x`. -/
def fibreEquiv (x : B) : E x ≃ₗ[𝕜] (Fin (r + 1) → 𝕜) :=
  if h : x ∈ e.baseSet then e.linearEquivAt 𝕜 x h
  else (trivializationAt (Fin (r + 1) → 𝕜) E x).linearEquivAt 𝕜 x
    (mem_baseSet_trivializationAt _ _ x)

/-- The line over `x` with the affine coordinates `t` in the trivialisation `e`. -/
def lineAt (x : B) (t : Fin r → 𝕜) : ProjectiveBundle 𝕜 r E :=
  mk x (Projectivization.mk 𝕜 ((fibreEquiv e x).symm (affineVector j t))
    fun h => affineVector_ne_zero j t ((fibreEquiv e x).symm.map_eq_zero_iff.1 h))

/-- The vector that represents the line `p` in the trivialisation `e`, up to a factor. -/
def vector (p : ProjectiveBundle 𝕜 r E) : Fin (r + 1) → 𝕜 :=
  fibreEquiv e p.proj p.line.rep

theorem vector_mk (x : B) (l : ℙ 𝕜 (E x)) :
    vector e (mk x l : ProjectiveBundle 𝕜 r E) = fibreEquiv e x l.rep := rfl

theorem exists_vector_lineAt (x : B) (t : Fin r → 𝕜) :
    ∃ a : 𝕜, a ≠ 0 ∧ vector e' (lineAt e j x t) =
      a • fibreEquiv e' x ((fibreEquiv e x).symm (affineVector j t)) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜
    ((fibreEquiv e x).symm (affineVector j t))
    fun h => affineVector_ne_zero j t ((fibreEquiv e x).symm.map_eq_zero_iff.1 h)
  exact ⟨a, a.ne_zero, by rw [lineAt, vector_mk, ← ha, Units.smul_def, map_smul]⟩

variable {e j} in
theorem lineAt_affineCoord {p : ProjectiveBundle 𝕜 r E} (hp : vector e p j ≠ 0) :
    lineAt e j p.proj (affineCoord j (vector e p)) = p := by
  refine congrArg (mk p.proj) (Eq.trans ?_ p.line.mk_rep)
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨(vector e p j)⁻¹, ?_⟩
  rw [affineVector_affineCoord hp, map_smul, vector, LinearEquiv.symm_apply_apply]

/-- The chart of the projective bundle given by a trivialisation `e` of `E` and the `j`-th affine
chart of projective space. -/
def chart : PartialEquiv (ProjectiveBundle 𝕜 r E) (B × (Fin r → 𝕜)) where
  toFun p := (p.proj, affineCoord j (vector e p))
  invFun y := lineAt e j y.1 y.2
  source := {p | p.proj ∈ e.baseSet ∧ vector e p j ≠ 0}
  target := {y | y.1 ∈ e.baseSet}
  map_source' _ hp := hp.1
  map_target' y hy := by
    obtain ⟨a, ha, h⟩ := exists_vector_lineAt e e j y.1 y.2
    refine ⟨hy, ?_⟩
    rw [h, LinearEquiv.apply_symm_apply, Pi.smul_apply, affineVector_same, smul_eq_mul, mul_one]
    exact ha
  left_inv' _ hp := lineAt_affineCoord hp.2
  right_inv' y _ := by
    obtain ⟨a, ha, h⟩ := exists_vector_lineAt e e j y.1 y.2
    refine Prod.ext rfl ?_
    rw [h, LinearEquiv.apply_symm_apply, affineCoord_smul j ha, affineCoord_affineVector]

/-- The vector with the affine coordinates `y.2`, carried from the trivialisation `e` to `e'`. -/
def changeVector (y : B × (Fin r → 𝕜)) : Fin (r + 1) → 𝕜 :=
  e.coordChangeL 𝕜 e' y.1 (affineVector j y.2)

theorem exists_vector_eq_changeVector {y : B × (Fin r → 𝕜)} (hy : y.1 ∈ e.baseSet ∩ e'.baseSet) :
    ∃ a : 𝕜, a ≠ 0 ∧ vector e' (lineAt e j y.1 y.2) = a • changeVector e e' j y := by
  obtain ⟨a, ha, h⟩ := exists_vector_lineAt e e' j y.1 y.2
  refine ⟨a, ha, h.trans ?_⟩
  rw [changeVector, fibreEquiv, dif_pos hy.2, fibreEquiv, dif_pos hy.1,
    Trivialization.coe_coordChangeL e e' hy]
  rfl

theorem chart_trans_source : ((chart e j).symm.trans (chart e' j')).source =
    {y | y ∈ (e.baseSet ∩ e'.baseSet) ×ˢ univ ∧ changeVector e e' j y j' ≠ 0} := by
  ext y
  have key (hy : y.1 ∈ e.baseSet ∩ e'.baseSet) :
      vector e' (lineAt e j y.1 y.2) j' ≠ 0 ↔ changeVector e e' j y j' ≠ 0 := by
    obtain ⟨a, ha, h⟩ := exists_vector_eq_changeVector e e' j hy
    rw [h, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right ha]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨⟨h1, h2⟩, trivial⟩, (key ⟨h1, h2⟩).1 h3⟩,
    fun ⟨⟨⟨h1, h2⟩, _⟩, h3⟩ => ⟨h1, h2, (key ⟨h1, h2⟩).2 h3⟩⟩

theorem chart_trans_apply {y : B × (Fin r → 𝕜)} (hy : y.1 ∈ e.baseSet ∩ e'.baseSet) :
    (chart e j).symm.trans (chart e' j') y = (y.1, affineCoord j' (changeVector e e' j y)) := by
  obtain ⟨a, ha, h⟩ := exists_vector_eq_changeVector e e' j hy
  exact Prod.ext rfl ((congrArg (affineCoord j') h).trans (affineCoord_smul j' ha _))

theorem continuousOn_changeVector :
    ContinuousOn (changeVector e e' j) ((e.baseSet ∩ e'.baseSet) ×ˢ univ) :=
  ((continuousOn_coordChange 𝕜 e e').comp continuousOn_fst fun _ hy => hy.1).clm_apply
    ((contDiff_affineVector 0 j).continuous.comp continuous_snd).continuousOn

theorem exists_vector_ne_zero (p : ProjectiveBundle 𝕜 r E) : ∃ j, vector e p j ≠ 0 :=
  Function.ne_iff.1 ((fibreEquiv e p.proj).map_ne_zero_iff.2 p.line.rep_nonzero)

variable (𝕜 r E) in
/-- The charts of the projective bundle. -/
def chartedSpaceCore : ChartedSpaceCore (B × (Fin r → 𝕜)) (ProjectiveBundle 𝕜 r E) where
  atlas := {φ | ∃ (e : Trivialization (Fin (r + 1) → 𝕜) (π (Fin (r + 1) → 𝕜) E))
    (_ : MemTrivializationAtlas e) (j : Fin (r + 1)), φ = chart e j}
  chartAt p := chart (trivializationAt (Fin (r + 1) → 𝕜) E p.proj)
    (exists_vector_ne_zero (trivializationAt (Fin (r + 1) → 𝕜) E p.proj) p).choose
  mem_chart_source p := ⟨mem_baseSet_trivializationAt _ _ _,
    (exists_vector_ne_zero (trivializationAt (Fin (r + 1) → 𝕜) E p.proj) p).choose_spec⟩
  chart_mem_atlas p := ⟨_, inferInstance, _, rfl⟩
  open_source := by
    rintro _ _ ⟨e, _, j, rfl⟩ ⟨e', _, j', rfl⟩
    rw [chart_trans_source]
    exact (continuousOn_changeVector e e' j).isOpen_inter_preimage
      ((e.open_baseSet.inter e'.open_baseSet).prod isOpen_univ)
      (isOpen_compl_singleton.preimage (continuous_apply j'))
  continuousOn_toFun := by
    rintro _ _ ⟨e, _, j, rfl⟩ ⟨e', _, j', rfl⟩
    rw [chart_trans_source]
    refine ContinuousOn.congr ?_ fun y hy => chart_trans_apply e e' j j' hy.1.1
    exact continuousOn_fst.prodMk ((contDiffOn_affineCoord 0 j').continuousOn.comp
      ((continuousOn_changeVector e e' j).mono fun _ hy => hy.1) fun _ hy => hy.2)

instance : TopologicalSpace (ProjectiveBundle 𝕜 r E) := (chartedSpaceCore 𝕜 r E).toTopologicalSpace

instance chartedSpace' : ChartedSpace (B × (Fin r → 𝕜)) (ProjectiveBundle 𝕜 r E) :=
  (chartedSpaceCore 𝕜 r E).toChartedSpace

theorem isOpen_chart_source : IsOpen (chart e j).source :=
  (chartedSpaceCore 𝕜 r E).open_source' ⟨e, inferInstance, j, rfl⟩

variable {HB : Type*} [TopologicalSpace HB] [ChartedSpace HB B]

/-- The **projective bundle** `P(E)` of a vector bundle `E` of rank `r + 1` on a manifold `B`, as a
manifold. Its points are the lines through the origin in the fibres of `E`, so that it lies over `B`
with the projective space of `E x` as the fibre over `x`. For a local trivialisation of `E` and an
index `j` it has the chart that sends the line through the vector `v` of `E x` with the coordinates
`v 0, …, v r` to `x`, in a chart of `B`, and the quotients `v i / v j`, `i ≠ j`. If `B` and `E` are
of class `C^n`, then so is `P(E)`; in particular it is a complex manifold if `E` is a holomorphic
vector bundle on a complex manifold.

Original citation: Bott, Tu, Differential Forms in Algebraic Topology.
See more: Randal-Williams, Characteristic classes and K-theory, Section 2.2; Benedetti, Lectures on
Differential Topology, arXiv:1907.10297
Convention: the points are lines and not hyperplanes; the base field is any field with a norm, where the source has `ℂ`. -/
instance chartedSpace : ChartedSpace (ModelProd HB (Fin r → 𝕜)) (ProjectiveBundle 𝕜 r E) :=
  ChartedSpace.comp _ (B × (Fin r → 𝕜)) _

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] (I : ModelWithCorners 𝕜 EB HB)
  (n : ℕ∞ω)

/-- The changes of coordinates of class `C^n` of the product of the base with a vector space. -/
def smoothPregroupoid : Pregroupoid (B × (Fin r → 𝕜)) where
  property f s := ContMDiffOn (I.prod 𝓘(𝕜, Fin r → 𝕜)) (I.prod 𝓘(𝕜, Fin r → 𝕜)) n f s
  comp hf hg _ _ _ := hg.comp (hf.mono inter_subset_left) fun _ hx => hx.2
  id_mem := contMDiffOn_id
  locality _ h := contMDiffOn_of_locally_contMDiffOn h
  congr _ h hf := hf.congr h

variable [ContMDiffVectorBundle n (Fin (r + 1) → 𝕜) E I]

theorem contMDiffOn_changeVector : ContMDiffOn (I.prod 𝓘(𝕜, Fin r → 𝕜)) 𝓘(𝕜, Fin (r + 1) → 𝕜) n
    (changeVector e e' j) ((e.baseSet ∩ e'.baseSet) ×ˢ univ) :=
  ((contMDiffOn_coordChangeL e e').comp contMDiffOn_fst fun _ hy => hy.1).clm_apply
    ((contDiff_affineVector n j).contMDiff.comp contMDiff_snd).contMDiffOn

theorem contMDiffOn_chart_trans : ContMDiffOn (I.prod 𝓘(𝕜, Fin r → 𝕜)) (I.prod 𝓘(𝕜, Fin r → 𝕜)) n
    ((chart e j).symm.trans (chart e' j')) ((chart e j).symm.trans (chart e' j')).source := by
  rw [chart_trans_source]
  refine ContMDiffOn.congr ?_ fun y hy => chart_trans_apply e e' j j' hy.1.1
  exact contMDiffOn_fst.prodMk ((contDiffOn_affineCoord n j').contMDiffOn.comp
    ((contMDiffOn_changeVector e e' j I n).mono fun _ hy => hy.1) fun _ hy => hy.2)

theorem hasGroupoid :
    HasGroupoid (ProjectiveBundle 𝕜 r E) (smoothPregroupoid (r := r) (B := B) I n).groupoid :=
  hasGroupoid_of_pregroupoid _ fun {f f'} hf hf' => by
    obtain ⟨_, ⟨_, rfl⟩, _, ⟨⟨e, _, j, rfl⟩, rfl⟩, rfl⟩ := hf
    obtain ⟨_, ⟨_, rfl⟩, _, ⟨⟨e', _, j', rfl⟩, rfl⟩, rfl⟩ := hf'
    exact contMDiffOn_chart_trans e e' j j' I n

instance [IsManifold I n B] : IsManifold (I.prod 𝓘(𝕜, Fin r → 𝕜)) n (ProjectiveBundle 𝕜 r E) := by
  have := hasGroupoid (r := r) (E := E) I n
  refine { StructureGroupoid.HasGroupoid.comp (smoothPregroupoid (r := r) (B := B) I n).groupoid
    ?_ with }
  intro f hf
  rw [mem_groupoid_of_pregroupoid] at hf
  exact (isLocalStructomorphOn_contDiffGroupoid_iff f).2 hf

end ProjectiveBundle

end Published3
