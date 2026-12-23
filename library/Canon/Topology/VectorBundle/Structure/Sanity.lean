import Canon.Topology.VectorBundle.Structure
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle

open Bundle MulOpposite Set Filter Topology

universe u

noncomputable section

namespace Bundle.OrthogonalStructure

variable (B : Type*) [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The trivial bundle `B × F` has an orthogonal structure containing its standard chart
`⟨b, v⟩ ↦ (b, v)` (the charts linear on fibres and isometric to it).
Catalogue: ht-def-vector-bundle-with-orthogonal-structure. -/
theorem exists_trivial :
    ∃ s : OrthogonalStructure F (Trivial B F), Trivial.trivialization B F ∈ s.atlas := by
  let S : Set (Trivialization F (π F (Trivial B F))) :=
    {e | (∀ x ∈ e.baseSet, IsLinearMap ℝ fun v : Trivial B F x => (e ⟨x, v⟩).2) ∧
      ∀ x ∈ e.baseSet, ∀ v w : F, inner ℝ (e ⟨x, v⟩).2 (e ⟨x, w⟩).2 = inner ℝ v w}
  have h0 : Trivial.trivialization B F ∈ S :=
    ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
  exact ⟨⟨S, fun b => ⟨_, h0, mem_univ b⟩, fun _ he => he.1,
    fun _ he _ he' x hx hx' v w => (he.2 x hx v w).trans (he'.2 x hx' v w).symm,
    fun _ hlin hc => ⟨hlin, fun x hx v w => hc _ h0 x hx (mem_univ x) v w⟩⟩, h0⟩

variable {B F}

/-- In an orthogonal structure on `B × F` containing the standard chart, every chart is a
fibrewise isometry `‖e ⟨x, v⟩‖ = ‖v‖` (so `v ↦ 2v` is never a chart).
Catalogue: ht-def-vector-bundle-with-orthogonal-structure. -/
theorem norm_eq (s : OrthogonalStructure F (Trivial B F))
    (hs : Trivial.trivialization B F ∈ s.atlas) {e : Trivialization F (π F (Trivial B F))}
    (he : e ∈ s.atlas) {x : B} (hx : x ∈ e.baseSet) (v : F) : ‖(e ⟨x, v⟩).2‖ = ‖v‖ := by
  have h : inner ℝ (e ⟨x, v⟩).2 (e ⟨x, v⟩).2 = inner ℝ v v :=
    s.inner_eq e he _ hs x hx (mem_univ x) v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- Two orthogonal structures on `B × F` containing the standard chart are equal (the atlas is
maximal, so a structure is determined by any one of its charts).
Catalogue: ht-def-vector-bundle-with-orthogonal-structure. -/
theorem eq_of_trivialization_mem (s t : OrthogonalStructure F (Trivial B F))
    (hs : Trivial.trivialization B F ∈ s.atlas) (ht : Trivial.trivialization B F ∈ t.atlas) :
    s = t := by
  have key : ∀ s t : OrthogonalStructure F (Trivial B F), Trivial.trivialization B F ∈ s.atlas →
      Trivial.trivialization B F ∈ t.atlas → s.atlas ⊆ t.atlas :=
    fun s t hs ht e he => t.maximal e (s.isLinear e he) fun e' he' x hx hx' v w =>
      (s.inner_eq e he _ hs x hx (mem_univ x) v w).trans
        (t.inner_eq _ ht e' he' x (mem_univ x) hx' v w)
  have h := Subset.antisymm (key s t hs ht) (key t s ht hs)
  cases s; cases t; cases h; rfl

end Bundle.OrthogonalStructure

namespace Bundle.HermitianStructure

variable (B : Type*) [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The trivial bundle `B × F` has a hermitian structure containing its standard chart.
Catalogue: ht-def-complex-vector-bundle-with-hermitian-structure. -/
theorem exists_trivial :
    ∃ s : HermitianStructure F (Trivial B F), Trivial.trivialization B F ∈ s.atlas := by
  let S : Set (Trivialization F (π F (Trivial B F))) :=
    {e | (∀ x ∈ e.baseSet, IsLinearMap ℂ fun v : Trivial B F x => (e ⟨x, v⟩).2) ∧
      ∀ x ∈ e.baseSet, ∀ v w : F, inner ℂ (e ⟨x, v⟩).2 (e ⟨x, w⟩).2 = inner ℂ v w}
  have h0 : Trivial.trivialization B F ∈ S :=
    ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
  exact ⟨⟨S, fun b => ⟨_, h0, mem_univ b⟩, fun _ he => he.1,
    fun _ he _ he' x hx hx' v w => (he.2 x hx v w).trans (he'.2 x hx' v w).symm,
    fun _ hlin hc => ⟨hlin, fun x hx v w => hc _ h0 x hx (mem_univ x) v w⟩⟩, h0⟩

variable {B F}

/-- In a hermitian structure on `B × F` containing the standard chart, every chart is a fibrewise
isometry `‖e ⟨x, v⟩‖ = ‖v‖`.
Catalogue: ht-def-complex-vector-bundle-with-hermitian-structure. -/
theorem norm_eq (s : HermitianStructure F (Trivial B F))
    (hs : Trivial.trivialization B F ∈ s.atlas) {e : Trivialization F (π F (Trivial B F))}
    (he : e ∈ s.atlas) {x : B} (hx : x ∈ e.baseSet) (v : F) : ‖(e ⟨x, v⟩).2‖ = ‖v‖ := by
  have h : inner ℂ (e ⟨x, v⟩).2 (e ⟨x, v⟩).2 = inner ℂ v v :=
    s.inner_eq e he _ hs x hx (mem_univ x) v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖(e ⟨x, v⟩).2‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'

/-- Two hermitian structures on `B × F` containing the standard chart are equal.
Catalogue: ht-def-complex-vector-bundle-with-hermitian-structure. -/
theorem eq_of_trivialization_mem (s t : HermitianStructure F (Trivial B F))
    (hs : Trivial.trivialization B F ∈ s.atlas) (ht : Trivial.trivialization B F ∈ t.atlas) :
    s = t := by
  have key : ∀ s t : HermitianStructure F (Trivial B F), Trivial.trivialization B F ∈ s.atlas →
      Trivial.trivialization B F ∈ t.atlas → s.atlas ⊆ t.atlas :=
    fun s t hs ht e he => t.maximal e (s.isLinear e he) fun e' he' x hx hx' v w =>
      (s.inner_eq e he _ hs x hx (mem_univ x) v w).trans
        (t.inner_eq _ ht e' he' x (mem_univ x) hx' v w)
  have h := Subset.antisymm (key s t hs ht) (key t s ht hs)
  cases s; cases t; cases h; rfl

end Bundle.HermitianStructure

namespace PrincipalBundle

/-- The chart `id : B × G → B × G` of the product over `B`. -/
def prodTrivialization (G B : Type u) [TopologicalSpace G] [TopologicalSpace B] :
    Trivialization G (Prod.fst : B × G → B) where
  toOpenPartialHomeomorph := (Homeomorph.refl (B × G)).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := univ_prod_univ.symm
  proj_toFun _ _ := rfl

/-- The right action `(b, x)·g = (b, x g)` of `G` on `B × G`. -/
@[instance_reducible]
def prodRightAction (G B : Type u) [Group G] : MulAction Gᵐᵒᵖ (B × G) where
  smul g p := (p.1, p.2 * g.unop)
  one_smul p := Prod.ext rfl (mul_one p.2)
  mul_smul g h p := Prod.ext rfl (mul_assoc p.2 h.unop g.unop).symm

attribute [local instance] prodRightAction

/-- The trivial principal `G`-bundle `B × G → B`, `(b, x)·g = (b, x g)`. -/
def prodTrivialBundle (G B : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] : PrincipalBundle.{u} G B where
  E := B × G
  continuousSMul :=
    ⟨continuous_snd.fst.prodMk (continuous_snd.snd.mul (continuous_unop.comp continuous_fst))⟩
  proj := Prod.fst
  proj_smul _ _ := rfl
  exists_trivialization b := ⟨prodTrivialization G B, mem_univ b, fun _ _ _ => rfl⟩

/-- The structure group of the trivial principal `G`-bundle `B × G` reduces to the trivial
subgroup `{e}`, by `B × {e} → B × G`.
Catalogue: ht-def-reduction-of-structure-group. -/
theorem nonempty_reduction_trivialBundle_bot (G B : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace B] :
    Nonempty ((prodTrivialBundle G B).Reduction
      (⟨(⊥ : Subgroup G).subtype, continuous_subtype_val⟩ : (⊥ : Subgroup G) →ₜ* G)) :=
  ⟨{ Q := prodTrivialBundle (⊥ : Subgroup G) B
     toFun := fun p => (p.1, (p.2 : G))
     continuous_toFun := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
     proj_toFun := fun _ => rfl
     toFun_smul := fun _ _ => rfl }⟩

variable {H G : Type*} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] {B : Type*}
  [TopologicalSpace B]

/-- Every principal `G`-bundle reduces along the identity `G → G`, by the identity map.
Catalogue: ht-def-reduction-of-structure-group. -/
theorem nonempty_reduction_id (P : PrincipalBundle.{u} G B) :
    Nonempty (P.Reduction (ContinuousMonoidHom.id G)) :=
  ⟨⟨P, id, continuous_id, fun _ => rfl, fun _ _ => rfl⟩⟩

/-- A reduction of `P` along a homomorphism from a trivial group gives a continuous global section
of `P` (the classical characterisation of reductions to `{e}` as trivializations).
Catalogue: ht-def-reduction-of-structure-group. -/
theorem Reduction.exists_section [Subsingleton H] {ρ : H →ₜ* G} {P : PrincipalBundle.{u} G B}
    (R : P.Reduction ρ) : ∃ s : B → P.E, Continuous s ∧ ∀ b, P.proj (s b) = b := by
  have hinj : ∀ q q' : R.Q.E, R.Q.proj q = R.Q.proj q' → q = q' := by
    intro q q' h
    obtain ⟨e, he, -⟩ := R.Q.exists_trivialization (R.Q.proj q)
    have hq : q ∈ e.source := e.mem_source.2 he
    have hq' : q' ∈ e.source := e.mem_source.2 (h ▸ he)
    exact e.toOpenPartialHomeomorph.injOn hq hq'
      (Prod.ext ((e.coe_fst hq).trans (h.trans (e.coe_fst hq').symm)) (Subsingleton.elim _ _))
  choose e he _ using R.Q.exists_trivialization
  have hsQ : ∀ b, R.Q.proj ((e b).toOpenPartialHomeomorph.symm (b, 1)) = b :=
    fun b => (e b).proj_symm_apply' (he b)
  refine ⟨fun b => R.toFun ((e b).toOpenPartialHomeomorph.symm (b, 1)),
    R.continuous_toFun.comp (continuous_iff_continuousAt.2 fun b => ?_),
    fun b => (R.proj_toFun _).trans (hsQ b)⟩
  have hc : ContinuousAt (fun x => (e b).toOpenPartialHomeomorph.symm (x, (1 : H))) b :=
    ((e b).toOpenPartialHomeomorph.continuousAt_symm ((e b).mem_target.2 (he b))).comp
      (continuous_id.prodMk continuous_const).continuousAt
  refine hc.congr ?_
  filter_upwards [(e b).open_baseSet.mem_nhds (he b)] with x hx
  exact hinj _ _ (by rw [(e b).proj_symm_apply' hx, hsQ])

/-- The image of a reduction meets every fibre of `P`: followed by the projection of `P`, the map
of a reduction is onto the base. -/
theorem Reduction.surjective_proj_comp_toFun {ρ : H →ₜ* G} {P : PrincipalBundle.{u} G B}
    (R : P.Reduction ρ) : Function.Surjective (P.proj ∘ R.toFun) := by
  intro b
  obtain ⟨e, he, -⟩ := R.Q.exists_trivialization b
  exact ⟨e.toOpenPartialHomeomorph.symm (b, 1),
    (R.proj_toFun _).trans (e.proj_symm_apply' he)⟩

end PrincipalBundle

namespace Bundle

/-- The empty structure imposes no reduction: its structure map `O → O` is bijective
(a framing, `Gₙ = 1`, or an orientation, `Gₙ = SO(n)`, is not).
Catalogue: ht-def-empty-structure-on-a-vector-bundle. -/
theorem emptyStructure_bijective : Function.Bijective emptyStructure :=
  ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

/-- The stabilisation square of the empty structure (Davis–Kirk, Exercise 136, for `Gₙ = O(n)`),
read in `O`: going `O(n) → O(n + 1) → O` by `A ↦ diag(A, 1)` and the level-`(n + 1)` map of the
empty structure is the level-`n` inclusion `O(n) → O`, the structure map `Gₙ → O(n)` being the
identity.
Catalogue: ht-def-empty-structure-on-a-vector-bundle. -/
theorem emptyStructure_mk_stabilize (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    emptyStructure (Quotient.mk _ ⟨n + 1, Matrix.orthogonalGroup.stabilize n A⟩) =
      (Quotient.mk _ ⟨n, A⟩ : StableOrthogonalGroup) := by
  refine ((DirectLimit.eq_of_le (⟨n, A⟩ : Σ d, Matrix.orthogonalGroup (Fin d) ℝ) (n + 1)
    n.le_succ).trans ?_).symm
  rw [MonoidHom.natLERec_apply, Nat.leRecOn_succ']
  rfl

/-- The case `n = 0`: `O(0)` is trivial, so the level-`0` map of the empty structure is trivial.
Catalogue: ht-def-empty-structure-on-a-vector-bundle. -/
theorem emptyStructure_mk_zero (A : Matrix.orthogonalGroup (Fin 0) ℝ) :
    emptyStructure (Quotient.mk _ ⟨0, A⟩ : StableOrthogonalGroup) = 1 := by
  rw [Subsingleton.elim A 1]
  exact (DirectLimit.one_def 0).symm

section StableTangent

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [IsTopologicalGroup StableOrthogonalGroup]

/-- A manifold carries a stable tangent structure for `emptyStructure` as soon as it carries
some stable `G`-structure: push the transition functions along `ρ : G → O` (the empty
structure is the weakest stable structure).
Catalogue: ht-def-empty-structure-on-a-vector-bundle. -/
theorem nonempty_stableTangentGStructure_emptyStructure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →ₜ* StableOrthogonalGroup}
    (s : Manifold.StableTangentGStructure I M ρ) :
    Nonempty (Manifold.StableTangentGStructure I M emptyStructure) :=
  Nonempty.map (fun r : Manifold.TangentReduction I M ρ => Quot.mk _
    { U := r.U
      isOpen_U := r.isOpen_U
      mem_U := r.mem_U
      transition := fun a b y => ρ (r.transition a b y)
      continuousOn_transition := fun a b =>
        ρ.continuous.comp_continuousOn (r.continuousOn_transition a b)
      transition_self := fun a y hy => by rw [r.transition_self a y hy, map_one]
      transition_comp := fun a b c y ha hb hc => by
        rw [← map_mul, r.transition_comp a b c y ha hb hc]
      chart := r.chart
      U_subset := r.U_subset
      frame := r.frame
      continuousOn_frame := r.continuousOn_frame
      spec := r.spec }) (Quot.inductionOn s fun r => ⟨r⟩)

end StableTangent

/-- The stable tangent bundle of `ℝⁿ` carries the empty structure (one chart, trivial frames).
Catalogue: ht-def-empty-structure-on-a-vector-bundle. -/
theorem nonempty_stableTangentGStructure_euclideanSpace (n : ℕ)
    [IsTopologicalGroup StableOrthogonalGroup] :
    Nonempty (Manifold.StableTangentGStructure (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin n)) emptyStructure) :=
  ⟨Quot.mk _
    { U := fun _ => univ
      isOpen_U := fun _ => isOpen_univ
      mem_U := fun _ => trivial
      transition := fun _ _ _ => 1
      continuousOn_transition := fun _ _ => continuousOn_const
      transition_self := fun _ _ _ => rfl
      transition_comp := fun _ _ _ _ _ _ _ => mul_one 1
      chart := fun _ => ⟨chartAt (EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin n)),
        chart_mem_atlas _ _⟩
      U_subset := fun _ _ _ => by simp [chartAt_self_eq]
      frame := fun _ _ => 1
      continuousOn_frame := fun _ => continuousOn_const
      spec := fun _ _ y _ _ => by
        have hm : Manifold.tangentCoordMatrix (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
            (EuclideanSpace ℝ (Fin n))
            ⟨chartAt (EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin n)), chart_mem_atlas _ _⟩
            ⟨chartAt (EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin n)), chart_mem_atlas _ _⟩
            y = 1 := by
          unfold Manifold.tangentCoordMatrix
          ext r s
          rw [Matrix.of_apply, (tangentBundleCore _ _).coordChange_self _ y
            (by simp [chartAt_self_eq])]
          simp [Matrix.one_apply, PiLp.single_apply]
        have h : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ) := isUnit_one
        have hu : h.unit = 1 := Units.ext h.unit_spec
        have ho : StableOrthogonalGroup.toGL 1 = 1 := by
          rw [DirectLimit.one_def (0 : ℕ)]
          exact (congrArg (Matrix.StableGeneralLinearGroup.of ℝ 0) (map_one _)).trans (map_one _)
        simp only [Manifold.tangentCoordGL, hm, hu, map_one, ho, mul_one, dite_eq_ite, ite_self] }⟩

end Bundle

namespace Bundle.OrthogonalStructure

/-- The standard orthogonal structure on the trivial bundle `B × F`: the charts linear on fibres
and isometric to the identity chart `⟨b, v⟩ ↦ (b, v)`.
Catalogue: ht-def-vector-bundle-with-orthogonal-structure. -/
def trivialStandard (B : Type*) [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] : OrthogonalStructure F (Trivial B F) where
  atlas := {e | (∀ x ∈ e.baseSet, IsLinearMap ℝ fun v : Trivial B F x => (e ⟨x, v⟩).2) ∧
      ∀ x ∈ e.baseSet, ∀ v w : F, inner ℝ (e ⟨x, v⟩).2 (e ⟨x, w⟩).2 = inner ℝ v w}
  exists_mem b := ⟨Trivial.trivialization B F,
    ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩, mem_univ b⟩
  isLinear _ he := he.1
  inner_eq _ he _ he' x hx hx' v w := (he.2 x hx v w).trans (he'.2 x hx' v w).symm
  maximal _ hlin hc := ⟨hlin, fun x hx v w => hc (Trivial.trivialization B F)
    ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩ x hx (mem_univ x) v w⟩

/-- The trivial rank-2 real vector bundle `S¹ × ℝ²` over the circle with its standard
orthogonal structure (Davis–Kirk §4.3.4, item 1, for the product bundle with the euclidean
metric).
Catalogue: ht-def-vector-bundle-with-orthogonal-structure. -/
def orthS1_prepWitness :
    OrthogonalStructure (EuclideanSpace ℝ (Fin 2))
      (Trivial Circle (EuclideanSpace ℝ (Fin 2))) :=
  trivialStandard Circle (EuclideanSpace ℝ (Fin 2))

end Bundle.OrthogonalStructure

namespace Bundle.HermitianStructure

/-- The standard hermitian structure on the trivial bundle `B × F`: the charts `ℂ`-linear on
fibres and unitary with respect to the identity chart.
Catalogue: ht-def-complex-vector-bundle-with-hermitian-structure. -/
def trivialStandard (B : Type*) [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] : HermitianStructure F (Trivial B F) where
  atlas := {e | (∀ x ∈ e.baseSet, IsLinearMap ℂ fun v : Trivial B F x => (e ⟨x, v⟩).2) ∧
      ∀ x ∈ e.baseSet, ∀ v w : F, inner ℂ (e ⟨x, v⟩).2 (e ⟨x, w⟩).2 = inner ℂ v w}
  exists_mem b := ⟨Trivial.trivialization B F,
    ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩, mem_univ b⟩
  isLinear _ he := he.1
  inner_eq _ he _ he' x hx hx' v w := (he.2 x hx v w).trans (he'.2 x hx' v w).symm
  maximal _ hlin hc := ⟨hlin, fun x hx v w => hc (Trivial.trivialization B F)
    ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩ x hx (mem_univ x) v w⟩

/-- The trivial rank-2 complex vector bundle `S¹ × ℂ²` over the circle with its standard
hermitian structure (Davis–Kirk §4.3.4, item 2, for the product bundle with the standard
hermitian metric).
Catalogue: ht-def-complex-vector-bundle-with-hermitian-structure. -/
def hermS1_prepWitness :
    HermitianStructure (EuclideanSpace ℂ (Fin 2))
      (Trivial Circle (EuclideanSpace ℂ (Fin 2))) :=
  trivialStandard Circle (EuclideanSpace ℂ (Fin 2))

end Bundle.HermitianStructure

namespace PrincipalBundle

attribute [local instance] prodRightAction

/-- The squaring homomorphism `U(1) → U(1)`, `z ↦ z²` (surjective, with kernel `{±1}`).
Catalogue: ht-def-reduction-of-structure-group. -/
def sqCircle : Circle →ₜ* Circle :=
  ⟨powMonoidHom 2, continuous_pow 2⟩

/-- The trivial principal `U(1)`-bundle `S¹ × U(1) → S¹` reduces along the squaring map
`U(1) → U(1)`, by `r (b, z) = (b, z²)`: `r (b, z w) = (b, z² w²) = r (b, z) · w²`. The
homomorphism is neither injective nor trivial (Davis–Kirk Definition 4.9 in its relaxed form).
Catalogue: ht-def-reduction-of-structure-group. -/
def redSq_prepWitness : (prodTrivialBundle Circle Circle).Reduction sqCircle where
  Q := prodTrivialBundle Circle Circle
  toFun p := (p.1, p.2 ^ 2)
  continuous_toFun := continuous_fst.prodMk ((continuous_pow 2).comp continuous_snd)
  proj_toFun _ := rfl
  toFun_smul q h := Prod.ext rfl (mul_pow q.2 h 2)

end PrincipalBundle

namespace PrincipalBundle

variable {H G : Type*} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] {B : Type*}
  [TopologicalSpace B]

/-- The definition in the form of the source. A reduction along `ρ : H → G` is the same as a
principal `H`-bundle `Q` with a continuous map `r` from `Q × G` to the total space of `P` that
is balanced, `r (q · h, g) = r (q, ρ h * g)`, so that it is a map from the Borel construction
`Q ×_H G`, that is `G`-equivariant, `r (q, g * g') = r (q, g) · g'`, and that lies over the
base. The map of the reduction is `q ↦ r (q, 1)`, and `r (q, g) = (map q) · g`. -/
theorem Reduction.nonempty_iff_exists_balanced (ρ : H →ₜ* G) (P : PrincipalBundle.{u} G B) :
    Nonempty (P.Reduction ρ) ↔
      ∃ (Q : PrincipalBundle.{u} H B) (r : Q.E × G → P.E), Continuous r ∧
        (∀ q h g, r (op h • q, g) = r (q, ρ h * g)) ∧
        (∀ q g g', r (q, g * g') = op g' • r (q, g)) ∧ ∀ q g, P.proj (r (q, g)) = Q.proj q := by
  constructor
  · rintro ⟨R⟩
    refine ⟨R.Q, fun x => op x.2 • R.toFun x.1,
      (continuous_op.comp continuous_snd).smul (R.continuous_toFun.comp continuous_fst),
      fun q h g => ?_, fun q g g' => ?_, fun q g => ?_⟩
    · change op g • R.toFun (op h • q) = op (ρ h * g) • R.toFun q
      rw [R.toFun_smul, op_mul, mul_smul]
    · change op (g * g') • R.toFun q = op g' • op g • R.toFun q
      rw [op_mul, mul_smul]
    · change P.proj (op g • R.toFun q) = R.Q.proj q
      rw [P.proj_smul, R.proj_toFun]
  · rintro ⟨Q, r, hr, hbal, heq, hproj⟩
    refine ⟨⟨Q, fun q => r (q, 1), hr.comp (continuous_id.prodMk continuous_const),
      fun q => hproj q 1, fun q h => ?_⟩⟩
    rw [hbal, mul_one, ← heq, one_mul]

/-- Along an injective homomorphism, for instance the inclusion of a subgroup, the map of a
reduction is injective: it identifies `Q` with a subset of the total space of `P` that is
stable under `H`, a subbundle with the smaller structure group. -/
theorem Reduction.injective_toFun {ρ : H →ₜ* G} (hρ : Function.Injective ρ)
    {P : PrincipalBundle.{u} G B} (R : P.Reduction ρ) : Function.Injective R.toFun := by
  intro q q' h
  have h1 : R.Q.proj q = R.Q.proj q' := by rw [← R.proj_toFun, ← R.proj_toFun, h]
  obtain ⟨a, rfl⟩ := R.Q.exists_smul_eq h1
  rw [R.toFun_smul] at h
  have h2 : ρ a = 1 := P.eq_one_of_smul_eq h.symm
  have h3 : a = 1 := hρ (h2.trans (map_one ρ).symm)
  rw [h3, op_one, one_smul]

/-- The inclusion of the integers in the real numbers, as a continuous homomorphism of the
multiplicative copies of the two groups. -/
def intToReal : Multiplicative ℤ →ₜ* Multiplicative ℝ :=
  ⟨AddMonoidHom.toMultiplicative (Int.castAddHom ℝ), continuous_of_discreteTopology⟩

/-- An example with a non-trivial bundle: the structure group of the trivial principal
`ℝ`-bundle over the circle `ℝ / ℤ` reduces to the integers, and the reduced bundle is the real
line over the circle, with the map `t ↦ (t mod ℤ, t)`. -/
def reductionRealLine : (trivial UnitAddCircle (Multiplicative ℝ)).Reduction intToReal where
  Q := realLine
  toFun := fun t => (((show ℝ from t) : UnitAddCircle), Multiplicative.ofAdd (show ℝ from t))
  continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).prodMk continuous_ofAdd
  proj_toFun := fun _ => rfl
  toFun_smul := fun t n => Prod.ext (realLine.proj_smul (op n) t) rfl

/-- The map of the example is `t ↦ (t mod ℤ, t)`, and the reduced bundle is the real line. -/
theorem reductionRealLine_toFun (t : ℝ) :
    reductionRealLine.Q = realLine ∧
      reductionRealLine.toFun t = ((t : UnitAddCircle), Multiplicative.ofAdd t) :=
  ⟨rfl, rfl⟩

/-- A principal bundle that does not reduce: the real line over the circle `ℝ / ℤ`, a principal
bundle for the integers, has no reduction along a homomorphism from a trivial group, in
particular none to the trivial subgroup. Such a reduction would give a continuous section `s`
of the covering `ℝ → ℝ / ℤ`, and `t ↦ s (t mod ℤ) - t` would be a continuous function with
integer values that differ by one at `0` and `1`. -/
theorem isEmpty_reduction_realLine {H : Type*} [Group H] [TopologicalSpace H] [Subsingleton H]
    (ρ : H →ₜ* Multiplicative ℤ) : IsEmpty (realLine.Reduction ρ) := by
  refine ⟨fun R => ?_⟩
  have key : ∃ σ : UnitAddCircle → ℝ, Continuous σ ∧ ∀ b, ((σ b : ℝ) : UnitAddCircle) = b :=
    R.exists_section
  obtain ⟨σ, hσ, hproj⟩ := key
  have hint : ∀ t : ℝ, ∃ n : ℤ, σ (t : UnitAddCircle) - t = n := by
    intro t
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (QuotientAddGroup.eq.mp (hproj (t : UnitAddCircle)))
    refine ⟨-k, ?_⟩
    have hk' : (k : ℝ) = -σ (t : UnitAddCircle) + t := by simpa using hk
    push_cast
    linarith
  have hf : Continuous fun t : ℝ => σ (t : UnitAddCircle) - t :=
    (hσ.comp (AddCircle.continuous_mk' (1 : ℝ))).sub continuous_id
  have h01 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.eq]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by simp⟩
  obtain ⟨n, hn⟩ := hint 0
  have hmem : (n : ℝ) - 1 / 2 ∈ Set.Icc (σ ((1 : ℝ) : UnitAddCircle) - 1)
      (σ ((0 : ℝ) : UnitAddCircle) - 0) := by
    rw [h01, ← hn]
    constructor <;> linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn hmem
  obtain ⟨m, hm⟩ := hint t
  have h2 : (2 * m : ℝ) = 2 * n - 1 := by
    have h3 : (m : ℝ) = (n : ℝ) - 1 / 2 := hm.symm.trans ht
    linarith
  have h4 : 2 * m = 2 * n - 1 := by exact_mod_cast h2
  omega

end PrincipalBundle
