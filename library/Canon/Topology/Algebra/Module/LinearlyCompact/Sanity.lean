import Canon.Lemmas.ComplementaryLemmas.DiscreteModules.Padic
import Canon.RingTheory.Coalgebra.LinearlyCompact
import Canon.Topology.Algebra.Module.LinearlyCompact
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Galois.Topology
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

open CategoryTheory Topology TensorProduct

universe u v w

variable (k : Type u) [Field k]

section TopVect

/-- A vector space with the discrete uniformity is a topological vector space. -/
theorem isCompleteLinearTopology_of_discreteUniformity (E : Type v) [AddCommGroup E]
    [Module k E] [UniformSpace E] [DiscreteUniformity E] : IsCompleteLinearTopology k E :=
  { toIsLinearTopology := inferInstance
    toT2Space := inferInstance
    toCompleteSpace := inferInstance }

/-- `ℝ` with its metric topology is not a topological vector space over `ℝ`: complete and
separated, but its topology is not linear. -/
theorem not_isCompleteLinearTopology_real :
    ¬ IsCompleteLinearTopology ℝ ℝ := by
  intro hℝ
  have hlin := hℝ.toIsLinearTopology
  have hunit : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ one_pos
  -- a subspace that is a neighbourhood of `0` inside the unit ball
  obtain ⟨N, hN, hball⟩ :=
    (IsLinearTopology.hasBasis_submodule ℝ (M := ℝ)).mem_iff.1 hunit
  have hNopen : IsOpen (N : Set ℝ) := AddSubgroup.isOpen_of_mem_nhds N.toAddSubgroup hN
  -- it misses `2`, hence vanishes
  have hbot : N = ⊥ := by
    refine (Ideal.eq_bot_or_top N).resolve_right ?_
    rintro rfl
    have h2 := hball (Submodule.mem_top (x := (2 : ℝ)))
    simp only [Metric.mem_ball, Real.dist_eq] at h2
    norm_num at h2
  rw [hbot] at hNopen
  exact not_isOpen_singleton (0 : ℝ) (by simpa using hNopen)

/-- Morphisms of `Top` are continuous. -/
theorem TopVect.continuous_hom {X Y : TopVect.{u, v} k} (φ : X ⟶ Y) :
    Continuous (show X.carrier →L[k] Y.carrier from φ) := by
  exact ContinuousLinearMap.continuous _

end TopVect

section LinearlyCompact

/-- The discrete line `k` is linearly compact (Zhu: the dual of the discrete line; Lefschetz:
closed affine subspaces with the finite intersection property meet). -/
theorem isLinearlyCompact_discrete_line
    [TopologicalSpace k] [DiscreteTopology k] : IsLinearlyCompact k k where
  nonempty_iInter_of_finite := fun F _ hF => by
    classical
    -- any two members of the family meet
    have hpair : ∀ a ∈ F, ∀ b ∈ F, ∃ x : k, x ∈ a ∧ x ∈ b := by
      intro a ha b hb
      obtain ⟨x, hx⟩ := hF {a, b} (by simp [Set.insert_subset_iff, ha, hb])
      exact ⟨x, Set.mem_iInter₂.1 hx a (by simp), Set.mem_iInter₂.1 hx b (by simp)⟩
    by_cases hfull : ∀ a ∈ F, a.direction = ⊤
    · -- every member is the whole line, so `0` is a common point
      refine ⟨0, Set.mem_iInter₂.2 fun a ha => ?_⟩
      obtain ⟨x, hx, -⟩ := hpair a ha a ha
      have hdir : (0 : k) -ᵥ x ∈ a.direction := by
        rw [hfull a ha]
        exact Submodule.mem_top
      have h0 := AffineSubspace.vadd_mem_of_mem_direction hdir hx
      rw [vsub_vadd] at h0
      exact h0
    · -- some member is a single point, which then lies in all the others
      push Not at hfull
      obtain ⟨b, hb, hne⟩ := hfull
      have hpt : b.direction = ⊥ := (Ideal.eq_bot_or_top b.direction).resolve_right hne
      obtain ⟨x, hx, -⟩ := hpair b hb b hb
      refine ⟨x, Set.mem_iInter₂.2 fun a ha => ?_⟩
      obtain ⟨y, hyb, hya⟩ := hpair b hb a ha
      have hyx := AffineSubspace.vsub_mem_direction hyb hx
      rw [hpt] at hyx
      have heq : y = x := vsub_eq_zero_iff_eq.1 ((Submodule.mem_bot k).1 hyx)
      rw [← heq]
      exact hya

/-- `ℝ` with its metric topology is not linearly compact over `ℝ` (its topology is not linear). -/
theorem not_isLinearlyCompact_real : ¬ IsLinearlyCompact ℝ ℝ := by
  intro hc
  exact not_isCompleteLinearTopology_real
    { toIsLinearTopology := hc.toIsLinearTopology
      toT2Space := inferInstance
      toCompleteSpace := inferInstance }

end LinearlyCompact

section Dual

/-- In `linearTopologyOf P`, every coset of a subspace `L` with `P L` is open. -/
theorem isOpen_linearTopologyOf_coset {E : Type v} [AddCommGroup E] [Module k E]
    (Q : Submodule k E → Prop) (N : Submodule k E) (hN : Q N) (a : E) :
    IsOpen[Submodule.linearTopologyOf k Q] {x | x - a ∈ N} := by
  refine TopologicalSpace.isOpen_generateFrom_of_mem ?_
  exact ⟨N, hN, a, rfl⟩

/-- If every allowed subspace is `⊤`, `linearTopologyOf P` is the indiscrete topology. -/
theorem linearTopologyOf_eq_top_of_forall {E : Type v} [AddCommGroup E] [Module k E]
    (Q : Submodule k E → Prop) (hQ : ∀ N, Q N → N = ⊤) :
    Submodule.linearTopologyOf k Q = ⊤ := by
  refine eq_top_iff.2 ?_
  refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.2 ?_
  rintro _ ⟨N, hN, a, rfl⟩
  obtain rfl := hQ N hN
  have huniv : {x : E | x - a ∈ (⊤ : Submodule k E)} = Set.univ := by simp
  show IsOpen[(⊤ : TopologicalSpace E)] {x : E | x - a ∈ (⊤ : Submodule k E)}
  rw [huniv]
  exact @isOpen_univ E ⊤

/-- The dual topology is not discrete: `{0}` is not open in `V*` for `V = ⊕_ℕ k` discrete (a
neighbourhood of `0` contains the functionals vanishing on a finite set). -/
theorem not_isOpen_zero_topDual_finsupp
    [TopologicalSpace (ℕ →₀ k)] [DiscreteTopology (ℕ →₀ k)] :
    ¬ IsOpen ({0} : Set (Module.topDual k (ℕ →₀ k))) := by
  classical
  -- around each of its points, an open set contains a translate of a finite annihilator
  have translate : ∀ U : Set (Module.topDual k (ℕ →₀ k)), IsOpen U → ∀ a ∈ U,
      ∃ T : Finset (ℕ →₀ k), ∀ g : Module.topDual k (ℕ →₀ k), (∀ x ∈ T, g.1 x = 0) →
        a + g ∈ U := by
    intro U hU
    induction hU with
    | basic s hs =>
      obtain ⟨N, hN, m, rfl⟩ := hs
      intro a ha
      have ha' : a - m ∈ N := ha
      rcases hN ⊥ (isOpen_discrete _) with ⟨T, hT⟩
      refine ⟨T, fun g hg => ?_⟩
      have hsplit : a + g - m = a - m + g := by abel
      show a + g - m ∈ N
      rw [hsplit]
      exact N.add_mem ha' (hT g bot_le hg)
    | univ =>
      intro a _
      exact ⟨∅, fun _ _ => trivial⟩
    | inter s t _ _ ihs iht =>
      rintro a ⟨has, hat⟩
      obtain ⟨A, hA⟩ := ihs a has
      obtain ⟨B, hB⟩ := iht a hat
      refine ⟨A ∪ B, fun g hg => ⟨?_, ?_⟩⟩
      · exact hA g fun x hx => hg x (Finset.mem_union_left _ hx)
      · exact hB g fun x hx => hg x (Finset.mem_union_right _ hx)
    | sUnion C _ ih =>
      rintro a ⟨s, hs, has⟩
      obtain ⟨A, hA⟩ := ih s hs a has
      exact ⟨A, fun g hg => ⟨s, hs, hA g hg⟩⟩
  intro hzero
  obtain ⟨T, hT⟩ := translate _ hzero 0 rfl
  -- a coordinate outside all supports gives a nonzero functional killing `T`
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (T.biUnion fun x => x.support)
  let coord : Module.topDual k (ℕ →₀ k) :=
    ⟨Finsupp.lapply n, isOpen_discrete _⟩
  have hvan : ∀ x ∈ T, coord.1 x = 0 := by
    intro x hx
    show x n = 0
    by_contra hxn
    exact hn (Finset.mem_biUnion.2 ⟨x, hx, Finsupp.mem_support_iff.2 hxn⟩)
  have hcoord : coord = 0 :=
    (zero_add coord).symm.trans (Set.mem_singleton_iff.1 (hT coord hvan))
  have heval :=
    congrArg (fun g : Module.topDual k (ℕ →₀ k) => g.1 (Finsupp.single n 1)) hcoord
  simp [coord] at heval

/-- Every functional on a discrete space is continuous. -/
theorem mem_topDual_of_discrete (E : Type v) [AddCommGroup E] [Module k E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [DiscreteTopology E]
    (φ : Module.Dual k E) : φ ∈ Module.topDual k E :=
  isOpen_discrete _

/-- The identity of `ℝ` (metric topology) is not a continuous functional for discrete `ℝ`. -/
theorem id_not_mem_topDual_real :
    (LinearMap.id : Module.Dual ℝ ℝ) ∉ Module.topDual ℝ ℝ := by
  intro hid
  have hker : IsOpen (LinearMap.ker (LinearMap.id : ℝ →ₗ[ℝ] ℝ) : Set ℝ) := hid
  exact not_isOpen_singleton (0 : ℝ) (by simpa using hker)

/-- `V*` in `Top` is the completion of its algebraic part `Module.topDual k V` for the
additive-group uniformity (not, for instance, the zero object of `Top`). -/
theorem Module.completedTopDual_carrier (E : Type v) [AddCommGroup E] [Module k E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] :
    letI := IsTopologicalAddGroup.rightUniformSpace (Module.topDual k E)
    (Module.completedTopDual k E).carrier = UniformSpace.Completion (Module.topDual k E) :=
  rfl

/-- For `V` discrete, the dual `V*` carries the pointwise topology: the annihilator of a finite
set is open (it is not discrete). -/
theorem isOpen_topDual_annihilator (E : Type v) [AddCommGroup E] [Module k E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [DiscreteTopology E] (A : Finset E) :
    IsOpen {φ : Module.topDual k E | ∀ a ∈ A, φ.1 a = 0} := by
  let N : Submodule k (Module.topDual k E) :=
    { carrier := {g | ∀ x ∈ A, g.1 x = 0}
      zero_mem' := fun x _ => by simp
      add_mem' := fun hg hg' x hx => by simp [hg x hx, hg' x hx]
      smul_mem' := fun c g hg x hx => by simp [hg x hx] }
  refine TopologicalSpace.isOpen_generateFrom_of_mem ?_
  refine ⟨N, fun _ _ => ⟨A, fun _ _ hg => hg⟩, 0, ?_⟩
  ext g
  exact (iff_of_eq (congrArg (· ∈ N) (sub_zero g))).symm

end Dual

section Tensor

variable {k}
variable (E F : Type v) [AddCommGroup E] [Module k E] [TopologicalSpace E]
variable [AddCommGroup F] [Module k F] [TopologicalSpace F]

/-- `V₁` discrete: every `L ⊇ V₁ ⊗ U₂` (`U₂` open) is open in `V₁ ⊗! V₂`. -/
theorem isOpen_shriekTopology_of_discrete_left [DiscreteTopology E]
    (N : Submodule k (E ⊗[k] F)) (U : Submodule k F) (hU : IsOpen (U : Set F))
    (hN : ∀ x, ∀ y ∈ U, x ⊗ₜ[k] y ∈ N) :
    IsOpen[TensorProduct.shriekTopology E F] (N : Set (E ⊗[k] F)) := by
  have hmem : ∀ (x : E) (y : F), x ∈ (⊥ : Submodule k E) ∨ y ∈ U → x ⊗ₜ[k] y ∈ N := by
    rintro x y (hx | hy)
    · obtain rfl : x = 0 := (Submodule.mem_bot k).1 hx
      rw [TensorProduct.zero_tmul]
      exact N.zero_mem
    · exact hN x y hy
  refine TopologicalSpace.isOpen_generateFrom_of_mem ?_
  exact ⟨N, ⟨⊥, U, isOpen_discrete _, hU, hmem⟩, 0, by ext; simp⟩

/-- `V₂` discrete: `L` is open in `V₁ ⊗→ V₂` as soon as each `U₁ ⊗ y ⊆ L` for an open `U₁`
depending on `y` (the inductive-limit topology). -/
theorem isOpen_arrowTopology_of_discrete_right [DiscreteTopology F]
    (N : Submodule k (E ⊗[k] F))
    (hN : ∀ y, ∃ U : Submodule k E, IsOpen (U : Set E) ∧ ∀ x ∈ U, x ⊗ₜ[k] y ∈ N) :
    IsOpen[TensorProduct.arrowTopology E F] (N : Set (E ⊗[k] F)) := by
  refine TopologicalSpace.isOpen_generateFrom_of_mem ?_
  refine ⟨N, ⟨⟨⊥, isOpen_discrete _, ?_⟩, hN⟩, 0, by ext; simp⟩
  intro x y hy
  obtain rfl : y = 0 := (Submodule.mem_bot k).1 hy
  rw [TensorProduct.tmul_zero]
  exact N.zero_mem

/-- `V₂` discrete: the same subspaces are open in `V₁ ⊗* V₂` (`⊗* = ⊗→` for discrete `V₂`). -/
theorem isOpen_starTopology_of_discrete_right [DiscreteTopology F]
    (N : Submodule k (E ⊗[k] F))
    (hN : ∀ y, ∃ U : Submodule k E, IsOpen (U : Set E) ∧ ∀ x ∈ U, x ⊗ₜ[k] y ∈ N) :
    IsOpen[TensorProduct.starTopology E F] (N : Set (E ⊗[k] F)) := by
  have hzero : ∀ x : E, ∀ y ∈ (⊥ : Submodule k F), x ⊗ₜ[k] y ∈ N := by
    intro x y hy
    obtain rfl : y = 0 := (Submodule.mem_bot k).1 hy
    rw [TensorProduct.tmul_zero]
    exact N.zero_mem
  refine TopologicalSpace.isOpen_generateFrom_of_mem ?_
  exact ⟨N, ⟨⟨⊤, ⊥, by simp, isOpen_discrete _, fun x _ y hy => hzero x y hy⟩,
    fun x => ⟨⊥, isOpen_discrete _, fun y hy => hzero x y hy⟩, hN⟩, 0, by ext; simp⟩

/-- `V₁` discrete: `L` is open in `V₁ ⊗* V₂` as soon as each `x ⊗ U₂ ⊆ L` for an open `U₂`
depending on `x` (no uniform `U₂` needed, unlike `⊗→`). -/
theorem isOpen_starTopology_of_discrete_left [DiscreteTopology E]
    (N : Submodule k (E ⊗[k] F))
    (hN : ∀ x, ∃ U : Submodule k F, IsOpen (U : Set F) ∧ ∀ y ∈ U, x ⊗ₜ[k] y ∈ N) :
    IsOpen[TensorProduct.starTopology E F] (N : Set (E ⊗[k] F)) := by
  have hzero : ∀ x ∈ (⊥ : Submodule k E), ∀ y : F, x ⊗ₜ[k] y ∈ N := by
    intro x hx y
    obtain rfl : x = 0 := (Submodule.mem_bot k).1 hx
    rw [TensorProduct.zero_tmul]
    exact N.zero_mem
  refine TopologicalSpace.isOpen_generateFrom_of_mem ?_
  exact ⟨N, ⟨⟨⊥, ⊤, isOpen_discrete _, by simp, fun x hx y _ => hzero x hx y⟩, hN,
    fun y => ⟨⊥, isOpen_discrete _, fun x hx => hzero x hx y⟩⟩, 0, by ext; simp⟩

/-- The only open subspace of `ℝ` (metric topology) is `ℝ`. -/
theorem eq_top_of_isOpen_real (U : Submodule ℝ ℝ) (hU : IsOpen (U : Set ℝ)) : U = ⊤ := by
  rcases Ideal.eq_bot_or_top U with h | h
  · exact (not_isOpen_singleton (0 : ℝ) (by simpa [h] using hU)).elim
  · exact h

/-- A subspace of `ℝ ⊗ ℝ` containing every `x ⊗ y` is everything. -/
theorem eq_top_of_tmul_mem_real {N : Submodule ℝ (ℝ ⊗[ℝ] ℝ)}
    (hN : ∀ a b : ℝ, a ⊗ₜ[ℝ] b ∈ N) : N = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  refine TensorProduct.induction_on z N.zero_mem hN ?_
  intro a b ha hb
  exact N.add_mem ha hb

/-- `{0}` is not open in the indiscrete topology of `ℝ ⊗ ℝ ≠ 0`. -/
theorem not_isOpen_zero_of_eq_top_real {τ : TopologicalSpace (ℝ ⊗[ℝ] ℝ)} (hτ : τ = ⊤) :
    ¬ IsOpen[τ] ({0} : Set (ℝ ⊗[ℝ] ℝ)) := by
  subst hτ
  intro hopen
  rw [TopologicalSpace.isOpen_top_iff] at hopen
  rcases hopen with hempty | huniv
  · exact Set.singleton_ne_empty _ hempty
  · have hmem : (1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ) ∈ ({0} : Set (ℝ ⊗[ℝ] ℝ)) := huniv ▸ Set.mem_univ _
    have hlid := congrArg (TensorProduct.lid ℝ ℝ) (Set.mem_singleton_iff.1 hmem)
    simp at hlid

/-- `ℝ ⊗! ℝ` (metric `ℝ`) is not discrete: `{0}` is not open. -/
theorem not_isOpen_zero_shriekTopology_real : ¬ IsOpen[TensorProduct.shriekTopology ℝ ℝ]
    ({0} : Set (ℝ ⊗[ℝ] ℝ)) := by
  refine not_isOpen_zero_of_eq_top_real (linearTopologyOf_eq_top_of_forall ℝ _ ?_)
  rintro L ⟨U₁, U₂, hU₁, -, hL⟩
  refine eq_top_of_tmul_mem_real fun x y => hL x y (.inl ?_)
  rw [eq_top_of_isOpen_real U₁ hU₁]
  exact Submodule.mem_top

/-- `ℝ ⊗→ ℝ` (metric `ℝ`) is not discrete: `{0}` is not open. -/
theorem not_isOpen_zero_arrowTopology_real : ¬ IsOpen[TensorProduct.arrowTopology ℝ ℝ]
    ({0} : Set (ℝ ⊗[ℝ] ℝ)) := by
  refine not_isOpen_zero_of_eq_top_real (linearTopologyOf_eq_top_of_forall ℝ _ ?_)
  rintro L ⟨-, hL⟩
  refine eq_top_of_tmul_mem_real fun x y => ?_
  obtain ⟨U, hU, hUL⟩ := hL y
  refine hUL x ?_
  rw [eq_top_of_isOpen_real U hU]
  exact Submodule.mem_top

/-- `ℝ ⊗* ℝ` (metric `ℝ`) is not discrete: `{0}` is not open. -/
theorem not_isOpen_zero_starTopology_real : ¬ IsOpen[TensorProduct.starTopology ℝ ℝ]
    ({0} : Set (ℝ ⊗[ℝ] ℝ)) := by
  refine not_isOpen_zero_of_eq_top_real (linearTopologyOf_eq_top_of_forall ℝ _ ?_)
  rintro L ⟨-, -, hL⟩
  refine eq_top_of_tmul_mem_real fun x y => ?_
  obtain ⟨U, hU, hUL⟩ := hL y
  refine hUL x ?_
  rw [eq_top_of_isOpen_real U hU]
  exact Submodule.mem_top

end Tensor

section Algebra

/-- A discrete algebra is a topological associative algebra. -/
theorem isTopologicalAssocAlgebra_of_discreteUniformity
    (R : Type v) [Ring R] [Algebra k R] [UniformSpace R] [DiscreteUniformity R] :
    IsTopologicalAssocAlgebra k R :=
  { toIsCompleteLinearTopology :=
      isCompleteLinearTopology_of_discreteUniformity k R
    isLinearTopology_left := by infer_instance
    continuous_mul_right := fun _ => continuous_of_discreteTopology }

/-- A non-discrete topological field (e.g. `k((t))`) is not a topological associative algebra:
its only ideals are `0` and itself, so open left ideals cannot form a basis at `0`. -/
theorem not_isTopologicalAssocAlgebra_of_field
    (L : Type v) [Field L] [Algebra k L] [UniformSpace L] [IsUniformAddGroup L]
    (hnd : ¬ IsOpen ({0} : Set L)) : ¬ IsTopologicalAssocAlgebra k L := by
  intro halg
  have hlin := halg.isLinearTopology_left
  have hsep : T2Space L := halg.toT2Space
  have hnhds : ({1}ᶜ : Set L) ∈ 𝓝 (0 : L) :=
    isOpen_compl_singleton.mem_nhds (by simp)
  -- an open ideal `J` that avoids `1`
  obtain ⟨J, hJ, hsub⟩ :=
    (IsLinearTopology.hasBasis_submodule L (M := L)).mem_iff.1 hnhds
  have hJopen : IsOpen (J : Set L) := AddSubgroup.isOpen_of_mem_nhds J.toAddSubgroup hJ
  rcases Ideal.eq_bot_or_top J with h | h
  · exact hnd (by simpa [h] using hJopen)
  · have hone : (1 : L) ∈ J := by
      rw [h]
      exact Submodule.mem_top
    exact hsub hone (Set.mem_singleton 1)

/-- Multiplication of `ℝ` (metric topology) on discrete `ℝ` is not an action. -/
theorem not_discreteAction_mul_real : ¬ ∃ act : DiscreteAction ℝ ℝ ℝ ℝ,
    act.toLinearMap = LinearMap.mul ℝ ℝ := by
  rintro ⟨act, hact⟩
  have hker : (LinearMap.ker ((LinearMap.mul ℝ ℝ).flip 1) : Set ℝ) = {0} :=
    Set.ext fun s => by simp
  have hopen := act.isOpen_ker 1
  rw [hact, hker] at hopen
  exact not_isOpen_singleton 0 hopen

/-- For discrete `V`, every bilinear map `V × W₁ → W₂` is an action. -/
theorem exists_discreteAction_of_discrete
    (E M N : Type v) [AddCommGroup E] [Module k E] [TopologicalSpace E] [DiscreteTopology E]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] (β : E →ₗ[k] M →ₗ[k] N) :
    ∃ act : DiscreteAction k E M N, act.toLinearMap = β :=
  ⟨{ toLinearMap := β, isOpen_ker := fun _ => isOpen_discrete _ }, rfl⟩

/-- Every discrete `ℝ`-module (metric topology on `ℝ`) is zero. -/
theorem DiscreteModuleCat.eq_zero_real
    (M : DiscreteModuleCat.{0} ℝ) (m : M.obj) : m = 0 := by
  by_contra hm
  -- a non-zero `m` would have annihilator `{0}`, which is not open
  have hann : {r : ℝ | r • m = 0} = {0} := by
    ext r
    rw [Set.mem_setOf_eq, Set.mem_singleton_iff, smul_eq_zero, or_iff_left hm]
  have hopen : IsOpen {r : ℝ | r • m = 0} := M.property m
  rw [hann] at hopen
  exact not_isOpen_singleton (0 : ℝ) hopen

/-- Over a discrete ring every module is discrete. -/
theorem DiscreteModuleCat.mem_of_discrete
    (R : Type v) [Ring R] [TopologicalSpace R] [DiscreteTopology R] (M : ModuleCat.{v} R) :
    ∃ N : DiscreteModuleCat R, N.obj = M :=
  Exists.intro ⟨M, fun _ => isOpen_discrete _⟩ rfl

/-- A linear endomorphism of an object acted on by `V` is a morphism iff it intertwines the
action. -/
theorem DiscreteActionCat.exists_hom_iff
    (E : Type v) [AddCommGroup E] [Module k E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (M : DiscreteActionCat.{u, v, w} k E) (g : M.carrier →ₗ[k] M.carrier) :
    (∃ φ : M ⟶ M, φ.hom = g) ↔
      ∀ e m, g (M.action.toLinearMap e m) = M.action.toLinearMap e (g m) := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact φ.comm
  · intro hg
    exact ⟨⟨g, hg⟩, rfl⟩

/-- For discrete `V`, every vector space with a bilinear map `V × X → X` is acted on by `V`. -/
theorem DiscreteActionCat.exists_of_discrete
    (E : Type v) [AddCommGroup E] [Module k E] [TopologicalSpace E] [DiscreteTopology E]
    (M : ModuleCat.{w} k) (β : E →ₗ[k] M →ₗ[k] M) :
    ∃ N : DiscreteActionCat k E, N.carrier = M ∧ N.action.toLinearMap ≍ β :=
  Exists.intro ⟨M, ⟨β, fun _ => isOpen_discrete _⟩⟩ ⟨rfl, HEq.rfl⟩

end Algebra

namespace ComplementaryLemmas.LinearlyCompact

universe v₁ v₂ w₁ w₂

section General

variable {C : Type u} [Category.{v₁} C] {D : Type w} [Category.{v₂} D] {FD : D → D → Type w₁}
  {CD : D → Type w₂} [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory D FD] (F : C ⥤ D)

/-- The endomorphisms that agree with `η` on finitely many given vectors form a neighbourhood of
`η`, and these neighbourhoods are a basis. -/
theorem hasBasis_nhds_endTopology (η : End F) :
    (@nhds _ F.endTopology η).HasBasis (fun s : Set (Σ X, ToType (F.obj X)) => s.Finite)
      fun s => {θ | ∀ p ∈ s, θ.app p.1 p.2 = η.app p.1 p.2} := by
  let _ (p : Σ X, ToType (F.obj X)) : TopologicalSpace (ToType (F.obj p.1)) := ⊥
  have (p : Σ X, ToType (F.obj X)) : DiscreteTopology (ToType (F.obj p.1)) := ⟨rfl⟩
  rw [nhds_induced, nhds_pi]
  simp only [nhds_discrete]
  exact (Filter.hasBasis_pi_pure _).comap _

/-- A map to `End F` is continuous when its value at every vector is locally constant. -/
theorem continuous_endTopology_iff {T : Type*} [TopologicalSpace T] {f : T → End F} :
    @Continuous T (End F) _ F.endTopology f ↔
      ∀ X (x : ToType (F.obj X)), IsLocallyConstant fun t => (f t).app X x := by
  let _ (p : Σ X, ToType (F.obj X)) : TopologicalSpace (ToType (F.obj p.1)) := ⊥
  rw [continuous_induced_rng, continuous_pi_iff, Sigma.forall]
  exact forall₂_congr fun X x => (@IsLocallyConstant.iff_continuous T _ _ ⊥ ⟨rfl⟩ _).symm

/-- The composition of endomorphisms is continuous. -/
theorem continuousMul_endTopology : @ContinuousMul (End F) F.endTopology _ := by
  let _ := F.endTopology
  refine ⟨(continuous_endTopology_iff F).2 fun X x => ?_⟩
  have h := (continuous_endTopology_iff F).1 (continuous_id (X := End F))
  refine (IsLocallyConstant.iff_exists_open _).2 fun p => ?_
  obtain ⟨U, hU, hpU, hU'⟩ := (IsLocallyConstant.iff_exists_open _).1 (h X x) p.2
  obtain ⟨V, hV, hpV, hV'⟩ := (IsLocallyConstant.iff_exists_open _).1 (h X (p.2.app X x)) p.1
  refine ⟨V ×ˢ U, hV.prod hU, ⟨hpV, hpU⟩, fun q hq => ?_⟩
  have h1 : q.2.app X x = p.2.app X x := hU' _ hq.2
  have h2 : q.1.app X (p.2.app X x) = p.1.app X (p.2.app X x) := hV' _ hq.1
  change (q.2.app X ≫ q.1.app X) x = (p.2.app X ≫ p.1.app X) x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h1, h2]

end General

open PreGaloisCategory in
/-- For a functor to finite sets this is the topology of the fundamental group of a Galois
category. -/
theorem induced_endTopology_aut {C : Type u} [Category.{v₁} C] (F : C ⥤ FintypeCat.{w}) :
    (inferInstance : TopologicalSpace (Aut F)) =
      .induced (fun σ => (σ.hom : End F)) F.endTopology := by
  refine le_antisymm
    (continuous_iff_le_induced.1 ((continuous_endTopology_iff F).2 fun X x => ?_)) ?_
  · have h : Continuous fun σ : Aut F => autEmbedding F σ X :=
      (continuous_apply X).comp continuous_induced_dom
    exact (IsLocallyConstant.of_discrete fun g : Aut (F.obj X) => g.hom x).comp_continuous h
  · let _ := F.endTopology
    let t : TopologicalSpace (Aut F) := .induced (fun σ => (σ.hom : End F)) F.endTopology
    have h := (continuous_endTopology_iff F).1 (continuous_induced_dom (t := F.endTopology)
      (f := fun σ : Aut F => (σ.hom : End F)))
    refine continuous_iff_le_induced.1 (continuous_pi fun X => ?_)
    have h1 : Continuous fun (σ : Aut F) (x : F.obj X) => σ.hom.app X x :=
      continuous_pi fun x => (h X x).continuous
    refine (((IsLocallyConstant.iff_continuous _).2 h1).desc _
      (fun (g : Aut (F.obj X)) (x : F.obj X) => g.hom x) fun g g' hg => ?_).continuous
    exact Iso.ext (ConcreteCategory.hom_ext _ _ (congrFun hg))

/-- The endomorphisms of a functor to modules are a topological ring. -/
theorem isTopologicalRing_endTopology {k : Type u} [Ring k] {C : Type w} [Category.{v₁} C]
    (F : C ⥤ ModuleCat.{v} k) : @IsTopologicalRing (End F) F.endTopology _ := by
  let _ := F.endTopology
  have := continuousMul_endTopology F
  have h := (continuous_endTopology_iff F).1 (continuous_id (X := End F))
  exact { continuous_add := (continuous_endTopology_iff F).2 fun X x =>
            ((h X x).comp_continuous continuous_fst).comp₂
              ((h X x).comp_continuous continuous_snd) (· + ·)
          continuous_neg := (continuous_endTopology_iff F).2 fun X x => (h X x).comp fun y => -y }

section Modules

variable (k : Type u) [CommRing k] {A : Type v} [Ring A] [Algebra k A]

/-- Let `P` be a class of modules over `A` with their submodules and finite products, such as the
modules that are integrable over a subgroup. The endomorphisms of the forgetful functor of `P` that
come from `A` are dense. -/
theorem dense_range_action (P : ObjectProperty (ModuleCat.{v} A))
    (h₁ : ∀ (X : ModuleCat.{v} A) (Y : Submodule A X), P X → P (ModuleCat.of A Y))
    (h₂ : ∀ (n : ℕ) (X : Fin n → ModuleCat.{v} A), (∀ i, P (X i)) → P (ModuleCat.of A (∀ i, X i))) :
    @Dense _ (P.ι ⋙ ModuleCat.restrictScalars (algebraMap k A)).endTopology
      {η | ∃ a : A, ∀ (X : P.FullSubcategory) (x : X.obj), (η.app X).hom x = a • x} := by
  let F := P.ι ⋙ ModuleCat.restrictScalars (algebraMap k A)
  let _ := F.endTopology
  refine fun η => (mem_closure_iff_nhds_basis (hasBasis_nhds_endTopology F η)).2 fun s hs => ?_
  obtain ⟨n, f, -, rfl⟩ := hs.fin_param
  let z (i : Fin n) : (f i).1.obj := (f i).2
  let Z : ModuleCat.{v} A := ModuleCat.of A (∀ i, (f i).1.obj)
  let S : Submodule A (∀ i, (f i).1.obj) := Submodule.span A {z}
  let Y : P.FullSubcategory := ⟨ModuleCat.of A S, h₁ Z S (h₂ n _ fun i => (f i).1.property)⟩
  let y : S := ⟨z, Submodule.mem_span_singleton_self z⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((η.app Y).hom y : S).2
  refine ⟨{ app X := actionHom k a X.obj
            naturality X X' g := ?_ }, ⟨a, fun X x => rfl⟩, ?_⟩
  · ext x
    exact (g.hom.hom.map_smul a x).symm
  · rintro _ ⟨i, rfl⟩
    let g : Y ⟶ (f i).1 := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.proj i ∘ₗ S.subtype))
    have h := congrArg (fun g => g.hom y) (η.naturality g)
    have h1 : (η.app (f i).1).hom (z i) = ((η.app Y).hom y : S).1 i := h
    exact (congrFun ha i).trans h1.symm

/-- A complete separated ring with a basis of neighbourhoods of `0` of open left ideals is the ring
of endomorphisms of the forgetful functor of its discrete modules, topology included. -/
theorem isHomeomorph_endTopology {A : Type v} [Ring A] [Algebra k A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsLinearTopology A A] [CompleteSpace A]
    [T2Space A] : @IsHomeomorph A (End (forgetDiscrete k A)) _ (forgetDiscrete k A).endTopology
      (actionEnd k A) :=
  isHomeomorph_actionEnd k

/-- The `p`-adic integers are the endomorphisms of the forgetful functor of their discrete modules,
the `p`-primary torsion groups. -/
theorem isHomeomorph_endTopology_padicInt (p : ℕ) [Fact p.Prime] :
    @IsHomeomorph ℤ_[p] (End (forgetDiscrete ℤ ℤ_[p])) _ (forgetDiscrete ℤ ℤ_[p]).endTopology
      (actionEnd ℤ ℤ_[p]) :=
  isHomeomorph_actionEnd_padicInt p

/-- The endomorphisms of the forgetful functor of the discrete modules over the `p`-adic integers
are not discrete. -/
theorem not_isOpen_endTopology_padicInt (p : ℕ) [Fact p.Prime] :
    ¬ IsOpen[(forgetDiscrete ℤ ℤ_[p]).endTopology] {(0 : End (forgetDiscrete ℤ ℤ_[p]))} := by
  let _ := (forgetDiscrete ℤ ℤ_[p]).endTopology
  intro h
  have h1 := isHomeomorph_endTopology_padicInt p
  refine not_isOpen_singleton_zero_padicInt p ?_
  convert h.preimage h1.continuous
  ext a
  exact (map_eq_zero_iff _ h1.injective).symm

end Modules

/-- With infinitely many objects `End F` need not be discrete: `{𝟙}` is not open in `End` of the
constant `Bool`-valued functor on `Discrete ℕ`. -/
theorem not_isOpen_endTopology_one :
    ¬ IsOpen[(Discrete.functor fun _ : ℕ => Bool).endTopology]
      {(𝟙 _ : End (Discrete.functor fun _ : ℕ => Bool))} := by
  set F := Discrete.functor fun _ : ℕ => Bool
  let _ := F.endTopology
  intro h
  obtain ⟨s, hs, hs'⟩ := (hasBasis_nhds_endTopology F (𝟙 F)).mem_iff.1 (h.mem_nhds rfl)
  obtain ⟨n, hn⟩ := (hs.image fun p => p.1.as).exists_notMem
  let η : End F := Discrete.natTrans fun X =>
    if X.as = n then TypeCat.ofHom (fun _ : Bool => true) else 𝟙 _
  have hη : η = 𝟙 F := hs' fun p hp => by
    have hX : p.1.as ≠ n := fun h => hn ⟨p, hp, h⟩
    simp [η, hX]
  have h1 := ConcreteCategory.congr_hom (congrArg (fun θ : End F => θ.app ⟨n⟩) hη) (false : Bool)
  simp [η] at h1

end ComplementaryLemmas.LinearlyCompact

section Fiber

open Limits Triangulated

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ i : ℤ, (shiftFunctor T i).Additive] [Pretriangulated T]
  [MonoidalCategory T] [SymmetricCategory T]

/-- The identity functor is a fiber functor (t-exactness preserves `≤ 0` and `≥ 0`). -/
theorem TStructure.nonempty_fiberFunctor_id (τ : TStructure T) :
    Nonempty (TStructure.FiberFunctor τ τ) := by
  constructor
  exact { functor := 𝟭 T, le_zero := fun _ hP => hP, ge_zero := fun _ hP => hP }

/-- A fiber functor is conservative. -/
theorem TStructure.FiberFunctor.isIso_of_isIso_map
    {τ : TStructure T} (Ψ : TStructure.FiberFunctor τ τ) {P Q : T} (g : P ⟶ Q)
    [IsIso (Ψ.functor.map g)] : IsIso g :=
  haveI := Ψ.reflectsIsomorphisms
  isIso_of_reflects_iso g Ψ.functor

end Fiber

section FiberPoint

open Limits Triangulated

/-- The zero pretriangulated category: one object, one morphism. -/
inductive PointTriangCat : Type
  | pt

namespace PointTriangCat

instance : Category.{0, 0} PointTriangCat where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance (P Q : PointTriangCat) : Subsingleton (P ⟶ Q) :=
  inferInstanceAs (Subsingleton PUnit)

instance :
    Preadditive PointTriangCat where
  homGroup := fun _ _ => inferInstanceAs (AddCommGroup PUnit)
  add_comp := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  comp_add := fun _ _ _ _ _ _ => Subsingleton.elim _ _

instance : HasZeroObject PointTriangCat where
  zero :=
    ⟨.pt, fun _ => ⟨⟨⟨PUnit.unit⟩, fun _ => rfl⟩⟩,
      fun _ => ⟨⟨⟨PUnit.unit⟩, fun _ => rfl⟩⟩⟩

instance :
    HasShift PointTriangCat ℤ :=
  hasShiftMk PointTriangCat ℤ
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _
      assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
      zero_add_hom_app _ _ := Subsingleton.elim _ _
      add_zero_hom_app _ _ := Subsingleton.elim _ _ }

instance (i : ℤ) : (shiftFunctor PointTriangCat i).Additive where
  map_add := Subsingleton.elim _ _

instance :
    Pretriangulated PointTriangCat where
  distinguishedTriangles := Set.univ
  isomorphic_distinguished := fun _ _ _ _ => Set.mem_univ _
  contractible_distinguished := fun _ => Set.mem_univ _
  distinguished_cocone_triangle := fun _ =>
    ⟨.pt, PUnit.unit, PUnit.unit, Set.mem_univ _⟩
  rotate_distinguished_triangle := fun _ =>
    ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩
  complete_distinguished_triangle_morphism :=
    fun _ _ _ _ _ _ _ => ⟨PUnit.unit, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

instance :
    MonoidalCategory PointTriangCat where
  tensorObj _ _ := .pt
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  tensorHom _ _ := PUnit.unit
  tensorUnit := .pt
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _

instance : SymmetricCategory PointTriangCat :=
  { braiding := fun _ _ => Iso.refl _ }

/-- The only t-structure on the zero category: every object is `≤ n` and `≥ n`. -/
def tStructure :
    TStructure PointTriangCat where
  le _ := ⊤
  ge _ := ⊤
  le_shift _ _ _ _ _ _ := trivial
  ge_shift _ _ _ _ _ _ := trivial
  zero' := fun _ _ _ _ _ => Subsingleton.elim _ _
  le_zero_le := le_rfl
  ge_one_le := le_rfl
  exists_triangle_zero_one _ := ⟨.pt, .pt, trivial, trivial,
    PUnit.unit, PUnit.unit, PUnit.unit, Set.mem_univ _⟩

end PointTriangCat

/-- The degenerate fiber functor: the identity of the zero pretriangulated category. -/
def fiberFunctorPoint :
    TStructure.FiberFunctor PointTriangCat.tStructure PointTriangCat.tStructure where
  functor := 𝟭 _
  le_zero _ hP := hP
  ge_zero _ hP := hP

end FiberPoint

section FiberDerived

open Limits Triangulated

/-- The derived category `D(Vect_ℚ)` (standard localization model). -/
abbrev DVectRat : Type 1 :=
  letI std := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  DerivedCategory (ModuleCat.{0} ℚ)

attribute [local instance]
  HasDerivedCategory.standard

/-- The symmetric monoidal structure of `D(Vect_ℚ)` by the biproduct `⊕` (a degenerate check; the
derived `⊗` is built below, `derivedMonoidal`, and carries `fiberFunctorDerived`). -/
noncomputable instance :
    CartesianMonoidalCategory DVectRat := CartesianMonoidalCategory.ofHasFiniteProducts

noncomputable instance : BraidedCategory DVectRat :=
  .ofCartesianMonoidalCategory

/-- The canonical t-structure on `D(Vect_ℚ)`. -/
noncomputable def tStructureDVectRat : TStructure DVectRat :=
  DerivedCategory.TStructure.t

/-- `D(Vect_ℚ)` is not the zero category: the line `ℚ` placed in degree `0` is non-zero. -/
theorem not_isZero_single_rat : ¬ IsZero
    ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ) : DVectRat) := by
  intro hzero
  have hid : 𝟙 (ModuleCat.of ℚ ℚ) = 0 := by
    apply (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).map_injective
    exact hzero.eq_of_src _ _
  have hone := congrArg (fun g : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => g.hom (1 : ℚ)) hid
  simp at hone

open ZeroObject in
/-- Exclusion: there is no fiber functor from `D(Vect_ℚ)` to the zero category. The functor to
the zero category is triangulated, monoidal and t-exact but not conservative: it inverts
`0 → 0` out of the non-zero `ℚ[0]`. -/
theorem TStructure.not_nonempty_fiberFunctor_dVectRat_point : ¬ Nonempty
    (TStructure.FiberFunctor tStructureDVectRat PointTriangCat.tStructure) := by
  rintro ⟨Ψ⟩
  let L : DVectRat := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  have hrefl := Ψ.reflectsIsomorphisms
  have hmap : IsIso (Ψ.functor.map (0 : L ⟶ 0)) := by
    refine ⟨⟨PUnit.unit, ?_, ?_⟩⟩ <;> exact Subsingleton.elim _ _
  have hiso : IsIso (0 : L ⟶ 0) := isIso_of_reflects_iso (0 : L ⟶ 0) Ψ.functor
  exact not_isZero_single_rat ((isZero_zero _).of_iso (asIso (0 : L ⟶ 0)))

/-- DEGENERATE (the identity functor, `X = pt`, biproduct `⊕` in place of the derived `⊗`):
`ev_x : QLisse(pt) = D(Vect_ℚ) → D(Vect_ℚ)`, the identity, triangulated, symmetric monoidal for
`⊕`, conservative and t-exact for the canonical t-structure; a degenerate check.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §1.2.8,
eq. (1.3), for `X = pt`. The symmetric monoidal structure is the biproduct one; the derived `⊗`
version is `fiberFunctorDerived` below, also DEGENERATE. -/
noncomputable def fiberFunctorDVectRat : TStructure.FiberFunctor
    tStructureDVectRat tStructureDVectRat where
  functor := 𝟭 _
  le_zero _ hP := hP
  ge_zero _ hP := hP

end FiberDerived

section TaylorSeries

noncomputable section

/-- `k[[t]]`, to be given the `t`-adic (product) topology with `k` discrete. -/
def TaylorSeriesTop : Type u :=
  PowerSeries k

instance : CommRing (TaylorSeriesTop k) := inferInstanceAs <|
  CommRing (PowerSeries k)

instance : Algebra k (TaylorSeriesTop k) := inferInstanceAs <|
  Algebra k (PowerSeries k)

/-- The `t`-adic uniformity on `k[[t]]`: the product uniformity with `k` discrete. -/
instance : UniformSpace (TaylorSeriesTop k) := @PowerSeries.WithPiTopology.instUniformSpace k ⊥

/-- The `n`-th coefficient of a series. -/
def TaylorSeriesTop.coeff (i : ℕ) : TaylorSeriesTop k →ₗ[k] k :=
  PowerSeries.coeff (R := k) i

section Instances

open PowerSeries.WithPiTopology

/-- `k` with the discrete uniformity, used to transport Mathlib's instances. -/
private abbrev TaylorSeriesTop.discreteUniformity :
    UniformSpace k := ⊥

attribute [local instance]
  TaylorSeriesTop.discreteUniformity

private instance : DiscreteUniformity k :=
  ⟨rfl⟩

instance : IsUniformAddGroup (TaylorSeriesTop k) := inferInstanceAs <|
  IsUniformAddGroup (PowerSeries k)

instance : T2Space (TaylorSeriesTop k) := inferInstanceAs <|
  T2Space (PowerSeries k)

instance : CompleteSpace (TaylorSeriesTop k) := inferInstanceAs <|
  CompleteSpace (PowerSeries k)

instance : IsTopologicalRing (TaylorSeriesTop k) := inferInstanceAs <|
  IsTopologicalRing (PowerSeries k)

/-- The open left ideals `t^n k[[t]]` form a basis at `0`. -/
instance : IsLinearTopology (TaylorSeriesTop k) (TaylorSeriesTop k) := inferInstanceAs <|
  IsLinearTopology (MvPowerSeries Unit k) (MvPowerSeries Unit k)

/-- The topology of `k[[t]]` is `k`-linear. -/
instance :
    IsLinearTopology k (TaylorSeriesTop k) := by
  refine IsLinearTopology.mk_of_hasBasis' k
    (IsLinearTopology.hasBasis_submodule (TaylorSeriesTop k)) fun J r s hs => ?_
  rw [Algebra.smul_def]
  exact J.smul_mem (algebraMap k (TaylorSeriesTop k) r) hs

/-- Each coefficient has open kernel. -/
theorem TaylorSeriesTop.isOpen_ker_coeff (i : ℕ) : IsOpen
    (LinearMap.ker (TaylorSeriesTop.coeff k i) : Set (TaylorSeriesTop k)) := by
  have hzeros := (isOpen_discrete ({0} : Set k)).preimage (continuous_coeff k i)
  exact hzeros

end Instances

/-- `k[[t]]` with its `t`-adic topology is a topological vector space (complete, separated, open
subspaces `t^n k[[t]]` a basis at `0`). -/
instance TaylorSeriesTop.isCompleteLinearTopology : IsCompleteLinearTopology k
    (TaylorSeriesTop k) where

/-- `k[[t]]` with its `t`-adic topology is a topological associative algebra. -/
instance TaylorSeriesTop.isTopologicalAssocAlgebra : IsTopologicalAssocAlgebra k
    (TaylorSeriesTop k) where
  isLinearTopology_left := by infer_instance
  continuous_mul_right g := continuous_mul_const g

/-- The evaluation pairing `∏_ℕ k × ⊕_ℕ k → k`, `(f, w) ↦ Σ_n w_n f_n`, on `k[[t]] ≅ ∏_ℕ k`. -/
def TaylorSeriesTop.evalPairing :
    TaylorSeriesTop k →ₗ[k] (ℕ →₀ k) →ₗ[k] k :=
  (Finsupp.linearCombination k fun i => TaylorSeriesTop.coeff k i).flip

/-- The evaluation pairing is an action of `k[[t]]` from the discrete `⊕_ℕ k` to `k`: for each
`w`, `f ↦ Σ_n w_n f_n` kills the open subspace `t^N k[[t]]`, `N` past the support of `w`. -/
def TaylorSeriesTop.evalAction :
    DiscreteAction k (TaylorSeriesTop k) (ℕ →₀ k) k where
  toLinearMap :=
    TaylorSeriesTop.evalPairing k
  isOpen_ker w := by
    classical
    let K : Submodule k (TaylorSeriesTop k) :=
      ⨅ i ∈ w.support, LinearMap.ker (TaylorSeriesTop.coeff k i)
    have hK : IsOpen (K : Set (TaylorSeriesTop k)) := by
      simp only [K, Submodule.coe_iInf]
      exact isOpen_biInter_finset fun i _ => TaylorSeriesTop.isOpen_ker_coeff k i
    refine Submodule.isOpen_mono (U := K) (fun g hg => ?_) hK
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker] at hg
    simp only [TaylorSeriesTop.evalPairing, LinearMap.flip_flip, LinearMap.mem_ker,
      Finsupp.sum, Finsupp.linearCombination_apply]
    simp only [Finset.sum_apply, LinearMap.coe_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [LinearMap.smul_apply, hg i hi, smul_zero]

/-- Separation of `⊗*` from `⊗→`: for discrete `V₁ = ⊕_ℕ k` and `V₂ = k[[t]]`, the kernel of
the evaluation pairing `V₁ ⊗ V₂ → k` is open in `V₁ ⊗* V₂` but not in `V₁ ⊗→ V₂` (no single
open `U₂ ⊆ k[[t]]` has `V₁ ⊗ U₂` inside it, since `tⁿ → 0` and `eₙ ⊗ tⁿ ↦ 1`). -/
theorem exists_isOpen_starTopology_not_isOpen_arrowTopology
    [TopologicalSpace (ℕ →₀ k)] [DiscreteTopology (ℕ →₀ k)] :
    ∃ P : Submodule k ((ℕ →₀ k) ⊗[k] TaylorSeriesTop k),
      IsOpen[TensorProduct.starTopology _ _] (P : Set ((ℕ →₀ k) ⊗[k] TaylorSeriesTop k)) ∧
        ¬ IsOpen[TensorProduct.arrowTopology _ _]
          (P : Set ((ℕ →₀ k) ⊗[k] TaylorSeriesTop k)) := by
  classical
  let ev : (ℕ →₀ k) ⊗[k] TaylorSeriesTop k →ₗ[k] k :=
    TensorProduct.lift (LinearMap.flip (TaylorSeriesTop.evalPairing k))
  have ev_tmul : ∀ w g, ev (w ⊗ₜ g) = TaylorSeriesTop.evalPairing k g w := fun _ _ => rfl
  refine ⟨LinearMap.ker ev, ?_, fun hopen => ?_⟩
  · refine isOpen_starTopology_of_discrete_left _ _ _ fun w =>
      ⟨LinearMap.ker ((TaylorSeriesTop.evalPairing k).flip w),
        (TaylorSeriesTop.evalAction k).isOpen_ker w, fun g hg => ?_⟩
    rw [LinearMap.mem_ker, ev_tmul]
    exact hg
  · -- Around each of its points, an open set of `⊗→` absorbs `V₁ ⊗ U₂` for a single open `U₂`.
    have absorb : ∀ O : Set ((ℕ →₀ k) ⊗[k] TaylorSeriesTop k),
        IsOpen[TensorProduct.arrowTopology _ _] O → ∀ a ∈ O,
        ∃ W : Submodule k (TaylorSeriesTop k), IsOpen (W : Set (TaylorSeriesTop k)) ∧
          ∀ x, ∀ y ∈ W, a + x ⊗ₜ[k] y ∈ O := by
      intro O hO
      induction hO with
      | basic s hs =>
        obtain ⟨L, ⟨⟨W, hW, hL⟩, _⟩, m, rfl⟩ := hs
        intro a ha
        refine ⟨W, hW, fun x y hy => ?_⟩
        show a + x ⊗ₜ[k] y - m ∈ L
        have hcomm : a + x ⊗ₜ[k] y - m = a - m + x ⊗ₜ[k] y := by abel
        rw [hcomm]
        exact L.add_mem ha (hL x y hy)
      | univ =>
        intro a _
        exact ⟨⊤, by simp only [Submodule.top_coe, isOpen_univ], fun _ _ _ => trivial⟩
      | inter s t _ _ ihs iht =>
        rintro a ⟨has, hat⟩
        obtain ⟨W, hW, hWs⟩ := ihs a has
        obtain ⟨W', hW', hWt⟩ := iht a hat
        exact ⟨W ⊓ W', hW.inter hW', fun x y hy => ⟨hWs x y hy.1, hWt x y hy.2⟩⟩
      | sUnion S _ ih =>
        rintro a ⟨s, hs, has⟩
        obtain ⟨W, hW, hWs⟩ := ih s hs a has
        exact ⟨W, hW, fun x y hy => ⟨s, hs, hWs x y hy⟩⟩
    obtain ⟨W, hW, hWev⟩ := absorb _ hopen 0 (LinearMap.ker ev).zero_mem
    letI : UniformSpace k := ⊥
    let pow : ℕ → TaylorSeriesTop k := fun n => (PowerSeries.X : PowerSeries k) ^ n
    have hpow : Filter.Tendsto pow Filter.atTop (𝓝 0) := by
      refine (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto
        (R := k) _ _ _).2 fun e => ?_
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_gt_atTop e] with j hej
      simp only [pow, PowerSeries.coeff_X_pow, hej.ne, if_false]
      exact map_zero (PowerSeries.coeff e)
    obtain ⟨j, hj⟩ := (hpow.eventually (hW.mem_nhds W.zero_mem)).exists
    have hker := hWev (Finsupp.single j 1) _ hj
    rw [zero_add] at hker
    have hone : ev (Finsupp.single j 1 ⊗ₜ[k] pow j) = 1 := by
      rw [ev_tmul]
      change (Finsupp.linearCombination k fun i => PowerSeries.coeff (R := k) i)
        (Finsupp.single j 1) (PowerSeries.X ^ j) = 1
      rw [Finsupp.linearCombination_single, one_smul k]
      exact PowerSeries.coeff_X_pow_self j
    exact one_ne_zero (hone.symm.trans hker)

/-- `ℚ[[t]]` with its `t`-adic topology is a topological vector space over `ℚ`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.1 (p. 110): a linearly compact space `lim V/U`, here `∏_ℕ ℚ`. -/
theorem isCompleteLinearTopology_taylorRat :
    IsCompleteLinearTopology ℚ (TaylorSeriesTop ℚ) :=
  TaylorSeriesTop.isCompleteLinearTopology (k := ℚ)

/-- `ℚ[[t]]` with its `t`-adic topology, as an object of `Top` over `ℚ`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.1 (p. 110). -/
def topVect_taylorRat : TopVect.{0, 0} ℚ :=
  ⟨TaylorSeriesTop ℚ⟩

/-- `ℚ[[t]]` with its `t`-adic topology is a topological associative algebra over `ℚ`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.1 (p. 112). -/
theorem isTopologicalAssocAlgebra_taylorRat :
    IsTopologicalAssocAlgebra ℚ (TaylorSeriesTop ℚ) :=
  TaylorSeriesTop.isTopologicalAssocAlgebra (k := ℚ)

/-- The evaluation pairing of `ℚ[[t]] ≅ ∏_ℕ ℚ` with the discrete `⊕_ℕ ℚ`, as an action into `ℚ`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.1 (p. 112). -/
def discreteAction_taylorRat :
    DiscreteAction ℚ (TaylorSeriesTop ℚ) (ℕ →₀ ℚ) ℚ :=
  TaylorSeriesTop.evalAction ℚ

/-- The action of `k[[t]]` on `k[t]/(t²) = k ⊕ k t` (coordinates `(a, b)` for `a + b t`):
`f · (a + b t) = f₀ a + (f₀ b + f₁ a) t`. -/
def TaylorSeriesTop.truncMul :
    TaylorSeriesTop k →ₗ[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) :=
  LinearMap.mk₂ k
    (fun g v => ![TaylorSeriesTop.coeff k 0 g * v 0,
      TaylorSeriesTop.coeff k 0 g * v 1 + TaylorSeriesTop.coeff k 1 g * v 0])
    (fun g g' v => by
      ext j
      fin_cases j <;> simp [map_add] <;> ring)
    (fun r g v => by
      ext j
      fin_cases j <;> simp [map_smul] <;> ring)
    (fun g v v' => by
      ext j
      fin_cases j <;> simp <;> ring)
    (fun r g v => by
      ext j
      fin_cases j <;> simp <;> ring)

/-- The action of `k[[t]]` on the discrete `k[t]/(t²)` is continuous: for each `x`, the kernel
of `f ↦ f · x` contains the open subspace `t² k[[t]]`. -/
def TaylorSeriesTop.truncAction :
    DiscreteAction k (TaylorSeriesTop k) (Fin 2 → k) (Fin 2 → k) where
  toLinearMap :=
    TaylorSeriesTop.truncMul k
  isOpen_ker v := by
    let K : Submodule k (TaylorSeriesTop k) :=
      LinearMap.ker (TaylorSeriesTop.coeff k 1) ⊓ LinearMap.ker (TaylorSeriesTop.coeff k 0)
    have hK : IsOpen (K : Set (TaylorSeriesTop k)) := by
      simp only [K, Submodule.coe_inf]
      exact (TaylorSeriesTop.isOpen_ker_coeff k 1).inter (TaylorSeriesTop.isOpen_ker_coeff k 0)
    refine Submodule.isOpen_mono (U := K) (fun g hg => ?_) hK
    simp only [K, Submodule.mem_inf, LinearMap.mem_ker] at hg
    obtain ⟨hg₁, hg₀⟩ := hg
    rw [LinearMap.mem_ker]
    ext j
    fin_cases j <;> simp [TaylorSeriesTop.truncMul, hg₀, hg₁]

/-- `k[t]/(t²)` (discrete) acted on by `k[[t]]` with its `t`-adic topology, over `ℚ`: the
truncation `k[[t]] → k[t]/(t²)` followed by multiplication, a non-semisimple discrete module.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.6, prose (p. 116). -/
def discreteActionCat_taylorRat_truncTwo :
    DiscreteActionCat.{0, 0, 0} ℚ (TaylorSeriesTop ℚ) :=
  { carrier := ModuleCat.of ℚ (Fin 2 → ℚ)
    action := TaylorSeriesTop.truncAction ℚ }

/-- Multiplication by `t` on `k[t]/(t²)`: `(a, b) ↦ (0, a)`. -/
def TaylorSeriesTop.truncShift :
    (Fin 2 → k) →ₗ[k] (Fin 2 → k) where
  toFun v := ![0, v 0]
  map_add' v v' := by
    ext j
    fin_cases j <;> simp
  map_smul' r v := by
    ext j
    fin_cases j <;> simp

theorem TaylorSeriesTop.truncMul_apply (g : TaylorSeriesTop k) (v : Fin 2 → k) :
    TaylorSeriesTop.truncMul k g v =
      ![TaylorSeriesTop.coeff k 0 g * v 0,
        TaylorSeriesTop.coeff k 0 g * v 1 + TaylorSeriesTop.coeff k 1 g * v 0] :=
  rfl

theorem TaylorSeriesTop.truncShift_apply (v : Fin 2 → k) :
    TaylorSeriesTop.truncShift k v = ![0, v 0] :=
  rfl

/-- Multiplication by `t` commutes with the action of `k[[t]]` on `k[t]/(t²)`. -/
theorem TaylorSeriesTop.truncShift_comm (g : TaylorSeriesTop k) (v : Fin 2 → k) :
    TaylorSeriesTop.truncShift k (TaylorSeriesTop.truncMul k g v) =
      TaylorSeriesTop.truncMul k g (TaylorSeriesTop.truncShift k v) := by
  simp only [TaylorSeriesTop.truncShift_apply, TaylorSeriesTop.truncMul_apply]
  ext j
  fin_cases j <;> simp

/-- Multiplication by `t`, a non-zero nilpotent endomorphism of `k[t]/(t²)` as an object acted on
by `ℚ[[t]]`: it intertwines the action (`k[[t]]` is commutative).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.6, prose (p. 116). -/
def discreteActionCatHom_taylorRat_truncShift : DiscreteActionCat.Hom ℚ
    discreteActionCat_taylorRat_truncTwo discreteActionCat_taylorRat_truncTwo :=
  { hom := TaylorSeriesTop.truncShift ℚ
    comm := fun g v => TaylorSeriesTop.truncShift_comm ℚ g v }

/-- The morphism `discreteActionCatHom_taylorRat_truncShift` is not zero (nor the identity). -/
theorem discreteActionCatHom_taylorRat_truncShift_ne_zero
    : discreteActionCatHom_taylorRat_truncShift.hom ![1, 0] ≠ 0 := by
  intro hzero
  have hval : discreteActionCatHom_taylorRat_truncShift.hom ![1, 0] = ![0, 1] :=
    TaylorSeriesTop.truncShift_apply ℚ ![1, 0]
  have hentry := congrFun hzero 1
  rw [hval] at hentry
  exact one_ne_zero hentry

end

end TaylorSeries

section FiberDerivedTensor

open CategoryTheory MonoidalCategory
open Limits CategoryTheory.Triangulated

namespace RT.Witnesses.Topology.Algebra.Module.LinearlyCompact

/-- `Vect_ℚ`. -/
abbrev VectRat := ModuleCat.{0} ℚ

noncomputable instance tensorLeft_preservesColimits (W : VectRat) :
    PreservesColimitsOfSize.{0, 0}
      ((curriedTensor VectRat).obj W) :=
  (ihom.adjunction W).leftAdjoint_preservesColimits

noncomputable instance tensorRight_preservesColimits (W : VectRat) :
    PreservesColimitsOfSize.{0, 0}
      ((curriedTensor VectRat).flip.obj W) :=
  preservesColimits_of_natIso
    (NatIso.ofComponents (fun V => β_ W V) : tensorLeft W ≅ tensorRight W)

lemma whiskerLeft_units_smul (V : VectRat) {W W' : VectRat} (s : ℤˣ) (g : W ⟶ W') :
    V ◁ (s • g) = s • (V ◁ g) := by
  simpa [Units.smul_def] using (tensorLeft V).map_zsmul (f := g) (r := (s : ℤ))

lemma units_smul_whiskerRight {W W' : VectRat} (s : ℤˣ) (g : W ⟶ W') (V : VectRat) :
    (s • g) ▷ V = s • (g ▷ V) := by
  simp only [Units.smul_def]
  exact (tensorRight V).map_zsmul (f := g) (r := (s : ℤ))

namespace Koszul

open GradedObject
open GradedObject.Monoidal

variable (X Y : GradedObject ℤ VectRat) (Z : GradedObject ℤ VectRat)

/-- The Koszul braiding `x ⊗ y ↦ (-1)^{pq} y ⊗ x` of `ℤ`-graded vector spaces. -/
noncomputable def braiding :
    X ⊗ Y ≅ Y ⊗ X where
  hom m := tensorObjDesc fun a b hab => (a * b).negOnePow •
    ((β_ (X a) (Y b)).hom ≫ ιTensorObj Y X b a m (by rw [add_comm]; exact hab))
  inv m := tensorObjDesc fun b a hba => (a * b).negOnePow •
    ((β_ (X a) (Y b)).inv ≫ ιTensorObj X Y a b m (by rw [add_comm]; exact hba))
  hom_inv_id := by
    ext m : 1
    apply tensorObj_ext
    intro a b hab
    simp only [categoryOfGradedObjects_comp, categoryOfGradedObjects_id, ι_tensorObjDesc_assoc,
      ι_tensorObjDesc, Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
      Iso.hom_inv_id_assoc, smul_smul, Int.units_mul_self, one_smul]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    ext m : 1
    apply tensorObj_ext
    intro b a hba
    simp only [categoryOfGradedObjects_comp, categoryOfGradedObjects_id, ι_tensorObjDesc_assoc,
      ι_tensorObjDesc, Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
      Iso.inv_hom_id_assoc, smul_smul, Int.units_mul_self, one_smul]
    exact (Category.comp_id _).symm

@[reassoc]
lemma ι_braiding_hom (a b m : ℤ) (hab : a + b = m) :
    ιTensorObj X Y a b m hab ≫ (braiding X Y).hom m =
      (a * b).negOnePow •
        (ιTensorObj X Y a b m hab ≫ (GradedObject.Monoidal.braiding X Y).hom m) := by
  simp [ι_tensorObjDesc, braiding, GradedObject.Monoidal.braiding]

variable {X Y Z} in
@[reassoc]
lemma ι_whiskerRight (φ : X ⟶ Y) (a b m : ℤ) (hab : a + b = m) :
    ιTensorObj X Z a b m hab ≫ (φ ▷ Z) m = (φ a ▷ Z b) ≫ ιTensorObj Y Z a b m hab := by
  change ιTensorObj X Z a b m hab ≫ Monoidal.tensorHom φ (𝟙 Z) m = _
  rw [ι_tensorHom]
  simp

variable {Y Z} in
@[reassoc]
lemma ι_whiskerLeft (φ : Y ⟶ Z) (a b m : ℤ) (hab : a + b = m) :
    ιTensorObj X Y a b m hab ≫ (X ◁ φ) m = (X a ◁ φ b) ≫ ιTensorObj X Z a b m hab := by
  change ιTensorObj X Y a b m hab ≫ Monoidal.tensorHom (𝟙 X) φ m = _
  rw [ι_tensorHom]
  simp

variable (U V W : GradedObject ℤ VectRat)

/-- The unsigned braiding of Mathlib. -/
local notation "uβ" =>
  GradedObject.Monoidal.braiding

@[reassoc]
lemma ι_uβ_hom (a b m : ℤ) (hab : a + b = m) :
    ιTensorObj U V a b m hab ≫ (uβ U V).hom m =
      (β_ (U a) (V b)).hom ≫ ιTensorObj V U b a m (by rw [add_comm]; exact hab) := by
  simp [ι_tensorObjDesc, GradedObject.Monoidal.braiding]

@[reassoc]
lemma ι₃'_braiding_whiskerRight (i j l m : ℤ) (hm : i + j + l = m) :
    ιTensorObj₃' U V W i j l m hm ≫ ((braiding U V).hom ▷ W) m =
      (i * j).negOnePow • (ιTensorObj₃' U V W i j l m hm ≫ ((uβ U V).hom ▷ W) m) := by
  simp only [ιTensorObj₃'_eq U V W i j l m hm _ rfl, Category.assoc,
    ι_whiskerRight, ← comp_whiskerRight_assoc, ι_braiding_hom,
    units_smul_whiskerRight, Linear.units_smul_comp]
  rfl

@[reassoc]
lemma ι₃_whiskerLeft_braiding (i j l m : ℤ) (hm : i + j + l = m) :
    ιTensorObj₃ U V W i j l m hm ≫ (U ◁ (braiding V W).hom) m =
      (j * l).negOnePow • (ιTensorObj₃ U V W i j l m hm ≫ (U ◁ (uβ V W).hom) m) := by
  simp only [ιTensorObj₃_eq U V W i j l m hm _ rfl, Category.assoc,
    ι_whiskerLeft, ← whiskerLeft_comp_assoc, ι_braiding_hom,
    whiskerLeft_units_smul, Linear.units_smul_comp]
  rfl

@[reassoc]
lemma ι₃_braiding (i j l m : ℤ) (hm : i + j + l = m) :
    ιTensorObj₃ U V W i j l m hm ≫ (braiding U (V ⊗ W)).hom m =
      (i * (j + l)).negOnePow • (ιTensorObj₃ U V W i j l m hm ≫ (uβ U (V ⊗ W)).hom m) := by
  have signed := ι_braiding_hom U (V ⊗ W) i (j + l) m ((add_assoc i j l).symm.trans hm)
  simp only [ιTensorObj₃_eq U V W i j l m hm _ rfl, Category.assoc]
  exact (congrArg (fun t => (U i ◁ ιTensorObj V W j l (j + l) rfl) ≫ t) signed).trans
    (Linear.comp_units_smul _ _ _)

@[reassoc]
lemma ι₃'_braiding (i j l m : ℤ) (hm : i + j + l = m) :
    ιTensorObj₃' U V W i j l m hm ≫ (braiding (U ⊗ V) W).hom m =
      ((i + j) * l).negOnePow •
        (ιTensorObj₃' U V W i j l m hm ≫ (uβ (U ⊗ V) W).hom m) := by
  have signed := ι_braiding_hom (U ⊗ V) W (i + j) l m hm
  simp only [ιTensorObj₃'_eq U V W i j l m hm _ rfl, Category.assoc]
  exact (congrArg (fun t => (ιTensorObj U V i j (i + j) rfl ▷ W l) ≫ t) signed).trans
    (Linear.comp_units_smul _ _ _)

@[reassoc]
lemma ι₃'_associator_hom (i j l m : ℤ) (hm : i + j + l = m) :
    ιTensorObj₃' U V W i j l m hm ≫ (α_ U V W).hom m =
      (α_ _ _ _).hom ≫ ιTensorObj₃ U V W i j l m hm :=
  ιTensorObj₃'_associator_hom U V W i j l m hm

@[reassoc]
lemma ι₃_associator_inv (i j l m : ℤ) (hm : i + j + l = m) :
    ιTensorObj₃ U V W i j l m hm ≫ (α_ U V W).inv m =
      (α_ _ _ _).inv ≫ ιTensorObj₃' U V W i j l m hm :=
  ιTensorObj₃_associator_inv U V W i j l m hm

@[reassoc]
lemma ι₃'_uβ_whiskerRight (i j l m : ℤ) (hm : i + j + l = m) (hm' : j + i + l = m) :
    ιTensorObj₃' U V W i j l m hm ≫ ((uβ U V).hom ▷ W) m =
      ((β_ (U i) (V j)).hom ▷ W l) ≫ ιTensorObj₃' V U W j i l m hm' := by
  simp only [ιTensorObj₃'_eq U V W i j l m hm _ rfl,
    ιTensorObj₃'_eq V U W j i l m hm' (i + j) (add_comm _ _), Category.assoc, ι_whiskerRight,
    ← comp_whiskerRight_assoc, ι_uβ_hom]

@[reassoc]
lemma ι₃_uβ_whiskerLeft (i j l m : ℤ) (hm : i + j + l = m) (hm' : i + l + j = m) :
    ιTensorObj₃ U V W i j l m hm ≫ (U ◁ (uβ V W).hom) m =
      (U i ◁ (β_ (V j) (W l)).hom) ≫ ιTensorObj₃ U W V i l j m hm' := by
  simp only [ιTensorObj₃_eq U V W i j l m hm _ rfl,
    ιTensorObj₃_eq U W V i l j m hm' (j + l) (add_comm _ _), Category.assoc, ι_whiskerLeft,
    ← whiskerLeft_comp_assoc, ι_uβ_hom]

lemma hexagon_forward :
    (α_ U V W).hom ≫ (braiding U (V ⊗ W)).hom ≫ (α_ V W U).hom =
      ((braiding U V).hom ▷ W) ≫ (α_ V U W).hom ≫ (V ◁ (braiding U W).hom) := by
  ext m : 1
  apply tensorObj₃'_ext
  intro i j l hm
  simp_rw [categoryOfGradedObjects_comp]
  have hm' : j + i + l = m := by
    rw [add_comm j i]
    exact hm
  -- moving `U` past `V ⊗ W` at once gives a single sign
  have hleft : ιTensorObj₃' U V W i j l m hm ≫ (α_ U V W).hom m ≫
      (braiding U (V ⊗ W)).hom m ≫ (α_ V W U).hom m =
        (i * (j + l)).negOnePow • (ιTensorObj₃' U V W i j l m hm ≫
          (α_ U V W).hom m ≫ (uβ U (V ⊗ W)).hom m ≫ (α_ V W U).hom m) := by
    erw [ιTensorObj₃'_associator_hom_assoc,
      ιTensorObj₃'_associator_hom_assoc]
    rw [← Category.assoc (ιTensorObj₃ _ _ _ _ _ _ _ _),
      ι₃_braiding, Linear.units_smul_comp, Linear.comp_units_smul,
      Category.assoc]
  -- moving it past `V` and then past `W` gives two
  have hright : ιTensorObj₃' U V W i j l m hm ≫ ((braiding U V).hom ▷ W) m ≫
      (α_ V U W).hom m ≫ (V ◁ (braiding U W).hom) m =
        ((i * j).negOnePow * (i * l).negOnePow) •
          (ιTensorObj₃' U V W i j l m hm ≫ ((uβ U V).hom ▷ W) m ≫ (α_ V U W).hom m ≫
            (V ◁ (uβ U W).hom) m) := by
    rw [ι₃'_braiding_whiskerRight_assoc U V W i j l m hm, Linear.units_smul_comp]
    simp only [Category.assoc, ι₃'_uβ_whiskerRight_assoc U V W i j l m hm hm']
    rw [ι₃'_associator_hom_assoc, ι₃'_associator_hom_assoc,
      ι₃_whiskerLeft_braiding, Linear.comp_units_smul,
      Linear.comp_units_smul, smul_smul]
  -- Mathlib's hexagon compares what remains
  have hplain : ιTensorObj₃' U V W i j l m hm ≫ (α_ U V W).hom m ≫ (uβ U (V ⊗ W)).hom m ≫
      (α_ V W U).hom m = ιTensorObj₃' U V W i j l m hm ≫ ((uβ U V).hom ▷ W) m ≫
        (α_ V U W).hom m ≫ (V ◁ (uβ U W).hom) m := by
    have hmathlib := congrArg (fun η => ιTensorObj₃' U V W i j l m hm ≫ η m)
      (BraidedCategory.hexagon_forward (C := GradedObject ℤ VectRat) U V W)
    simp only [categoryOfGradedObjects_comp] at hmathlib
    exact hmathlib
  refine hleft.trans (Eq.trans ?_ hright.symm)
  rw [mul_add, Int.negOnePow_add, hplain]

lemma hexagon_reverse :
    (α_ U V W).inv ≫ (braiding (U ⊗ V) W).hom ≫ (α_ W U V).inv =
      (U ◁ (braiding V W).hom) ≫ (α_ U W V).inv ≫ ((braiding U W).hom ▷ V) := by
  ext m : 1
  apply tensorObj₃_ext
  intro i j l hm
  simp_rw [categoryOfGradedObjects_comp]
  have hm' : i + l + j = m := (add_right_comm i l j).trans hm
  -- moving `U ⊗ V` past `W` at once gives a single sign
  have hleft : ιTensorObj₃ U V W i j l m hm ≫ (α_ U V W).inv m ≫
      (braiding (U ⊗ V) W).hom m ≫ (α_ W U V).inv m =
        ((i + j) * l).negOnePow • (ιTensorObj₃ U V W i j l m hm ≫
          (α_ U V W).inv m ≫ (uβ (U ⊗ V) W).hom m ≫ (α_ W U V).inv m) := by
    rw [ι₃_associator_inv_assoc, ι₃_associator_inv_assoc,
      ι₃'_braiding_assoc, Linear.units_smul_comp,
      Linear.comp_units_smul, Category.assoc]
  -- moving `V` first and `U` afterwards gives two
  have hright : ιTensorObj₃ U V W i j l m hm ≫ (U ◁ (braiding V W).hom) m ≫
      (α_ U W V).inv m ≫ ((braiding U W).hom ▷ V) m =
        ((j * l).negOnePow * (i * l).negOnePow) •
          (ιTensorObj₃ U V W i j l m hm ≫ (U ◁ (uβ V W).hom) m ≫ (α_ U W V).inv m ≫
            ((uβ U W).hom ▷ V) m) := by
    rw [ι₃_whiskerLeft_braiding_assoc U V W i j l m hm, Linear.units_smul_comp]
    simp only [Category.assoc, ι₃_uβ_whiskerLeft_assoc U V W i j l m hm hm']
    rw [ι₃_associator_inv_assoc, ι₃_associator_inv_assoc,
      ι₃'_braiding_whiskerRight, Linear.comp_units_smul,
      Linear.comp_units_smul, smul_smul]
  -- Mathlib's hexagon compares what remains
  have hplain : ιTensorObj₃ U V W i j l m hm ≫ (α_ U V W).inv m ≫ (uβ (U ⊗ V) W).hom m ≫
      (α_ W U V).inv m = ιTensorObj₃ U V W i j l m hm ≫ (U ◁ (uβ V W).hom) m ≫
        (α_ U W V).inv m ≫ ((uβ U W).hom ▷ V) m := by
    have hmathlib := congrArg (fun η => ιTensorObj₃ U V W i j l m hm ≫ η m)
      (BraidedCategory.hexagon_reverse (C := GradedObject ℤ VectRat) U V W)
    simp only [categoryOfGradedObjects_comp] at hmathlib
    exact hmathlib
  refine hleft.trans (Eq.trans ?_ hright.symm)
  rw [add_mul, Int.negOnePow_add, mul_comm ((i * l).negOnePow), hplain]

lemma braiding_naturality_right {X V W : GradedObject ℤ VectRat} (φ : V ⟶ W) :
    X ◁ φ ≫ (braiding X W).hom = (braiding X V).hom ≫ φ ▷ X := by
  ext m : 1
  apply tensorObj_ext
  intro a b hab
  have hplain := congrArg (fun η => ιTensorObj X V a b m hab ≫ η m)
    (BraidedCategory.braiding_naturality_right (C := GradedObject ℤ VectRat) X φ)
  simp only [categoryOfGradedObjects_comp] at hplain ⊢
  rw [ι_whiskerLeft_assoc] at hplain ⊢
  rw [ι_braiding_hom, ι_braiding_hom_assoc,
    Linear.comp_units_smul, Linear.units_smul_comp]
  exact congrArg _ hplain

lemma braiding_naturality_left {U V Z : GradedObject ℤ VectRat} (φ : U ⟶ V) :
    φ ▷ Z ≫ (braiding V Z).hom = (braiding U Z).hom ≫ Z ◁ φ := by
  ext m : 1
  apply tensorObj_ext
  intro a b hab
  have hplain := congrArg (fun η => ιTensorObj U Z a b m hab ≫ η m)
    (BraidedCategory.braiding_naturality_left (C := GradedObject ℤ VectRat) φ Z)
  simp only [categoryOfGradedObjects_comp] at hplain ⊢
  rw [ι_whiskerRight_assoc] at hplain ⊢
  rw [ι_braiding_hom, ι_braiding_hom_assoc,
    Linear.comp_units_smul, Linear.units_smul_comp]
  exact congrArg _ hplain

lemma symmetry : (braiding U V).hom ≫ (braiding V U).hom = 𝟙 _ := by
  ext m : 1
  apply tensorObj_ext
  intro a b hab
  simp only [braiding, categoryOfGradedObjects_comp, categoryOfGradedObjects_id,
    ι_tensorObjDesc_assoc, ι_tensorObjDesc, Linear.units_smul_comp, Linear.comp_units_smul,
    Category.assoc, SymmetricCategory.symmetry_assoc, smul_smul, mul_comm b a,
    Int.units_mul_self, one_smul]
  exact (Category.comp_id _).symm

end Koszul

section Complexes

open HomologicalComplex

/-- The braiding of `Vect_ℚ` on the bicomplex `(K^p ⊗ L^q)_{p,q}`. -/
noncomputable def tensorBicomplexBraiding (E F : CochainComplex VectRat ℤ) :
    (((curriedTensor VectRat).mapBifunctorHomologicalComplex _ _).obj E).obj F ≅
      (((curriedTensor VectRat).flip.mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj E).obj F :=
  HomologicalComplex.Hom.isoOfComponents (fun p =>
      HomologicalComplex.Hom.isoOfComponents (fun q => β_ (E.X p) (F.X q))
        (fun q q' _ => (BraidedCategory.braiding_naturality_right (E.X p) (F.d q q')).symm))
    (fun p p' _ => by
      ext q : 1
      exact (BraidedCategory.braiding_naturality_left _ (F.X q)).symm)

/-- The Koszul braiding `K ⊗ L ≅ L ⊗ K` of cochain complexes of `ℚ`-vector spaces. -/
noncomputable def braidingComplex (E F : CochainComplex VectRat ℤ) : E ⊗ F ≅ F ⊗ E :=
  HomologicalComplex₂.total.mapIso (tensorBicomplexBraiding E F) (ComplexShape.up ℤ) ≪≫
    HomologicalComplex.mapBifunctorFlipIso F E (curriedTensor VectRat) (ComplexShape.up ℤ)

lemma braidingComplex_hom_f (E F : CochainComplex VectRat ℤ) (m : ℤ) :
    (braidingComplex E F).hom.f m = (Koszul.braiding E.X F.X).hom m := by
  apply mapBifunctor.hom_ext
  intro p q hpq
  erw [Koszul.ι_braiding_hom E.X F.X p q m hpq, Koszul.ι_uβ_hom]
  simp only [braidingComplex, tensorBicomplexBraiding,
    Iso.trans_hom, comp_f, HomologicalComplex₂.total.mapIso_hom]
  erw [HomologicalComplex₂.ιTotal_map_assoc]; simp only [Hom.isoOfComponents_hom_f]
  erw [ι_mapBifunctorFlipIso_hom]
  refine (Linear.comp_units_smul ..).trans ?_
  rw [mul_comm p q]
  rfl

/-- The underlying graded object of a cochain complex. -/
abbrev gr (E : CochainComplex VectRat ℤ) : GradedObject ℤ VectRat := E.X

lemma braidingComplex_hom_f' (E F : CochainComplex VectRat ℤ) :
    (braidingComplex E F).hom.f = (Koszul.braiding E.X F.X).hom :=
  funext fun m => braidingComplex_hom_f E F m

lemma whiskerRight_f' {E F : CochainComplex VectRat ℤ} (φ : E ⟶ F)
    (G : CochainComplex VectRat ℤ) (m : ℤ) :
    (φ ▷ G).f m = ((φ.f : gr E ⟶ gr F) ▷ gr G) m :=
  rfl

lemma whiskerLeft_f' (E : CochainComplex VectRat ℤ)
    {F G : CochainComplex VectRat ℤ} (φ : F ⟶ G) (m : ℤ) :
    (E ◁ φ).f m = (gr E ◁ (φ.f : gr F ⟶ gr G)) m :=
  rfl

lemma associator_hom_f' (E F G : CochainComplex VectRat ℤ) (m : ℤ) :
    (α_ E F G).hom.f m = (α_ (gr E) (gr F) (gr G)).hom m :=
  rfl

lemma associator_inv_f' (E F G : CochainComplex VectRat ℤ) (m : ℤ) :
    (α_ E F G).inv.f m = (α_ (gr E) (gr F) (gr G)).inv m :=
  rfl

/-- Cochain complexes of `ℚ`-vector spaces with the Koszul sign rule: a symmetric monoidal
category. -/
noncomputable instance :
    SymmetricCategory (CochainComplex VectRat ℤ) where
  braiding := braidingComplex
  braiding_naturality_right E F G φ := by
    apply HomologicalComplex.hom_ext
    intro m
    simp only [comp_f, whiskerRight_f', whiskerLeft_f', braidingComplex_hom_f']
    exact congrArg (fun η => η m) (Koszul.braiding_naturality_right (X := E.X) φ.f)
  braiding_naturality_left φ G := by
    apply HomologicalComplex.hom_ext
    intro m
    simp only [comp_f, whiskerRight_f', whiskerLeft_f', braidingComplex_hom_f']
    exact congrArg (fun η => η m) (Koszul.braiding_naturality_left (Z := G.X) φ.f)
  hexagon_forward E F G := by
    apply HomologicalComplex.hom_ext
    intro m
    simp only [comp_f, whiskerRight_f', whiskerLeft_f', associator_hom_f',
      braidingComplex_hom_f']
    exact congrArg (fun η => η m) (Koszul.hexagon_forward E.X F.X G.X)
  hexagon_reverse E F G := by
    apply HomologicalComplex.hom_ext
    intro m
    simp only [comp_f, whiskerRight_f', whiskerLeft_f', associator_inv_f',
      braidingComplex_hom_f']
    exact congrArg (fun η => η m) (Koszul.hexagon_reverse E.X F.X G.X)
  symmetry E F := by
    apply HomologicalComplex.hom_ext
    intro m
    simp only [comp_f, id_f, braidingComplex_hom_f']
    exact congrArg (fun η => η m) (Koszul.symmetry E.X F.X)

end Complexes

section Contractible

open HomologicalComplex LinearMap

section LinearAlgebra

variable {A B C : Type}
variable [AddCommGroup A] [Module ℚ A]
variable [AddCommGroup B] [Module ℚ B]
variable [AddCommGroup C] [Module ℚ C]
variable (d₁ : A →ₗ[ℚ] B) (d₂ : B →ₗ[ℚ] C)
variable (hzero : ∀ x, d₂ (d₁ x) = 0) (hex : ker d₂ ≤ range d₁) (CA : Submodule ℚ A)
  (hA : IsCompl (ker d₁) CA) (CB : Submodule ℚ B) (hB : IsCompl (ker d₂) CB)

/-- `d₁` restricted to a complement of its kernel, onto its range. -/
noncomputable def complEquivRange :
    CA ≃ₗ[ℚ] range d₁ :=
  (Submodule.quotientEquivOfIsCompl _ _ hA).symm.trans
    d₁.quotKerEquivRange

lemma complEquivRange_apply (x : CA) :
    (complEquivRange d₁ CA hA x : B) = d₁ x := by
  have hclass : (Submodule.quotientEquivOfIsCompl _ _ hA).symm x =
      Submodule.Quotient.mk (x : A) := by
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    exact Eq.symm (Submodule.quotientEquivOfIsCompl_apply_mk_right hA x)
  simp [complEquivRange, hclass, LinearMap.quotKerEquivRange_apply_mk]

/-- The contracting map `B → A` of a split exact segment `A → B → C`. -/
noncomputable def splitMap :
    B →ₗ[ℚ] A :=
  CA.subtype ∘ₗ
    (complEquivRange d₁ CA hA).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict (range d₁)
        ((ker d₂).projection CB hB)
        (fun z => hex (Submodule.projection_apply_mem hB z))

lemma d₁_splitMap (y : B) :
    d₁ (splitMap d₁ d₂ hex CA hA CB hB y) = (ker d₂).projection CB hB y := by
  have hy := complEquivRange_apply d₁ CA hA ((complEquivRange d₁ CA hA).symm
    ⟨(ker d₂).projection CB hB y, hex (Submodule.projection_apply_mem hB y)⟩)
  rw [LinearEquiv.apply_symm_apply] at hy
  exact hy.symm

include hzero in
lemma splitMap_d₁ (x : A) :
    splitMap d₁ d₂ hex CA hA CB hB (d₁ x) =
      CA.projection (ker d₁) hA.symm x := by
  -- `w` is the component of `x` in the complement `CA`.
  obtain ⟨w, hw⟩ : ∃ w : CA, (w : A) = CA.projection (ker d₁) hA.symm x :=
    ⟨⟨_, Submodule.projection_apply_mem hA.symm x⟩, rfl⟩
  -- `d₁ x` is a cocycle, so projecting onto `ker d₂` fixes it.
  have hfix : (ker d₂).projection CB hB (d₁ x) = d₁ x :=
    Submodule.projection_apply_left hB ⟨d₁ x, hzero x⟩
  -- `d₁` does not see the component of `x` in its kernel.
  have hcomp : d₁ (CA.projection (ker d₁) hA.symm x) = d₁ x := by
    have hker : d₁ ((ker d₁).projection CA hA x) = 0 := Submodule.projection_apply_mem hA x
    calc d₁ (CA.projection (ker d₁) hA.symm x)
        = d₁ ((ker d₁).projection CA hA x) + d₁ (CA.projection (ker d₁) hA.symm x) := by
          rw [hker, zero_add]
      _ = d₁ x := by
          rw [← map_add, Submodule.projection_add_projection_eq_self hA x]
  have hinv : (complEquivRange d₁ CA hA).symm
      ⟨(ker d₂).projection CB hB (d₁ x),
        hex (Submodule.projection_apply_mem hB (d₁ x))⟩ = w := by
    refine (LinearEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
    rw [complEquivRange_apply, hw]
    exact hfix.trans hcomp.symm
  exact (congrArg Subtype.val hinv).trans hw

end LinearAlgebra

variable (P : CochainComplex VectRat ℤ)

/-- A complement of the cocycles in degree `n`. -/
noncomputable def complD (m : ℤ) :
    Submodule ℚ (P.X m) :=
  Classical.choose <|
    exists_isCompl (ker (P.d m (m + 1)).hom)

lemma isCompl_complD (m : ℤ) :
    IsCompl (ker (P.d m (m + 1)).hom) (complD P m) :=
  Classical.choose_spec <|
    exists_isCompl (ker (P.d m (m + 1)).hom)

lemma d_d_apply (a b c : ℤ) (v : P.X a) :
    (P.d b c).hom ((P.d a b).hom v) = 0 := by
  change (P.d a b ≫ P.d b c).hom v = 0
  rw [P.d_comp_d]
  rfl

variable {P}

lemma ker_le_range_of_acyclic (hP : P.Acyclic) (n : ℤ) :
    ker (P.d (n + 1) (n + 1 + 1)).hom ≤
      range (P.d n (n + 1)).hom := by
  have hex := (P.exactAt_iff' n (n + 1) (n + 1 + 1) (by simp) (by simp)).1 (hP (n + 1))
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
  exact hex

/-- The contracting homotopy of an acyclic complex of `ℚ`-vector spaces, in degree `m + 1`. -/
noncomputable def contraction (hP : P.Acyclic) (n : ℤ) :
    P.X (n + 1) ⟶ P.X n :=
  ModuleCat.ofHom (splitMap
    (P.d n (n + 1)).hom (P.d (n + 1) (n + 1 + 1)).hom
    (ker_le_range_of_acyclic hP n)
    (complD P n) (isCompl_complD P n)
    (complD P (n + 1)) (isCompl_complD P (n + 1)))

/-- The components of the contracting homotopy. -/
noncomputable def contractionHom (hP : P.Acyclic) (a b : ℤ)
    (hab : (ComplexShape.up ℤ).Rel b a) : P.X a ⟶ P.X b := by
  change b + 1 = a at hab
  subst hab
  exact contraction hP b

lemma nullHomotopicMap'_contractionHom (hP : P.Acyclic) :
    Homotopy.nullHomotopicMap' (contractionHom hP) = 𝟙 P := by
  ext i : 1
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
  rw [Homotopy.nullHomotopicMap'_f (c := ComplexShape.up ℤ)
    (k₂ := n) (k₀ := n + 1 + 1) rfl rfl]
  ext v
  change (contraction hP (n + 1)).hom ((P.d (n + 1) (n + 1 + 1)).hom v) +
    (P.d n (n + 1)).hom ((contraction hP n).hom v) = v
  simp only [ModuleCat.hom_ofHom, contraction]
  rw [splitMap_d₁ _ _
      (d_d_apply P (n + 1) (n + 1 + 1) (n + 1 + 1 + 1)),
    d₁_splitMap]
  have hsplit := Submodule.projection_add_projection_eq_self (isCompl_complD P (n + 1)) v
  exact (add_comm _ _).trans hsplit

/-- An acyclic complex of `ℚ`-vector spaces is contractible. -/
noncomputable def homotopyOfAcyclic (hP : P.Acyclic) :
    Homotopy (𝟙 P) 0 :=
  (Homotopy.ofEq
    (nullHomotopicMap'_contractionHom hP).symm).trans
      (Homotopy.nullHomotopy' (contractionHom hP))

end Contractible

section QuasiIso

open HomologicalComplex
open HomotopyCategory Pretriangulated

lemma isIso_quotient_map_of_quasiIso {E F : CochainComplex VectRat ℤ}
    (φ : E ⟶ F) [QuasiIso φ] :
    IsIso ((quotient VectRat (ComplexShape.up ℤ)).map φ) := by
  have hφ : HomotopyCategory.quasiIso VectRat (ComplexShape.up ℤ)
      ((quotient VectRat (ComplexShape.up ℤ)).map φ) :=
    (quotient_map_mem_quasiIso_iff φ).2
      ((HomologicalComplex.mem_quasiIso_iff φ).2 inferInstance)
  rw [quasiIso_eq_trW_subcategoryAcyclic] at hφ
  -- The cone of `φ` is acyclic, hence contractible, hence zero up to homotopy.
  obtain ⟨⟨D⟩, a, b, htri, hD⟩ := hφ
  have hcone : IsZero ((quotient VectRat (ComplexShape.up ℤ)).obj D) := by
    refine (isZero_quotient_obj_iff D).2 ⟨homotopyOfAcyclic ?_⟩
    exact (quotient_obj_mem_subcategoryAcyclic_iff_acyclic D).1 hD
  exact (Triangle.isZero₃_iff_isIso₁ _ htri).1 hcone

lemma quasiIso_whiskerRight {E F : CochainComplex VectRat ℤ}
    (φ : E ⟶ F) [QuasiIso φ] (G : CochainComplex VectRat ℤ) :
    QuasiIso (φ ▷ G) := by
  have hiso := isIso_quotient_map_of_quasiIso φ
  -- Lift the inverse of `φ` in the homotopy category to a map of complexes.
  obtain ⟨ψ, hψ⟩ := (quotient VectRat (ComplexShape.up ℤ)).map_surjective
    (inv ((quotient VectRat (ComplexShape.up ℤ)).map φ))
  have hE : Homotopy (φ ≫ ψ) (𝟙 E) := homotopyOfEq _ _ (by simp [hψ])
  have hF : Homotopy (ψ ≫ φ) (𝟙 F) := homotopyOfEq _ _ (by simp [hψ])
  let e : HomotopyEquiv (E ⊗ G) (F ⊗ G) :=
    { hom := φ ▷ G
      inv := ψ ▷ G
      homotopyHomInvId := (Homotopy.ofEq (comp_whiskerRight φ ψ G).symm).trans
        ((mapBifunctorMapHomotopy₁ hE (𝟙 G) (curriedTensor VectRat) (ComplexShape.up ℤ)).trans
          (Homotopy.ofEq (id_whiskerRight E G)))
      homotopyInvHomId := (Homotopy.ofEq (comp_whiskerRight ψ φ G).symm).trans
        ((mapBifunctorMapHomotopy₁ hF (𝟙 G) (curriedTensor VectRat) (ComplexShape.up ℤ)).trans
          (Homotopy.ofEq (id_whiskerRight F G))) }
  exact e.quasiIso_hom

/-- Quasi-isomorphisms of complexes of `ℚ`-vector spaces are stable under `⊗`. -/
instance :
    (HomologicalComplex.quasiIso VectRat
      (ComplexShape.up ℤ)).IsMonoidal where
  whiskerRight φ hφ G := by
    have hq : QuasiIso φ := (HomologicalComplex.mem_quasiIso_iff φ).1 hφ
    exact (HomologicalComplex.mem_quasiIso_iff _).2 (quasiIso_whiskerRight φ G)
  whiskerLeft G _ _ φ hφ := by
    have hq : QuasiIso φ := (HomologicalComplex.mem_quasiIso_iff φ).1 hφ
    have hright := quasiIso_whiskerRight φ G
    -- The braiding reduces the left case to the right one.
    have hconj : G ◁ φ = (β_ G _).hom ≫ (φ ▷ G) ≫ (β_ G _).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact BraidedCategory.braiding_naturality_right G φ
    refine (HomologicalComplex.mem_quasiIso_iff _).2 ?_
    rw [hconj]
    infer_instance

end QuasiIso

section Derived

attribute [local instance]
  HasDerivedCategory.standard

/-- `D(Vect_ℚ)` with the derived tensor product (localization of the Koszul tensor product of
complexes at the quasi-isomorphisms). -/
@[instance_reducible]
noncomputable def derivedMonoidal : MonoidalCategory (DerivedCategory VectRat) :=
  inferInstanceAs (MonoidalCategory
    (LocalizedMonoidal DerivedCategory.Q
      (HomologicalComplex.quasiIso VectRat (ComplexShape.up ℤ))
      (Iso.refl _)))

attribute [local instance high]
  derivedMonoidal

/-- The derived tensor product on `D(Vect_ℚ)` is symmetric. -/
@[instance_reducible]
noncomputable def derivedSymmetric : SymmetricCategory (DerivedCategory VectRat) :=
  inferInstanceAs (SymmetricCategory
    (LocalizedMonoidal DerivedCategory.Q
      (HomologicalComplex.quasiIso VectRat (ComplexShape.up ℤ))
      (Iso.refl _)))

attribute [local instance high]
  derivedSymmetric

/-- DEGENERATE (the identity functor, `X = pt`): the fiber functor
`ev_x : QLisse(X) → Vect_ℚ` at `X = pt`, the identity of `D(Vect_ℚ)`, symmetric monoidal for the
derived tensor product, triangulated, conservative and t-exact for the canonical t-structure; a
degenerate check.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §1.2.8,
eq. (1.3), for `X = pt` (`QLisse(pt) = Vect`). -/
noncomputable def _root_.fiberFunctorDerived : TStructure.FiberFunctor
    (DerivedCategory.TStructure.t (C := VectRat)) (DerivedCategory.TStructure.t (C := VectRat))
    where
  functor := 𝟭 _
  le_zero _ h := h
  ge_zero _ h := h

end Derived

end LinearlyCompact
end RT.Witnesses.Topology.Algebra.Module

end FiberDerivedTensor
