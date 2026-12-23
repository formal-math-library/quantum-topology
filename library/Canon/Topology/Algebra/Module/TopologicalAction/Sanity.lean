import Canon.Topology.Algebra.Module.TopologicalAction
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions

open TensorProduct Topology Filter

universe u v w w₁

attribute [local instance] LieRing.ofAssociativeRing

variable (k : Type u) [Field k]

section Helpers

/-- For discrete `V₁`, `V₂` the `⊗*` topology on `V₁ ⊗ V₂` is discrete. -/
theorem discreteTopology_starTopology (V₁ V₂ : Type v) [AddCommGroup V₁] [Module k V₁]
    [TopologicalSpace V₁] [IsTopologicalAddGroup V₁] [DiscreteTopology V₁] [AddCommGroup V₂]
    [Module k V₂] [TopologicalSpace V₂] [IsTopologicalAddGroup V₂] [DiscreteTopology V₂] :
    @DiscreteTopology (V₁ ⊗[k] V₂) (TensorProduct.starTopology (k := k) V₁ V₂) := by
  let _ := TensorProduct.starTopology (k := k) V₁ V₂
  have _ : IsTopologicalAddGroup (V₁ ⊗[k] V₂) :=
    Submodule.isTopologicalAddGroup_linearTopologyOf k _
  refine discreteTopology_of_isOpen_singleton_zero (TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨⊥, ⟨⟨⊥, ⊥, isOpen_discrete _, isOpen_discrete _, fun x hx y _ => ?_⟩,
      fun x => ⟨⊥, isOpen_discrete _, fun y hy => ?_⟩,
      fun y => ⟨⊥, isOpen_discrete _, fun x hx => ?_⟩⟩, 0, ?_⟩)
  · rw [(Submodule.mem_bot k).1 hx, TensorProduct.zero_tmul]; exact Submodule.zero_mem _
  · rw [(Submodule.mem_bot k).1 hy, TensorProduct.tmul_zero]; exact Submodule.zero_mem _
  · rw [(Submodule.mem_bot k).1 hx, TensorProduct.zero_tmul]; exact Submodule.zero_mem _
  · ext z; simp

namespace TopologicalActionSanity

open CategoryTheory Limits

/-- For `x ≠ 0`, `Hom(k x, -)` is the forgetful functor `ModuleCat k ⥤ AddCommGrp`
(evaluation at `x`), which preserves direct sums, so `k x` is compact. -/
theorem isDirectSumCompact_span_singleton {X : Type w} [AddCommGroup X] [Module k X] (x : X)
    (hx : x ≠ 0) : IsDirectSumCompact (ModuleCat.of k (Submodule.span k {x})) := by
  let P := ModuleCat.of k (Submodule.span k {x})
  let e : k ≃ₗ[k] Submodule.span k {x} := LinearEquiv.toSpanNonzeroSingleton k X x hx
  let x' : Submodule.span k {x} := ⟨x, Submodule.mem_span_singleton_self x⟩
  have he : ∀ z : Submodule.span k {x}, z = e.symm z • x' := fun z => by
    conv_lhs => rw [← e.apply_symm_apply z]
    rw [LinearEquiv.toSpanNonzeroSingleton_apply]
    rfl
  let E : ∀ Y : ModuleCat.{w} k, (P ⟶ Y) ≃+ Y := fun Y =>
    { toFun := fun φ => φ.hom x'
      invFun := fun y => ModuleCat.ofHom (LinearMap.toSpanSingleton k Y y ∘ₗ e.symm.toLinearMap)
      left_inv := fun φ => by
        ext z
        simp only [ModuleCat.hom_ofHom, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, LinearMap.toSpanSingleton_apply]
        conv_rhs => rw [he z]
        rw [map_smul]
      right_inv := fun y => by
        simp only [ModuleCat.hom_ofHom, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, LinearMap.toSpanSingleton_apply]
        have : e.symm x' = 1 := by
          rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_one]
        rw [this, one_smul]
      map_add' := fun φ ψ => rfl }
  let N : preadditiveCoyoneda.obj (Opposite.op P) ≅ forget₂ (ModuleCat.{w} k) AddCommGrpCat :=
    NatIso.ofComponents (fun Y => (E Y).toAddCommGrpIso) fun f => rfl
  intro J
  exact preservesColimitsOfShape_of_natIso N.symm

/-- Over a field, a compact module (`Hom(X, -)` commutes with direct sums) is
finite-dimensional. With a basis `(bₙ)`, the map `X → ∐ₙ X`, `bₙ ↦ ιₙ bₙ`, has every
component nonzero, while the maps with finitely many nonzero components contain the image of
every leg, hence are all maps. -/
theorem finite_of_isDirectSumCompact {X : Type w} [AddCommGroup X] [Module k X]
    (hX : IsDirectSumCompact (ModuleCat.of k X)) : Module.Finite k X := by
  classical
  let ι := Module.Basis.ofVectorSpaceIndex k X
  let b : Module.Basis ι k X := Module.Basis.ofVectorSpace k X
  let P := ModuleCat.of k X
  let f : ι → ModuleCat.{w} k := fun _ => P
  let π : ι → (∐ f ⟶ P) := fun n => Sigma.desc fun j => if j = n then 𝟙 _ else 0
  let G := preadditiveCoyoneda.obj (Opposite.op P)
  have := hX ι
  have hc := isColimitOfPreserves G (colimit.isColimit (Discrete.functor f))
  let H : AddSubgroup (P ⟶ ∐ f) :=
    { carrier := {φ | ∃ s : Finset ι, ∀ n ∉ s, φ ≫ π n = 0}
      zero_mem' := ⟨∅, fun n _ => zero_comp⟩
      add_mem' := by
        rintro φ ψ ⟨s, hs⟩ ⟨t, ht⟩
        exact ⟨s ∪ t, fun n hn => by
          rw [Finset.mem_union, not_or] at hn
          rw [Preadditive.add_comp, hs n hn.1, ht n hn.2, add_zero]⟩
      neg_mem' := by
        rintro φ ⟨s, hs⟩
        exact ⟨s, fun n hn => by rw [Preadditive.neg_comp, hs n hn, neg_zero]⟩ }
  have key : ∀ j (h : P ⟶ f j), h ≫ Sigma.ι f j ∈ H := fun j h =>
    ⟨{j}, fun n hn => by
      rw [Category.assoc, Sigma.ι_desc, if_neg (fun h => hn (Finset.mem_singleton.2 h.symm)),
        comp_zero]⟩
  have hq : AddCommGrpCat.ofHom (QuotientAddGroup.mk' H) = 0 := by
    refine hc.hom_ext fun ⟨j⟩ => ?_
    ext h
    exact (QuotientAddGroup.eq_zero_iff _).mpr (key j h)
  let g : P ⟶ ∐ f := ModuleCat.ofHom (b.constr k fun n => (Sigma.ι f n).hom (b n))
  obtain ⟨s, hs⟩ : g ∈ H :=
    (QuotientAddGroup.eq_zero_iff g).mp (congrArg (fun q => q.hom g) hq)
  have h1 : ∀ n, (g ≫ π n).hom (b n) = b n := fun n => by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, Module.Basis.constr_basis,
      ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Sigma.ι_desc, if_pos rfl, ModuleCat.hom_id,
      LinearMap.id_apply]
  have hmem : ∀ n, n ∈ s := fun n => by
    by_contra hn
    have := h1 n
    rw [hs n hn, ModuleCat.hom_zero, LinearMap.zero_apply] at this
    exact b.ne_zero n this.symm
  have : Finite ι := Finite.of_injective (fun n => (⟨n, hmem n⟩ : s)) fun a c h => by
    simpa using congrArg Subtype.val h
  exact Module.Finite.of_basis b

end TopologicalActionSanity

end Helpers

namespace TopologicalActionSanity

/-- `2 × 2` matrices over `k`, given the discrete uniformity below. -/
def Mat2 : Type u := Matrix (Fin 2) (Fin 2) k

noncomputable instance : Ring (Mat2 k) := inferInstanceAs (Ring (Matrix (Fin 2) (Fin 2) k))

noncomputable instance : Algebra k (Mat2 k) :=
  inferInstanceAs (Algebra k (Matrix (Fin 2) (Fin 2) k))

/-- The discrete uniformity on `Mat2 k`. -/
instance : UniformSpace (Mat2 k) := ⊥

instance : DiscreteUniformity (Mat2 k) := ⟨rfl⟩

/-- The action map `g ⊗ M → M` of a Lie module as a bilinear map. -/
def lieBilin (g M : Type v) [LieRing g] [LieAlgebra k g] [AddCommGroup M] [Module k M]
    [LieRingModule g M] [LieModule k g M] : g →ₗ[k] M →ₗ[k] M :=
  LinearMap.mk₂ k (fun x m => ⁅x, m⁆) add_lie smul_lie lie_add lie_smul

section SeqSpace

/-- `k` with the discrete uniformity, to put the product topology on `k^ℕ`. -/
private abbrev discreteK : UniformSpace k := ⊥

attribute [local instance] discreteK

private instance : DiscreteUniformity k := ⟨rfl⟩

/-- `k^ℕ = ∏_ℕ k` with the product topology, `k` discrete (a linearly compact space). -/
def SeqSpace : Type u := ℕ → k

noncomputable instance : CommRing (SeqSpace k) := inferInstanceAs (CommRing (ℕ → k))

noncomputable instance : Algebra k (SeqSpace k) := inferInstanceAs (Algebra k (ℕ → k))

instance : UniformSpace (SeqSpace k) := inferInstanceAs (UniformSpace (ℕ → k))

instance : IsUniformAddGroup (SeqSpace k) := inferInstanceAs (IsUniformAddGroup (ℕ → k))

instance : T2Space (SeqSpace k) := inferInstanceAs (T2Space (ℕ → k))

instance : CompleteSpace (SeqSpace k) := inferInstanceAs (CompleteSpace (ℕ → k))

/-- `k^ℕ` acts on `k^(ℕ) = ℕ →₀ k` pointwise. -/
noncomputable instance : Module (SeqSpace k) (ℕ →₀ k) := inferInstanceAs (Module (ℕ → k) (ℕ →₀ k))

/-- `k^ℕ` acts on `k^(ℕ) = ℕ →₀ k` pointwise (as an associative, hence Lie, module). -/
noncomputable instance : LieRingModule (SeqSpace k) (ℕ →₀ k) := LieRingModule.ofAssociativeModule

instance : IsScalarTower k (SeqSpace k) (ℕ →₀ k) :=
  ⟨fun c f w => by ext n; exact mul_assoc c (f n) (w n)⟩

instance : LieModule k (SeqSpace k) (ℕ →₀ k) := LieModule.ofAssociativeModule

omit [Field k] in
/-- Each coordinate `f ↦ f n` has open kernel on `k^ℕ`. -/
theorem SeqSpace.isOpen_setOf_eq (n : ℕ) (c : k) : IsOpen {f : SeqSpace k | f n = c} :=
  (continuous_apply n : Continuous fun f : ℕ → k => f n).isOpen_preimage ({c} : Set k)
    (isOpen_discrete _)

/-- The evaluation pairing `k^ℕ × k^(ℕ) → k`, `(f, w) ↦ Σ_n w_n f_n`. -/
noncomputable def SeqSpace.evalPairing : SeqSpace k →ₗ[k] (ℕ →₀ k) →ₗ[k] k :=
  (Finsupp.linearCombination k fun n => (LinearMap.proj n : (ℕ → k) →ₗ[k] k)).flip

/-- `⟨f, w⟩ = Σ_n w_n f_n`. -/
theorem SeqSpace.evalPairing_apply (f : SeqSpace k) (w : ℕ →₀ k) :
    SeqSpace.evalPairing k f w = w.sum fun n c => c * f n := by
  have key : ∀ g : ℕ → k,
      Finsupp.linearCombination k (fun n => (LinearMap.proj n : (ℕ → k) →ₗ[k] k)) w g =
        w.sum fun n c => c * g n := fun g => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  exact key f

/-- `⟨f, a δₙ⟩ = a f(n)`. -/
theorem SeqSpace.evalPairing_single (f : SeqSpace k) (n : ℕ) (c : k) :
    SeqSpace.evalPairing k f (Finsupp.single n c) = c * f n := by
  rw [SeqSpace.evalPairing_apply, Finsupp.sum_single_index (zero_mul _)]

/-- The evaluation pairing is an action of `k^ℕ` from `k^(ℕ)` to `k` in the sense of
`DiscreteAction` (for each `w` it kills the `f` vanishing on the support of `w`). -/
noncomputable def SeqSpace.evalAction : DiscreteAction k (SeqSpace k) (ℕ →₀ k) k where
  toLinearMap := SeqSpace.evalPairing k
  isOpen_ker w := by
    classical
    let U : Submodule k (SeqSpace k) :=
      ⨅ n ∈ w.support, LinearMap.ker (LinearMap.proj n : (ℕ → k) →ₗ[k] k)
    have hU : IsOpen (U : Set (SeqSpace k)) := by
      simp only [U, Submodule.coe_iInf]
      exact isOpen_biInter_finset fun n _ => SeqSpace.isOpen_setOf_eq k n 0
    refine Submodule.isOpen_mono (U := U) (fun f hf => ?_) hU
    have hf' : ∀ n ∈ w.support, f n = 0 := fun n hn =>
      (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hf n) hn
    show SeqSpace.evalPairing k f w = 0
    rw [SeqSpace.evalPairing_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun n hn => by simp only [hf' n hn, mul_zero]

end SeqSpace

end TopologicalActionSanity

open TopologicalActionSanity

section CommAlgebra

/-- Degenerate case: a discrete commutative `k`-algebra is a commutative topological associative
algebra. It is its own discrete quotient.
Catalogue: rt-def-commutative-topological-associative-algebra. -/
theorem isCommTopologicalAssocAlgebra_of_discreteUniformity (A : Type v) [CommRing A]
    [Algebra k A] [UniformSpace A] [DiscreteUniformity A] : IsCommTopologicalAssocAlgebra k A where
  toIsLinearTopology := inferInstance
  toT2Space := inferInstance
  toCompleteSpace := inferInstance
  isLinearTopology_left := inferInstance
  continuous_mul_right _ := continuous_of_discreteTopology
  mul_comm := mul_comm

/-- Non-instance: discrete `2 × 2` matrices form a topological associative algebra that is not
commutative (`E₁₂ E₂₁ ≠ E₂₁ E₁₂`).
Catalogue: rt-def-commutative-topological-associative-algebra. -/
theorem not_isCommTopologicalAssocAlgebra_mat2 : ¬ IsCommTopologicalAssocAlgebra k (Mat2 k) := by
  intro h
  have h2 : (!![0, 1; 0, 0] * !![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) =
      !![0, 0; 1, 0] * !![0, 1; 0, 0] := h.mul_comm _ _
  simpa [Matrix.mul_fin_two] using congrFun (congrFun h2 0) 0

/-- Characterisation (the source's definition): the product of a commutative topological
associative algebra factors through `A ⊗! A`, i.e. `A ⊗ A → A` is continuous for `⊗!`.
Catalogue: rt-def-commutative-topological-associative-algebra. -/
theorem IsCommTopologicalAssocAlgebra.continuous_mul_shriek (A : Type v) [Ring A] [Algebra k A]
    [UniformSpace A] [IsUniformAddGroup A] [h : IsCommTopologicalAssocAlgebra k A] :
    Continuous[TensorProduct.shriekTopology (k := k) A A, _] (LinearMap.mul' k A) := by
  let _ := TensorProduct.shriekTopology (k := k) A A
  have _ : IsTopologicalAddGroup (A ⊗[k] A) :=
    Submodule.isTopologicalAddGroup_linearTopologyOf k _
  have _ : IsLinearTopology A A := h.isLinearTopology_left
  refine continuous_of_continuousAt_zero (LinearMap.mul' k A).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, IsLinearTopology.hasBasis_open_ideal.tendsto_right_iff]
  intro I hI
  let L : Submodule k (A ⊗[k] A) := (I.restrictScalars k).comap (LinearMap.mul' k A)
  have hL : IsOpen (L : Set (A ⊗[k] A)) := by
    refine TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨L, ⟨I.restrictScalars k, I.restrictScalars k, hI, hI, fun x y hxy => ?_⟩, 0, by ext z; simp⟩
    show LinearMap.mul' k A (x ⊗ₜ y) ∈ I.restrictScalars k
    rw [LinearMap.mul'_apply, Submodule.restrictScalars_mem]
    rcases hxy with hx | hy
    · rw [h.mul_comm x y]; exact I.mul_mem_left y hx
    · exact I.mul_mem_left x hy
  exact Filter.mem_of_superset (hL.mem_nhds L.zero_mem) fun z hz => hz

end CommAlgebra

section LieAlgebra

/-- Degenerate case: a Lie algebra with the discrete topology is a topological Lie algebra.
Catalogue: rt-def-topological-lie-algebra-discrete-modules. -/
theorem isTopologicalLieAlgebra_of_discreteUniformity (g : Type v) [LieRing g] [LieAlgebra k g]
    [UniformSpace g] [DiscreteUniformity g] : IsTopologicalLieAlgebra k g where
  toIsLinearTopology := inferInstance
  toT2Space := inferInstance
  toCompleteSpace := inferInstance
  continuous_lie := by
    let _ := TensorProduct.starTopology (k := k) g g
    have _ := discreteTopology_starTopology k g g
    exact continuous_of_discreteTopology

/-- Characterisation: the bracket of a topological Lie algebra is separately continuous,
`y ↦ ⁅x, y⁆` is continuous (the `x ⊗ U₂(x)` clause of `⊗*`).
Catalogue: rt-def-topological-lie-algebra-discrete-modules. -/
theorem IsTopologicalLieAlgebra.continuous_lie_left (g : Type v) [LieRing g] [LieAlgebra k g]
    [UniformSpace g] [IsUniformAddGroup g] [h : IsTopologicalLieAlgebra k g] (x : g) :
    Continuous fun y : g => ⁅x, y⁆ := by
  let _ := TensorProduct.starTopology (k := k) g g
  have h1 : Continuous fun y : g => x ⊗ₜ[k] y := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨L, ⟨-, hx, -⟩, m, rfl⟩
    obtain ⟨U, hU, hUL⟩ := hx x
    refine isOpen_iff_forall_mem_open.2 fun y₀ hy₀ => ⟨{y | y - y₀ ∈ U}, fun y hy => ?_,
      (continuous_sub_right y₀).isOpen_preimage _ hU, by simp [U.zero_mem]⟩
    have := L.add_mem hy₀ (hUL _ hy)
    show x ⊗ₜ[k] y - m ∈ L
    convert this using 1
    rw [TensorProduct.tmul_sub]; abel
  exact (h.continuous_lie.comp h1).congr fun y => by simp

/-- Degenerate case: a trivial Lie module (zero action) is a discrete module over any
topological Lie algebra.
Catalogue: rt-def-topological-lie-algebra-discrete-modules. -/
theorem LieModule.isDiscrete_of_isTrivial (g M : Type v) [LieRing g] [LieAlgebra k g]
    [TopologicalSpace g] [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    [LieModule.IsTrivial g M] : LieModule.IsDiscrete k g M :=
  ⟨fun m => by simp only [trivial_lie_zero]; exact isOpen_univ⟩

/-- A discrete module that does not factor through a discrete quotient: `k^ℕ` (product
topology) acting pointwise on `k^(ℕ)`. The stabiliser of `w` is open, since it is fixed by the
finitely many coordinates in the support of `w`. No open subspace acts by zero on all of `k^(ℕ)`.
Catalogue: rt-def-topological-lie-algebra-discrete-modules. -/
theorem LieModule.isDiscrete_seqSpace : LieModule.IsDiscrete k (SeqSpace k) (ℕ →₀ k) := by
  classical
  refine ⟨fun m => isOpen_iff_forall_mem_open.2 fun f₀ hf₀ =>
    ⟨{f | ∀ n ∈ m.support, f n = f₀ n}, fun f hf => ?_, ?_, fun n _ => rfl⟩⟩
  · have h0 : f₀ • m = 0 := hf₀
    have h0n : ∀ n, f₀ n * m n = 0 := fun n => congrArg (fun w : ℕ →₀ k => w n) h0
    show f • m = 0
    ext n
    show f n * m n = 0
    by_cases hn : n ∈ m.support
    · rw [hf n hn]; exact h0n n
    · rw [Finsupp.notMem_support_iff.1 hn, mul_zero]
  · have : {f : SeqSpace k | ∀ n ∈ m.support, f n = f₀ n} =
        ⋂ n ∈ m.support, {f : SeqSpace k | f n = f₀ n} := by ext; simp
    rw [this]
    exact isOpen_biInter_finset fun n _ => SeqSpace.isOpen_setOf_eq k n (f₀ n)

end LieAlgebra

section Heisenberg

/-- A product of linearly topologised `k`-modules is linearly topologised. -/
theorem isLinearTopology_prod_of_field (M₁ M₂ : Type v) [AddCommGroup M₁] [Module k M₁]
    [TopologicalSpace M₁] [IsLinearTopology k M₁] [AddCommGroup M₂] [Module k M₂]
    [TopologicalSpace M₂] [IsLinearTopology k M₂] : IsLinearTopology k (M₁ × M₂) := by
  have h := (IsLinearTopology.hasBasis_submodule k (M := M₁)).prod
    (IsLinearTopology.hasBasis_submodule k (M := M₂))
  rw [← nhds_prod_eq] at h
  exact IsLinearTopology.mk_of_hasBasis' k (S := Submodule k (M₁ × M₂))
    (s := fun p : Submodule k M₁ × Submodule k M₂ => p.1.prod p.2) h
    fun s r m hm => s.smul_mem r hm

/-- A product `∏ᵢ Mᵢ` of linearly topologised `k`-modules is linearly topologised. -/
theorem isLinearTopology_pi_of_field {ι : Type} (M : ι → Type v) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] [∀ i, TopologicalSpace (M i)] [∀ i, IsLinearTopology k (M i)] :
    IsLinearTopology k (∀ i, M i) := by
  have h := Filter.hasBasis_pi fun i => IsLinearTopology.hasBasis_submodule k (M := M i)
  have e : 𝓝 (0 : ∀ i, M i) = Filter.pi fun i => 𝓝 0 := nhds_pi
  rw [← e] at h
  exact IsLinearTopology.mk_of_hasBasis' k (S := Submodule k (∀ i, M i))
    (s := fun If : Set ι × (∀ i, Submodule k (M i)) => Submodule.pi If.1 If.2) h
    fun s r m hm => s.smul_mem r hm

namespace TopologicalActionSanity

attribute [local instance] discreteK

/-- The discrete uniformity on `k^(ℕ) = ℕ →₀ k`. -/
private abbrev discreteFinsupp : UniformSpace (ℕ →₀ k) := ⊥

attribute [local instance] discreteFinsupp

private instance : DiscreteUniformity (ℕ →₀ k) := ⟨rfl⟩

/-- The Heisenberg algebra `k^ℕ × k^(ℕ) × k·c`: `k^ℕ` with the product topology,
`k^(ℕ)` and the centre `k·c` discrete. -/
def Heis : Type u := SeqSpace k × (ℕ →₀ k) × k

noncomputable instance : AddCommGroup (Heis k) :=
  inferInstanceAs (AddCommGroup (SeqSpace k × (ℕ →₀ k) × k))

noncomputable instance : Module k (Heis k) :=
  inferInstanceAs (Module k (SeqSpace k × (ℕ →₀ k) × k))

instance : UniformSpace (Heis k) := inferInstanceAs (UniformSpace (SeqSpace k × (ℕ →₀ k) × k))

instance : IsUniformAddGroup (Heis k) :=
  inferInstanceAs (IsUniformAddGroup (SeqSpace k × (ℕ →₀ k) × k))

instance : IsCompleteLinearTopology k (Heis k) where
  toIsLinearTopology :=
    haveI : IsLinearTopology k (SeqSpace k) := isLinearTopology_pi_of_field k fun _ : ℕ => k
    isLinearTopology_prod_of_field k (SeqSpace k) ((ℕ →₀ k) × k)
  toT2Space := inferInstanceAs (T2Space (SeqSpace k × (ℕ →₀ k) × k))
  toCompleteSpace := inferInstanceAs (CompleteSpace (SeqSpace k × (ℕ →₀ k) × k))

/-- The `k^ℕ` component. -/
noncomputable def Heis.seq : Heis k →ₗ[k] SeqSpace k := LinearMap.fst k _ _

/-- The `k^(ℕ)` component. -/
noncomputable def Heis.fin : Heis k →ₗ[k] ℕ →₀ k := LinearMap.fst k _ _ ∘ₗ LinearMap.snd k _ _

/-- The central component. -/
noncomputable def Heis.cen : Heis k →ₗ[k] k := LinearMap.snd k _ _ ∘ₗ LinearMap.snd k _ _

/-- `f ↦ (f, 0, 0)`. -/
noncomputable def Heis.ofSeq : SeqSpace k →ₗ[k] Heis k := LinearMap.inl k _ _

/-- `w ↦ (0, w, 0)`. -/
noncomputable def Heis.ofFin : (ℕ →₀ k) →ₗ[k] Heis k :=
  LinearMap.inr k _ _ ∘ₗ LinearMap.inl k _ _

/-- `a ↦ (0, 0, a)`, the centre. -/
noncomputable def Heis.central : k →ₗ[k] Heis k := LinearMap.inr k _ _ ∘ₗ LinearMap.inr k _ _

/-- The cocycle `ω((f, w, a), (f', w', a')) = ⟨f, w'⟩ - ⟨f', w⟩`. -/
noncomputable def Heis.omega : Heis k →ₗ[k] Heis k →ₗ[k] k :=
  (SeqSpace.evalPairing k).compl₂ (Heis.fin k) ∘ₗ Heis.seq k -
    ((SeqSpace.evalPairing k).compl₂ (Heis.fin k) ∘ₗ Heis.seq k).flip

/-- `ω(x, y) = ⟨f, w'⟩ - ⟨f', w⟩`. -/
theorem Heis.omega_apply (x y : Heis k) : Heis.omega k x y =
    SeqSpace.evalPairing k (Heis.seq k x) (Heis.fin k y) -
      SeqSpace.evalPairing k (Heis.seq k y) (Heis.fin k x) := rfl

/-- The centre has zero `k^ℕ` component. -/
@[simp] theorem Heis.seq_central (a : k) : Heis.seq k (Heis.central k a) = 0 := rfl

/-- The centre has zero `k^(ℕ)` component. -/
@[simp] theorem Heis.fin_central (a : k) : Heis.fin k (Heis.central k a) = 0 := rfl

/-- The central component of `a c` is `a`. -/
@[simp] theorem Heis.cen_central (a : k) : Heis.cen k (Heis.central k a) = a := rfl

/-- The `k^ℕ` component of `(f, 0, 0)`. -/
@[simp] theorem Heis.seq_ofSeq (f : SeqSpace k) : Heis.seq k (Heis.ofSeq k f) = f := rfl

/-- The `k^(ℕ)` component of `(f, 0, 0)`. -/
@[simp] theorem Heis.fin_ofSeq (f : SeqSpace k) : Heis.fin k (Heis.ofSeq k f) = 0 := rfl

/-- The `k^ℕ` component of `(0, w, 0)`. -/
@[simp] theorem Heis.seq_ofFin (w : ℕ →₀ k) : Heis.seq k (Heis.ofFin k w) = 0 := rfl

/-- The `k^(ℕ)` component of `(0, w, 0)`. -/
@[simp] theorem Heis.fin_ofFin (w : ℕ →₀ k) : Heis.fin k (Heis.ofFin k w) = w := rfl

/-- The centre is in the right kernel of `ω`. -/
theorem Heis.omega_central (x : Heis k) (a : k) : Heis.omega k x (Heis.central k a) = 0 := by
  simp [Heis.omega_apply]

/-- The centre is in the left kernel of `ω`. -/
theorem Heis.central_omega (x : Heis k) (a : k) : Heis.omega k (Heis.central k a) x = 0 := by
  simp [Heis.omega_apply]

/-- The Heisenberg bracket `⁅x, y⁆ = ω(x, y) c`. -/
noncomputable instance : LieRing (Heis k) :=
  { (inferInstance : AddCommGroup (Heis k)) with
    bracket := fun x y => Heis.central k (Heis.omega k x y)
    add_lie := fun x y z => by simp only [map_add, LinearMap.add_apply]
    lie_add := fun x y z => by simp only [map_add]
    lie_self := fun x => by simp only [Heis.omega_apply, sub_self, map_zero]
    leibniz_lie := fun x y z => by
      simp only [Heis.omega_central, Heis.central_omega, map_zero, add_zero] }

/-- The bracket is `ω(x, y) c`. -/
theorem Heis.lie_def (x y : Heis k) : ⁅x, y⁆ = Heis.central k (Heis.omega k x y) := rfl

/-- The Heisenberg bracket is `k`-bilinear. -/
noncomputable instance : LieAlgebra k (Heis k) where
  lie_smul c x y := by simp only [Heis.lie_def, map_smul]

/-- The open subspace `{(f, 0, 0) | ⟨f, w⟩ = 0}`. -/
noncomputable def Heis.nbhd (w : ℕ →₀ k) : Submodule k (Heis k) :=
  LinearMap.ker (LinearMap.snd k (SeqSpace k) ((ℕ →₀ k) × k)) ⊓
    (LinearMap.ker ((SeqSpace.evalPairing k).flip w)).comap (Heis.seq k)

/-- `Heis.nbhd w` is open. -/
theorem Heis.isOpen_nbhd (w : ℕ →₀ k) : IsOpen (Heis.nbhd k w : Set (Heis k)) := by
  refine IsOpen.inter ?_ ?_
  · exact (isOpen_discrete ({0} : Set ((ℕ →₀ k) × k))).preimage
      (continuous_snd (X := SeqSpace k) (Y := (ℕ →₀ k) × k))
  · exact ((SeqSpace.evalAction k).isOpen_ker w).preimage
      (continuous_fst (X := SeqSpace k) (Y := (ℕ →₀ k) × k))

/-- On `Heis.nbhd w` the `k^(ℕ)` part and `⟨·, w⟩` vanish. -/
theorem Heis.mem_nbhd {w : ℕ →₀ k} {x : Heis k} (hx : x ∈ Heis.nbhd k w) :
    Heis.fin k x = 0 ∧ SeqSpace.evalPairing k (Heis.seq k x) w = 0 := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨congrArg Prod.fst (LinearMap.mem_ker.1 h1), h2⟩

/-- Characterisation (`⊗*` vs `⊗!`, instance): the Heisenberg algebra `k^ℕ × k^(ℕ) × k·c` is a
topological Lie algebra: its bracket is `⊗*`-continuous.
Catalogue: rt-def-topological-lie-algebra-discrete-modules. -/
theorem _root_.isTopologicalLieAlgebra_heis : IsTopologicalLieAlgebra k (Heis k) where
  continuous_lie := by
    let _ := TensorProduct.starTopology (k := k) (Heis k) (Heis k)
    have _ : IsTopologicalAddGroup (Heis k ⊗[k] Heis k) :=
      Submodule.isTopologicalAddGroup_linearTopologyOf k _
    set B := TensorProduct.lift
      (LinearMap.mk₂ k (fun x y : Heis k => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul)
    have hB : ∀ x y : Heis k, Heis.omega k x y = 0 → x ⊗ₜ y ∈ LinearMap.ker B := fun x y h => by
      rw [LinearMap.mem_ker, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Heis.lie_def, h,
        map_zero]
    have hK : IsOpen (LinearMap.ker B : Set (Heis k ⊗[k] Heis k)) := by
      refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨LinearMap.ker B,
        ⟨⟨Heis.nbhd k 0, Heis.nbhd k 0, Heis.isOpen_nbhd k 0, Heis.isOpen_nbhd k 0,
          fun x hx y hy => hB x y ?_⟩,
        fun x => ⟨Heis.nbhd k (Heis.fin k x), Heis.isOpen_nbhd k _, fun y hy => hB x y ?_⟩,
        fun y => ⟨Heis.nbhd k (Heis.fin k y), Heis.isOpen_nbhd k _, fun x hx => hB x y ?_⟩⟩,
        0, by ext z; simp⟩
      · rw [Heis.omega_apply, (Heis.mem_nbhd k hx).1, (Heis.mem_nbhd k hy).1]; simp
      · rw [Heis.omega_apply, (Heis.mem_nbhd k hy).1, (Heis.mem_nbhd k hy).2]; simp
      · rw [Heis.omega_apply, (Heis.mem_nbhd k hx).1, (Heis.mem_nbhd k hx).2]; simp
    refine continuous_of_continuousAt_zero B.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero]
    exact tendsto_const_nhds.congr' (Filter.eventually_of_mem
      (hK.mem_nhds (LinearMap.ker B).zero_mem) fun z hz => (LinearMap.mem_ker.1 hz).symm)

/-- Non-instance (`⊗*` vs `⊗!`): the bracket of the Heisenberg algebra is not `⊗!`-continuous.
No open `U₁` has `⟨U₁, k^(ℕ)⟩ = 0`: `(δₙ, 0, 0) → 0` in `k^ℕ`, so `δₙ ⊗ (0, δₙ, 0) → 0` in
`⊗!`, while `⁅(δₙ, 0, 0), (0, δₙ, 0)⁆ = c` for every `n`.
Catalogue: rt-def-topological-lie-algebra-discrete-modules. -/
theorem Heis.not_continuous_lie_shriek :
    ¬ Continuous[TensorProduct.shriekTopology (k := k) (Heis k) (Heis k), _]
      (TensorProduct.lift
        (LinearMap.mk₂ k (fun x y : Heis k => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul)) := by
  intro hc
  let _ := TensorProduct.shriekTopology (k := k) (Heis k) (Heis k)
  set B := TensorProduct.lift
    (LinearMap.mk₂ k (fun x y : Heis k => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul)
  let e : ℕ → Heis k := fun n => Heis.ofSeq k (Pi.single n 1)
  let e' : ℕ → Heis k := fun n => Heis.ofFin k (Finsupp.single n 1)
  have hδ : Tendsto (fun n : ℕ => (Pi.single n 1 : SeqSpace k)) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => tendsto_const_nhds.congr'
      ((eventually_gt_atTop i).mono fun n hn => by simp [hn.ne])
  have he : Tendsto e atTop (𝓝 0) := by
    have hc' : Continuous (Heis.ofSeq k) :=
      (continuous_id (X := SeqSpace k)).prodMk (continuous_const (y := ((0, 0) : (ℕ →₀ k) × k)))
    have h := (hc'.tendsto 0).comp hδ
    rwa [map_zero] at h
  have ht : Tendsto (fun n => e n ⊗ₜ[k] e' n) atTop (𝓝 0) := by
    refine TopologicalSpace.tendsto_nhds_generateFrom_iff.2 ?_
    rintro _ ⟨L, ⟨U₁, U₂, hU₁, -, hL⟩, m, rfl⟩ h0
    have hm : m ∈ L := by simpa using L.neg_mem h0
    filter_upwards [he (hU₁.mem_nhds U₁.zero_mem)] with n hn
    exact L.sub_mem (hL _ _ (Or.inl hn)) hm
  have hBn : ∀ n, B (e n ⊗ₜ e' n) = Heis.central k 1 := fun n => by
    rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, Heis.lie_def, Heis.omega_apply]
    simp [e, e', SeqSpace.evalPairing_single]
    exact congrArg (Heis.central k) (Pi.single_eq_same (M := fun _ : ℕ => k) n 1)
  have hlim := (hc.tendsto 0).comp ht
  rw [map_zero] at hlim
  simp only [Function.comp_def, hBn] at hlim
  have h10 := congrArg (Heis.cen k) (tendsto_nhds_unique tendsto_const_nhds hlim)
  simp at h10

end TopologicalActionSanity

end Heisenberg

section Action

/-- Agreement: for `C = Vect_k` (`R = k`), an action `V × X → Y` is exactly an action of `V`
from the discrete `X` to the discrete `Y` in the sense of §19.1 (`DiscreteAction`). The compact
subobjects of `X` are its finite-dimensional subspaces, and each `k x` is one.
Catalogue: rt-def-action-v-x-y-topological-vector-space-objects-c-continuity. -/
theorem topologicalAction_iff_discreteAction (V X Y : Type v) [AddCommGroup V] [Module k V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] (f : V →ₗ[k] X →ₗ[k] Y) :
    (∃ a : ModuleTopologicalAction k k V X Y, a.toLinearMap = f) ↔
      ∃ d : DiscreteAction k V X Y, d.toLinearMap = f := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨⟨a.toLinearMap, fun x => ?_⟩, rfl⟩
    by_cases hx : x = 0
    · subst hx
      exact Submodule.isOpen_mono (U := ⊤) (fun v _ => by simp) (by simp)
    obtain ⟨U, hU, hUx⟩ :=
      a.exists_isOpen _ (TopologicalActionSanity.isDirectSumCompact_span_singleton k x hx)
    exact Submodule.isOpen_mono
      (fun v hv => hUx v hv x (Submodule.mem_span_singleton_self x)) hU
  · rintro ⟨d, rfl⟩
    refine ⟨⟨d.toLinearMap, fun v r x => (d.toLinearMap v).map_smul r x, fun X' hX' => ?_⟩, rfl⟩
    have hfin := TopologicalActionSanity.finite_of_isDirectSumCompact k hX'
    obtain ⟨S, rfl⟩ : X'.FG := Module.Finite.iff_fg.1 hfin
    refine ⟨⨅ s ∈ S, LinearMap.ker (d.toLinearMap.flip s), ?_, fun v hv x hx => ?_⟩
    · simp only [Submodule.coe_iInf]
      exact isOpen_biInter_finset fun s _ => d.isOpen_ker s
    · simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply] at hv
      exact (Submodule.span_le (p := LinearMap.ker (d.toLinearMap v)).2 fun s hs => hv s hs) hx

/-- The evaluation pairing `k^ℕ × k^(ℕ) → k` is an action. On each compact (finite-dimensional)
`X' ⊆ k^(ℕ)` it factors through a discrete quotient of `k^ℕ`, but no single open subspace of
`k^ℕ` kills all of `k^(ℕ)`.
Catalogue: rt-def-action-v-x-y-topological-vector-space-objects-c-continuity. -/
theorem exists_topologicalAction_evalPairing :
    ∃ a : ModuleTopologicalAction k k (SeqSpace k) (ℕ →₀ k) k,
      a.toLinearMap = SeqSpace.evalPairing k :=
  (topologicalAction_iff_discreteAction k _ _ _ _).2 ⟨SeqSpace.evalAction k, rfl⟩

/-- Degenerate case: for every `k`-algebra `R`, the zero map `V ⊗ X → Y` is an action (it
factors through `V/V`).
Catalogue: rt-def-action-v-x-y-topological-vector-space-objects-c-continuity. -/
theorem exists_topologicalAction_zero (R : Type w) [Ring R] [Algebra k R] (V : Type v)
    [AddCommGroup V] [Module k V] [TopologicalSpace V] [IsTopologicalAddGroup V] (X Y : Type w₁)
    [AddCommGroup X] [Module k X] [Module R X] [IsScalarTower k R X] [AddCommGroup Y] [Module k Y]
    [Module R Y] [IsScalarTower k R Y] :
    ∃ a : ModuleTopologicalAction k R V X Y, a.toLinearMap = 0 :=
  ⟨⟨0, fun _ r _ => by simp, fun _ _ => ⟨⊤, by simp, fun _ _ _ _ => by simp⟩⟩, rfl⟩

/-- Degenerate case: for every `k`-algebra `R` and discrete `V`, every `k`-bilinear map
`V ⊗ X → Y` that is `R`-linear in `X` is an action (it factors through `V/0 = V`).
Catalogue: rt-def-action-v-x-y-topological-vector-space-objects-c-continuity. -/
theorem exists_topologicalAction_of_discreteTopology (R : Type w) [Ring R] [Algebra k R]
    (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [DiscreteTopology V] (X Y : Type w₁) [AddCommGroup X] [Module k X] [Module R X]
    [IsScalarTower k R X] [AddCommGroup Y] [Module k Y] [Module R Y] [IsScalarTower k R Y]
    (f : V →ₗ[k] X →ₗ[k] Y) (hf : ∀ v (r : R) x, f v (r • x) = r • f v x) :
    ∃ a : ModuleTopologicalAction k R V X Y, a.toLinearMap = f :=
  ⟨⟨f, hf, fun _ _ => ⟨⊥, isOpen_discrete _, fun v hv _ _ => by
    rw [(Submodule.mem_bot k).1 hv, map_zero, LinearMap.zero_apply]⟩⟩, rfl⟩

/-- Agreement: a discrete module over a topological Lie algebra is an action of `g` on an object
of `C = Vect_k`, through its bracket.
Catalogue: rt-def-action-topological-lie-algebra-object-c. -/
theorem LieModule.IsDiscrete.exists_topologicalLieAction (g M : Type v) [LieRing g]
    [LieAlgebra k g] [TopologicalSpace g] [IsTopologicalAddGroup g] [AddCommGroup M] [Module k M]
    [LieRingModule g M] [LieModule k g M] [hM : LieModule.IsDiscrete k g M] :
    ∃ a : ModuleTopologicalLieAction k k g M, ∀ x m, a.toLinearMap x m = ⁅x, m⁆ := by
  let hd : DiscreteAction k g M M := ⟨lieBilin k g M, fun m => hM.isOpen_setOf_lie_eq_zero m⟩
  obtain ⟨a, ha⟩ := (topologicalAction_iff_discreteAction k g M M (lieBilin k g M)).2 ⟨hd, rfl⟩
  refine ⟨{ toModuleTopologicalAction := a, map_lie := fun x y m => ?_ },
    fun x m => by rw [ha]; rfl⟩
  rw [ha]
  exact lie_lie x y m

/-- Degenerate case: for every `k`-algebra `R`, the zero action of `g` on an `R`-module `X` (the
trivial representation) is an action of the topological Lie algebra `g`.
Catalogue: rt-def-action-topological-lie-algebra-object-c. -/
theorem exists_topologicalLieAction_zero (R : Type w) [Ring R] [Algebra k R] (g : Type v)
    [LieRing g] [LieAlgebra k g] [TopologicalSpace g] [IsTopologicalAddGroup g] (X : Type w₁)
    [AddCommGroup X] [Module k X] [Module R X] [IsScalarTower k R X] :
    ∃ a : ModuleTopologicalLieAction k R g X, a.toLinearMap = 0 := by
  obtain ⟨a, ha⟩ := exists_topologicalAction_zero k R g X X
  exact ⟨⟨a, fun x y m => by simp [ha]⟩, ha⟩

/-- Non-instance (sign): over a field of characteristic `≠ 2`, the negated adjoint action
`x · m = -⁅x, m⁆` of discrete `2 × 2` matrices is not an action of the Lie algebra (it is one for
the opposite commutator convention).
Catalogue: rt-def-action-topological-lie-algebra-object-c. -/
theorem not_exists_topologicalLieAction_neg_ad (h2 : (2 : k) ≠ 0) :
    ¬ ∃ a : ModuleTopologicalLieAction k k (Mat2 k) (Mat2 k),
      ∀ x m, a.toLinearMap x m = -⁅x, m⁆ := by
  rintro ⟨a, ha⟩
  let x : Mat2 k := !![1, 0; 0, 0]
  let y : Mat2 k := !![0, 1; 0, 0]
  let m : Mat2 k := !![0, 0; 1, 0]
  have key : -⁅⁅x, y⁆, m⁆ = ⁅⁅x, y⁆, m⁆ := by
    have h := a.map_lie x y m
    simp only [ha, lie_neg, neg_neg] at h
    rw [h, lie_lie]
  have hM : ((!![1, 0; 0, 0] * !![0, 1; 0, 0] - !![0, 1; 0, 0] * !![1, 0; 0, 0]) * !![0, 0; 1, 0] -
      !![0, 0; 1, 0] * (!![1, 0; 0, 0] * !![0, 1; 0, 0] - !![0, 1; 0, 0] * !![1, 0; 0, 0]) :
        Matrix (Fin 2) (Fin 2) k) 0 0 = 1 := by
    simp
  have hB : ⁅⁅x, y⁆, m⁆ 0 0 = 1 := hM
  have e : -(⁅⁅x, y⁆, m⁆ 0 0) = ⁅⁅x, y⁆, m⁆ 0 0 := congrFun (congrFun key 0) 0
  rw [hB] at e
  exact h2 (by linear_combination -e)

end Action

section GeneralC

open CategoryTheory Limits MonoidalCategory

/-- Compactness (`Hom(X, -)` commutes with direct sums) is invariant under isomorphism. -/
theorem TopologicalActionSanity.isDirectSumCompact_of_iso {C : Type w₁} [Category.{w} C]
    [Abelian C] {X Y : C} (e : X ≅ Y) (hX : IsDirectSumCompact X) : IsDirectSumCompact Y :=
  fun J =>
    have := hX J
    Limits.preservesColimitsOfShape_of_natIso (preadditiveCoyoneda.mapIso e.symm.op)

/-- Agreement (`C = R`-mod): for a `k`-algebra `R` and any proof `hC` of (*) for `ModuleCat R`, an
action `V × X → Y` in the general sense (`TopologicalAction`, a `k`-linear map
`V → Hom(X, Y)` killing each compact subobject on an open subspace) with underlying bilinear map
`f` exists iff an action in the `R`-module form (`ModuleTopologicalAction`) with the same map
exists. Compact subobjects of `X` correspond to submodules `X' ⊆ X` with `ModuleCat.of R X'`
compact.
Catalogue: rt-def-action-v-x-y-topological-vector-space-objects-c-continuity. -/
theorem topologicalAction_moduleCat_iff (R : Type w) [Ring R] [Algebra k R] (V : Type v)
    [AddCommGroup V] [Module k V] [TopologicalSpace V] [IsTopologicalAddGroup V] (X Y : Type w₁)
    [AddCommGroup X] [Module k X] [Module R X] [IsScalarTower k R X] [AddCommGroup Y] [Module k Y]
    [Module R Y] [IsScalarTower k R Y] (hC : IsGeneratedByCompactSubobjects (ModuleCat.{w₁} R))
    (f : V →ₗ[k] X →ₗ[k] Y) :
    (∃ a : TopologicalAction k (ModuleCat.{w₁} R) hC V (ModuleCat.of R X) (ModuleCat.of R Y),
      ∀ v x, (a.act v).hom x = f v x) ↔
      ∃ b : ModuleTopologicalAction k R V X Y, b.toLinearMap = f := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨⟨f, fun v r x => ?_, fun X' hX' => ?_⟩, rfl⟩
    · rw [← ha, ← ha, map_smul]
    · have : Mono (ModuleCat.ofHom X'.subtype) :=
        (ModuleCat.mono_iff_injective _).2 X'.injective_subtype
      let S : Subobject (ModuleCat.of R X) := Subobject.mk (ModuleCat.ofHom X'.subtype)
      obtain ⟨U, hU, hUa⟩ := a.exists_isOpen S (TopologicalActionSanity.isDirectSumCompact_of_iso
        (Subobject.underlyingIso (ModuleCat.ofHom X'.subtype)).symm hX')
      refine ⟨U, hU, fun v hv x hx => ?_⟩
      have h1 := congrArg (fun φ => φ.hom ((Subobject.underlyingIso
        (ModuleCat.ofHom X'.subtype)).inv.hom ⟨x, hx⟩)) (hUa v hv)
      have h2 : S.arrow.hom ((Subobject.underlyingIso (ModuleCat.ofHom X'.subtype)).inv.hom
          ⟨x, hx⟩) = x := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Subobject.underlyingIso_arrow]
        rfl
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, h2, ModuleCat.hom_zero,
        LinearMap.zero_apply] at h1
      rw [← ha]
      exact h1
  · rintro ⟨b, rfl⟩
    refine ⟨⟨@LinearMap.mk k k _ _ (RingHom.id k) V (ModuleCat.of R X ⟶ ModuleCat.of R Y) _ _ _
        (Linear.homModule (ModuleCat.of R X) (ModuleCat.of R Y))
        ⟨fun v => ModuleCat.ofHom ⟨⟨b.toLinearMap v, map_add _⟩, b.map_smul v⟩,
          fun v w => by ext x; simp⟩
        (fun c v => by
          ext x
          change b.toLinearMap (c • v) x = (algebraMap k R c) • b.toLinearMap v x
          rw [map_smul, LinearMap.smul_apply, algebraMap_smul]), fun X' hX' => ?_⟩,
      fun v x => rfl⟩
    have hinj : Function.Injective X'.arrow.hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    let N : Submodule R X := LinearMap.range X'.arrow.hom
    let e : (X' : ModuleCat.{w₁} R) ≅ ModuleCat.of R N :=
      (LinearEquiv.ofInjective X'.arrow.hom hinj).toModuleIso
    obtain ⟨U, hU, hUb⟩ :=
      b.exists_isOpen N (TopologicalActionSanity.isDirectSumCompact_of_iso e hX')
    refine ⟨U, hU, fun v hv => ?_⟩
    ext y
    exact hUb v hv _ ⟨y, rfl⟩

/-- Agreement (`C = R`-mod): for a `k`-algebra `R` and any proof `hC` of (*) for `ModuleCat R`, an
action of `g` on `X` in the general sense (`TopologicalLieAction`, `map_lie` an identity of
morphisms `a⁅x, y⁆ = a y ≫ a x - a x ≫ a y`) with underlying bilinear map `f` exists iff an action
in the `R`-module form (`ModuleTopologicalLieAction`, `a⁅x, y⁆ m = a x (a y m) - a y (a x m)`)
with the same map exists.
Catalogue: rt-def-action-topological-lie-algebra-object-c. -/
theorem topologicalLieAction_moduleCat_iff (R : Type w) [Ring R] [Algebra k R] (g : Type v)
    [LieRing g] [LieAlgebra k g] [TopologicalSpace g] [IsTopologicalAddGroup g] (X : Type w₁)
    [AddCommGroup X] [Module k X] [Module R X] [IsScalarTower k R X]
    (hC : IsGeneratedByCompactSubobjects (ModuleCat.{w₁} R)) (f : g →ₗ[k] X →ₗ[k] X) :
    (∃ a : TopologicalLieAction k (ModuleCat.{w₁} R) hC g (ModuleCat.of R X),
      ∀ x m, (a.act x).hom m = f x m) ↔
      ∃ b : ModuleTopologicalLieAction k R g X, b.toLinearMap = f := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := (topologicalAction_moduleCat_iff k R g X X hC f).1 ⟨a.toTopologicalAction, ha⟩
    refine ⟨⟨b, fun x y m => ?_⟩, hb⟩
    have h := congrArg (fun φ => φ.hom m) (a.map_lie x y)
    simp only [ModuleCat.hom_sub, ModuleCat.hom_comp, LinearMap.sub_apply,
      LinearMap.comp_apply, ha] at h
    rw [hb]
    exact h
  · rintro ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := (topologicalAction_moduleCat_iff k R g X X hC b.toLinearMap).2
      ⟨b.toModuleTopologicalAction, rfl⟩
    refine ⟨⟨a, fun x y => ?_⟩, ha⟩
    ext m
    simp only [ModuleCat.hom_sub, ModuleCat.hom_comp, LinearMap.sub_apply, LinearMap.comp_apply,
      ha]
    exact b.map_lie x y m

/-- Inhabitant (`C = Vect_ℚ`, `R`-module form): the evaluation pairing `ℚ^ℕ × ℚ^(ℕ) → ℚ` is an
action, with its map pinned: some action has underlying bilinear map the pairing. It does not
factor through one discrete quotient of `ℚ^ℕ`.
Catalogue: rt-def-action-v-x-y-topological-vector-space-objects-c-continuity. -/
theorem nonempty_moduleTopologicalAction_evalPairingRat :
    ∃ a : ModuleTopologicalAction ℚ ℚ (SeqSpace ℚ) (ℕ →₀ ℚ) ℚ,
      a.toLinearMap = SeqSpace.evalPairing ℚ :=
  exists_topologicalAction_evalPairing ℚ

/-- Inhabitant (`C = Vect_ℚ`, `R`-module form): `ℚ^ℕ` (product topology) acting pointwise on
`ℚ^(ℕ)`, a discrete module that does not factor through one discrete quotient, is an action of
the topological Lie algebra `ℚ^ℕ`, with its map pinned: some action is `x · m = ⁅x, m⁆`.
Catalogue: rt-def-action-topological-lie-algebra-object-c. -/
theorem nonempty_moduleTopologicalLieAction_seqSpaceRat :
    ∃ a : ModuleTopologicalLieAction ℚ ℚ (SeqSpace ℚ) (ℕ →₀ ℚ),
      ∀ x m, a.toLinearMap x m = ⁅x, m⁆ :=
  haveI := LieModule.isDiscrete_seqSpace ℚ
  LieModule.IsDiscrete.exists_topologicalLieAction ℚ (SeqSpace ℚ) (ℕ →₀ ℚ)

/-- A finite-dimensional `P ∈ Vect_k` is compact: `Hom(P, -) ≅ P* ⊗ -` (as additive
groups), and `P* ⊗ -` preserves colimits (it has the right adjoint `Hom(P*, -)`). -/
theorem TopologicalActionSanity.isDirectSumCompact_of_finiteDimensional (P : ModuleCat.{u} k)
    [FiniteDimensional k P] : IsDirectSumCompact P := by
  let D := ModuleCat.of k (Module.Dual k P)
  let E : ∀ Y : ModuleCat.{u} k, (P ⟶ Y) ≃+ (Module.Dual k P ⊗[k] Y) := fun Y =>
    (ModuleCat.homAddEquiv.trans (dualTensorHomEquiv k P Y).symm.toAddEquiv)
  have hE : ∀ (Y : ModuleCat.{u} k) (t : Module.Dual k P ⊗[k] Y),
      dualTensorHomEquiv k P Y t = dualTensorHom k P Y t := fun _ _ => rfl
  have key : ∀ {Y Y' : ModuleCat.{u} k} (f : Y ⟶ Y') (t : Module.Dual k P ⊗[k] Y),
      dualTensorHomEquiv k P Y' (LinearMap.lTensor (Module.Dual k P) f.hom t) =
        f.hom ∘ₗ dualTensorHomEquiv k P Y t := by
    intro Y Y' f t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      ext z
      simp [hE, dualTensorHom_apply]
    | add a b ha hb => simp only [map_add, ha, hb, LinearMap.comp_add]
  have nat : ∀ {Y Y' : ModuleCat.{u} k} (f : Y ⟶ Y') (φ : P ⟶ Y),
      E Y' (φ ≫ f) = LinearMap.lTensor (Module.Dual k P) f.hom (E Y φ) := by
    intro Y Y' f φ
    apply (dualTensorHomEquiv k P Y').injective
    show dualTensorHomEquiv k P Y' ((dualTensorHomEquiv k P Y').symm (φ ≫ f).hom) =
      dualTensorHomEquiv k P Y' (LinearMap.lTensor (Module.Dual k P) f.hom
        ((dualTensorHomEquiv k P Y).symm φ.hom))
    rw [key, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl
  let N : preadditiveCoyoneda.obj (Opposite.op P) ≅
      MonoidalCategory.tensorLeft D ⋙ forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u} :=
    NatIso.ofComponents (fun Y => (E Y).toAddCommGrpIso) fun f => by
      ext φ
      exact nat f φ
  intro J
  exact Limits.preservesColimitsOfShape_of_natIso N.symm

namespace TopologicalActionSanity

variable {k}

/-- The inclusion of a submodule is a monomorphism of `Vect_k`. -/
instance mono_ofHom_subtype {X : ModuleCat.{u} k} (N : Submodule k X) :
    Mono (ModuleCat.ofHom N.subtype) :=
  (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)

/-- The subobject `span s ⊆ X` of a finite set `s`. -/
noncomputable abbrev spanSub {X : ModuleCat.{u} k} (s : Finset X) : Subobject X :=
  Subobject.mk (ModuleCat.ofHom (Submodule.span k (s : Set X)).subtype)

/-- `span s` is compact. -/
theorem isDirectSumCompact_spanSub {X : ModuleCat.{u} k} (s : Finset X) :
    IsDirectSumCompact (spanSub s : ModuleCat.{u} k) :=
  isDirectSumCompact_of_iso (Subobject.underlyingIso _).symm
    (isDirectSumCompact_of_finiteDimensional k (ModuleCat.of k (Submodule.span k (s : Set X))))

/-- The arrow of a subobject of `X ∈ Vect_k` is injective. -/
theorem injective_arrow {X : ModuleCat.{u} k} (P : Subobject X) : Function.Injective P.arrow.hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- Every element of `span s` comes from `spanSub s`. -/
theorem mem_range_spanSub {X : ModuleCat.{u} k} (s : Finset X) {x : X}
    (hx : x ∈ Submodule.span k (s : Set X)) : ∃ y, (spanSub s).arrow.hom y = x := by
  refine ⟨(Subobject.underlyingIso
    (ModuleCat.ofHom (Submodule.span k (s : Set X)).subtype)).inv.hom ⟨x, hx⟩, ?_⟩
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Subobject.underlyingIso_arrow]
  rfl

/-- `span s ≤ P` when `s` lies in the image of `P`. -/
theorem spanSub_le {X : ModuleCat.{u} k} (s : Finset X) (P : Subobject X)
    (h : ∀ x ∈ s, ∃ y, P.arrow.hom y = x) : spanSub s ≤ P := by
  have hle : Submodule.span k (s : Set X) ≤ LinearMap.range P.arrow.hom :=
    Submodule.span_le.2 fun x hx => h x hx
  refine Subobject.mk_le_of_comm (ModuleCat.ofHom
    ((LinearEquiv.ofInjective _ (injective_arrow P)).symm.toLinearMap ∘ₗ
      Submodule.inclusion hle)) ?_
  ext z
  change P.arrow.hom ((LinearEquiv.ofInjective _ (injective_arrow P)).symm
    (Submodule.inclusion hle z)) = z
  exact LinearEquiv.ofInjective_symm_apply (f := P.arrow.hom) (h := injective_arrow P)
    (Submodule.inclusion hle z)

/-- In a cocone over the compact subobjects, the value at `x` does not depend on the
compact subobject through which `x` is read. -/
theorem cocone_eq {X : ModuleCat.{u} k} (c : Cocone (compactSubobjectsDiagram X))
    (P Q : {P : Subobject X // IsDirectSumCompact (P : ModuleCat.{u} k)}) (h : P.1 ≤ Q.1)
    (y : (P.1 : ModuleCat.{u} k)) (z : (Q.1 : ModuleCat.{u} k))
    (hyz : P.1.arrow.hom y = Q.1.arrow.hom z) : (c.ι.app P).hom y = (c.ι.app Q).hom z := by
  have hw := c.w (homOfLE h : P ⟶ Q)
  have hz : (Subobject.ofLE P.1 Q.1 h).hom y = z := injective_arrow Q.1 (by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Subobject.ofLE_arrow, hyz])
  rw [← hw, ← hz]
  rfl

/-- The value of a cocone at `x`, read through `span {x}`. -/
noncomputable def coconeVal {X : ModuleCat.{u} k} (c : Cocone (compactSubobjectsDiagram X))
    (x : X) : c.pt :=
  (c.ι.app ⟨spanSub {x}, isDirectSumCompact_spanSub {x}⟩).hom
    (mem_range_spanSub (x := x) {x} (Submodule.subset_span (by simp))).choose

/-- `coconeVal` is read through any compact subobject containing `x`. -/
theorem coconeVal_eq {X : ModuleCat.{u} k} (c : Cocone (compactSubobjectsDiagram X))
    (P : {P : Subobject X // IsDirectSumCompact (P : ModuleCat.{u} k)})
    (y : (P.1 : ModuleCat.{u} k)) : coconeVal c (P.1.arrow.hom y) = (c.ι.app P).hom y :=
  cocone_eq c ⟨spanSub {P.1.arrow.hom y}, isDirectSumCompact_spanSub _⟩ P
    (spanSub_le _ _ fun x hx => ⟨y, (Finset.mem_singleton.1 hx).symm⟩) _ _
    (mem_range_spanSub (x := P.1.arrow.hom y) {P.1.arrow.hom y}
      (Submodule.subset_span (by simp))).choose_spec

end TopologicalActionSanity

/-- `Vect_k` satisfies (*): every `X` is the inductive limit of its compact (finite-
dimensional) subobjects. -/
theorem TopologicalActionSanity.isGeneratedByCompactSubobjects_moduleCat :
    IsGeneratedByCompactSubobjects (ModuleCat.{u} k) := by
  intro X
  open TopologicalActionSanity in
  have val2 : ∀ (c : Cocone (compactSubobjectsDiagram X)) (s : Finset X) (x : X)
      (hx : x ∈ Submodule.span k (s : Set X)), ∃ y, (spanSub s).arrow.hom y = x ∧
        coconeVal c x = (c.ι.app ⟨spanSub s, isDirectSumCompact_spanSub s⟩).hom y := by
    intro c s x hx
    obtain ⟨y, hy⟩ := mem_range_spanSub s hx
    refine ⟨y, hy, ?_⟩
    rw [← hy]
    exact coconeVal_eq c ⟨spanSub s, isDirectSumCompact_spanSub s⟩ y
  refine ⟨{ desc := fun c => ModuleCat.ofHom
              { toFun := TopologicalActionSanity.coconeVal c
                map_add' := fun x y => ?_
                map_smul' := fun a x => ?_ }
            fac := fun c P => ?_
            uniq := fun c m hm => ?_ }⟩
  · classical
    obtain ⟨x', hx', ex⟩ := val2 c {x, y} x (Submodule.subset_span (by simp))
    obtain ⟨y', hy', ey⟩ := val2 c {x, y} y (Submodule.subset_span (by simp))
    obtain ⟨z', hz', ez⟩ := val2 c {x, y} (x + y)
      (Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
    have : z' = x' + y' :=
      TopologicalActionSanity.injective_arrow _ (by rw [map_add, hx', hy', hz'])
    rw [ex, ey, ez, this]
    exact map_add _ x' y'
  · obtain ⟨x', hx', ex⟩ := val2 c {x} x (Submodule.subset_span (by simp))
    obtain ⟨z', hz', ez⟩ := val2 c {x} (a • x)
      (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
    have : z' = a • x' := TopologicalActionSanity.injective_arrow _ (by rw [map_smul, hx', hz'])
    rw [ex, ez, this]
    exact map_smul _ a x'
  · ext y
    exact TopologicalActionSanity.coconeVal_eq c P y
  · ext x
    obtain ⟨y, hy⟩ := TopologicalActionSanity.mem_range_spanSub (k := k) (x := x) {x}
      (Submodule.subset_span (by simp))
    have h1 : m.hom ((TopologicalActionSanity.spanSub {x}).arrow.hom y) =
        (c.ι.app ⟨TopologicalActionSanity.spanSub {x},
          TopologicalActionSanity.isDirectSumCompact_spanSub _⟩).hom y :=
      congrArg (fun φ => φ.hom y) (hm ⟨TopologicalActionSanity.spanSub {x},
        TopologicalActionSanity.isDirectSumCompact_spanSub _⟩)
    have h2 : TopologicalActionSanity.coconeVal c
        ((TopologicalActionSanity.spanSub {x}).arrow.hom y) =
        (c.ι.app ⟨TopologicalActionSanity.spanSub {x},
          TopologicalActionSanity.isDirectSumCompact_spanSub _⟩).hom y :=
      TopologicalActionSanity.coconeVal_eq c ⟨TopologicalActionSanity.spanSub {x},
        TopologicalActionSanity.isDirectSumCompact_spanSub _⟩ y
    rw [hy] at h1 h2
    exact h1.trans h2.symm

/-- Inhabitant (general `C`, here `C = Vect_ℚ`, which satisfies (*)): the evaluation pairing
`ℚ^ℕ × ℚ^(ℕ) → ℚ` is an action `V × X → Y`, with its map pinned: some action has
`(a.act v).hom x = ⟨v, x⟩`. It does not factor through one discrete quotient.
Catalogue: rt-def-action-v-x-y-topological-vector-space-objects-c-continuity. -/
theorem nonempty_topologicalAction_evalPairingRat :
    ∃ a : TopologicalAction ℚ (ModuleCat.{0} ℚ)
      (TopologicalActionSanity.isGeneratedByCompactSubobjects_moduleCat ℚ) (SeqSpace ℚ)
      (ModuleCat.of ℚ (ℕ →₀ ℚ)) (ModuleCat.of ℚ ℚ),
      ∀ v x, (a.act v).hom x = SeqSpace.evalPairing ℚ v x :=
  (topologicalAction_moduleCat_iff ℚ ℚ (SeqSpace ℚ) (ℕ →₀ ℚ) ℚ
    (TopologicalActionSanity.isGeneratedByCompactSubobjects_moduleCat ℚ)
    (SeqSpace.evalPairing ℚ)).2 (exists_topologicalAction_evalPairing ℚ)

/-- Inhabitant (general `C`, here `C = Vect_ℚ`): `ℚ^ℕ` (product topology) acting pointwise on
`ℚ^(ℕ)` is an action of the topological Lie algebra `ℚ^ℕ` on `ℚ^(ℕ) ∈ Vect_ℚ`, with its map
pinned: some action has `(a.act x).hom m = ⁅x, m⁆`.
Catalogue: rt-def-action-topological-lie-algebra-object-c. -/
theorem nonempty_topologicalLieAction_seqSpaceRat :
    ∃ a : TopologicalLieAction ℚ (ModuleCat.{0} ℚ)
      (TopologicalActionSanity.isGeneratedByCompactSubobjects_moduleCat ℚ) (SeqSpace ℚ)
      (ModuleCat.of ℚ (ℕ →₀ ℚ)),
      ∀ x m, (a.act x).hom m = ⁅x, m⁆ := by
  haveI := LieModule.isDiscrete_seqSpace ℚ
  obtain ⟨b, hb⟩ := LieModule.IsDiscrete.exists_topologicalLieAction ℚ (SeqSpace ℚ) (ℕ →₀ ℚ)
  obtain ⟨a, ha⟩ := (topologicalLieAction_moduleCat_iff ℚ ℚ (SeqSpace ℚ) (ℕ →₀ ℚ)
    (TopologicalActionSanity.isGeneratedByCompactSubobjects_moduleCat ℚ) b.toLinearMap).2 ⟨b, rfl⟩
  exact ⟨a, fun x m => (ha x m).trans (hb x m)⟩

/-- Model (general `C`, here `C = Vect_ℚ`): the evaluation pairing `ℚ^ℕ × ℚ^(ℕ) → ℚ` as an action
`V × X → Y`, as data; its map is `SeqSpace.evalPairing ℚ`
(`topologicalAction_evalPairingRat_act`).
Catalogue: rt-def-action-v-x-y-topological-vector-space-objects-c-continuity. -/
noncomputable def topologicalAction_evalPairingRat : TopologicalAction ℚ (ModuleCat.{0} ℚ)
    (TopologicalActionSanity.isGeneratedByCompactSubobjects_moduleCat ℚ) (SeqSpace ℚ)
    (ModuleCat.of ℚ (ℕ →₀ ℚ)) (ModuleCat.of ℚ ℚ) where
  act := (ModuleCat.homLinearEquiv (S := ℚ)).symm.toLinearMap ∘ₗ SeqSpace.evalPairing ℚ
  exists_isOpen X' hX' := by
    obtain ⟨a, ha⟩ := nonempty_topologicalAction_evalPairingRat
    obtain ⟨U, hU, hUa⟩ := a.exists_isOpen X' hX'
    refine ⟨U, hU, fun v hv => ?_⟩
    have e : ((ModuleCat.homLinearEquiv (S := ℚ)).symm.toLinearMap ∘ₗ
        SeqSpace.evalPairing ℚ) v = a.act v :=
      ModuleCat.hom_ext (LinearMap.ext fun x => (ha v x).symm)
    rw [e]
    exact hUa v hv

/-- The model `topologicalAction_evalPairingRat` is the evaluation pairing `⟨v, x⟩ = Σ xₙ vₙ`.
Catalogue: rt-def-action-v-x-y-topological-vector-space-objects-c-continuity. -/
theorem topologicalAction_evalPairingRat_act (v : SeqSpace ℚ) (x : ℕ →₀ ℚ) :
    (topologicalAction_evalPairingRat.act v).hom x = SeqSpace.evalPairing ℚ v x :=
  rfl

/-- Example (general `C`, here `C = Vect_ℚ`): `ℚ^ℕ` (product topology) acting pointwise on
`ℚ^(ℕ)`, regarded as an object of `Vect_ℚ`, giving a topological Lie action, as data; its map
is `⁅x, m⁆` (`topologicalLieAction_seqSpaceRat_act`).
Catalogue: rt-def-action-topological-lie-algebra-object-c. -/
noncomputable def topologicalLieAction_seqSpaceRat : TopologicalLieAction ℚ (ModuleCat.{0} ℚ)
    (TopologicalActionSanity.isGeneratedByCompactSubobjects_moduleCat ℚ) (SeqSpace ℚ)
    (ModuleCat.of ℚ (ℕ →₀ ℚ)) where
  act := (ModuleCat.homLinearEquiv (S := ℚ)).symm.toLinearMap ∘ₗ
    TopologicalActionSanity.lieBilin ℚ (SeqSpace ℚ) (ℕ →₀ ℚ)
  exists_isOpen X' hX' := by
    obtain ⟨a, ha⟩ := nonempty_topologicalLieAction_seqSpaceRat
    obtain ⟨U, hU, hUa⟩ := a.exists_isOpen X' hX'
    refine ⟨U, hU, fun v hv => ?_⟩
    have e : ((ModuleCat.homLinearEquiv (S := ℚ)).symm.toLinearMap ∘ₗ
        TopologicalActionSanity.lieBilin ℚ (SeqSpace ℚ) (ℕ →₀ ℚ)) v = a.act v :=
      ModuleCat.hom_ext (LinearMap.ext fun m => (ha v m).symm)
    rw [e]
    exact hUa v hv
  map_lie x y := by
    obtain ⟨a, ha⟩ := nonempty_topologicalLieAction_seqSpaceRat
    have h : ∀ z, ((ModuleCat.homLinearEquiv (S := ℚ)).symm.toLinearMap ∘ₗ
        TopologicalActionSanity.lieBilin ℚ (SeqSpace ℚ) (ℕ →₀ ℚ)) z = a.act z :=
      fun z => ModuleCat.hom_ext (LinearMap.ext fun m => (ha z m).symm)
    rw [h, h, h]
    exact a.map_lie x y

/-- The model `topologicalLieAction_seqSpaceRat` acts by the bracket `⁅x, m⁆` (pointwise product).
Catalogue: rt-def-action-topological-lie-algebra-object-c. -/
theorem topologicalLieAction_seqSpaceRat_act (x : SeqSpace ℚ) (m : ℕ →₀ ℚ) :
    (topologicalLieAction_seqSpaceRat.act x).hom m = ⁅x, m⁆ :=
  rfl

end GeneralC

section Slant

open TensorProduct.completedShriek

variable {k} (V₁ : Type v) (V₂ : Type w) [AddCommGroup V₁] [Module k V₁] [UniformSpace V₁]
  [IsUniformAddGroup V₁] [IsCompleteLinearTopology k V₁] [AddCommGroup V₂] [Module k V₂]
  [UniformSpace V₂] [IsUniformAddGroup V₂] [IsCompleteLinearTopology k V₂]

omit [IsUniformAddGroup V₁] [IsCompleteLinearTopology k V₁] [IsUniformAddGroup V₂]
  [IsCompleteLinearTopology k V₂] in
/-- A linear map out of `V₁ ⊗ V₂` into a linearly topologised `W` is continuous for `⊗!`
when the preimage of each open subspace contains `U₁ ⊗ V₂ + V₁ ⊗ U₂` for open `U₁`, `U₂`. -/
theorem TensorProduct.continuous_shriek_of_forall {W : Type w₁} [AddCommGroup W] [Module k W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [IsLinearTopology k W]
    (g : V₁ ⊗[k] V₂ →ₗ[k] W)
    (hg : ∀ U : Submodule k W, IsOpen (U : Set W) → ∃ (U₁ : Submodule k V₁) (U₂ : Submodule k V₂),
      IsOpen (U₁ : Set V₁) ∧ IsOpen (U₂ : Set V₂) ∧ ∀ x y, (x ∈ U₁ ∨ y ∈ U₂) → g (x ⊗ₜ y) ∈ U) :
    Continuous[TensorProduct.shriekTopology (k := k) V₁ V₂, _] g := by
  let _ := TensorProduct.shriekTopology (k := k) V₁ V₂
  have _ : IsTopologicalAddGroup (V₁ ⊗[k] V₂) :=
    Submodule.isTopologicalAddGroup_linearTopologyOf k _
  refine continuous_of_continuousAt_zero g.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, (IsLinearTopology.hasBasis_submodule (R := k)).tendsto_right_iff]
  intro U hU
  obtain ⟨U₁, U₂, h₁, h₂, hsub⟩ := hg U (U.toAddSubgroup.isOpen_of_mem_nhds hU)
  let L : Submodule k (V₁ ⊗[k] V₂) := U.comap g
  have hL : IsOpen (L : Set (V₁ ⊗[k] V₂)) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨L, ⟨U₁, U₂, h₁, h₂, hsub⟩, 0, by ext z; simp⟩
  exact Filter.mem_of_superset (hL.mem_nhds L.zero_mem) fun z hz => hz

omit [IsCompleteLinearTopology k V₂] in
/-- The slant map `id ⊗ ψ` on the image of `V₁ ⊗ V₂`: `x ⊗ y ↦ ψ(y) x`, extended
linearly. -/
theorem TensorProduct.completedShriek.rslant_shriekCoe (ψ : Module.topDual k V₂)
    (t : V₁ ⊗[k] V₂) :
    rslant V₁ V₂ ψ (shriekCoe V₁ V₂ t) =
      TensorProduct.rid k V₁ (TensorProduct.map LinearMap.id ψ.1 t) := by
  let _ := TensorProduct.shriekTopology (k := k) V₁ V₂
  have _ : IsTopologicalAddGroup (V₁ ⊗[k] V₂) :=
    Submodule.isTopologicalAddGroup_linearTopologyOf k _
  let _ := IsTopologicalAddGroup.rightUniformSpace (V₁ ⊗[k] V₂)
  have _ := isUniformAddGroup_of_addCommGroup (G := V₁ ⊗[k] V₂)
  let g := (TensorProduct.rid k V₁ : V₁ ⊗[k] k →ₗ[k] V₁) ∘ₗ TensorProduct.map LinearMap.id ψ.1
  have hc : Continuous g := TensorProduct.continuous_shriek_of_forall V₁ V₂ g fun U hU =>
    ⟨U, LinearMap.ker ψ.1, hU, ψ.2, fun a b hab => by
      rcases hab with ha | hb
      · simpa [g] using U.smul_mem (ψ.1 b) ha
      · simp [g, LinearMap.mem_ker.1 hb]⟩
  have hg : UniformContinuous g :=
    uniformContinuous_addMonoidHom_of_continuous (f := g.toAddMonoidHom) hc
  exact UniformSpace.Completion.extension_coe hg t

omit [IsCompleteLinearTopology k V₁] in
/-- The slant map `φ ⊗ id` on the image of `V₁ ⊗ V₂`: `x ⊗ y ↦ φ(x) y`, extended
linearly. -/
theorem TensorProduct.completedShriek.lslant_shriekCoe (φ : Module.topDual k V₁)
    (t : V₁ ⊗[k] V₂) :
    lslant V₁ V₂ φ (shriekCoe V₁ V₂ t) =
      TensorProduct.lid k V₂ (TensorProduct.map φ.1 LinearMap.id t) := by
  let _ := TensorProduct.shriekTopology (k := k) V₁ V₂
  have _ : IsTopologicalAddGroup (V₁ ⊗[k] V₂) :=
    Submodule.isTopologicalAddGroup_linearTopologyOf k _
  let _ := IsTopologicalAddGroup.rightUniformSpace (V₁ ⊗[k] V₂)
  have _ := isUniformAddGroup_of_addCommGroup (G := V₁ ⊗[k] V₂)
  let g := (TensorProduct.lid k V₂ : k ⊗[k] V₂ →ₗ[k] V₂) ∘ₗ TensorProduct.map φ.1 LinearMap.id
  have hc : Continuous g := TensorProduct.continuous_shriek_of_forall V₁ V₂ g fun U hU =>
    ⟨LinearMap.ker φ.1, U, φ.2, hU, fun a b hab => by
      rcases hab with ha | hb
      · simp [g, LinearMap.mem_ker.1 ha]
      · simpa [g] using U.smul_mem (φ.1 a) hb⟩
  have hg : UniformContinuous g :=
    uniformContinuous_addMonoidHom_of_continuous (f := g.toAddMonoidHom) hc
  exact UniformSpace.Completion.extension_coe hg t

omit [IsCompleteLinearTopology k V₂] in
/-- The slant map `id ⊗ ψ` on a pure tensor: `x ⊗ y ↦ ψ(y) x`. -/
theorem TensorProduct.completedShriek.rslant_shriekCoe_tmul (ψ : Module.topDual k V₂) (x : V₁)
    (y : V₂) : rslant V₁ V₂ ψ (shriekCoe V₁ V₂ (x ⊗ₜ y)) = ψ.1 y • x := by
  simp [rslant_shriekCoe]

omit [IsCompleteLinearTopology k V₁] in
/-- The slant map `φ ⊗ id` on a pure tensor: `x ⊗ y ↦ φ(x) y`. -/
theorem TensorProduct.completedShriek.lslant_shriekCoe_tmul (φ : Module.topDual k V₁) (x : V₁)
    (y : V₂) : lslant V₁ V₂ φ (shriekCoe V₁ V₂ (x ⊗ₜ y)) = φ.1 x • y := by
  simp [lslant_shriekCoe]

omit [IsUniformAddGroup V₁] [IsCompleteLinearTopology k V₁] [IsCompleteLinearTopology k V₂] in
/-- `y ↦ x ⊗ y` is continuous from `V₂` to `V₁ ⊗ V₂` with the `⊗!` topology. -/
theorem TensorProduct.continuous_tmul_shriek (x : V₁) :
    Continuous[_, TensorProduct.shriekTopology (k := k) V₁ V₂] (TensorProduct.mk k V₁ V₂ x) := by
  let _ := TensorProduct.shriekTopology (k := k) V₁ V₂
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨L, ⟨U₁, U₂, -, hU₂, hL⟩, m, rfl⟩
  refine isOpen_iff_forall_mem_open.2 fun y₀ hy₀ => ⟨{y | y - y₀ ∈ U₂}, fun y hy => ?_,
    (continuous_sub_right y₀).isOpen_preimage _ hU₂, by simp [U₂.zero_mem]⟩
  have := L.add_mem hy₀ (hL x _ (Or.inr hy))
  show x ⊗ₜ[k] y - m ∈ L
  convert this using 1
  rw [TensorProduct.tmul_sub, TensorProduct.mk_apply]; abel

omit [IsUniformAddGroup V₁] [IsCompleteLinearTopology k V₁] [IsUniformAddGroup V₂]
  [IsCompleteLinearTopology k V₂] in
/-- The canonical map `V₁ ⊗ V₂ → V₁ ⊗! V₂` is continuous for the `⊗!` topology. -/
theorem TensorProduct.completedShriek.continuous_shriekCoe :
    Continuous[TensorProduct.shriekTopology (k := k) V₁ V₂, _] (shriekCoe V₁ V₂) := by
  let _ := TensorProduct.shriekTopology (k := k) V₁ V₂
  have _ : IsTopologicalAddGroup (V₁ ⊗[k] V₂) :=
    Submodule.isTopologicalAddGroup_linearTopologyOf k _
  let _ := IsTopologicalAddGroup.rightUniformSpace (V₁ ⊗[k] V₂)
  exact UniformSpace.Completion.continuous_coe _

end Slant

section Coaction

open TensorProduct.completedShriek

variable {k} {A : Type v} [CommRing A] [Algebra k A] [UniformSpace A] [IsUniformAddGroup A]
  [IsCommTopologicalAssocAlgebra k A]
  {comul : A →L[k] (TensorProduct.completedShriek k A A).carrier} {counit : Module.topDual k A}
  [IndAffineGroup.IsBialgebra k A comul counit] {V : Type w} [AddCommGroup V] [Module k V]
  [UniformSpace V] [IsUniformAddGroup V] [IsCompleteLinearTopology k V]

/-- Characterisation: the coaction of an action is injective (split by `ε ⊗ id`).
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
theorem IndAffineGroup.Action.injective_coact (a : IndAffineGroup.Action k A comul counit V) :
    Function.Injective a.coact := fun v w h => by
  rw [← a.counit_coact v, ← a.counit_coact w, h]

/-- Non-instance: on a nonzero `V`, the zero map `V → O_G ⊗! V` is not an action (it violates
the counit law).
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
theorem IndAffineGroup.not_exists_action_zero [Nontrivial V] :
    ¬ ∃ a : IndAffineGroup.Action k A comul counit V, a.coact = 0 := by
  rintro ⟨a, ha⟩
  obtain ⟨v, w, hvw⟩ := exists_pair_ne V
  apply hvw
  rw [← a.counit_coact v, ← a.counit_coact w, ha]
  simp

/-- Degenerate case: the trivial coaction `v ↦ 1 ⊗ v` is an action (`Δ(1) = 1 ⊗ 1` and `ε(1) = 1`
are laws of `IndAffineGroup.IsBialgebra`).
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
theorem IndAffineGroup.exists_action_trivial :
    ∃ a : IndAffineGroup.Action k A comul counit V, ∀ v, a.coact v = shriekCoe A V (1 ⊗ₜ v) := by
  have hΔ := IndAffineGroup.IsBialgebra.comul_one (k := k) (comul := comul) (counit := counit)
  have hε := IndAffineGroup.IsBialgebra.counit_one (k := k) (comul := comul) (counit := counit)
  have hc : Continuous (shriekCoe A V ∘ₗ TensorProduct.mk k A V 1) := by
    let _ := TensorProduct.shriekTopology (k := k) A V
    exact (continuous_shriekCoe A V).comp (TensorProduct.continuous_tmul_shriek A V 1)
  let c : V →L[k] (TensorProduct.completedShriek k A V).carrier :=
    ⟨shriekCoe A V ∘ₗ TensorProduct.mk k A V 1, hc⟩
  refine ⟨⟨c, fun φ₁ φ₂ ψ v => ?_, fun v => ?_⟩, fun v => rfl⟩
  · have h1 : ∀ v, c v = shriekCoe A V (1 ⊗ₜ v) := fun v => rfl
    rw [h1, rslant_shriekCoe_tmul, lslant_shriekCoe_tmul, h1, rslant_shriekCoe_tmul,
      map_smul, hΔ, ← map_smul, TensorProduct.smul_tmul', rslant_shriekCoe_tmul]
    simp only [map_smul, smul_eq_mul]
    ring
  · show lslant A V counit (shriekCoe A V (1 ⊗ₜ v)) = v
    rw [lslant_shriekCoe_tmul, hε, one_smul]

end Coaction

section ConstantZ2

open TensorProduct.completedShriek

namespace TopologicalActionSanity

/-- `O_G = k^{ℤ/2}`, the functions on `ℤ/2`, with the discrete topology. -/
def Z2Fun : Type u := ZMod 2 → k

noncomputable instance : CommRing (Z2Fun k) := inferInstanceAs (CommRing (ZMod 2 → k))

noncomputable instance : Algebra k (Z2Fun k) := inferInstanceAs (Algebra k (ZMod 2 → k))

instance : UniformSpace (Z2Fun k) := ⊥

instance : DiscreteUniformity (Z2Fun k) := ⟨rfl⟩

instance : IsCompleteLinearTopology k (Z2Fun k) where

instance : IsCommTopologicalAssocAlgebra k (Z2Fun k) :=
  isCommTopologicalAssocAlgebra_of_discreteUniformity k (Z2Fun k)

/-- The line `k` with the discrete topology. -/
def DiscreteLine : Type u := k

noncomputable instance : AddCommGroup (DiscreteLine k) := inferInstanceAs (AddCommGroup k)

noncomputable instance : Module k (DiscreteLine k) := inferInstanceAs (Module k k)

instance : UniformSpace (DiscreteLine k) := ⊥

instance : DiscreteUniformity (DiscreteLine k) := ⟨rfl⟩

instance : IsCompleteLinearTopology k (DiscreteLine k) where

/-- The delta function `δ_g` at `g ∈ ℤ/2`. -/
noncomputable def Z2Fun.delta (g : ZMod 2) : Z2Fun k := Pi.single g 1

/-- `Δ f = Σ_{g, h} f (g + h) δ_g ⊗ δ_h`, written out over `ℤ/2 = {0, 1}`. -/
noncomputable def Z2Fun.comulAlg : Z2Fun k →ₗ[k] Z2Fun k ⊗[k] Z2Fun k where
  toFun f := f 0 • (Z2Fun.delta k 0 ⊗ₜ Z2Fun.delta k 0 + Z2Fun.delta k 1 ⊗ₜ Z2Fun.delta k 1) +
    f 1 • (Z2Fun.delta k 0 ⊗ₜ Z2Fun.delta k 1 + Z2Fun.delta k 1 ⊗ₜ Z2Fun.delta k 0)
  map_add' f f' := by
    show (f 0 + f' 0) • _ + (f 1 + f' 1) • _ = _
    simp only [add_smul]; abel
  map_smul' c f := by
    show (c * f 0) • _ + (c * f 1) • _ = _
    simp only [mul_smul, RingHom.id_apply, smul_add]

/-- The comultiplication `O_G → O_G ⊗! O_G` of `ℤ/2`. -/
noncomputable def Z2Fun.comul :
    Z2Fun k →L[k] (TensorProduct.completedShriek k (Z2Fun k) (Z2Fun k)).carrier :=
  ⟨shriekCoe (Z2Fun k) (Z2Fun k) ∘ₗ Z2Fun.comulAlg k, continuous_of_discreteTopology⟩

/-- Evaluation `f ↦ f g` at `g ∈ ℤ/2`, a continuous functional on `k^{ℤ/2}`. -/
noncomputable def Z2Fun.evalAt (g : ZMod 2) : Module.topDual k (Z2Fun k) :=
  ⟨LinearMap.proj (R := k) (φ := fun _ : ZMod 2 => k) g,
    isOpen_discrete (α := Z2Fun k)
      (LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ : ZMod 2 => k) g) : Set (ZMod 2 → k))⟩

/-- The counit `ε f = f 0`, evaluation at the identity. -/
noncomputable def Z2Fun.counit : Module.topDual k (Z2Fun k) := Z2Fun.evalAt k 0

/-- The identity functional on the discrete line. -/
noncomputable def DiscreteLine.id : Module.topDual k (DiscreteLine k) :=
  ⟨LinearMap.id, isOpen_discrete (α := DiscreteLine k)
    (LinearMap.ker (LinearMap.id : DiscreteLine k →ₗ[k] DiscreteLine k) : Set (DiscreteLine k))⟩

/-- The function `f` on `ℤ/2` with `f 0 = 1`, `f 1 = 2` (not group-like unless
`3 = 0` in `k`). -/
def Z2Fun.nonGroupLike : Z2Fun k := fun g => if g = 0 then 1 else 2

/-- `evalAt g f = f g`. -/
theorem Z2Fun.evalAt_apply (g : ZMod 2) (f : Z2Fun k) : (Z2Fun.evalAt k g).1 f = f g := rfl

/-- Values of `δ_g`. -/
theorem Z2Fun.delta_apply (g h : ZMod 2) : Z2Fun.delta k g h = if h = g then 1 else 0 :=
  Pi.single_apply g 1 h

/-- The identity functional. -/
theorem DiscreteLine.id_apply (v : DiscreteLine k) : (DiscreteLine.id k).1 v = v := rfl

/-- `Δ f = Σ_{g, h} f (g + h) δ_g ⊗ δ_h` in `O_G ⊗! O_G`. -/
theorem Z2Fun.comul_apply (f : Z2Fun k) :
    Z2Fun.comul k f = shriekCoe (Z2Fun k) (Z2Fun k) (Z2Fun.comulAlg k f) := rfl

/-- Sums of functions on `ℤ/2` are pointwise. -/
theorem Z2Fun.add_apply (f f' : Z2Fun k) (g : ZMod 2) : (f + f') g = f g + f' g := rfl

/-- Scalar multiples of functions on `ℤ/2` are pointwise. -/
theorem Z2Fun.smul_apply (c : k) (f : Z2Fun k) (g : ZMod 2) : (c • f) g = c * f g := rfl

omit [Field k] in
/-- A function on `ℤ/2` is determined by its values at `0` and `1`. -/
theorem Z2Fun.ext_iff' {f f' : Z2Fun k} : f = f' ↔ f 0 = f' 0 ∧ f 1 = f' 1 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ => funext fun g => ?_⟩
  fin_cases g
  · exact h0
  · exact h1

end TopologicalActionSanity

/-- Instance (group ind-scheme laws): the comultiplication `Δ f (g, h) = f (g + h)` and counit
`ε f = f 0` of the constant group scheme `ℤ/2` are co-associative and co-unital.
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
instance TopologicalActionSanity.Z2Fun.isCoassocCounital :
    IndAffineGroup.IsCoassocCounital k (Z2Fun k) (Z2Fun.comul k) (Z2Fun.counit k) where
  coassoc φ₁ φ₂ φ₃ f := by
    simp only [Z2Fun.comul_apply, rslant_shriekCoe, lslant_shriekCoe]
    simp only [Z2Fun.comulAlg, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      TensorProduct.map_tmul, TensorProduct.rid_tmul, TensorProduct.lid_tmul, LinearMap.id_apply,
      smul_eq_mul, Z2Fun.delta_apply]
    simp
    ring
  lslant_counit_comul f := by
    rw [Z2Fun.comul_apply, lslant_shriekCoe, Z2Fun.ext_iff']
    simp [Z2Fun.comulAlg, Z2Fun.counit, Z2Fun.evalAt_apply, Z2Fun.add_apply, Z2Fun.smul_apply,
      Z2Fun.delta_apply]
  rslant_counit_comul f := by
    rw [Z2Fun.comul_apply, rslant_shriekCoe, Z2Fun.ext_iff']
    simp [Z2Fun.comulAlg, Z2Fun.counit, Z2Fun.evalAt_apply, Z2Fun.add_apply, Z2Fun.smul_apply,
      Z2Fun.delta_apply]

namespace TopologicalActionSanity

/-- For discrete `V₁`, `V₂` the `⊗!` topology on `V₁ ⊗ V₂` is discrete. -/
theorem discreteTopology_shriekTopology (V₁ V₂ : Type v) [AddCommGroup V₁] [Module k V₁]
    [TopologicalSpace V₁] [DiscreteTopology V₁] [AddCommGroup V₂] [Module k V₂]
    [TopologicalSpace V₂] [DiscreteTopology V₂] :
    @DiscreteTopology (V₁ ⊗[k] V₂) (TensorProduct.shriekTopology (k := k) V₁ V₂) := by
  let _ := TensorProduct.shriekTopology (k := k) V₁ V₂
  have _ : IsTopologicalAddGroup (V₁ ⊗[k] V₂) :=
    Submodule.isTopologicalAddGroup_linearTopologyOf k _
  refine discreteTopology_of_isOpen_singleton_zero (TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨⊥, ⟨⊥, ⊥, isOpen_discrete _, isOpen_discrete _, fun x y hxy => ?_⟩, 0, ?_⟩)
  · rcases hxy with hx | hy
    · rw [(Submodule.mem_bot k).1 hx, TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    · rw [(Submodule.mem_bot k).1 hy, TensorProduct.tmul_zero]; exact Submodule.zero_mem _
  · ext z; simp

/-- Products of functions on `ℤ/2` are pointwise. -/
theorem Z2Fun.mul_apply (f f' : Z2Fun k) (g : ZMod 2) : (f * f') g = f g * f' g := rfl

/-- The unit of `k^{ℤ/2}` is the constant function `1`. -/
theorem Z2Fun.one_apply (g : ZMod 2) : (1 : Z2Fun k) g = 1 := rfl

/-- The zero of `k^{ℤ/2}` is the constant function `0`. -/
theorem Z2Fun.zero_apply (g : ZMod 2) : (0 : Z2Fun k) g = 0 := rfl

/-- `1 = δ₀ + δ₁` in `k^{ℤ/2}`. -/
theorem Z2Fun.one_eq : (1 : Z2Fun k) = Z2Fun.delta k 0 + Z2Fun.delta k 1 := by
  rw [Z2Fun.ext_iff']
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  exact ⟨by simp [Z2Fun.one_apply, Z2Fun.add_apply, Z2Fun.delta_apply, h10], by
    simp [Z2Fun.one_apply, Z2Fun.add_apply, Z2Fun.delta_apply, h10]⟩

/-- `δ_g δ_h = [g = h] δ_g`. -/
theorem Z2Fun.delta_mul_delta (g h : ZMod 2) :
    Z2Fun.delta k g * Z2Fun.delta k h = if g = h then Z2Fun.delta k g else 0 := by
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl, Z2Fun.ext_iff']
    simp only [Z2Fun.mul_apply, Z2Fun.delta_apply]
    constructor <;> split_ifs <;> simp
  · rw [if_neg hgh, Z2Fun.ext_iff']
    simp only [Z2Fun.mul_apply, Z2Fun.delta_apply, Z2Fun.zero_apply]
    constructor <;> split_ifs <;> simp_all

/-- The comultiplication of `ℤ/2` on `A ⊗ A` is multiplicative. -/
theorem Z2Fun.comulAlg_mul (f f' : Z2Fun k) :
    Z2Fun.comulAlg k (f * f') = Z2Fun.comulAlg k f * Z2Fun.comulAlg k f' := by
  simp only [Z2Fun.comulAlg, LinearMap.coe_mk, AddHom.coe_mk, Z2Fun.mul_apply, add_mul, mul_add,
    smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, Z2Fun.delta_mul_delta]
  simp [show (1 : ZMod 2) ≠ 0 by decide, show (0 : ZMod 2) ≠ 1 by decide, mul_smul, smul_add]

/-- `Δ1 = 1 ⊗ 1` on `A ⊗ A`. -/
theorem Z2Fun.comulAlg_one : Z2Fun.comulAlg k 1 = (1 : Z2Fun k) ⊗ₜ[k] (1 : Z2Fun k) := by
  simp only [Z2Fun.comulAlg, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Z2Fun.one_eq]
  simp [Z2Fun.add_apply, Z2Fun.delta_apply, show (1 : ZMod 2) ≠ 0 by decide,
    TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

/-- The primitive comultiplication `Δ1 = 1 ⊗ 1`, `Δu = u ⊗ 1 + 1 ⊗ u` on `k^{ℤ/2}` with
basis `1`, `u = δ₁`: `Δ f = f(0) 1 ⊗ 1 + (f(1) - f(0)) (u ⊗ 1 + 1 ⊗ u)`. -/
noncomputable def Z2Fun.primComulAlg : Z2Fun k →ₗ[k] Z2Fun k ⊗[k] Z2Fun k where
  toFun f := f 0 • ((1 : Z2Fun k) ⊗ₜ (1 : Z2Fun k)) +
    (f 1 - f 0) • (Z2Fun.delta k 1 ⊗ₜ (1 : Z2Fun k) + (1 : Z2Fun k) ⊗ₜ Z2Fun.delta k 1)
  map_add' f f' := by
    show (f 0 + f' 0) • _ + ((f 1 + f' 1) - (f 0 + f' 0)) • _ = _
    rw [show (f 1 + f' 1) - (f 0 + f' 0) = (f 1 - f 0) + (f' 1 - f' 0) by ring]
    simp only [add_smul]; abel
  map_smul' c f := by
    show (c * f 0) • _ + (c * f 1 - c * f 0) • _ = _
    rw [show c * f 1 - c * f 0 = c * (f 1 - f 0) by ring]
    simp only [mul_smul, RingHom.id_apply, smul_add]

/-- The primitive comultiplication `O_G → O_G ⊗! O_G`. -/
noncomputable def Z2Fun.primComul :
    Z2Fun k →L[k] (TensorProduct.completedShriek k (Z2Fun k) (Z2Fun k)).carrier :=
  ⟨shriekCoe (Z2Fun k) (Z2Fun k) ∘ₗ Z2Fun.primComulAlg k, continuous_of_discreteTopology⟩

end TopologicalActionSanity

/-- Instance (group ind-scheme laws, with `Δ` and `ε` algebra maps): the comultiplication
`Δ f (g, h) = f (g + h)` and counit `ε f = f 0` of the constant group scheme `ℤ/2` satisfy
`Δ1 = 1 ⊗ 1`, `Δ(fg) = Δf Δg`, `ε1 = 1`, `ε(fg) = ε(f)ε(g)`.
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
instance TopologicalActionSanity.Z2Fun.isBialgebra :
    IndAffineGroup.IsBialgebra k (Z2Fun k) (Z2Fun.comul k) (Z2Fun.counit k) where
  toIsCoassocCounital := Z2Fun.isCoassocCounital k
  comul_one := by rw [Z2Fun.comul_apply, Z2Fun.comulAlg_one]
  comul_mul f f' := by
    let _ := TensorProduct.shriekTopology (k := k) (Z2Fun k) (Z2Fun k)
    have _ : IsTopologicalAddGroup (Z2Fun k ⊗[k] Z2Fun k) :=
      Submodule.isTopologicalAddGroup_linearTopologyOf k _
    let _ := IsTopologicalAddGroup.rightUniformSpace (Z2Fun k ⊗[k] Z2Fun k)
    have _ : DiscreteTopology (Z2Fun k ⊗[k] Z2Fun k) :=
      discreteTopology_shriekTopology k (Z2Fun k) (Z2Fun k)
    show ((Z2Fun.comulAlg k (f * f') : Z2Fun k ⊗[k] Z2Fun k) :
        UniformSpace.Completion (Z2Fun k ⊗[k] Z2Fun k)) =
      (Z2Fun.comulAlg k f : UniformSpace.Completion (Z2Fun k ⊗[k] Z2Fun k)) *
        (Z2Fun.comulAlg k f' : UniformSpace.Completion (Z2Fun k ⊗[k] Z2Fun k))
    rw [Z2Fun.comulAlg_mul, UniformSpace.Completion.coe_mul]
  counit_one := rfl
  counit_mul _ _ := rfl

/-- Instance (the primitive comultiplication is co-associative and co-unital): `Δ1 = 1 ⊗ 1`,
`Δu = u ⊗ 1 + 1 ⊗ u`, `ε = f ↦ f 0` on `k^{ℤ/2}`.
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
theorem TopologicalActionSanity.Z2Fun.isCoassocCounital_primComul :
    IndAffineGroup.IsCoassocCounital k (Z2Fun k) (Z2Fun.primComul k) (Z2Fun.counit k) where
  coassoc φ₁ φ₂ φ₃ f := by
    simp only [Z2Fun.primComul, ContinuousLinearMap.coe_mk', LinearMap.coe_comp,
      Function.comp_apply, rslant_shriekCoe, lslant_shriekCoe]
    simp only [Z2Fun.primComulAlg, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      TensorProduct.map_tmul, TensorProduct.rid_tmul, TensorProduct.lid_tmul, LinearMap.id_apply,
      smul_eq_mul, Z2Fun.add_apply, Z2Fun.smul_apply, Z2Fun.delta_apply, Pi.one_apply]
    simp [Z2Fun.one_eq, Z2Fun.add_apply, Z2Fun.delta_apply]
    ring
  lslant_counit_comul f := by
    simp only [Z2Fun.primComul, ContinuousLinearMap.coe_mk', LinearMap.coe_comp,
      Function.comp_apply, lslant_shriekCoe]
    rw [Z2Fun.ext_iff']
    simp [Z2Fun.primComulAlg, Z2Fun.counit, Z2Fun.evalAt_apply, Z2Fun.add_apply, Z2Fun.smul_apply,
      Z2Fun.delta_apply, Z2Fun.one_eq]
  rslant_counit_comul f := by
    simp only [Z2Fun.primComul, ContinuousLinearMap.coe_mk', LinearMap.coe_comp,
      Function.comp_apply, rslant_shriekCoe]
    rw [Z2Fun.ext_iff']
    simp [Z2Fun.primComulAlg, Z2Fun.counit, Z2Fun.evalAt_apply, Z2Fun.add_apply, Z2Fun.smul_apply,
      Z2Fun.delta_apply, Z2Fun.one_eq]

/-- Non-instance (`Δ` an algebra map): let `(2 : k) ≠ 0`. The primitive comultiplication on
`k^{ℤ/2}` (`Δu = u ⊗ 1 + 1 ⊗ u`, `u = δ₁`) is co-associative and co-unital
(`Z2Fun.isCoassocCounital_primComul`) but not multiplicative: `u² = u`, while
`(Δu)² = u ⊗ 1 + 2 u ⊗ u + 1 ⊗ u ≠ Δu`. Evaluating at `(1, 1)` gives `2` against `4`.
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
theorem TopologicalActionSanity.Z2Fun.not_isBialgebra_primComul (h2 : (2 : k) ≠ 0) :
    ¬ IndAffineGroup.IsBialgebra k (Z2Fun k) (Z2Fun.primComul k) (Z2Fun.counit k) := by
  intro h
  have hm := h.comul_mul (Z2Fun.delta k 1) (Z2Fun.delta k 1)
  let _ := TensorProduct.shriekTopology (k := k) (Z2Fun k) (Z2Fun k)
  have _ : IsTopologicalAddGroup (Z2Fun k ⊗[k] Z2Fun k) :=
    Submodule.isTopologicalAddGroup_linearTopologyOf k _
  let _ := IsTopologicalAddGroup.rightUniformSpace (Z2Fun k ⊗[k] Z2Fun k)
  have _ : DiscreteTopology (Z2Fun k ⊗[k] Z2Fun k) :=
    discreteTopology_shriekTopology k (Z2Fun k) (Z2Fun k)
  have hm' : ((Z2Fun.primComulAlg k (Z2Fun.delta k 1 * Z2Fun.delta k 1) : Z2Fun k ⊗[k] Z2Fun k) :
      UniformSpace.Completion (Z2Fun k ⊗[k] Z2Fun k)) =
      ((Z2Fun.primComulAlg k (Z2Fun.delta k 1) * Z2Fun.primComulAlg k (Z2Fun.delta k 1) :
        Z2Fun k ⊗[k] Z2Fun k) : UniformSpace.Completion (Z2Fun k ⊗[k] Z2Fun k)) := by
    rw [UniformSpace.Completion.coe_mul]
    exact hm
  have hinj : Z2Fun.primComulAlg k (Z2Fun.delta k 1 * Z2Fun.delta k 1) =
      Z2Fun.primComulAlg k (Z2Fun.delta k 1) * Z2Fun.primComulAlg k (Z2Fun.delta k 1) :=
    UniformSpace.Completion.coe_injective _ hm'
  rw [Z2Fun.delta_mul_delta, if_pos rfl] at hinj
  let ev : Z2Fun k →ₐ[k] k := Pi.evalAlgHom k (fun _ : ZMod 2 => k) 1
  let χ : Z2Fun k ⊗[k] Z2Fun k →ₐ[k] k := Algebra.TensorProduct.productMap ev ev
  have hev : ∀ f : Z2Fun k, ev f = f 1 := fun _ => rfl
  have he := congrArg χ hinj
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [map_mul] at he
  simp only [χ, Z2Fun.primComulAlg, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    Algebra.TensorProduct.productMap_apply_tmul, hev, Z2Fun.delta_apply, Z2Fun.one_apply, if_pos,
    if_neg h01, smul_eq_mul] at he
  apply h2
  linear_combination -he

/-- Inhabitant (group ind-scheme laws at `k = ℚ`): the constant group scheme `ℤ/2` over `ℚ`.
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
theorem z2Rat_isBialgebra :
    IndAffineGroup.IsBialgebra ℚ (Z2Fun ℚ) (Z2Fun.comul ℚ) (Z2Fun.counit ℚ) :=
  TopologicalActionSanity.Z2Fun.isBialgebra ℚ

/-- Non-instance (coassociativity): let `(3 : k) ≠ 0`. The coaction `v ↦ f ⊗ v` of `k^{ℤ/2}` on
the line, `f 0 = 1`, `f 1 = 2`, is counital but is not an action: coassociativity forces `f` to be
group-like (`f (g + h) = f g f h`), and `f (1 + 1) = 1 ≠ 4 = f 1 f 1`.
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
theorem IndAffineGroup.not_exists_action_z2_nonGroupLike (h3 : (3 : k) ≠ 0) :
    ¬ ∃ a : IndAffineGroup.Action k (Z2Fun k) (Z2Fun.comul k) (Z2Fun.counit k) (DiscreteLine k),
      ∀ v, a.coact v = shriekCoe (Z2Fun k) (DiscreteLine k) (Z2Fun.nonGroupLike k ⊗ₜ v) := by
  rintro ⟨a, ha⟩
  have h := a.coassoc (Z2Fun.evalAt k 1) (Z2Fun.evalAt k 1) (DiscreteLine.id k)
    (show DiscreteLine k from (1 : k))
  rw [ha, rslant_shriekCoe_tmul, lslant_shriekCoe_tmul, ha, rslant_shriekCoe_tmul] at h
  have hΔ : ∀ f : Z2Fun k, Z2Fun.comul k f = shriekCoe (Z2Fun k) (Z2Fun k) (Z2Fun.comulAlg k f) :=
    fun f => rfl
  rw [hΔ, rslant_shriekCoe] at h
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have e0 : Z2Fun.nonGroupLike k 0 = 1 := rfl
  have e1 : Z2Fun.nonGroupLike k 1 = 2 := if_neg h10
  simp only [Z2Fun.comulAlg, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply, Z2Fun.evalAt_apply,
    DiscreteLine.id_apply, Z2Fun.delta_apply, e0, e1, h10, if_true, if_false, smul_eq_mul] at h
  have key : (1 : k) * (1 * (0 * 0 + 1 * 1) + 2 * (1 * 0 + 0 * 1)) = (2 * 1) * 2 := h
  apply h3
  linear_combination -key

end ConstantZ2
