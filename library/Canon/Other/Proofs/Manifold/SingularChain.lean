import Canon.Other.Proofs.Manifold.SingularHomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Integral singular chains and their pairing with cochains

Elementwise access to Mathlib's singular chain complex with integer coefficients: the chain of a
singular simplex, the faces of a simplex, and the additive map on chains extending a function of
simplices. `singularChainComplex X` is by definition the complex whose homology is
`Canon.singularHomology`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial

namespace Canon

variable (X : Type) [TopologicalSpace X]

/-- The singular chain complex of a space with integer coefficients, as Mathlib builds it from the
singular simplicial set. -/
abbrev singularChainComplex : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)

/-- The group of singular `n`-chains. -/
abbrev singularChains (n : ℕ) : ModuleCat.{0} ℤ :=
  (singularChainComplex X).X n

/-- A singular `n`-simplex: a continuous map from the standard simplex. -/
abbrev SingularSimplex (n : ℕ) : Type :=
  C(stdSimplex ℝ (Fin (n + 1)), X)

variable {X} {n : ℕ}

/-- The inclusion of the summand of a simplex into the chains. -/
def SingularSimplex.chainHom (σ : SingularSimplex X n) : ModuleCat.of ℤ ℤ ⟶ singularChains X n :=
  SSet.ιChainComplex (R := ModuleCat.of ℤ ℤ) (X := TopCat.toSSet.obj (TopCat.of X))
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm σ)

/-- A singular simplex as a chain with coefficient one. -/
def SingularSimplex.toChain (σ : SingularSimplex X n) : singularChains X n :=
  σ.chainHom (1 : ℤ)

/-- The `i`-th face: restriction to the face opposite the `i`-th vertex. -/
def SingularSimplex.face (σ : SingularSimplex X (n + 1)) (i : Fin (n + 2)) : SingularSimplex X n :=
  σ.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

variable {A : Type} [AddCommGroup A]

/-- The linear extension to chains of a function of singular simplices. -/
def singularCochainHom (f : SingularSimplex X n → A) : singularChains X n ⟶ ModuleCat.of ℤ A :=
  Sigma.desc fun x ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A
    (f ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌) x)))

theorem chainHom_comp_singularCochainHom (f : SingularSimplex X n → A) (σ : SingularSimplex X n) :
    σ.chainHom ≫ singularCochainHom f = ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A (f σ)) := by
  simp [SingularSimplex.chainHom, singularCochainHom, SSet.ιChainComplex]
  erw [Sigma.ι_desc]
  simp

/-- Evaluation of a cochain, given on simplices, on a chain. -/
def evalChain (f : SingularSimplex X n → A) : singularChains X n →+ A :=
  (singularCochainHom f).hom.toAddMonoidHom

@[simp]
theorem evalChain_toChain (f : SingularSimplex X n → A) (σ : SingularSimplex X n) :
    evalChain f σ.toChain = f σ := by
  change (ConcreteCategory.hom (singularCochainHom f)) σ.toChain = f σ
  rw [SingularSimplex.toChain, ← ConcreteCategory.comp_apply, chainHom_comp_singularCochainHom]
  simp

/-- Additive maps on chains that agree on every simplex are equal. -/
theorem singularChains_addHom_ext {f g : singularChains X n →+ A}
    (h : ∀ σ : SingularSimplex X n, f σ.toChain = g σ.toChain) : f = g := by
  let F : singularChains X n ⟶ ModuleCat.of ℤ A :=
    ModuleCat.ofHom
      { toFun := f, map_add' := map_add f, map_smul' := fun m x ↦ map_intCast_smul f ℤ ℤ m x }
  let F' : singularChains X n ⟶ ModuleCat.of ℤ A :=
    ModuleCat.ofHom
      { toFun := g, map_add' := map_add g, map_smul' := fun m x ↦ map_intCast_smul g ℤ ℤ m x }
  have key : F = F' := by
    refine SSet.chainComplex_hom_ext fun x ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have := h ((TopCat.of X).toSSetObjEquiv _ x)
    simp only [SingularSimplex.toChain, SingularSimplex.chainHom, Equiv.symm_apply_apply] at this
    exact this
  ext c
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) c

variable (X) in
/-- The boundary map from `(n + 1)`-chains to `n`-chains. -/
def singularBoundary (n : ℕ) : singularChains X (n + 1) →+ singularChains X n :=
  ((singularChainComplex X).d (n + 1) n).hom.toAddMonoidHom

theorem singularBoundary_toChain (σ : SingularSimplex X (n + 1)) :
    singularBoundary X n σ.toChain =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (σ.face i).toChain := by
  change (ConcreteCategory.hom ((singularChainComplex X).d (n + 1) n)) σ.toChain = _
  rw [SingularSimplex.toChain, SingularSimplex.chainHom, ← ConcreteCategory.comp_apply]
  erw [SSet.ιChainComplex_d]
  simp
  rfl

theorem singularBoundary_boundary (c : singularChains X (n + 2)) :
    singularBoundary X n (singularBoundary X (n + 1) c) = 0 := by
  exact ConcreteCategory.congr_hom ((singularChainComplex X).d_comp_d (n + 2) (n + 1) n) c

/-- A chain is a cycle when its boundary vanishes; every `0`-chain is one. -/
def IsSingularCycle (c : singularChains X n) : Prop :=
  (singularChainComplex X).d n (n - 1) c = 0

theorem isSingularCycle_succ {c : singularChains X (n + 1)} :
    IsSingularCycle c ↔ singularBoundary X n c = 0 :=
  Iff.rfl

theorem isSingularCycle_zero (c : singularChains X 0) : IsSingularCycle c := by
  simp [IsSingularCycle]

theorem isSingularCycle_boundary (b : singularChains X (n + 1)) :
    IsSingularCycle (singularBoundary X n b) := by
  cases n with
  | zero => exact isSingularCycle_zero _
  | succ n => exact singularBoundary_boundary b

/-- The `i`-th vertex of the standard simplex. -/
def simplexVertex (i : Fin (n + 1)) : stdSimplex ℝ (Fin (n + 1)) :=
  stdSimplex.vertex i

instance : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
  (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ (0 : Fin (n + 1))⟩

instance : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace

end Canon

end
