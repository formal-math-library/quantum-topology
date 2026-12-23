import Canon.Other.Proofs.TQFT.FiniteGauge.CochainPullback
import Canon.Other.Proofs.TQFT.FiniteGauge.Prism

/-!
# The classical action of Dijkgraaf–Witten theory on cycles

The value on a cycle of the pullback of a group cocycle along a bundle depends neither on the
labelling used for the pullback nor on the representative of a homology class of cycles or of a
cohomology class of cocycles, and it is the same for isomorphic bundles.
-/

noncomputable section

open CategoryTheory

namespace Canon.FiniteGauge

variable {G : Type} [Group G] {n : ℕ}

theorem edgeLabels_comp_succAbove_zero (x : Fin (n + 2) → G) :
    edgeLabels (x ∘ (0 : Fin (n + 2)).succAbove) = fun k ↦ edgeLabels x k.succ := rfl

theorem edgeLabels_comp_succAbove_succ (x : Fin (n + 2) → G) (j : Fin (n + 1)) :
    edgeLabels (x ∘ j.succ.succAbove) = Fin.contractNth j (· * ·) (edgeLabels x) := by
  funext k
  rcases lt_trichotomy (k : ℕ) (j : ℕ) with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h]
    simp only [edgeLabels, Function.comp_apply]
    rw [Fin.succAbove_of_castSucc_lt, Fin.succAbove_of_castSucc_lt]
    · rfl
    all_goals simp [Fin.lt_def]
    all_goals omega
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h]
    simp only [edgeLabels, Function.comp_apply]
    rw [Fin.succAbove_of_castSucc_lt, Fin.succAbove_of_le_castSucc]
    · simp [mul_assoc]
    all_goals simp [Fin.lt_def, Fin.le_def]
    all_goals omega
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h]
    simp only [edgeLabels, Function.comp_apply]
    rw [Fin.succAbove_of_le_castSucc, Fin.succAbove_of_le_castSucc]
    · rfl
    all_goals simp [Fin.le_def]
    all_goals omega

/-- The homogeneous form of a cochain turns the group differential into the omission sum. -/
theorem tupleCoboundary_edgeLabels (f : CircleCochain G n) (x : Fin (n + 2) → G) :
    tupleCoboundary (fun y ↦ f (edgeLabels y)) x =
      inhomogeneousCochains.d (circleCoefficients G) n f (edgeLabels x) := by
  rw [inhomogeneousCochains.d_hom_apply, tupleCoboundary, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, edgeLabels_comp_succAbove_zero, Fin.val_succ,
    edgeLabels_comp_succAbove_succ]
  congr 1

theorem IsCircleCocycle.tupleCoboundary_eq_zero {f : CircleCochain G n} (hf : IsCircleCocycle f) :
    tupleCoboundary (fun y ↦ f (edgeLabels y)) = 0 := by
  funext x
  rw [tupleCoboundary_edgeLabels, hf]
  rfl

namespace PrincipalBundle

variable {X : Type} [TopologicalSpace X] (P : PrincipalBundle G X)

/-- The labels of the vertices of a lift of a simplex. -/
def vertexLabels (ψ : P.TotalSpace → G) (σ : SingularSimplex X n) : Fin (n + 1) → G :=
  fun i ↦ ψ (P.lift σ (simplexVertex i))

theorem pullbackCochain_def (f : CircleCochain G n) (ψ : P.TotalSpace → G)
    (σ : SingularSimplex X n) :
    P.pullbackCochain f ψ σ = f (edgeLabels (P.vertexLabels ψ σ)) :=
  rfl

theorem face_vertex (τ : SingularSimplex X (n + 1)) (j : Fin (n + 2)) (i : Fin (n + 1)) :
    τ.face j (simplexVertex i) = τ (simplexVertex (j.succAbove i)) := by
  simp [SingularSimplex.face, simplexVertex]

/-- The vertex labels of a face are those of the simplex up to one right factor, which is common
to all labellings. -/
theorem exists_vertexLabels_face (σ : SingularSimplex X (n + 1)) (j : Fin (n + 2)) :
    ∃ g : G, ∀ ψ, P.IsLabelling ψ →
      P.vertexLabels ψ σ ∘ j.succAbove = fun i ↦ P.vertexLabels ψ (σ.face j) i * g := by
  obtain ⟨g, hg⟩ := P.exists_smul_lift (σ := σ.face j) (τ := (P.lift σ).face j)
    fun t ↦ P.proj_lift σ _
  refine ⟨g.unop, fun ψ hψ ↦ funext fun i ↦ ?_⟩
  have := hg (simplexVertex i)
  rw [face_vertex] at this
  simp only [vertexLabels, Function.comp_apply]
  rw [this, ← MulOpposite.op_unop g]
  exact hψ _ _

/-- The cochain homotopy between the pullbacks along two labellings. -/
def labellingPrism (f : CircleCochain G (n + 1)) (ψ ψ' : P.TotalSpace → G)
    (σ : SingularSimplex X n) : Additive Circle :=
  prismSum (fun y ↦ f (edgeLabels y)) (P.vertexLabels ψ σ) (P.vertexLabels ψ' σ)

theorem prismSum_edgeLabels_mul_right (f : CircleCochain G (n + 1)) (a b : Fin (n + 1) → G)
    (g : G) :
    prismSum (fun y ↦ f (edgeLabels y)) (fun i ↦ a i * g) (fun i ↦ b i * g) =
      prismSum (fun y ↦ f (edgeLabels y)) a b := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : prismVertices (fun i ↦ a i * g) (fun i ↦ b i * g) i =
      fun j ↦ prismVertices a b i j * g := by
    funext j
    simp only [prismVertices]
    split_ifs <;> rfl
  simp only [this, edgeLabels_mul_right]

/-- Changing the labelling changes the pullback of a cocycle by the coboundary of the prism. -/
theorem pullbackEval_sub {f : CircleCochain G (n + 1)} (hf : IsCircleCocycle f)
    {ψ ψ' : P.TotalSpace → G} (hψ : P.IsLabelling ψ) (hψ' : P.IsLabelling ψ')
    (c : singularChains X (n + 1)) :
    P.pullbackEval f ψ' c - P.pullbackEval f ψ c =
      evalChain (P.labellingPrism f ψ ψ') (singularBoundary X n c) := by
  have key : P.pullbackEval f ψ' - P.pullbackEval f ψ =
      (evalChain (P.labellingPrism f ψ ψ')).comp (singularBoundary X n) := by
    refine singularChains_addHom_ext fun σ ↦ ?_
    have h := prismSum_tupleCoboundary (fun y ↦ f (edgeLabels y))
      (P.vertexLabels ψ σ) (P.vertexLabels ψ' σ)
    rw [hf.tupleCoboundary_eq_zero] at h
    simp only [prismSum, Pi.zero_apply, smul_zero, Finset.sum_const_zero] at h
    simp only [pullbackEval, AddMonoidHom.sub_apply, evalChain_toChain, AddMonoidHom.comp_apply,
      singularBoundary_toChain, map_sum, map_zsmul, pullbackCochain_def]
    refine (sub_eq_zero.mp h.symm).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    obtain ⟨g, hg⟩ := P.exists_vertexLabels_face σ j
    congr 1
    have := prismSum_edgeLabels_mul_right f (P.vertexLabels ψ (σ.face j))
      (P.vertexLabels ψ' (σ.face j)) g
    rw [← hg ψ hψ, ← hg ψ' hψ'] at this
    exact this
  simpa using DFunLike.congr_fun key c

/-- On a cycle the pullback of a cocycle does not depend on the labelling. -/
theorem pullbackEval_eq_of_cycle {f : CircleCochain G n} (hf : IsCircleCocycle f)
    {ψ ψ' : P.TotalSpace → G} (hψ : P.IsLabelling ψ) (hψ' : P.IsLabelling ψ')
    {c : singularChains X n} (hc : IsSingularCycle c) :
    P.pullbackEval f ψ' c = P.pullbackEval f ψ c := by
  cases n with
  | zero =>
    have : P.pullbackCochain f ψ' = P.pullbackCochain f ψ := by
      funext σ
      simp only [pullbackCochain]
      congr 1
      exact Subsingleton.elim _ _
    simp [pullbackEval, this]
  | succ n =>
    have := P.pullbackEval_sub hf hψ hψ' c
    rw [isSingularCycle_succ.mp hc, map_zero] at this
    exact sub_eq_zero.mp this

/-- Pullback commutes with the differentials. -/
theorem pullbackEval_boundary (f : CircleCochain G n) {ψ : P.TotalSpace → G}
    (hψ : P.IsLabelling ψ) (b : singularChains X (n + 1)) :
    P.pullbackEval f ψ (singularBoundary X n b) =
      P.pullbackEval (inhomogeneousCochains.d (circleCoefficients G) n f) ψ b := by
  have key : (P.pullbackEval f ψ).comp (singularBoundary X n) =
      P.pullbackEval (inhomogeneousCochains.d (circleCoefficients G) n f) ψ := by
    refine singularChains_addHom_ext fun σ ↦ ?_
    simp only [pullbackEval, AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum,
      map_zsmul, evalChain_toChain, pullbackCochain_def]
    rw [← tupleCoboundary_edgeLabels, tupleCoboundary]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨g, hg⟩ := P.exists_vertexLabels_face σ j
    rw [hg ψ hψ, edgeLabels_mul_right]
  exact DFunLike.congr_fun key b

/-- An isomorphism transports labellings and pullbacks. -/
theorem pullbackEval_iso {Q : PrincipalBundle G X} (φ : P.Iso Q) (f : CircleCochain G n)
    {ψ : Q.TotalSpace → G} (hψ : Q.IsLabelling ψ) :
    P.IsLabelling (ψ ∘ φ) ∧ P.pullbackEval f (ψ ∘ φ) = Q.pullbackEval f ψ := by
  refine ⟨fun g p ↦ ?_, congrArg evalChain (funext fun σ ↦ ?_)⟩
  · simp only [Function.comp_apply, φ.map_smul, hψ g]
  · rw [Q.pullbackCochain_eq f hψ (σ := σ)
      (τ := ⟨φ ∘ P.lift σ, φ.toHomeomorph.continuous.comp (P.lift σ).continuous⟩)
      fun t ↦ (φ.proj_apply _).trans (P.proj_lift σ t)]
    rfl

end PrincipalBundle

variable {X : Type} [TopologicalSpace X]

/-- The value of the pullback of a cocycle on a cycle, computed with some labelling. -/
def PrincipalBundle.cycleValue (P : PrincipalBundle G X) (f : CircleCochain G n)
    (c : singularChains X n) : Additive Circle :=
  P.pullbackEval f P.exists_isLabelling.choose c

theorem PrincipalBundle.cycleValue_eq (P : PrincipalBundle G X) {f : CircleCochain G n}
    (hf : IsCircleCocycle f) {c : singularChains X n} (hc : IsSingularCycle c)
    {ψ : P.TotalSpace → G} (hψ : P.IsLabelling ψ) :
    P.cycleValue f c = P.pullbackEval f ψ c :=
  (P.pullbackEval_eq_of_cycle hf hψ P.exists_isLabelling.choose_spec hc)

theorem PrincipalBundle.cycleValue_congr {P Q : PrincipalBundle G X} (φ : P.Iso Q)
    {f : CircleCochain G n} (hf : IsCircleCocycle f) {c : singularChains X n}
    (hc : IsSingularCycle c) : P.cycleValue f c = Q.cycleValue f c := by
  obtain ⟨ψ, hψ⟩ := Q.exists_isLabelling
  obtain ⟨h, e⟩ := P.pullbackEval_iso φ f hψ
  rw [P.cycleValue_eq hf hc h, Q.cycleValue_eq hf hc hψ, e]

theorem PrincipalBundle.cycleValue_add_boundary (P : PrincipalBundle G X) {f : CircleCochain G n}
    (hf : IsCircleCocycle f) {c : singularChains X n} (hc : IsSingularCycle c)
    (b : singularChains X (n + 1)) :
    P.cycleValue f (c + singularBoundary X n b) = P.cycleValue f c := by
  obtain ⟨ψ, hψ⟩ := P.exists_isLabelling
  have hcb : IsSingularCycle (c + singularBoundary X n b) := by
    rw [IsSingularCycle, map_add, hc, isSingularCycle_boundary b, add_zero]
  rw [P.cycleValue_eq hf hcb hψ, P.cycleValue_eq hf hc hψ, map_add,
    P.pullbackEval_boundary f hψ, hf]
  have h0 : P.pullbackEval (0 : CircleCochain G (n + 1)) ψ = 0 :=
    singularChains_addHom_ext fun σ ↦ by simp [PrincipalBundle.pullbackEval,
      PrincipalBundle.pullbackCochain]
  rw [h0, AddMonoidHom.zero_apply, add_zero]

/-- A cocycle as a function of tuples. -/
def cocycleFun (x : groupCohomology.cocycles (circleCoefficients G) n) : CircleCochain G n :=
  groupCohomology.iCocycles (circleCoefficients G) n x

theorem isCircleCocycle_cocycleFun (x : groupCohomology.cocycles (circleCoefficients G) n) :
    IsCircleCocycle (cocycleFun x) := by
  rw [IsCircleCocycle, cocycleFun, ← groupCohomology.inhomogeneousCochains.d_def]
  exact ConcreteCategory.congr_hom
    ((groupCohomology.inhomogeneousCochains (circleCoefficients G)).iCycles_d n (n + 1)) x

end Canon.FiniteGauge

end
