/-
Tests for the transfer of a covering.
-/
import Canon.Published3.Covering.Transfer
import Canon.Lemmas.Bordism.Lagrangian
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for the transfer of a covering

The lifts of a singular simplex along a covering correspond to the points over one of its points.
So for a covering with `k` sheets the projection of the transfer of a chain is `k` times the chain,
and the transfer is a chain map.  The transfer of cochains is dual to it, commutes with the
coboundary, and is the identity for the identity covering.
-/

namespace Published3.TransferSanity

universe u v

open CategoryTheory Simplicial Opposite AlgebraicTopology

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]

/-- A simplex `τ` is a lift of `σ` when `p (τ t) = σ t` at every point `t` of the standard simplex.
-/
theorem mem_simplexLifts_iff (p : C(E, X)) {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    τ ∈ simplexLifts p σ ↔ ∀ t, p (SingularSimplex.toMap τ t) = SingularSimplex.toMap σ t :=
  ⟨fun h t => congrArg (fun ρ => SingularSimplex.toMap ρ t) h, fun h => SingularSimplex.ext_toMap h⟩

/-- Along a covering, the lifts of a simplex correspond to the points over its value at `t`. -/
theorem bijOn_simplexLifts {p : C(E, X)} (hp : IsCoveringMap p) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    Set.BijOn (fun τ => SingularSimplex.toMap τ t) (simplexLifts p σ)
      (p ⁻¹' {SingularSimplex.toMap σ t}) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  refine ⟨fun τ hτ => (mem_simplexLifts_iff p σ τ).1 hτ t, fun τ hτ τ' hτ' h => ?_, fun e he => ?_⟩
  · refine SingularSimplex.ext_toMap fun s => congrFun (hp.eq_of_comp_eq
      (SingularSimplex.toMap τ).continuous (SingularSimplex.toMap τ').continuous
      (funext fun s => ?_) t h) s
    exact ((mem_simplexLifts_iff p σ τ).1 hτ s).trans ((mem_simplexLifts_iff p σ τ').1 hτ' s).symm
  · obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts (SingularSimplex.toMap σ) t e he
    refine ⟨SingularSimplex.ofMap F, (mem_simplexLifts_iff p σ _).2 fun s => ?_, ?_⟩
    · rw [SingularSimplex.toMap_ofMap]
      exact congrFun hF s
    · simpa only [SingularSimplex.toMap_ofMap] using hF0

/-- Along a covering, the `i`-th faces of the lifts of a simplex are the lifts of its `i`-th face.
-/
theorem bijOn_δ {p : C(E, X)} (hp : IsCoveringMap p) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (i : Fin (n + 2)) :
    Set.BijOn ((TopCat.toSSet.obj (TopCat.of E)).δ i) (simplexLifts p σ)
      (simplexLifts p ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) := by
  let t : stdSimplex ℝ (Fin (n + 1)) := ⟨_, single_mem_stdSimplex ℝ 0⟩
  have h := bijOn_simplexLifts hp ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) t
  have h' := bijOn_simplexLifts hp σ (stdSimplex.map i.succAbove t)
  have hm : Set.MapsTo ((TopCat.toSSet.obj (TopCat.of E)).δ i) (simplexLifts p σ)
      (simplexLifts p ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) := fun τ hτ =>
    (δ_singularSimplexMap n p i τ).symm.trans (congrArg _ hτ)
  refine ⟨hm, fun τ hτ τ' hτ' hδ => h'.injOn hτ hτ' (congrArg (fun ρ => SingularSimplex.toMap ρ t)
    hδ),
    fun ρ hρ => ?_⟩
  obtain ⟨τ, hτ, hτρ⟩ := h'.surjOn (h.mapsTo hρ)
  exact ⟨τ, hτ, h.injOn (hm hτ) hρ hτρ⟩

/-- The lifts of a simplex along a covering with finite fibres are finitely many. -/
theorem finite_simplexLifts {p : C(E, X)} (hp : IsCoveringMap p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : (simplexLifts p σ).Finite :=
  (Set.BijOn.finite_iff_finite (bijOn_simplexLifts hp σ ⟨_, single_mem_stdSimplex ℝ 0⟩)).2 (hf _)

/-- The transfer of a singular simplex is the sum of its lifts. -/
theorem chainTransfer_single {p : C(E, X)} (hp : IsCoveringMap p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    chainTransfer p n (Finsupp.single σ 1) =
      ∑ τ ∈ (finite_simplexLifts hp hf σ).toFinset, Finsupp.single τ 1 := by
  rw [chainTransfer, Finsupp.linearCombination_single, one_smul,
    finsum_mem_eq_finite_toFinset_sum _ (finite_simplexLifts hp hf σ)]

/-- For a covering with `k` sheets, the projection of the transfer of a chain is `k` times the
chain. -/
theorem push_chainTransfer {p : C(E, X)} (hp : IsCoveringMap p) {k : ℕ} (hk : k ≠ 0)
    (hf : ∀ x, (p ⁻¹' {x}).ncard = k) (n : ℕ) (c : singularChain X n) :
    singularChainPush n p (chainTransfer p n c) = (k : ℤ) • c := by
  have hfin : ∀ x, (p ⁻¹' {x}).Finite := fun x => Set.finite_of_ncard_ne_zero (by rwa [hf x])
  refine LinearMap.congr_fun (f := singularChainPush n p ∘ₗ chainTransfer p n)
    (g := (k : ℤ) • LinearMap.id) (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_) c
  change singularChainPush n p (chainTransfer p n (Finsupp.single σ 1)) =
    (k : ℤ) • Finsupp.single σ (1 : ℤ)
  rw [chainTransfer_single hp hfin, map_sum, Finset.sum_congr rfl (g := fun _ => Finsupp.single σ
    1),
    Finset.sum_const, ← Set.ncard_eq_toFinset_card _ (finite_simplexLifts hp hfin σ)]
  · rw [(bijOn_simplexLifts hp σ ⟨_, single_mem_stdSimplex ℝ 0⟩).ncard_eq, hf, natCast_zsmul]
  · intro τ hτ
    rw [singularChainPush, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have h : τ ∈ simplexLifts p σ := (Set.Finite.mem_toFinset _).1 hτ
    exact congrArg (Finsupp.single · 1) h

/-- The transfer of cochains is dual to that of chains: the value of the transfer of `φ` at a chain
`c` is the value of `φ` at the transfer of `c`. -/
theorem linearCombination_chainTransfer {p : C(E, X)} (hp : IsCoveringMap p)
    (hf : ∀ x, (p ⁻¹' {x}).Finite) {A : Type v} [AddCommGroup A] {n : ℕ} (φ : singularCochain E A n)
    (c : singularChain X n) :
    Finsupp.linearCombination ℤ φ (chainTransfer p n c) =
      Finsupp.linearCombination ℤ (cochainTransfer p φ) c := by
  refine LinearMap.congr_fun (f := Finsupp.linearCombination ℤ φ ∘ₗ chainTransfer p n)
    (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_) c
  change Finsupp.linearCombination ℤ φ (chainTransfer p n (Finsupp.single σ 1)) =
    Finsupp.linearCombination ℤ (cochainTransfer p φ) (Finsupp.single σ 1)
  rw [chainTransfer_single hp hf, map_sum, Finsupp.linearCombination_single, one_smul,
    cochainTransfer, finsum_mem_eq_finite_toFinset_sum _ (finite_simplexLifts hp hf σ)]
  exact Finset.sum_congr rfl fun τ _ => by rw [Finsupp.linearCombination_single, one_smul]

/-- The transfer of cochains commutes with the coboundary. -/
theorem coboundary_cochainTransfer {p : C(E, X)} (hp : IsCoveringMap p)
    (hf : ∀ x, (p ⁻¹' {x}).Finite) {A : Type v} [AddCommGroup A] {n : ℕ} (φ : singularCochain E A n)
      :
    singularCoboundary ℤ X A n (cochainTransfer p φ) =
      cochainTransfer p (singularCoboundary ℤ E A n φ) := by
  funext σ
  change ∑ i : Fin (n + 2), ((-1) ^ (i : ℕ) : ℤ) • cochainTransfer p φ
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = ∑ᶠ τ ∈ simplexLifts p σ,
    ∑ i : Fin (n + 2), ((-1) ^ (i : ℕ) : ℤ) • φ ((TopCat.toSSet.obj (TopCat.of E)).δ i τ)
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_simplexLifts hp hf σ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum, ← finsum_mem_eq_finite_toFinset_sum _ (finite_simplexLifts hp hf σ)]
  exact congrArg _ (finsum_mem_eq_of_bijOn _ (bijOn_δ hp σ i) fun _ _ => rfl).symm

/-- The transfer of chains commutes with the boundary. -/
theorem boundary_chainTransfer {p : C(E, X)} (hp : IsCoveringMap p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (n : ℕ) (c : singularChain X (n + 1)) :
    singularChainBoundary E (n + 1) (chainTransfer p (n + 1) c) =
      chainTransfer p n (singularChainBoundary X (n + 1) c) := by
  refine LinearMap.congr_fun (f := singularChainBoundary E (n + 1) ∘ₗ chainTransfer p (n + 1))
    (g := chainTransfer p n ∘ₗ singularChainBoundary X (n + 1))
    (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_) c
  change singularChainBoundary E (n + 1) (chainTransfer p (n + 1) (Finsupp.single σ 1)) =
    chainTransfer p n (singularChainBoundary X (n + 1) (Finsupp.single σ 1))
  simp only [singularChainBoundary, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [chainTransfer_single hp hf, chainTransfer_single hp hf, ← Finsupp.lmapDomain_apply ℤ ℤ,
    map_sum,
    ← finsum_mem_eq_finite_toFinset_sum _ (finite_simplexLifts hp hf _),
    ← finsum_mem_eq_finite_toFinset_sum _ (finite_simplexLifts hp hf _)]
  refine finsum_mem_eq_of_bijOn _ (bijOn_δ hp σ i) fun τ _ => ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-! ### Examples -/

/-- For the identity covering the transfer of chains is the identity. -/
theorem chainTransfer_id (X : Type) [TopologicalSpace X] (n : ℕ) (c : singularChain X n) :
    chainTransfer (ContinuousMap.id X) n c = c := by
  refine LinearMap.congr_fun (g := LinearMap.id) (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_)
    c
  change chainTransfer (ContinuousMap.id X) n (Finsupp.single σ 1) = Finsupp.single σ 1
  rw [chainTransfer, Finsupp.linearCombination_single, one_smul]
  exact finsum_mem_singleton

/-- For the identity covering the transfer of cochains is the identity. -/
theorem cochainTransfer_id (X : Type) [TopologicalSpace X] (n : ℕ) (φ : singularCochain X ℤ n) :
    cochainTransfer (ContinuousMap.id X) φ = φ :=
  funext fun _ => finsum_mem_singleton

/-- The covering of a point by a discrete space `S`, finite or infinite: the value of the transfer
of a cochain `φ` at the point is the sum of the values of `φ` at the points of `S`.  For infinite
`S` this is meant for cochains with finitely many non-zero values, the cochains with compact
support. -/
theorem cochainTransfer_const (S : Type) [TopologicalSpace S] (φ : singularCochain S ℤ 0)
    (σ : (TopCat.toSSet.obj (TopCat.of Unit)) _⦋0⦌) :
    cochainTransfer (ContinuousMap.const S ()) φ σ = ∑ᶠ a : S, φ (SingularSimplex.vertexAt a) := by
  have h : simplexLifts (ContinuousMap.const S ()) σ = Set.univ :=
    Set.eq_univ_of_forall fun τ => (mem_simplexLifts_iff _ σ τ).2 fun _ => rfl
  rw [cochainTransfer, h, finsum_mem_univ]
  exact (finsum_eq_of_bijective _ ⟨SingularSimplex.vertexAt_injective,
    SingularSimplex.exists_vertexAt⟩ fun _ => rfl).symm

/-- A point covered by two points has two lifts: the transfer of the cochain with the value `1` at
every point has the value `2`. -/
theorem cochainTransfer_bool (σ : (TopCat.toSSet.obj (TopCat.of Unit)) _⦋0⦌) :
    cochainTransfer (ContinuousMap.const Bool ()) (fun _ => (1 : ℤ)) σ = 2 := by
  rw [cochainTransfer_const, finsum_eq_sum_of_fintype]
  rfl

end Published3.TransferSanity
