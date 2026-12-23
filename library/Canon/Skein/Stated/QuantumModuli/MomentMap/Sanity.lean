import Canon.Skein.Stated.QuantumModuli.MomentMap

noncomputable section

open Set unitInterval CategoryTheory
open scoped Manifold MatrixGroups TensorProduct

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {𝓝' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']

variable {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)} {k : Type*} [Field k]

namespace Kauffman

variable {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)} {R : Type*}
  [CommRing R] {ω : Rˣ} {M : ArcMarkedSurface 𝓝' F'} [FiniteDimensional ℝ E']
  [IsManifold 𝓝' ((⊤ : ℕ∞) : WithTop ℕ∞) F'] [SecondCountableTopology F']
  [Fact (Module.finrank ℝ E' = 2)]
  {oM : ManifoldOrientation (𝓝'.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1)}

/-- The edges of the model land on the boundary component `∂ ∋ v_a` of `Σ` (the collar). -/
theorem QuantumMomentMapAt.edge_mem_connectedComponentIn {k : ℕ} {a : S.Edge}
    (μ : QuantumMomentMapAt S o R ω M oM k a) (m : M.Edge) (t : I) :
    μ.emb.toFun (M.edge m t) ∈ connectedComponentIn (𝓝.boundary F) (S.basepoint a) := by
  rw [← μ.collar m]
  refine ⟨M.edge m t, (isPreconnected_range (M.edge m).continuous).subset_connectedComponentIn
    ⟨½, rfl⟩ ?_ ⟨t, rfl⟩, rfl⟩
  rintro _ ⟨u, rfl⟩
  exact M.edge_mem m u

/-- For `M = D₁` (`k = 2`) the two edges of `D₁` go to two distinct edges `a' ≠ a''` of `Σ`. -/
theorem QuantumMomentMapAt.exists_target_ne {a : S.Edge}
    (μ : QuantumMomentMapAt S o R ω M oM 2 a) :
    ∃ m m' : M.Edge, μ.emb.target m ≠ μ.emb.target m' := by
  obtain ⟨m, m', hm, -⟩ := Nat.card_eq_two_iff.1 μ.model.1
  exact ⟨m, m', μ.target_injective.ne hm⟩

/-- `µ_q(x₁ ⊗ ⋯ ⊗ x_n) = µ_q^1(x₁) ⋯ µ_q^n(x_n)`, in this order. -/
theorem quantumMomentMap_tprod {k n : ℕ} {a : Fin n → S.Edge}
    (μ : ∀ j, QuantumMomentMapAt S o R ω M oM k (a j))
    (hinj : Function.Injective fun j => connectedComponentIn (𝓝.boundary F) (S.basepoint (a j)))
    (hsurj : ∀ b, ∃ j, S.basepoint b ∈ connectedComponentIn (𝓝.boundary F) (S.basepoint (a j)))
    (x : Fin n → StatedSkeinAlgebra M oM R ω) :
    quantumMomentMap μ hinj hsurj (PiTensorProduct.tprod R x) =
      (List.ofFn fun j => (μ j).toAlgHom (x j)).prod := by
  simp only [quantumMomentMap, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    AlgHom.toLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]

/-- `µ_q` is unital. -/
theorem quantumMomentMap_one {k n : ℕ} {a : Fin n → S.Edge}
    (μ : ∀ j, QuantumMomentMapAt S o R ω M oM k (a j))
    (hinj : Function.Injective fun j => connectedComponentIn (𝓝.boundary F) (S.basepoint (a j)))
    (hsurj : ∀ b, ∃ j, S.basepoint b ∈ connectedComponentIn (𝓝.boundary F) (S.basepoint (a j))) :
    quantumMomentMap μ hinj hsurj 1 = 1 := by
  rw [PiTensorProduct.one_def, quantumMomentMap_tprod]
  simp only [Pi.one_apply, map_one, List.ofFn_const, List.prod_replicate, one_pow]

/-- With no marked boundary component (`n = 0`, so `A = ∅`) `µ_q` is the unit `R → S_A(Σ)`. -/
theorem quantumMomentMap_zero {k : ℕ} {a : Fin 0 → S.Edge}
    (μ : ∀ j, QuantumMomentMapAt S o R ω M oM k (a j))
    (hinj : Function.Injective fun j => connectedComponentIn (𝓝.boundary F) (S.basepoint (a j)))
    (hsurj : ∀ b, ∃ j, S.basepoint b ∈ connectedComponentIn (𝓝.boundary F) (S.basepoint (a j)))
    (x : Fin 0 → StatedSkeinAlgebra M oM R ω) :
    quantumMomentMap μ hinj hsurj (PiTensorProduct.tprod R x) = 1 := by
  rw [quantumMomentMap_tprod]
  simp only [List.ofFn_zero, List.prod_nil]

variable {G FH FD : Type*} [TopologicalSpace G] [ChartedSpace H G] [TopologicalSpace FH]
  [ChartedSpace H FH] [TopologicalSpace FD] [ChartedSpace H FD] {ι : Type*} {g n : ℕ}
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) G] [SecondCountableTopology G]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) FH] [SecondCountableTopology FH]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) FD] [SecondCountableTopology FD]
  {S₀ : ArcMarkedSurface 𝓝 G} {o₀ : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (G × Icc (-1 : ℝ) 1)}
  {p : ι → S₀.Edge × S₀.Edge} {π : C(G, F')} {H₁ : ArcMarkedSurface 𝓝 FH}
  {oH : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (FH × Icc (-1 : ℝ) 1)} {D₁ : ArcMarkedSurface 𝓝 FD}
  {oD : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (FD × Icc (-1 : ℝ) 1)}

/-- A local moment map lives on a nonempty surface: its edge `a` has points in `F`. So `o` is an
orientation of a nonempty `F × [-1,1]`, and no degenerate (empty) instance exists. -/
theorem QuantumMomentMapAt.nonempty_surface {k : ℕ} {a : S.Edge}
    (_μ : QuantumMomentMapAt S o R ω M oM k a) : Nonempty F :=
  ⟨S.edge a 0⟩

end Kauffman

namespace Kauffman.MomentMapSanity

/-- The model space of the square has dimension 2. -/
instance fact_finrank_square :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by rw [Module.finrank_prod, finrank_euclideanSpace_fin]⟩

/-- The square `I × I` with its left (`false`, `t ↦ (0, t)`) and right (`true`, `t ↦ (1, t)`)
sides as edges. -/
def squareTwoEdges : ArcMarkedSurface ((𝓡∂ 1).prod (𝓡∂ 1)) (I × I) where
  Edge := Bool
  edge b := ⟨fun t => (cond b 1 0, t), by fun_prop⟩
  injective := by
    rintro ⟨b, s⟩ ⟨c, t⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    cases b <;> cases c <;> simp_all
  edge_mem b t := by
    rw [ModelWithCorners.boundary_prod]
    refine Or.inr ⟨?_, trivial⟩
    rw [boundary_Icc]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  finrank_eq := by simp
  compactSpace := inferInstance
  t2Space := inferInstance

/-- Both edges of the square lie on its one boundary circle: the left side, the top and the right
side are joined inside `∂(I × I)`. -/
theorem squareTwoEdges_sameComponent :
    squareTwoEdges.basepoint true ∈ connectedComponentIn
      (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (I × I)) (squareTwoEdges.basepoint false) := by
  have hL : _root_.IsPreconnected (({0} : Set I) ×ˢ (univ : Set I)) :=
    isPreconnected_singleton.prod isPreconnected_univ
  have hT : _root_.IsPreconnected ((univ : Set I) ×ˢ ({1} : Set I)) :=
    isPreconnected_univ.prod isPreconnected_singleton
  have hR : _root_.IsPreconnected (({1} : Set I) ×ˢ (univ : Set I)) :=
    isPreconnected_singleton.prod isPreconnected_univ
  have hLT := _root_.IsPreconnected.union ((0 : I), (1 : I)) (by simp) (by simp) hL hT
  have hall := _root_.IsPreconnected.union ((1 : I), (1 : I)) (by simp) (by simp) hLT hR
  have h0 : squareTwoEdges.basepoint false ∈ (({0} : Set I) ×ˢ (univ : Set I) ∪
      (univ : Set I) ×ˢ ({1} : Set I)) ∪ ({1} : Set I) ×ˢ (univ : Set I) :=
    Or.inl (Or.inl ⟨rfl, trivial⟩)
  have h1 : squareTwoEdges.basepoint true ∈ (({0} : Set I) ×ˢ (univ : Set I) ∪
      (univ : Set I) ×ˢ ({1} : Set I)) ∪ ({1} : Set I) ×ˢ (univ : Set I) :=
    Or.inr ⟨rfl, trivial⟩
  refine hall.subset_connectedComponentIn h0 ?_ h1
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  rintro ⟨x, y⟩ ((⟨hx, -⟩ | ⟨-, hy⟩) | ⟨hx, -⟩)
  · exact Or.inr ⟨Or.inl hx, trivial⟩
  · exact Or.inl ⟨trivial, Or.inr hy⟩
  · exact Or.inr ⟨Or.inr hx, trivial⟩

end Kauffman.MomentMapSanity

namespace Kauffman

variable {R : Type*} [CommRing R] {ω : Rˣ} {M : ArcMarkedSurface 𝓝' F'} [FiniteDimensional ℝ E']
  [IsManifold 𝓝' ((⊤ : ℕ∞) : WithTop ℕ∞) F'] [SecondCountableTopology F']
  [Fact (Module.finrank ℝ E' = 2)]
  {oM : ManifoldOrientation (𝓝'.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1)}

/-- Two distinct edges `a ≠ b` on one boundary component shut out every local moment map `µ_q^1`
at `a` (Theorem 8.1's hypothesis fails). -/
theorem QuantumMomentMapAt.isEmpty_of_sameComponent {a b : S.Edge} (hab : a ≠ b)
    (hb : S.basepoint b ∈ connectedComponentIn (𝓝.boundary F) (S.basepoint a)) :
    IsEmpty (QuantumMomentMapAt S o R ω M oM 1 a) := by
  refine ⟨fun μ => hab ?_⟩
  have hsub := (Nat.card_eq_one_iff_unique.1 (μ.regime a)).1
  exact congrArg Subtype.val (@Subsingleton.elim _ hsub
    ⟨a, mem_connectedComponentIn (S.edge_mem a _)⟩ ⟨b, hb⟩)

/-- Conditional; builds no inhabitant (CO-31): on a surface with one edge per marked boundary
component (the regime), whose edge `b ≠ a` forgotten is `m₁`, the forgetful embedding at `a`
with the morphism it induces is a local moment map. -/
theorem QuantumMomentMapAt.nonempty_forget_of_edgesPerComponent (a b : S.Edge) (hab : a ≠ b)
    (hreg : S.EdgesPerComponent 1) (hM : (S.forget {b}).IsPuncturedPolygon 1 1)
    (f : StatedSkeinAlgebra (S.forget {b}) o R ω →ₐ[R] StatedSkeinAlgebra S o R ω)
    (hf : ∀ (L : (S.forget {b}).StatedTangle) (L' : S.StatedTangle),
      L'.ribbon = (fun x => ((S.forgetEmbedding {b} o).toFun x.1, x.2)) '' L.ribbon →
      (∀ y v, L'.HasState y v ↔
        ∃ x, L.HasState x v ∧ ((S.forgetEmbedding {b} o).toFun x.1, x.2) = y) →
      f (StatedSkeinAlgebra.of (S.forget {b}) o R ω L) = StatedSkeinAlgebra.of S o R ω L') :
    Nonempty (QuantumMomentMapAt S o R ω (S.forget {b}) o 1 a) := by
  have ha : a ∉ ({b} : Set S.Edge) := hab
  have : Subsingleton (S.forget {b}).Edge := (Nat.card_eq_one_iff_unique.1 hM.1).1
  let emb := S.forgetEmbedding ({b} : Set S.Edge) o
  refine ⟨⟨Or.inl rfl, hreg, hM, emb, Subtype.val_injective, fun m => ?_, f, hf⟩⟩
  rw [Subsingleton.elim m ⟨a, ha⟩]
  exact Set.image_id _

/-- With `k = 1` the regime makes `j ↦ a j` a bijection onto the edges of `Σ`: one factor `µ_q^j`
per edge, KK's indexing by boundary punctures. For `n = 0`, `hsurj` leaves `Σ` without edges. -/
theorem quantumMomentMap_index_bijective {n : ℕ} {a : Fin n → S.Edge}
    (μ : ∀ j, QuantumMomentMapAt S o R ω M oM 1 (a j))
    (hinj : Function.Injective fun j => connectedComponentIn (𝓝.boundary F) (S.basepoint (a j)))
    (hsurj : ∀ b, ∃ j, S.basepoint b ∈ connectedComponentIn (𝓝.boundary F) (S.basepoint (a j))) :
    Function.Bijective a := by
  refine ⟨fun i j h => hinj (congrArg (fun e => connectedComponentIn (𝓝.boundary F)
    (S.basepoint e)) h), fun b => ?_⟩
  obtain ⟨j, hj⟩ := hsurj b
  have hsub := (Nat.card_eq_one_iff_unique.1 ((μ j).regime (a j))).1
  exact ⟨j, congrArg Subtype.val (@Subsingleton.elim _ hsub
    ⟨a j, mem_connectedComponentIn (S.edge_mem (a j) _)⟩ ⟨b, hj⟩)⟩

/-- The two-edge square is outside the regime for `k = 1`: its one boundary circle holds both
edges. -/
theorem not_edgesPerComponent_one : ¬ MomentMapSanity.squareTwoEdges.EdgesPerComponent 1 := by
  intro h
  have hsub := (Nat.card_eq_one_iff_unique.1 (h false)).1
  exact Bool.false_ne_true (congrArg Subtype.val (@Subsingleton.elim _ hsub
    ⟨false, mem_connectedComponentIn (MomentMapSanity.squareTwoEdges.edge_mem false _)⟩
    ⟨true, MomentMapSanity.squareTwoEdges_sameComponent⟩))

/-- No local moment map `µ_q^1` lives on the square with two edges on its one boundary circle, at
either edge, whatever the orientation, the model and its orientation. -/
theorem QuantumMomentMapAt.isEmpty_squareTwoEdges
    (o : ManifoldOrientation (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) ((I × I) × Icc (-1 : ℝ) 1))
    (a : Bool) : IsEmpty (QuantumMomentMapAt MomentMapSanity.squareTwoEdges o R ω M oM 1 a) := by
  have h := MomentMapSanity.squareTwoEdges_sameComponent
  cases a
  · exact QuantumMomentMapAt.isEmpty_of_sameComponent Bool.false_ne_true h
  · refine QuantumMomentMapAt.isEmpty_of_sameComponent Bool.false_ne_true.symm ?_
    rw [← connectedComponentIn_eq h]
    exact mem_connectedComponentIn (MomentMapSanity.squareTwoEdges.edge_mem false _)

end Kauffman

