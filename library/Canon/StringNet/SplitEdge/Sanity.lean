import Canon.FusionTheory.LevinWen.Witnesses.EdgeSpace
import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.DualBases
import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.Fibonacci
import Canon.Lemmas.FurtherNotions.LevinWen.Energies
import Canon.Lemmas.FurtherNotions.LevinWen.GroupFrame
import Canon.Lemmas.FurtherNotions.LevinWen.LoopMatrix
import Canon.Lemmas.FurtherNotions.LevinWen.StateSpace
import Canon.Lemmas.FurtherNotions.LevinWen.Toric
import Canon.Lemmas.TensorCat.VecG.UnitarySpherical
import Canon.Lemmas.StringNet.SplitEdgeGround
import Canon.StringNet.SplitEdge.Witnesses.CopiedLabels

/-!
# Tests for the Levin–Wen Hamiltonian

For every unitary fusion category:

* The amplitudes of a loop are the matrices of commuting orthogonal projections, which are the
  plaquette operators of string nets. They do not depend on the dual bases by which the loop is
  merged into the links, and their absolute values on a circle are known.
* The Hamiltonian is a sum of commuting local projections. Its states of energy zero are the string
  nets of the closed surface, and it is the Hamiltonian on the state space of the dual cell
  decomposition.
* On the sphere there is one ground state, with whole and with split links.
* The model with split links is a part of that with whole links on the graph with a vertex in the
  middle of every link. It does not matter from which half the spin there takes its label.
* Copying the label of every link to its halves carries, up to phases, the Hamiltonian with whole
  links to that with split links.
* The energies are known for a circle, for unstable spins and for links with the unit object.

The examples are the Fibonacci category and the group of order two, which gives the toric code and
the Hamiltonian `FusionTheory.levinWenHamiltonian` of the fusion theory of that group.
-/

namespace StringNet

namespace SplitEdgeSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB FurtherNotions.LevinWen
  Supplements.LevinWen
open scoped Classical

/-- An orthonormal basis of every space of morphisms from the unit. -/
abbrev Frame (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] : Type _ :=
  {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) // ∀ W, IsOrthonormalFamily (B W)}

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} (B : Frame C)

/-! ### The loop around a plaquette -/

variable (C Γ o first) in
/-- A label for every link and a frame vector of the space of every vertex. -/
abbrev Labelling : Type _ :=
  Σ l : E → SimpleClass C, ∀ v, Fin (Module.finrank ℂ
    (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v))

/-- The matrix of the amplitudes of a loop around the plaquette `p`. -/
noncomputable def loopMatrix (p : F) : Matrix (Labelling C Γ o first) (Labelling C Γ o first) ℂ :=
  Matrix.of fun q' q =>
    if h : (∀ e, ¬ PlaquetteHasLink Γ p e → q'.1 e = q.1 e) ∧
        ∀ v, ¬ PlaquetteHasVertex Γ p v → (q'.2 v : ℕ) = q.2 v then
      loopAmplitude Γ o first p q.1 q'.1 h.1 (fun v => B.1 _ (q.2 v)) fun v => B.1 _ (q'.2 v)
    else 0

/-- The string net of a labelling, weighted by the roots of the dimensions. -/
noncomputable def net (q : Labelling C Γ o first) :
    space ℂ C Γ.dual o fun v => Γ.flip (first.1 v) :=
  (∏ e, (Real.sqrt (PivotalCategoryB.scalarDim ℂ (q.1 e).out).re : ℂ)) •
    mk ℂ Γ.dual o _ (fun e => (q.1 e).out) fun v => B.1 _ (q.2 v)

/-- The amplitude is homogeneous in the vectors at the vertices before the loop is merged, and
conjugate homogeneous in those after it. -/
theorem loopAmplitude_smul (p : F) {l l' : E → SimpleClass C}
    (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e)
    (ψ : ∀ v : {v // PlaquetteHasVertex Γ p v},
      𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v.1)
    (χ : ∀ v : {v // PlaquetteHasVertex Γ p v},
      𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l' e).out) v.1)
    (a b : {v // PlaquetteHasVertex Γ p v} → ℂ) :
    loopAmplitude Γ o first p l l' hl (fun v => a v • ψ v) (fun v => b v • χ v) =
      (∏ v, a v * star (b v)) * loopAmplitude Γ o first p l l' hl ψ χ := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  have := IsFusion.simple_unit ℂ C
  have hs : ∀ {A : C} {s} {v : {v // PlaquetteHasVertex Γ p v}},
      daggerInner (loopedVertex Γ o first p A l l' hl s v.1 (a v • ψ v)) (b v • χ v) =
        a v * star (b v) * daggerInner (loopedVertex Γ o first p A l l' hl s v.1 (ψ v)) (χ v) := by
    intro A s v
    have h : loopedVertex Γ o first p A l l' hl s v.1 (a v • ψ v) =
        a v • loopedVertex Γ o first p A l l' hl s v.1 (ψ v) :=
      (congrArg (· ≫ _) (cornerVertex_smul o _ _ _ _ _ (a v) (ψ v))).trans
        (Linear.smul_comp _ _ _ _ _ _)
    rw [h, daggerInner_smul_left, daggerInner_smul_right, mul_assoc]
    rfl
  simp only [loopAmplitude, hs, finsum_eq_sum_of_fintype, Finset.prod_mul_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  ring

section

variable [Fintype (SimpleClass C)]

private theorem loopMatrix_eq (p : F) : loopMatrix (Γ := Γ) (o := o) (first := first) B p =
    LinearMap.toMatrix (indexBasis B) (indexBasis B) (plaquette ℂ Γ.dual o _ p) :=
  Matrix.ext fun q' q => (toMatrix_plaquette B p q q').symm

/-- In every unitary fusion category the amplitudes are the matrix elements of an orthogonal
projection. -/
theorem isStarProjection_loopMatrix (p : F) :
    IsStarProjection (loopMatrix (Γ := Γ) (o := o) (first := first) B p) := by
  rw [loopMatrix_eq]
  exact isStarProjection_toMatrix_plaquette B p

/-- These projections commute. -/
theorem commute_loopMatrix (p p' : F) :
    Commute (loopMatrix (Γ := Γ) (o := o) (first := first) B p) (loopMatrix B p') := by
  rw [loopMatrix_eq, loopMatrix_eq]
  exact (commute_plaquette ℂ Γ.dual o _ p p').map (LinearMap.toMatrixAlgEquiv (indexBasis B))

/-- They are the plaquette operators of string nets, in the basis of nets. -/
theorem exists_basis_net : ∃ b : Module.Basis (Labelling C Γ o first) ℂ
      (space ℂ C Γ.dual o fun v => Γ.flip (first.1 v)),
    (∀ q, b q = net B q) ∧
      ∀ p : F, LinearMap.toMatrix b b (plaquette ℂ Γ.dual o _ p) = loopMatrix B p :=
  ⟨indexBasis B, indexBasis_eq B, fun p => (loopMatrix_eq B p).symm⟩

end

/-- Dual bases, for a loop of every colour, by which it is merged into the links around `p`. -/
structure MergeBases (o : Orientation Γ.dual) (p : F) (l l' : E → SimpleClass C) where
  /-- the number of members -/
  size : SimpleClass C → {e // PlaquetteHasLink Γ p e} → ℕ
  /-- the morphisms that merge the loop into a link -/
  merge i e (m : Fin (size i e)) :
    loopColour o (loopAt p i.out) (fun e => (l e).out) e.1 ⟶ (l' e.1).out
  /-- the morphisms that split it off again -/
  split i e (m : Fin (size i e)) :
    (l' e.1).out ⟶ loopColour o (loopAt p i.out) (fun e => (l e).out) e.1
  /-- they are dual for the trace pairing -/
  isDualPair i e : TensorNetwork.IsDualPair (StateSum.tracePairing (StateSum.scalarTraceForm ℂ)
    (loopColour o (loopAt p i.out) (fun e => (l e).out) e.1) (l' e.1).out) (merge i e) (split i e)

/-- The amplitude of the loop, merged into the links by the dual bases `b`. -/
noncomputable def MergeBases.amplitude {p : F} {l l' : E → SimpleClass C}
    (b : MergeBases o p l l') (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e)
    (ψ : ∀ v : {v // PlaquetteHasVertex Γ p v},
      𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v.1)
    (χ : ∀ v : {v // PlaquetteHasVertex Γ p v},
      𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l' e).out) v.1) : ℂ :=
  (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out ^ 2)⁻¹ *
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out *
      ((∏ e ∈ Finset.univ.filter (PlaquetteHasLink Γ p),
          (Real.sqrt (PivotalCategoryB.scalarDim ℂ (l e).out).re : ℂ) *
            (Real.sqrt (PivotalCategoryB.scalarDim ℂ (l' e).out).re : ℂ)) *
        ∑ m : ∀ e, Fin (b.size i e), FurtherTheory.StringNet.mergedPairing i.out hl ψ χ
          (fun e => b.merge i e (m e)) fun e => b.split i e (m e))

/-- The amplitude does not depend on the dual bases of the trace pairing by which the loop is merged
into the links. -/
theorem loopAmplitude_eq_amplitude (p : F) {l l' : E → SimpleClass C} (b : MergeBases o p l l')
    (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e) :
    loopAmplitude Γ o first p l l' hl = b.amplitude hl := by
  funext ψ χ
  unfold loopAmplitude
  refine congrArg _ (finsum_congr fun i => congrArg _ (congrArg _ ?_))
  exact FurtherTheory.StringNet.sum_prod_loopedVertex_eq i.out hl ψ χ _ _ (b.isDualPair i)

/-- On a circle in the sphere the amplitude from the label `i` to the label `j` has the absolute
value `d_i d_j / D`. -/
theorem norm_loopMatrix_circle {o : Orientation loopSphere.dual}
    {first : {a : Fin 1 → Fin 2 // ∀ v, loopSphere.vert (a v) = v}} (p : Fin 2)
    (q q' : Labelling C loopSphere o first) : ‖loopMatrix B p q' q‖ =
      (PivotalCategoryB.scalarDim ℂ (q.1 0).out).re *
        (PivotalCategoryB.scalarDim ℂ (q'.1 0).out).re /
        ∑ᶠ i : SimpleClass C, (PivotalCategoryB.scalarDim ℂ i.out).re ^ 2 := by
  have hv : ∀ p v, PlaquetteHasVertex loopSphere p v := by
    unfold PlaquetteHasVertex
    decide
  have he : ∀ p e, PlaquetteHasLink loopSphere p e := by
    unfold PlaquetteHasLink
    decide
  rw [loopMatrix, Matrix.of_apply, dif_pos ⟨fun e h => (h (he p e)).elim, fun v h =>
    (h (hv p v)).elim⟩]
  exact norm_loopAmplitude_circle B p q.1 q'.1 _ (fun v => q.2 v.1) fun v => q'.2 v.1

/-! ### Whole links -/

variable [Fintype F]

/-- The site is the vertex `v` or a link that ends there. -/
def IsAt (Γ : CombinatorialMapB D V E F) (v : V) : E ⊕ V → Prop
  | Sum.inl e => ∃ h, Γ.vert h = v ∧ Γ.edge h = e
  | Sum.inr w => w = v

/-- The sites at a vertex, and those at the corners of a plaquette. -/
noncomputable def region (Γ : CombinatorialMapB D V E F) : V ⊕ F → Finset (E ⊕ V)
  | Sum.inl v => Finset.univ.filter (IsAt Γ v)
  | Sum.inr p => Finset.univ.filter fun s => ∃ h, Γ.face h = p ∧ IsAt Γ (Γ.vert h) s

/-- The Hamiltonian is a sum of commuting projections, each for a vertex or a plaquette, that act
only on the sites there. -/
theorem exists_isCommutingLocalProjectors :
    ∃ P : V ⊕ F → EuclideanSpace ℂ (∀ s, SplitEdgeSite C Γ o first false s) →L[ℂ] _,
      Quantum.IsCommutingLocalProjectors (region Γ) P ∧
        latticeHamiltonian Γ o first B = ∑ i, P i := by
  refine ⟨_, isCommutingLocalProjectors_term B (region Γ) fun i t => ?_,
    (congrArg _ (hamiltonianMatrix_eq B)).trans (map_sum _ _ _)⟩
  have h : ∀ v, FurtherNotions.LevinWen.IsAt Γ v t ↔ IsAt Γ v t := fun v => by
    rcases t with e | w <;> exact Iff.rfl
  rcases i with v | p
  · exact (Finset.mem_filter_univ _).trans (h v).symm
  · refine (Finset.mem_filter_univ _).trans ⟨fun ⟨d, hd, ht⟩ => ⟨_, ⟨d, hd, rfl⟩, (h _).2 ht⟩, ?_⟩
    rintro ⟨_, ⟨d, hd, rfl⟩, ht⟩
    exact ⟨d, hd, (h _).1 ht⟩

/-- The states of energy zero are the string nets of the closed surface. -/
theorem nonempty_ker_linearEquiv :
    Nonempty (LinearMap.ker (latticeHamiltonian Γ o first B).toLinearMap ≃ₗ[ℂ]
      closedSpace ℂ C Γ.dual o fun v => Γ.flip (first.1 v)) :=
  ⟨LinearEquiv.ofBijective _ (bijective_toClosed_netMap B)⟩

variable (C) in
/-- Square roots of the dimensions of the simple objects. -/
abbrev RootDim : Type _ :=
  {r : SimpleClass C → ℂ // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    r (SimpleClass.unit ℂ C) = 1 ∧ ∀ i, r (SimpleClass.dual ℂ i) = r i}

/-- The tensor product of the morphisms at the vertices of a configuration, or zero if a spin is not
stable. -/
noncomputable def vertexState (c : ∀ s, SplitEdgeSite C Γ o first false s) :
    stateSpace ℂ C Γ.dual o ⟨_, FurtherTheory.StringNet.dual_face_first (first := first)⟩ :=
  if h : ∀ v, IsStable c v then
    labelIncl ℂ C Γ.dual o _ (fun e => (c (Sum.inl e)).down)
      (PiTensorProduct.tprod ℂ fun v => stableVertex B.1 c v (h v))
  else 0

/-- The Hamiltonian is that of the Levin–Wen model on the state space of the dual map,
`StringNet.levinWenHamiltonian`. -/
theorem exists_intertwiner (r : RootDim C) (hr : ∀ i, ∃ x : ℝ, 0 < x ∧ r.1 i = x) :
    ∃ Ψ : EuclideanSpace ℂ (∀ s, SplitEdgeSite C Γ o first false s) →ₗ[ℂ]
        stateSpace ℂ C Γ.dual o _,
      Function.Surjective Ψ ∧ (∀ c, Ψ (EuclideanSpace.single c 1) = vertexState B c) ∧
        ∀ ψ, Ψ (latticeHamiltonian Γ o first B false ψ) =
          levinWenHamiltonian ℂ Γ o _ r FurtherTheory.StringNet.dual_face_first (Ψ ψ) := by
  obtain ⟨Ψ, h₁, h₂, h₃, h₄⟩ := exists_intertwiner_levinWenHamiltonian (o := o) (first := first)
    B r hr
  refine ⟨Ψ, h₁, fun c => ?_, h₄⟩
  unfold vertexState
  split_ifs with h
  · have hl : linkLabel (halfConfig false c) = fun e => (c (Sum.inl e)).down := funext fun e =>
      congrArg (fun e => (c (Sum.inl e)).down) (Function.surjInv_eq Γ.edge_surjective e)
    let W (l : E → SimpleClass C) v :=
      𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v
    have key : ∀ {l l' : E → SimpleClass C} (_ : l = l') {ψ : ∀ v, W l v} {ψ' : ∀ v, W l' v},
        (∀ v, HEq (ψ v) (ψ' v)) → labelIncl ℂ C Γ.dual o _ l (PiTensorProduct.tprod ℂ ψ) =
          labelIncl ℂ C Γ.dual o _ l' (PiTensorProduct.tprod ℂ ψ') := by
      rintro l _ rfl ψ ψ' h
      rw [funext fun v => eq_of_heq (h v)]
    exact (h₂ c (isNet_halfConfig_iff.2 h)).trans (key hl fun v => frame_heq B.1 rfl _ _
      (by rw [hl]))
  · exact h₃ c (mt isNet_halfConfig_iff.1 h)

/-- Spins are local: if all links carry the unit object, a vertex whose spin has another label costs
its own term and those of the plaquettes with a corner there, and every other plaquette has the mean
energy `1 - 1 / D`. -/
theorem hamiltonian_unit (hΓ : ∀ p, ∃ h, Γ.face h = p ∧ Γ.face (Γ.flip h) ≠ p)
    {c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s}
    (hc : ∀ e, (c (Sum.inl e)).down = SimpleClass.unit ℂ C) :
    (latticeHamiltonian Γ o first B false (EuclideanSpace.single c 1)) c =
      ∑ v, (if ∀ h, (c (Sum.inr v)).1 h = SimpleClass.unit ℂ C then 0 else 1) +
        ∑ p, (1 - if ∀ h, Γ.face h = p →
          ∀ h', (c (Sum.inr (Γ.vert h))).1 h' = SimpleClass.unit ℂ C then
            (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out ^ 2)⁻¹ else 0) := by
  have hv : ∀ v, IsStable c v ↔ ∀ h, (c (Sum.inr v)).1 h = SimpleClass.unit ℂ C := fun v =>
    forall_congr' fun h => Eq.congr_right (hc _)
  simp only [← hv]
  exact latticeHamiltonian_unlabelled B hΓ fun _ => hc _

/-- On a circle the label `i` has the mean energy `2 (1 - d_i ^ 2 / D)` if the spin is stable. -/
theorem hamiltonian_circle {o : Orientation loopSphere.dual}
    {first : {a : Fin 1 → Fin 2 // ∀ v, loopSphere.vert (a v) = v}}
    {c : ∀ s : Fin 1 ⊕ Fin 1, SplitEdgeSite C loopSphere o first false s}
    (hc : ∀ h, (c (Sum.inr 0)).1 h = (c (Sum.inl 0)).down) :
    (latticeHamiltonian loopSphere o first B false (EuclideanSpace.single c 1)) c =
      (2 * (1 - (PivotalCategoryB.scalarDim ℂ (c (Sum.inl 0)).down.out).re ^ 2 /
        ∑ᶠ i : SimpleClass C, (PivotalCategoryB.scalarDim ℂ i.out).re ^ 2) : ℝ) :=
  latticeHamiltonian_circle B fun h => (hc h).trans
    (congrArg (fun e => (c (Sum.inl e)).down) (Subsingleton.elim _ _))

/-! ### Split links -/

/-- On the sphere there is one ground state up to a scalar, and its energy is zero. -/
theorem finrank_groundSpace (hΓ : Γ.HasGenus 0) {split : Bool}
    [Fintype (∀ s, SplitEdgeSite C Γ o first split s)] :
    Module.finrank ℂ (Quantum.groundSpace (latticeHamiltonian Γ o first B split)) = 1 ∧
      ∀ ψ ∈ Quantum.groundSpace (latticeHamiltonian Γ o first B split),
        latticeHamiltonian Γ o first B split ψ = 0 := by
  obtain ⟨ψ, h0, hψ, h⟩ :=
    exists_groundSpace_latticeHamiltonian_eq_span (o := o) (first := first) B hΓ (split := split)
  rw [h]
  refine ⟨finrank_span_singleton h0, fun φ hφ => ?_⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hφ
  rw [map_smul, hψ, smul_zero]

/-- With split links the model is that with whole links on the graph with a vertex in the middle of
every link, for the configurations whose spins there have the label of a half. -/
theorem exists_linearIsometry :
    ∃ I : EuclideanSpace ℂ (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) →ₗᵢ[ℂ]
        EuclideanSpace ℂ (∀ s : D ⊕ (V ⊕ E), SplitEdgeSite C (halved Γ) (halvedOrientation o)
          (halvedFirst o first) false s),
      (∀ c, I (EuclideanSpace.single c 1) = EuclideanSpace.single (halvedConfig c) 1) ∧
        ∀ ψ, latticeHamiltonian (halved Γ) (halvedOrientation o) (halvedFirst o first) B false
          (I ψ) = I (latticeHamiltonian Γ o first B true ψ) :=
  exists_linearIsometry_halved B

/-- Where the halves of every link agree, the Hamiltonian with split links is that with whole links:
copying the labels, with a phase for every configuration, carries the one to the other. -/
theorem exists_linearIsometry_whole :
    ∃ J : EuclideanSpace ℂ (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) →ₗᵢ[ℂ]
        EuclideanSpace ℂ (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s),
      (∀ c, ∃ u : ℂ, ‖u‖ = 1 ∧
        J (EuclideanSpace.single c 1) = EuclideanSpace.single (halfConfig false c) u) ∧
      ∀ ψ, latticeHamiltonian Γ o first B true (J ψ) =
        J (latticeHamiltonian Γ o first B false ψ) :=
  exists_linearIsometry_halfConfig B

/-- If at a corner of every plaquette the spin has another label than its leg or the halves of the
leg differ, the energy is the number of links whose halves differ, of vertices whose spin has
another label, and of plaquettes. -/
theorem hamiltonian_unstable {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s}
    (hc : ∀ p, ∃ h, Γ.face h = p ∧ ((c (Sum.inr (Γ.vert h))).1 ⟨h, rfl⟩ ≠ (c (Sum.inl h)).down ∨
      (c (Sum.inl (Γ.flip h))).down ≠ (c (Sum.inl h)).down)) :
    latticeHamiltonian Γ o first B true (EuclideanSpace.single c 1) =
      (Nat.card {e // ∃ h, Γ.edge h = e ∧ (c (Sum.inl (Γ.flip h))).down ≠ (c (Sum.inl h)).down} +
        Nat.card {v // ∃ h, (c (Sum.inr v)).1 h ≠ (c (Sum.inl h.1)).down} +
          Nat.card F : ℂ) • EuclideanSpace.single c 1 := by
  have hs : ∀ {α : Type} [Fintype α] {P Q : α → Prop}, (∀ a, ¬ P a ↔ Q a) →
      ∑ a, (if P a then 0 else 1 : ℂ) = Nat.card {a // Q a} := fun {α _ P Q} h => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_congr rfl fun a _ =>
      (ite_not (P a) (1 : ℂ) 0).symm, Finset.sum_boole]
    simp only [h]
  obtain ⟨I, hI, h⟩ := exists_linearIsometry_halved (o := o) (first := first) B
  refine I.injective ?_
  rw [← h, hI, latticeHamiltonian_of_not_isStable B fun p => ?_, map_smul, hI, Fintype.sum_sum_type,
    hs fun v => (not_congr isStable_halvedConfig_inl).trans not_forall,
    hs fun e => (not_congr isStable_halvedConfig_inr).trans
      (not_forall.trans (exists_congr fun h => Classical.not_imp)),
    Nat.card_eq_fintype_card (α := F), add_comm (Nat.card _ : ℂ)]
  obtain ⟨h, hp, hh | hh⟩ := hc p
  · exact ⟨Sum.inl h, hp, fun hs => hh (isStable_halvedConfig_inl.1 hs ⟨h, rfl⟩)⟩
  · exact ⟨Sum.inr (Γ.flip h), (congrArg Γ.face (Γ.flip_flip h)).trans hp, fun hs =>
      hh (isStable_halvedConfig_inr.1 hs h (Γ.edge_flip_eq h).symm)⟩

end General

/-! ### Examples -/

section Fibonacci

open FSymbol.Fibonacci
attribute [local instance] FSymbol.Fibonacci.Fib.isFusion

/-- In the Fibonacci category the golden anyon on a circle has the mean energy `2 / (1 + φ ^ 2)`. -/
theorem fibonacci_circle :
    ∃ (_ : RigidCategory (Fib complexDatum)) (_ : PivotalCategoryB (Fib complexDatum))
      (_ : MonoidalPreadditive (Fib complexDatum)) (_ : MonoidalLinear ℂ (Fib complexDatum))
      (_ : IsUnitarySphericalFusion (Fib complexDatum)) (τ : SimpleClass (Fib complexDatum)),
      τ ≠ SimpleClass.unit ℂ _ ∧ ∀ {o first} (B : Frame (Fib complexDatum))
        (c : ∀ s : Fin 1 ⊕ Fin 1, SplitEdgeSite _ loopSphere o first false s),
        (c (Sum.inl 0)).down = τ → (∀ h, (c (Sum.inr 0)).1 h = τ) →
          (latticeHamiltonian loopSphere o first B false (EuclideanSpace.single c 1)) c =
            (2 / (1 + Real.goldenRatio ^ 2) : ℝ) := by
  have hpre : MonoidalPreadditive (Fib complexDatum) := Fib.monoidalPreadditiveB complexDatum
  have hlin : MonoidalLinear ℂ (Fib complexDatum) := Fib.monoidalLinear complexDatum
  obtain ⟨R, P, hU, τ, hτ, hdim⟩ := FurtherTheory.StringNet.exists_isUnitarySphericalFusion_fib
  refine ⟨R, P, hpre, hlin, hU, τ, hτ, fun B c hc hv =>
    (hamiltonian_circle B fun h => (hv h).trans hc.symm).trans (congrArg _ ?_)⟩
  have hu : {SimpleClass.unit ℂ _, τ} = (Set.univ : Set (SimpleClass (Fib complexDatum))) :=
    Set.eq_univ_of_forall fun i => (em (i = SimpleClass.unit ℂ _)).imp_right fun h => (hdim i h).1
  rw [hc, ← finsum_mem_univ, ← hu, finsum_mem_pair hτ.symm, scalarDim_unit_out, (hdim τ hτ).2,
    Complex.one_re, one_pow, Complex.ofReal_re]
  field_simp
  ring

end Fibonacci

section Toric

open FurtherTheory.StringNet (TrivialVecG)

local instance : IsUnitarySphericalFusion (TrivialVecG ℂ (Multiplicative (ZMod 2))) :=
  VecG.isUnitarySphericalFusion

/-- The configurations of the group of order two on whole links whose spins are stable: the labels
of every spin are those of the links. -/
abbrev StableConfig {D V E F : Type} [Finite D] (Γ : CombinatorialMapB D V E F)
    (o : Orientation Γ.dual) (first : {a : V → D // ∀ v, Γ.vert (a v) = v}) : Type _ :=
  {c : ∀ s : E ⊕ V, SplitEdgeSite (TrivialVecG ℂ (Multiplicative (ZMod 2))) Γ o first false s //
    ∀ v h, (c (Sum.inr v)).1 h = (c (Sum.inl (Γ.edge h.1))).down}

/-- The matrix element of the operator `A` from the basis vector `x` to the basis vector `y`. -/
noncomputable abbrev entry {ι : Type*} [DecidableEq ι]
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (x y : ι) : ℂ :=
  A (EuclideanSpace.single x 1) y

/-- On every graph whose plaquettes run along no link twice, the configurations with stable spins of
the group of order two are qubits on the links that add up to zero around every vertex. In suitable
frames the model is between them the toric code, raised by the number of vertices and plaquettes. -/
theorem exists_toricCode : ∃ B : Frame (TrivialVecG ℂ (Multiplicative (ZMod 2))),
    ∀ {D V E F : Type} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
      {Γ : CombinatorialMapB D V E F} {o first}, (∀ h, Γ.face (Γ.flip h) ≠ Γ.face h) →
      ∃ q : StableConfig Γ o first ≃ {x : E → ZMod 2 // ∀ v, Γ.star v ⬝ᵥ x = 0},
        (∀ c e, (q c).1 e = 0 ↔ (c.1 (Sum.inl e)).down = SimpleClass.unit ℂ _) ∧
        ∀ c c', entry (latticeHamiltonian Γ o first B) c.1 c'.1 =
          entry (LevinWen.ZModTwo.hamiltonian Γ) (q c).1 (q c').1 +
            if c' = c then (Fintype.card V + Fintype.card F : ℂ) else 0 := by
  obtain ⟨B, hB⟩ := exists_groupFrame (Multiplicative (ZMod 2))
  refine ⟨B, fun {D V E F} _ _ _ _ {Γ o first} hp => ?_⟩
  obtain ⟨q, hq⟩ := bijective_qubits (Γ := Γ) (o := o) (first := first)
  refine ⟨q, fun c e => (Eq.congr_left (congrFun (hq c) e)).trans qubits_eq_zero_iff,
    fun c c' => ?_⟩
  obtain ⟨x, hx⟩ := exists_wholeConfig_eq c.1 c.2
  obtain ⟨x', hx'⟩ := exists_wholeConfig_eq c'.1 c'.2
  have h := latticeHamiltonian_toric B hB hp x x'
  rw [hx, hx'] at h
  have hl : ∀ {x : NetIndex _ Γ o first} {c}, wholeConfig x = c.1 →
      qubits x.1 = (q c).1 := fun {x c} h =>
    (congrArg (fun c => qubits fun e => (c (Sum.inl e)).down) h).trans (hq c).symm
  exact h.trans (congrArg₂ _ (congrArg₂ (fun y y' => (LevinWen.ZModTwo.hamiltonian Γ
    (EuclideanSpace.single y 1)) y') (hl hx) (hl hx')) (if_congr Subtype.ext_iff.symm rfl rfl))

/-- On every trivalent graph with a branching whose plaquettes run along no link twice, the model of
the group of order two is between configurations with stable spins that of the fusion theory of the
group, `FusionTheory.levinWenHamiltonian`, raised by the number of vertices and plaquettes. -/
theorem exists_levinWenHamiltonian_zmodTwo :
    ∃ B : Frame (TrivialVecG ℂ (Multiplicative (ZMod 2))),
    ∀ {D V E F : Type} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
      {Γ : CombinatorialMapB D V E F} {o first}, Γ.IsTrivalent →
      ∀ b : {dir : E → D // Γ.IsBranching dir}, (∀ h, Γ.face (Γ.flip h) ≠ Γ.face h) →
      ∃ q : StableConfig Γ o first → ∀ x, FusionTheory.zmodTwo.SiteBasis Γ x,
        Function.Injective q ∧
        (∀ c e, FusionTheory.zmodTwo.dartLabel Γ (q c) (b.1 e) = 0 ↔
          (c.1 (Sum.inl e)).down = SimpleClass.unit ℂ _) ∧
        ∀ c c', entry (latticeHamiltonian Γ o first B) c.1 c'.1 =
          entry (FusionTheory.zmodTwo.levinWenHamiltonian Γ b) (q c) (q c') +
            if c' = c then (Fintype.card V + Fintype.card F : ℂ) else 0 := by
  obtain ⟨B, hB⟩ := exists_toricCode
  refine ⟨B, fun {D V E F} _ _ _ _ {Γ o first} hΓ b hp => ?_⟩
  obtain ⟨q, hq, h⟩ := hB (o := o) (first := first) hp
  refine ⟨fun c => FusionTheory.zmodTwo.edgeConfig Γ b.1 b.2.1 (q c).1, fun c c' hc =>
    q.injective (Subtype.ext (FusionTheory.FullRegister.edgeConfig_injective _ _ _ _ hc)),
    fun c e => ?_, fun c c' => (h c c').trans (congrArg (· + _) ?_)⟩
  · rw [FusionTheory.FullRegister.dartLabel_edgeConfig_dir, hq]
  · have h1 := FusionTheory.EdgeSpace.levinWenHamiltonian_zmodTwo_edgeEquiv hΓ b.2
      (EuclideanSpace.single (q c).1 1)
    rw [FusionTheory.EdgeSpace.edgeEquiv_single] at h1
    exact ((congrArg (fun ψ => ψ.ofLp (FusionTheory.zmodTwo.edgeConfig Γ b.1 b.2.1 (q c').1))
      h1).trans (FusionTheory.EdgeSpace.edgeEquiv_apply _ _ _ _ _ _ _)).symm

end Toric

end SplitEdgeSanity

end StringNet

namespace Supplements.LevinWen.Sanity

/-! ### The spins in the middle of split links -/

universe v u

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB StringNet FurtherNotions.LevinWen
open scoped Classical

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} (B : StringNet.SplitEdgeSanity.Frame C)

private theorem latticeHamiltonian_true_apply
    (c c' : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) :
    (latticeHamiltonian Γ o first B true (EuclideanSpace.single c 1)) c' =
      (latticeHamiltonian (halved Γ) (halvedOrientation o) (halvedFirst o first) B false
        (EuclideanSpace.single (halvedConfig c) 1)) (halvedConfig c') := by
  simp only [latticeHamiltonian, Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.submatrix_apply]

/-- If all halves of links carry the unit object, the mean energy is that of whole links with the
unit object. -/
theorem hamiltonian_unit (hΓ : ∀ p, ∃ h, Γ.face h = p ∧ Γ.face (Γ.flip h) ≠ p)
    {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s}
    (hc : ∀ h, (c (Sum.inl h)).down = SimpleClass.unit ℂ C) :
    (latticeHamiltonian Γ o first B true (EuclideanSpace.single c 1)) c =
      ∑ v, (if ∀ h, (c (Sum.inr v)).1 h = SimpleClass.unit ℂ C then 0 else 1) +
        ∑ p, (1 - if ∀ h, Γ.face h = p →
          ∀ h', (c (Sum.inr (Γ.vert h))).1 h' = SimpleClass.unit ℂ C then
            (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out ^ 2)⁻¹ else 0) := by
  have he : ∀ e, IsStable (halvedConfig c) (Sum.inr e) := fun e =>
    isStable_halvedConfig_inr.2 fun h _ => (hc _).trans (hc _).symm
  have hv : ∀ v, IsStable (halvedConfig c) (Sum.inl v) ↔
      ∀ h, (c (Sum.inr v)).1 h = SimpleClass.unit ℂ C := fun v =>
    isStable_halvedConfig_inl.trans (forall_congr' fun h => Eq.congr_right (hc _))
  have hp : ∀ p, (∀ d, (halved Γ).face d = p → IsStable (halvedConfig c) ((halved Γ).vert d)) ↔
      ∀ h, Γ.face h = p → ∀ h', (c (Sum.inr (Γ.vert h))).1 h' = SimpleClass.unit ℂ C := fun p =>
    ⟨fun H h hp => (hv _).1 (H (Sum.inl h) hp), fun H d => by
      rcases d with h | h
      exacts [fun hp => (hv _).2 (H h hp), fun _ => he _]⟩
  rw [latticeHamiltonian_true_apply, latticeHamiltonian_unlabelled B (fun p =>
    (hΓ p).imp' Sum.inl fun h hh => hh) hc, Fintype.sum_sum_type]
  simp only [hv, he, hp, if_true, Finset.sum_const_zero, add_zero]

/-- A configuration of split links as one of whole links on the graph with a vertex in the middle of
every link. The spin in the middle of the link `e` has the label of the half `r e` on both sides. -/
noncomputable def middleConfig (r : {r : E → D // ∀ e, Γ.edge (r e) = e})
    (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) : ∀ s : D ⊕ (V ⊕ E),
      SplitEdgeSite C (halved Γ) (halvedOrientation o) (halvedFirst o first) false s
  | Sum.inr (Sum.inr e) => ⟨fun _ => (c (Sum.inl (r.1 e))).down,
      Fin.cast (finrank_vertexWord_halved_inr o first e _).symm 0⟩
  | Sum.inl h => halvedConfig c (Sum.inl h)
  | Sum.inr (Sum.inl v) => halvedConfig c (Sum.inr (Sum.inl v))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [DaggerCategory C]
  [IsUnitarySphericalFusion C] [Fintype V] [Fintype E] [Fintype F] in
theorem middleConfig_congr {r r' : {r : E → D // ∀ e, Γ.edge (r e) = e}}
    {c c' : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s} {e : E}
    (h : (c (Sum.inl (r.1 e))).down = (c' (Sum.inl (r'.1 e))).down) :
    middleConfig r c (Sum.inr (Sum.inr e)) = middleConfig r' c' (Sum.inr (Sum.inr e)) :=
  congrArg (fun a => (⟨fun _ => a, Fin.cast (finrank_vertexWord_halved_inr o first e _).symm 0⟩ :
    SplitEdgeSite C (halved Γ) (halvedOrientation o) (halvedFirst o first) false
      (Sum.inr (Sum.inr e)))) h

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [DaggerCategory C]
  [IsUnitarySphericalFusion C] [Fintype V] [Fintype E] [Fintype F] in
theorem isStable_middleConfig_inr {r : {r : E → D // ∀ e, Γ.edge (r e) = e}}
    {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s} {e : E} :
    IsStable (middleConfig r c) (Sum.inr e) ↔
      ∀ h, Γ.edge h = e → (c (Sum.inl h)).down = (c (Sum.inl (r.1 e))).down := by
  refine ⟨fun h k hk => (h ⟨Sum.inr k, congrArg Sum.inr hk⟩).symm, fun h => ?_⟩
  rintro ⟨k | k, hk⟩
  · exact (Sum.inl_ne_inr hk).elim
  · exact (h k (Sum.inr.inj hk)).symm

omit [Fintype F] in
theorem plaquetteEntry_middleConfig {r r' : {r : E → D // ∀ e, Γ.edge (r e) = e}} {p : F}
    {c c' : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s}
    (h : plaquetteEntry B p (middleConfig r c) (middleConfig r c') ≠ 0) :
    plaquetteEntry B p (middleConfig r' c) (middleConfig r' c') =
      plaquetteEntry B p (middleConfig r c) (middleConfig r c') := by
  have hr := locallyRelated_of_ne_zero B h
  have hm : ∀ {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s}
      (_ : ∀ v, PlaquetteHasVertex (halved Γ) p v → IsStable (middleConfig r c) v) t,
        Sees (halved Γ) (Sum.inr p) t → middleConfig r' c t = middleConfig r c t := by
    rintro c hc (h | v | e) ⟨v', hv', ht⟩
    · rfl
    · rfl
    · obtain rfl : Sum.inr e = v' := ht
      exact middleConfig_congr (isStable_middleConfig_inr.1 (hc _ hv') _ (r'.2 e))
  refine plaquetteEntry_congr B (hm fun v hv => (hr.2.2 v hv).1) (hm fun v hv => (hr.2.2 v hv).2) ?_
  rintro (h | v | e)
  · exact Iff.rfl
  · exact Iff.rfl
  · by_cases hv : PlaquetteHasVertex (halved Γ) p (Sum.inr e)
    · have ht : Sees (halved Γ) (Sum.inr p) (Sum.inr (Sum.inr e)) := ⟨_, hv, rfl⟩
      rw [hm (fun v hv => (hr.2.2 v hv).1) _ ht, hm (fun v hv => (hr.2.2 v hv).2) _ ht]
    · have hl : ∀ k, Γ.edge k = e → (c' (Sum.inl k)).down = (c (Sum.inl k)).down := fun k hk =>
        congrArg ULift.down (hr.1 k fun hp => hv (hk ▸
          plaquetteHasVertex_of_plaquetteHasLink (Γ := halved Γ) (Sum.inr k) hp))
      exact iff_of_true (middleConfig_congr (hl _ (r'.2 e))) (middleConfig_congr (hl _ (r.2 e)))

/-- It does not matter from which half the spin in the middle of a link takes its label. -/
theorem hamiltonian_middle (r : {r : E → D // ∀ e, Γ.edge (r e) = e})
    (c c' : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) :
    (latticeHamiltonian Γ o first B true (EuclideanSpace.single c 1)) c' =
      (latticeHamiltonian (halved Γ) (halvedOrientation o) (halvedFirst o first) B false
        (EuclideanSpace.single (middleConfig r c) 1)) (middleConfig r c') := by
  let r₀ : {r : E → D // ∀ e, Γ.edge (r e) = e} := ⟨posDart Γ.dual o, fun e =>
    (posDart_spec Γ.dual o e).2⟩
  have h₀ : halvedConfig (C := C) (o := o) (first := first) = middleConfig r₀ :=
    funext fun c => funext fun s => by rcases s with h | v | e <;> rfl
  have hinj (r : {r : E → D // ∀ e, Γ.edge (r e) = e}) :
      middleConfig r c' = middleConfig r c ↔ c' = c := by
    refine ⟨fun h => halvedConfig_injective (funext fun s => ?_), congrArg _⟩
    rcases s with h' | v | e
    · exact congrFun h (Sum.inl h')
    · exact congrFun h (Sum.inr (Sum.inl v))
    · exact middleConfig_congr (r := r₀) (r' := r₀) (congrArg ULift.down (congrFun h (Sum.inl _)))
  have hs : ∀ x, IsStable (middleConfig r₀ c) x ↔ IsStable (middleConfig r c) x := by
    rintro (v | e)
    · exact Iff.rfl
    · rw [isStable_middleConfig_inr, isStable_middleConfig_inr]
      exact ⟨fun h k hk => (h k hk).trans (h _ (r.2 e)).symm,
        fun h k hk => (h k hk).trans (h _ (r₀.2 e)).symm⟩
  have hp : ∀ p, plaquetteEntry B p (middleConfig r₀ c) (middleConfig r₀ c') =
      plaquetteEntry B p (middleConfig r c) (middleConfig r c') := fun p => by
    by_cases h : plaquetteEntry B p (middleConfig r c) (middleConfig r c') = 0
    · exact (by_contra fun h' => h' ((plaquetteEntry_middleConfig B h').symm.trans h)).trans h.symm
    · exact plaquetteEntry_middleConfig B h
  rw [latticeHamiltonian_true_apply, h₀, latticeHamiltonian_single_apply,
    latticeHamiltonian_single_apply]
  simp only [hinj, hs, hp]

end Supplements.LevinWen.Sanity
