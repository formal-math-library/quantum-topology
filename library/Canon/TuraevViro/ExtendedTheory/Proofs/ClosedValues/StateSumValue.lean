/-
The state sum of a triangulated closed cobordism.
-/
import Canon.Lemmas.BordismPresentation.Generation.Translation.Surjective
import Canon.Lemmas.DefectTQFT.TuraevViro.SphericalFusion
import Canon.Lemmas.TuraevViro.Extended.Composition.StateMaps
import Canon.StateSum.SingularManifoldInvariant
import Canon.TuraevViro.Extended.TriangulatedBordism
import Canon.TuraevViro.ExtendedTheory.Proofs.ClosedValues.OrientedTriangulation

/-!
# The state sum of a triangulated closed cobordism

A cobordism between empty surfaces is a closed 3-manifold.  The state sum of a triangulation of
it is multiplication by the state sum invariant of an oriented triangulation of the opposite
orientation, as the positive tetrahedra of the model are the negatively ordered ones.

## Main results

* `ShortProofs.TVClosedValues.map_eq_invariant_smul_id`: between surfaces without vertices the map
  of a complex is its invariant times the identity.
* `ShortProofs.TVClosedValues.exists_isSingularManifoldInvariant_value`: the value of a triangulated
  closed cobordism is the invariant of an oriented triangulation of a closed 3-manifold
  diffeomorphic to it with the opposite orientation.
-/

open CategoryTheory MonoidalCategory TensorCat TuraevViro BordismB TriangulationB
open PreAbstractSimplicialComplex Set Manifold
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace ShortProofs.TVClosedValues

section Scalar

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- The labels of the representatives are a set of representatives of the simple objects. -/
theorem existsUnique_label (X : C) (hX : IsSimpleObject k X) :
    ∃! a : {X : C // IsSimpleObject k X},
      a ∈ Set.range (label k (C := C)) ∧ Nonempty (X ≅ (a : C)) := by
  obtain ⟨s, ⟨e⟩⟩ := SimpleClass.exists_nonempty_iso_out X
    ((isSimpleObject_iff_simple_of_isSemisimple k X).1 hX)
  refine ⟨label k s, ⟨⟨s, rfl⟩, ⟨e⟩⟩, ?_⟩
  rintro _ ⟨⟨t, rfl⟩, ⟨e'⟩⟩
  exact congrArg _ (SimpleClass.eq_of_nonempty_out_iso ⟨e'.symm ≪≫ e⟩)

/-- On a surface without vertices the vector of the empty state undoes its coordinate. -/
theorem stateInsert_comp_stateExtract {n : ℕ} (hn : n = 0)
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : Fin 0 → Fin n}
    (S : DiscClosure K P v) (Y : Fin 0 → Center C) (l : K.OrdEdge → SimpleClass C)
    (σ : ∀ t : K.OrdTriangle, DiscClosure.State k l t) :
    S.stateInsert k Y l σ ∘ₗ S.stateExtract k Y l σ = LinearMap.id := by
  classical
  subst hn
  have : IsEmpty K.OrdEdge := ⟨fun e => e.1.1.elim0⟩
  have : IsEmpty K.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  have hins : S.labelledInsert k Y l σ (PiTensorProduct.tprod k fun j => j.elim0) =
      PiTensorProduct.tprod k fun f => isEmptyElim f :=
    (PiTensorProduct.tmulEquivDep_apply k _ _ _).trans
      (congrArg _ (funext fun f => isEmptyElim f))
  refine @DirectSum.linearMap_ext _ _ _ _ _ _ (fun a b => Classical.propDecidable _) _ _ _ _ _
    fun l' => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  obtain rfl : l' = l := Subsingleton.elim _ _
  obtain rfl : a = fun f => isEmptyElim f := funext fun f => isEmptyElim f
  show S.stateInsert k Y l' σ (S.stateExtract k Y l' σ (S.include_ k Y l'
    (PiTensorProduct.tprod k _))) = S.include_ k Y l' (PiTensorProduct.tprod k _)
  rw [← hins]
  show (S.stateInsert k Y l' σ ∘ₗ S.stateExtract k Y l' σ ∘ₗ S.stateInsert k Y l' σ)
    (PiTensorProduct.tprod k fun j => j.elim0) = _
  rw [S.stateExtract_comp_stateInsert_self k Y l' σ σ, if_pos rfl, LinearMap.comp_id]
  rfl

/-- Between surfaces without vertices the map of a closed complex is multiplication by the
invariant of the complex with the orderings outside `Q` as positive ones. -/
theorem map_eq_invariant_smul_id {n m : ℕ} (hn : n = 0)
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : Fin 0 → Fin n}
    (S : DiscClosure K P v) {L : PreAbstractSimplicialComplex (Fin m)}
    {Q O : Set (Fin 4 → Fin m)} (W : RelativeComplex S S L Q) (hL : L.IsSingularManifold)
    (hO : L.IsOrientation O)
    (hQO : ∀ v : Fin 4 → Fin m, Function.Injective v → Finset.univ.image v ∈ L.faces →
      (v ∈ O ↔ v ∉ Q))
    (Y : Fin 0 → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    W.map k Y r D =
      StateSum.invariant k (Set.range (label k (C := C))) L O • LinearMap.id := by
  classical
  subst hn
  have : IsEmpty K.OrdEdge := ⟨fun e => e.1.1.elim0⟩
  have : IsEmpty K.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite L.OrdTriangle := Subtype.finite
  let : Fintype (L.OrdEdge → SimpleClass C) := Fintype.ofFinite _
  let : ∀ ℓ : L.OrdEdge → SimpleClass C, Fintype (∀ t, DiscClosure.State k ℓ t) := fun ℓ =>
    Fintype.ofFinite _
  let l : K.OrdEdge → SimpleClass C := isEmptyElim
  let σ : ∀ t : K.OrdTriangle, DiscClosure.State k l t := isEmptyElim
  -- the term of every state is the identity
  have hterm : ∀ x : RelativeComplex.LabelledState k C L, W.stateTerm k Y x = LinearMap.id := by
    intro x
    have hs : x.1 ∘ W.sourceEdge = l := Subsingleton.elim _ _
    have ht : x.1 ∘ W.targetEdge = l := Subsingleton.elim _ _
    refine Eq.trans ?_ (stateInsert_comp_stateExtract k rfl S Y l σ)
    rw [RelativeComplex.stateTerm,
      S.stateExtract_congr k Y (σ := σ) (τ := W.sourceState k x) hs.symm fun t => isEmptyElim t,
      S.stateInsert_congr k Y (σ := W.targetState k x) (τ := σ) ht fun t => isEmptyElim t]
    simp only [LinearMap.comp_assoc]
    congr 1
    simp only [← LinearMap.comp_assoc, discTransport_comp, discTransport_refl, LinearMap.id_comp]
  -- all cells are inner
  have hx : ∀ x : Fin m, x ∉ Set.range W.source ∧ x ∉ Set.range W.target := fun x =>
    ⟨fun ⟨y, _⟩ => y.elim0, fun ⟨y, _⟩ => y.elim0⟩
  have he : ∀ e : L.OrdEdge, e ∉ Set.range W.sourceEdge ∧ e ∉ Set.range W.targetEdge := fun e =>
    ⟨fun ⟨y, _⟩ => isEmptyElim y, fun ⟨y, _⟩ => isEmptyElim y⟩
  rw [W.map_eq_sum k Y r D]
  simp only [hterm]
  rw [← Finset.sum_smul]
  congr 1
  have hinj : Function.Injective (label k (C := C)) := fun a b h =>
    SimpleClass.eq_of_nonempty_out_iso
      ⟨eqToIso (show a.out = b.out from congrArg (fun x => (x.1 : C)) h)⟩
  have hv : L.vertices.ncard = m := by
    rw [show L.vertices = Set.univ from Set.eq_univ_of_forall W.singleton_mem]
    simp
  rw [StateSum.invariant, if_pos ⟨hL, hO, existsUnique_label k⟩, hv,
    IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass]
  let e : SimpleClass C ≃ Set.range (label k (C := C)) := Equiv.ofInjective _ hinj
  rw [← finsum_comp_equiv (Equiv.piCongrRight fun _ : L.OrdEdge => e), finsum_eq_sum_of_fintype,
    Finset.mul_sum]
  refine ((Finset.sum_congr (Finset.ext fun x => by simp) fun _ _ => rfl).trans
    (Fintype.sum_sigma _)).trans (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [StateSum.simplicialInvariant, dif_pos ⟨IsOrdered.isVertexOrder, hL, hO⟩,
    StateSum.Model.contraction]
  simp only [RelativeComplex.stateWeight, RelativeComplex.cellWeight, RelativeComplex.cellFactor,
    (hx _).1, (hx _).2, (he _).1, (he _).2, and_self, or_self, if_false]
  rw [← Finset.mul_sum, finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← finsum_eq_sum_of_fintype, mul_assoc,
    mul_comm (∏ᶠ _, PivotalCategoryB.scalarDim k _)]
  refine congrArg₂ _ rfl (congrArg₂ _ (finsum_congr fun s => ?_) ?_)
  · refine finprod_congr fun σ => ?_
    have hσ : σ.toFun ∈ O ↔ σ.toFun ∈ Qᶜ :=
      hQO _ σ.toFun_injective (by rw [σ.image_toFun]; exact σ.verts_mem)
    simp only [StateSum.Model.tetrahedronWeight]
    by_cases h : σ.toFun ∈ O
    · rw [if_pos (hσ.1 h), if_pos h]
      rfl
    · rw [if_neg (mt hσ.2 h), if_neg h]
      rfl
  · exact finprod_congr fun d => (StateSum.sphericalTrace_id k _).symm

end Scalar

section Closed

variable {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty N.carrier]
  {S S' : BordismB M N} [IsEmpty S.carrier] [IsEmpty S'.carrier]

omit [IsEmpty M.carrier] in
/-- Nothing is collapsed in a cobordism over an empty outgoing end. -/
def collapsedHomeomorph (W : TwoBordism S S') : W.Collapsed ≃ₜ W.carrier where
  toFun := Quot.lift id fun _ _ h => isEmptyElim h.choose_spec.choose_spec.choose
  invFun := Quot.mk _
  left_inv := fun q => Quot.inductionOn q fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quot_mk

/-- A cobordism between empty surfaces has no boundary. -/
theorem boundary_eq_empty (W : TwoBordism S S') :
    ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary W.carrier = ∅ := by
  have := isEmpty_cylinder_carrier M
  have := isEmpty_cylinder_carrier N
  rw [W.boundary_eq]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ((⟨p, -⟩ | ⟨p, -⟩) | (⟨p, -⟩ | ⟨p, -⟩)) <;> exact isEmptyElim p.2

/-- A map which preserves orientation from a space of positive dimension is differentiable. -/
theorem mdifferentiableAt_of_preservesAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X'] [ChartedSpace H' X']
    [IsManifold I' 1 X'] {o : Manifold.Orientation I X} {o' : Manifold.Orientation I' X'}
    {f : X → X'} {x : X} (h : o.PreservesAt o' f x) : MDifferentiableAt I I' f x := by
  by_contra hnd
  obtain ⟨A, hA, -⟩ := h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact hv (A.injective ((hA v).trans ((DFunLike.congr_fun
    (mfderiv_zero_of_not_mdifferentiableAt hnd) v).trans (map_zero A).symm)))

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **The value of a closed cobordism.**  The state sum of a triangulated connected cobordism
between empty surfaces is multiplication by the state sum invariant of an oriented triangulation
of an oriented closed 3-manifold over the half-space diffeomorphic to it with the opposite
orientation. -/
theorem exists_isSingularManifoldInvariant_value {E : BordismB (ClosedOrientedManifold.empty 1) N}
    [IsEmpty E.carrier] {p : Fin 0 → N.carrier} {T : SurfaceTriangulation false E p}
    {W : TwoBordism E E} [ConnectedSpace W.carrier] (K : CobordismTriangulation W T T)
    (Y : Fin 0 → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD : D.1 ≠ 0) :
    ∃ (X : BordismB (BordismPresentation.Generation.toSurface E)
        (BordismPresentation.Generation.toSurface E))
      (Φ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), 𝓡∂ (1 + 1 + 1)⟯ X.carrier)
      (_ : BoundarylessManifold (𝓡∂ 3) X.carrier) (U : TriangulationB X.carrier)
      (oU : U.Orientation 3) (z : k),
      W.orientation.Preserves X.orientation Φ ∧
      Manifold.IsFundamentalCycle (-X.orientation) oU.singularChain ∧
      StateSum.IsSingularManifoldInvariant k C U.complex.toPreAbstractSimplicialComplex
        oU.positiveOrderings z ∧
      K.value k Y r D = z • T.closure.projector k Y ⟨r.1, r.2.1⟩ := by
  classical
  obtain ⟨X, Φ, hΦ, -, -⟩ := BordismPresentation.Generation.exists_bordism_diffeomorph W
  have hb : BoundarylessManifold (𝓡∂ 3) X.carrier := by
    refine ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 ?_
    rw [← Φ.image_boundary (by simp), boundary_eq_empty, Set.image_empty]
  have hconn : ConnectedSpace X.carrier :=
    Φ.toHomeomorph.surjective.connectedSpace Φ.continuous
  let φ : W.Collapsed ≃ₜ X.carrier := (collapsedHomeomorph W).trans Φ.toHomeomorph
  let U : TriangulationB X.carrier := K.triangulation.mapHomeomorph φ
  have hpos : ∀ s ∈ {s : Fin (3 + 1) → Fin K.triangulation.numVertices |
      K.triangulation.IsPositiveOrderingOver
        (orientBy false W.orientation) (Quot.mk W.SameSegment) s},
      U.IsPositiveOrdering (d := 3) X.orientation s := by
    intro s (h : K.triangulation.IsPositiveOrderingOver (d := 3) W.orientation (Quot.mk _) s)
    obtain ⟨hs, hf, F, hF, hpres⟩ := h
    refine ⟨hs, hf, Φ ∘ F, fun t => ?_, fun t => ?_⟩
    · show Φ (F t) = φ (K.triangulation.toHomeomorph _)
      rw [← hF t]
      rfl
    · exact Manifold.Orientation.PreservesAt.comp (hΦ (F t)) (hpres t)
        (Φ.mdifferentiable (by simp) _) (mdifferentiableAt_of_preservesAt (hpres t))
  obtain ⟨oU, hfund, hiff⟩ := exists_orientation_neg_isFundamentalCycle U X.orientation
    K.relative.isOrientation hpos
  have hsm := isSingularManifold_of_boundaryless U
  have hO := oU.isOrientation_positiveOrderings hsm
  have hd : IsAdditiveSpherical.categoryDim k C ≠ 0 := by
    rw [IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass]
    exact fun h => hD (pow_eq_zero_iff two_ne_zero |>.1 (D.2.trans h))
  have : IsSphericalFusion k C := { ‹IsFusion k C›, ‹IsSpherical C› with }
  refine ⟨X, Φ, hb, U, oU, _, hΦ, hfund, ⟨inferInstance,
    IsSphericalFusion.isFiniteSemisimpleSpherical k, hd, hsm, hO,
    Set.range (label k (C := C)), existsUnique_label k, rfl⟩, ?_⟩
  have hn : T.triangulation.numVertices = 0 := by
    by_contra h
    exact IsEmpty.false (T.triangulation.toHomeomorph ⟨_,
      T.triangulation.complex.map_mem_realization _ (T.triangulation.singleton_mem
        ⟨0, Nat.pos_of_ne_zero h⟩) (fun _ => Finset.mem_singleton_self _)
        (stdSimplex.barycenter (𝕜 := ℝ) (X := Fin 1))⟩)
  rw [CobordismTriangulation.value,
    map_eq_invariant_smul_id k hn T.closure K.relative hsm hO hiff Y r D, LinearMap.comp_smul,
    LinearMap.comp_id]

end Closed

end ShortProofs.TVClosedValues

end
