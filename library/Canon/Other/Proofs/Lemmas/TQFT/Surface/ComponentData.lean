import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.Lemmas.Manifold.Pants.Morse
import Canon.Other.Proofs.Lemmas.TQFT.StateSum.Contraction
import Canon.Other.Proofs.Lemmas.TQFT.Surface.EulerChar
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PantsEuler
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PieceOperator
import Canon.Other.Proofs.TQFT.LabelledTensor

/-!
# The components of a surface bordism with their ends and genera

Each component of a bordism of closed one-manifolds has its incoming and outgoing circles and a
genus, read off its Euler characteristic. Gluing merges the components joined by circles of the
middle manifold and adds to the genus the number of those circles less that of the components,
plus one.

## Main definitions

* `Bordism.inComponent`, `Bordism.outComponent`: the component of an end.
* `Bordism.IsComponentGenus W g`: `g` gives the genera of the components.

## Main results

* `Bordism.exists_equiv_cylinder`, `Bordism.isComponentGenus_models`: the elementary bordisms.
* `Bordism.exists_equiv_of_isEquivalent`, `Bordism.exists_equiv_sum`,
  `Bordism.exists_isComponentGenus_comp`: equivalence, disjoint union and gluing.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

variable {X Y Z X' Y' : ClosedOrientedManifold 1} (W : Bordism X Y)

/-- The collared surface model is locally connected. -/
theorem locallyConnectedSpace_collarModel :
    LocallyConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) :=
  have : LocallyPathConnectedSpace {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} :=
    (convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap.isLinear
      0).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (EuclideanHalfSpace 1) :=
    inferInstanceAs (LocallyPathConnectedSpace {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0})
  inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanHalfSpace 1))

instance surfaceLocallyConnectedSpace : LocallyConnectedSpace W.carrier :=
  have := locallyConnectedSpace_collarModel
  ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) W.carrier

instance surfaceFiniteComponents : Finite (ConnectedComponents W.carrier) :=
  finite_connectedComponents W.carrier

/-- The incoming zero section. -/
def inSection : C(X.carrier, W.carrier) :=
  ⟨fun x ↦ W.inCollar (x, 0),
    W.isOpenEmbedding_inCollar.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The outgoing zero section. -/
def outSection : C(Y.carrier, W.carrier) :=
  ⟨fun y ↦ W.outCollar (y, 0),
    W.isOpenEmbedding_outCollar.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The component of the bordism at a component of the incoming end. -/
def inComponent : ConnectedComponents X.carrier → ConnectedComponents W.carrier :=
  W.inSection.continuous.connectedComponentsMap

/-- The component of the bordism at a component of the outgoing end. -/
def outComponent : ConnectedComponents Y.carrier → ConnectedComponents W.carrier :=
  W.outSection.continuous.connectedComponentsMap

/-- The function `g` gives the genus of each component: the Euler characteristic of a component
is two less twice its genus and less the number of its ends. -/
def IsComponentGenus (g : ConnectedComponents W.carrier → ℕ) : Prop :=
  ∀ c, HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier)
    (2 - 2 * (g c : ℤ) - Nat.card {s // W.inComponent s = c} -
      Nat.card {s // W.outComponent s = c})

/-- The genera are unique. -/
theorem IsComponentGenus.unique {g g' : ConnectedComponents W.carrier → ℕ}
    (h : W.IsComponentGenus g) (h' : W.IsComponentGenus g') : g = g' :=
  funext fun c ↦ by
    have := (h c).unique (h' c)
    omega

section Spaces

variable {M : Type} [TopologicalSpace M]

/-- A set of components is clopen. -/
theorem isClopen_components [LocallyConnectedSpace M] (s : Set (ConnectedComponents M)) :
    IsClopen (ConnectedComponents.mk ⁻¹' s : Set M) :=
  have : DiscreteTopology (ConnectedComponents M) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ ↦ isOpen_connectedComponent
  (isClopen_discrete s).preimage ConnectedComponents.continuous_coe

/-- Over finitely many components Euler characteristics add. -/
theorem hasEulerChar_components [LocallyConnectedSpace M] {χ : ConnectedComponents M → ℤ}
    (h : ∀ c, HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {c} : Set M) (χ c))
    (s : Finset (ConnectedComponents M)) :
    HasEulerChar ↥(ConnectedComponents.mk ⁻¹' (s : Set (ConnectedComponents M)) : Set M)
      (∑ c ∈ s, χ c) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have : IsEmpty ↥(ConnectedComponents.mk ⁻¹'
        ((∅ : Finset (ConnectedComponents M)) : Set (ConnectedComponents M)) : Set M) := by
      simp
    simpa using hasEulerChar_of_isEmpty (X := ↥(ConnectedComponents.mk ⁻¹'
        ((∅ : Finset (ConnectedComponents M)) : Set (ConnectedComponents M)) : Set M))
  | @insert c s hc ih =>
    rw [Finset.sum_insert hc, Finset.coe_insert]
    set T := ConnectedComponents.mk ⁻¹' (insert c (s : Set (ConnectedComponents M))) with hT
    have hU : ConnectedComponents.mk ⁻¹' {c} ⊆ T := preimage_mono (by simp)
    have hV : ConnectedComponents.mk ⁻¹' (s : Set (ConnectedComponents M)) ⊆ T :=
      preimage_mono (subset_insert _ _)
    refine HasEulerChar.of_disjoint (X := T) (U := Subtype.val ⁻¹' (ConnectedComponents.mk ⁻¹' {c}))
      (V := Subtype.val ⁻¹' (ConnectedComponents.mk ⁻¹' (s : Set (ConnectedComponents M))))
      ((isClopen_components _).isOpen.preimage continuous_subtype_val)
      ((isClopen_components _).isOpen.preimage continuous_subtype_val) ?_ ?_
      ((h c).of_homeomorph (subsetHomeomorph hU))
      (ih.of_homeomorph (subsetHomeomorph hV))
    · exact eq_univ_of_forall fun x ↦ x.2
    · refine ((disjoint_singleton_left.2 ?_).preimage _).preimage _
      simpa using hc

end Spaces

/-- Equivalent bordisms have the same components, ends and genera. -/
theorem exists_equiv_of_isEquivalent {W' : Bordism X Y} (h : W.IsEquivalent W') :
    ∃ e : ConnectedComponents W.carrier ≃ ConnectedComponents W'.carrier,
      (∀ s, e (W.inComponent s) = W'.inComponent s) ∧
      (∀ s, e (W.outComponent s) = W'.outComponent s) ∧
      ∀ g, W.IsComponentGenus g → W'.IsComponentGenus (g ∘ e.symm) := by
  obtain ⟨Φ, -, hi, ho⟩ := h
  let e := TQFT.Labelling.componentsEquiv Φ.toHomeomorph
  have hin : ∀ s, e (W.inComponent s) = W'.inComponent s := fun s ↦ by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
    exact congrArg ConnectedComponents.mk (hi x).eq_of_nhds
  have hout : ∀ s, e (W.outComponent s) = W'.outComponent s := fun s ↦ by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe s
    exact congrArg ConnectedComponents.mk (ho y).eq_of_nhds
  refine ⟨e, hin, hout, fun g hg c ↦ ?_⟩
  obtain ⟨c, rfl⟩ := e.surjective c
  have hset : Φ.toHomeomorph ⁻¹' (ConnectedComponents.mk ⁻¹' {e c}) =
      (ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) :=
    Set.ext fun w ↦ e.injective.eq_iff (a := ConnectedComponents.mk w) (b := c)
  simp only [comp_apply, Equiv.symm_apply_apply, ← hin, ← hout, e.injective.eq_iff]
  exact ((hg c).of_homeomorph (Homeomorph.setCongr hset.symm)).of_homeomorph
    (preimageHomeomorph Φ.toHomeomorph _)

/-- A connected bordism with the Euler characteristic of genus zero has genus zero. -/
theorem isComponentGenus_zero [ConnectedSpace W.carrier]
    (h : HasEulerChar W.carrier
      (2 - (TQFT.componentCount X.carrier : ℤ) - TQFT.componentCount Y.carrier)) :
    W.IsComponentGenus 0 := fun c ↦ by
  have hsub : Subsingleton (ConnectedComponents W.carrier) :=
    ⟨fun a b ↦ by
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
      exact ConnectedComponents.coe_eq_coe'.2
        (PreconnectedSpace.isPreconnected_univ.subset_connectedComponent (mem_univ b) (mem_univ a))⟩
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun s ↦ hsub.elim _ _),
    Nat.card_congr (Equiv.subtypeUnivEquiv fun s ↦ hsub.elim _ _),
    show (ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) = univ from
      eq_univ_of_forall fun _ ↦ hsub.elim _ _]
  simpa using h.of_homeomorph (Homeomorph.Set.univ W.carrier).symm

/-- The components of a cylinder are those of either end, with genus zero. -/
theorem exists_equiv_cylinder (φ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ) :
    ∃ e : ConnectedComponents X.carrier ≃ ConnectedComponents (cylinder φ hφ).carrier,
      (∀ s, (cylinder φ hφ).inComponent s = e s) ∧
      (∀ s, (cylinder φ hφ).outComponent s =
        e ((TQFT.Labelling.componentsEquiv φ.toHomeomorph).symm s)) ∧
      (cylinder φ hφ).IsComponentGenus 0 := by
  let C := cylinder φ hφ
  let p : C(C.carrier, X.carrier) := ⟨Prod.fst, continuous_fst⟩
  have hin : ∀ x, C.inCollar (x, 0) = (x, (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)) :=
    fun x ↦ Manifold.cylinderCollarBot_zero x
  have hline : ∀ x (r r' : Icc (0 : ℝ) 1),
      ConnectedComponents.mk (α := C.carrier) (x, r) = ConnectedComponents.mk (x, r') :=
    fun x r r' ↦ ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_range (f := fun r : Icc (0 : ℝ) 1 ↦ ((x, r) : X.carrier × Icc (0 : ℝ) 1))
        (by fun_prop)).subset_connectedComponent ⟨r', rfl⟩ ⟨r, rfl⟩)
  let e : ConnectedComponents X.carrier ≃ ConnectedComponents C.carrier :=
    { toFun := C.inComponent
      invFun := p.continuous.connectedComponentsMap
      left_inv := fun c ↦ by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        exact congrArg ConnectedComponents.mk (congrArg Prod.fst (hin x))
      right_inv := fun c ↦ by
        obtain ⟨⟨x, r⟩, rfl⟩ := ConnectedComponents.surjective_coe c
        exact (congrArg ConnectedComponents.mk (hin x)).trans (hline x _ r) }
  have hout : ∀ s, C.outComponent s = e ((TQFT.Labelling.componentsEquiv φ.toHomeomorph).symm s) :=
    fun s ↦ by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe s
      refine Eq.trans ?_ ((congrArg ConnectedComponents.mk (hin (φ.symm y))).trans
        (hline (φ.symm y) _ ⟨1, right_mem_Icc.2 zero_le_one⟩)).symm
      exact congrArg ConnectedComponents.mk (Manifold.cylinderCollarTop_zero (φ.symm y))
  refine ⟨e, fun _ ↦ rfl, hout, fun c ↦ ?_⟩
  have h₁ : Nat.card {s // C.inComponent s = c} = 1 :=
    Nat.card_eq_one_iff_exists.2 ⟨⟨e.symm c, e.apply_symm_apply c⟩, fun s ↦
      Subtype.ext (e.injective (s.2.trans (e.apply_symm_apply c).symm))⟩
  have h₂ : Nat.card {s // C.outComponent s = c} = 1 :=
    Nat.card_eq_one_iff_exists.2 ⟨⟨TQFT.Labelling.componentsEquiv φ.toHomeomorph (e.symm c),
      by simp [hout]⟩, fun s ↦ Subtype.ext (by
        have := s.2
        rw [hout, ← Equiv.eq_symm_apply, Equiv.symm_apply_eq] at this
        exact this)⟩
  have h0 : HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {c} : Set C.carrier) 0 :=
    TQFT.hasEulerChar_cylinder_clopen (isClopen_components (M := C.carrier) {c})
  rw [h₁, h₂]
  simpa using h0

/-- The two discs and the two pairs of pants are connected of genus zero. -/
theorem isComponentGenus_models :
    TQFT.discTo.IsComponentGenus 0 ∧ TQFT.discFrom.IsComponentGenus 0 ∧
      TQFT.pantsMul.IsComponentGenus 0 ∧ TQFT.pantsComul.IsComponentGenus 0 := by
  have : ConnectedSpace Manifold.CollaredDisc :=
    isConnected_iff_connectedSpace.1 (show IsConnected {z : ℂ | ‖z‖ ≤ 1} by
      rw [show {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 by ext; simp]
      exact (convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)
  have hP := Manifold.PantsDomain.connectedSpace_surface
  have : ConnectedSpace TQFT.discTo.carrier := this
  have : ConnectedSpace TQFT.discFrom.carrier := this
  have : ConnectedSpace TQFT.pantsMul.carrier := hP
  have : ConnectedSpace TQFT.pantsComul.carrier := hP
  refine ⟨isComponentGenus_zero _ ?_, isComponentGenus_zero _ ?_, isComponentGenus_zero _ ?_,
    isComponentGenus_zero _ ?_⟩ <;> rw [TQFT.componentCount_circle] <;>
    first | rw [TQFT.componentCount_empty] | rw [TQFT.componentCount_circle_disjointUnion_circle]
  exacts [TQFT.hasEulerChar_disc, TQFT.hasEulerChar_disc, TQFT.hasEulerChar_pantsMul,
    TQFT.hasEulerChar_pantsComul]

/-- The components of a disjoint union are those of the two parts, with their ends and genera. -/
theorem exists_equiv_sum (W' : Bordism X' Y') :
    ∃ e : ConnectedComponents (W.sum W').carrier ≃
        ConnectedComponents W.carrier ⊕ ConnectedComponents W'.carrier,
      (∀ s, e ((W.sum W').inComponent s) = Sum.map W.inComponent W'.inComponent
        (TQFT.Labelling.sumComponentsEquiv X.carrier X'.carrier s)) ∧
      (∀ s, e ((W.sum W').outComponent s) = Sum.map W.outComponent W'.outComponent
        (TQFT.Labelling.sumComponentsEquiv Y.carrier Y'.carrier s)) ∧
      ∀ g g', W.IsComponentGenus g → W'.IsComponentGenus g' →
        (W.sum W').IsComponentGenus (Sum.elim g g' ∘ e) := by
  let e : ConnectedComponents (W.sum W').carrier ≃
      ConnectedComponents W.carrier ⊕ ConnectedComponents W'.carrier :=
    TQFT.Labelling.sumComponentsEquiv W.carrier W'.carrier
  let eX := TQFT.Labelling.sumComponentsEquiv X.carrier X'.carrier
  let eY := TQFT.Labelling.sumComponentsEquiv Y.carrier Y'.carrier
  have hmk : ∀ w, e (ConnectedComponents.mk w) =
      Sum.map ConnectedComponents.mk ConnectedComponents.mk w := fun w ↦
    Continuous.connectedComponentsLift_apply_coe
      (ConnectedComponents.continuous_coe.sumMap ConnectedComponents.continuous_coe) w
  have hin : ∀ s, e ((W.sum W').inComponent s) = Sum.map W.inComponent W'.inComponent (eX s) :=
    fun s ↦ by
      obtain ⟨x | x, rfl⟩ := ConnectedComponents.surjective_coe s <;> exact hmk _
  have hout : ∀ s, e ((W.sum W').outComponent s) = Sum.map W.outComponent W'.outComponent (eY s) :=
    fun s ↦ by
      obtain ⟨x | x, rfl⟩ := ConnectedComponents.surjective_coe s <;> exact hmk _
  refine ⟨e, hin, hout, fun g g' hg hg' c ↦ ?_⟩
  have hcl : ∀ {A B : Type} (u : A → ConnectedComponents W.carrier)
      (v : B → ConnectedComponents W'.carrier) (z : _ ⊕ _),
      Nat.card {s : A ⊕ B // Sum.map u v s = z} = z.elim (fun a ↦ Nat.card {s // u s = a})
        fun b ↦ Nat.card {s // v s = b} := by
    intro A B u v z
    rcases z with z | z
    · refine (Nat.card_eq_of_bijective
        (fun a : {a // u a = z} ↦ (⟨.inl a.1, congrArg Sum.inl a.2⟩ :
          {s : A ⊕ B // Sum.map u v s = Sum.inl z}))
        ⟨fun a a' h ↦ Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), ?_⟩).symm
      rintro ⟨a | b, h⟩
      exacts [⟨⟨a, Sum.inl_injective h⟩, rfl⟩, absurd h Sum.inr_ne_inl]
    · refine (Nat.card_eq_of_bijective
        (fun b : {b // v b = z} ↦ (⟨.inr b.1, congrArg Sum.inr b.2⟩ :
          {s : A ⊕ B // Sum.map u v s = Sum.inr z}))
        ⟨fun a a' h ↦ Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)), ?_⟩).symm
      rintro ⟨a | b, h⟩
      exacts [absurd h Sum.inl_ne_inr, ⟨⟨b, Sum.inr_injective h⟩, rfl⟩]
  obtain ⟨c, rfl⟩ := e.symm.surjective c
  have hset : (ConnectedComponents.mk ⁻¹' {e.symm c} : Set (W.carrier ⊕ W'.carrier)) =
      Sum.map ConnectedComponents.mk ConnectedComponents.mk ⁻¹' {c} := Set.ext fun w ↦ by
    simp only [mem_preimage, mem_singleton_iff]
    exact e.eq_symm_apply.trans (hmk w ▸ Iff.rfl)
  rw [Nat.card_congr
      (Equiv.subtypeEquiv eX (q := fun s ↦ Sum.map W.inComponent W'.inComponent s = c)
      fun s ↦ by rw [← hin, Equiv.eq_symm_apply]),
    Nat.card_congr
        (Equiv.subtypeEquiv eY (q := fun s ↦ Sum.map W.outComponent W'.outComponent s = c)
      fun s ↦ by rw [← hout, Equiv.eq_symm_apply]),
    hcl, hcl]
  refine HasEulerChar.of_homeomorph ?_
    ((sumSetHomeomorph _).trans (Homeomorph.setCongr hset.symm))
  rcases c with c | c <;> simp only [comp_apply, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
  · have hi : Sum.inl ⁻¹' (Sum.map ConnectedComponents.mk ConnectedComponents.mk ⁻¹'
        {(Sum.inl c : ConnectedComponents W.carrier ⊕ ConnectedComponents W'.carrier)}) =
        (ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) := by ext; simp
    have : IsEmpty ↥(Sum.inr ⁻¹' (Sum.map ConnectedComponents.mk ConnectedComponents.mk ⁻¹'
        {(Sum.inl c : ConnectedComponents W.carrier ⊕ ConnectedComponents W'.carrier)})) :=
      (isEmpty_subtype _).2 fun _ h ↦ Sum.inr_ne_inl h
    simpa using ((hg c).of_homeomorph (Homeomorph.setCongr hi.symm)).sum hasEulerChar_of_isEmpty
  · have hi : Sum.inr ⁻¹' (Sum.map ConnectedComponents.mk ConnectedComponents.mk ⁻¹'
        {(Sum.inr c : ConnectedComponents W.carrier ⊕ ConnectedComponents W'.carrier)}) =
        (ConnectedComponents.mk ⁻¹' {c} : Set W'.carrier) := by ext; simp
    have : IsEmpty ↥(Sum.inl ⁻¹' (Sum.map ConnectedComponents.mk ConnectedComponents.mk ⁻¹'
        {(Sum.inr c : ConnectedComponents W.carrier ⊕ ConnectedComponents W'.carrier)})) :=
      (isEmpty_subtype _).2 fun _ h ↦ Sum.inl_ne_inr h
    simpa using hasEulerChar_of_isEmpty.sum ((hg' c).of_homeomorph (Homeomorph.setCongr hi.symm))

/-! ### Gluing -/

/-- The component of a glued bordism that holds a component of one of the two parts. -/
def compComponent (V : Bordism Y Z) :
    ConnectedComponents W.carrier ⊕ ConnectedComponents V.carrier →
      ConnectedComponents (W.comp V).carrier :=
  Sum.elim (W.gluing V).continuous_inl.connectedComponentsMap
    (W.gluing V).continuous_inr.connectedComponentsMap

/-- Two components joined by a middle circle lie in one component of the glued bordism. -/
theorem compComponent_outComponent (V : Bordism Y Z) (s : ConnectedComponents Y.carrier) :
    W.compComponent V (.inl (W.outComponent s)) = W.compComponent V (.inr (V.inComponent s)) := by
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe s
  exact congrArg ConnectedComponents.mk ((W.gluing V).inl_eq_inr_iff.2 ⟨y, rfl, rfl⟩)

/-- Every component of a glued bordism holds a component of one of the parts. -/
theorem compComponent_surjective (V : Bordism Y Z) : Surjective (W.compComponent V) := fun c ↦ by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  rcases (W.gluing V).exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩
  exacts [⟨.inl w, rfl⟩, ⟨.inr w, rfl⟩]

/-- The points of a glued bordism in components of the parts with a property. -/
def componentsSet (V : Bordism Y Z)
    (S : ConnectedComponents W.carrier ⊕ ConnectedComponents V.carrier → Prop) :
    Set (W.gluing V).Space :=
  (W.gluing V).inl '' (ConnectedComponents.mk ⁻¹' {c | S (.inl c)}) ∪
    (W.gluing V).inr '' (ConnectedComponents.mk ⁻¹' {c | S (.inr c)})

/-- These points form a closed set. -/
theorem isClosed_componentsSet (V : Bordism Y Z)
    (S : ConnectedComponents W.carrier ⊕ ConnectedComponents V.carrier → Prop) :
    IsClosed (W.componentsSet V S) :=
  have : T2Space (W.gluing V).Space := inferInstanceAs (T2Space (W.comp V).carrier)
  (((isClopen_components _).isClosed.isCompact.image (W.gluing V).continuous_inl).isClosed).union
    (((isClopen_components _).isClosed.isCompact.image (W.gluing V).continuous_inr).isClosed)

/-- A property which agrees across the middle circles is that of a point. -/
theorem mem_componentsSet_iff (V : Bordism Y Z)
    {S : ConnectedComponents W.carrier ⊕ ConnectedComponents V.carrier → Prop}
    (hS : ∀ s, S (.inl (W.outComponent s)) ↔ S (.inr (V.inComponent s))) :
    (∀ w : W.carrier, (W.gluing V).inl w ∈ W.componentsSet V S ↔
      S (.inl (ConnectedComponents.mk w))) ∧
    ∀ v : V.carrier, (W.gluing V).inr v ∈ W.componentsSet V S ↔
      S (.inr (ConnectedComponents.mk v)) := by
  have hcompat : ∀ w v, (W.gluing V).inl w = (W.gluing V).inr v →
      (S (.inl (ConnectedComponents.mk w)) ↔ S (.inr (ConnectedComponents.mk v))) := fun w v h ↦ by
    obtain ⟨y, rfl, rfl⟩ := (W.gluing V).inl_eq_inr_iff.1 h
    exact hS (ConnectedComponents.mk y)
  refine ⟨fun w ↦ ⟨?_, fun h ↦ .inl ⟨w, h, rfl⟩⟩, fun v ↦ ⟨?_, fun h ↦ .inr ⟨v, h, rfl⟩⟩⟩
  · rintro (⟨w', h, he⟩ | ⟨v, h, he⟩)
    · exact (W.gluing V).inl_injective he ▸ h
    · exact (hcompat w v he.symm).2 h
  · rintro (⟨w, h, he⟩ | ⟨v', h, he⟩)
    · exact (hcompat w v he).1 h
    · exact (W.gluing V).inr_injective he ▸ h

/-- Components of the parts in one component of the glued bordism are chained by middle circles. -/
theorem compComponent_minimal (V : Bordism Y Z)
    (S : ConnectedComponents W.carrier ⊕ ConnectedComponents V.carrier → Prop)
    (hS : ∀ s, S (.inl (W.outComponent s)) ↔ S (.inr (V.inComponent s))) ⦃z z'⦄
    (hzz : W.compComponent V z = W.compComponent V z') (hz : S z) : S z' := by
  obtain ⟨hl, hr⟩ := W.mem_componentsSet_iff V hS
  obtain ⟨hl', hr'⟩ := W.mem_componentsSet_iff V (S := fun z ↦ ¬ S z) fun s ↦ not_congr (hS s)
  have hclopen : IsClopen (W.componentsSet V S) := by
    refine ⟨W.isClosed_componentsSet V S, ?_⟩
    rw [show W.componentsSet V S = (W.componentsSet V fun z ↦ ¬ S z)ᶜ from Set.ext fun p ↦ ?_]
    · exact (W.isClosed_componentsSet V _).isOpen_compl
    rcases (W.gluing V).exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · rw [mem_compl_iff, hl', hl, not_not]
    · rw [mem_compl_iff, hr', hr, not_not]
  have hiff : ∀ z, ∃ p, W.compComponent V z = ConnectedComponents.mk p ∧
      (p ∈ W.componentsSet V S ↔ S z) := fun z ↦ by
    rcases z with z | z <;> obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe z
    exacts [⟨_, rfl, hl w⟩, ⟨_, rfl, hr w⟩]
  obtain ⟨p, hp, hpS⟩ := hiff z
  obtain ⟨p', hp', hpS'⟩ := hiff z'
  exact hpS'.1 (hclopen.connectedComponent_subset (hpS.2 hz)
    (ConnectedComponents.coe_eq_coe'.1 ((hp.symm.trans hzz).trans hp').symm))

/-- The incoming ends of a glued bordism. -/
theorem inComponent_comp (V : Bordism Y Z) (s : ConnectedComponents X.carrier) :
    (W.comp V).inComponent s = W.compComponent V (.inl (W.inComponent s)) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
  rfl

/-- The outgoing ends of a glued bordism. -/
theorem outComponent_comp (V : Bordism Y Z) (s : ConnectedComponents Z.carrier) :
    (W.comp V).outComponent s = W.compComponent V (.inr (V.outComponent s)) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
  rfl

/-- Counting a fibre of a composite by the fibres of the inner map. -/
theorem card_fibre_comp {A B R : Type*} [Fintype A] [Fintype B] [DecidableEq R] (u : A → B)
    (f : B → R) (r : R) :
    Nat.card {s // f (u s) = r} = ∑ b with f b = r, Nat.card {s // u s = b} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := u) (t := Finset.univ.filter fun b ↦ f b = r)
    fun s hs ↦ by simpa using hs]
  refine Finset.sum_congr rfl fun b hb ↦ congrArg Finset.card ?_
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact ⟨And.right, fun h ↦ ⟨h ▸ hb, h⟩⟩

/-- The genus of a component of a glued bordism: the sum of the genera plus the number of the
middle circles, less that of the components, plus one. -/
theorem exists_isComponentGenus_comp (V : Bordism Y Z) [Fintype (ConnectedComponents Y.carrier)]
    [Fintype (ConnectedComponents W.carrier)] [Fintype (ConnectedComponents V.carrier)]
    [DecidableEq (ConnectedComponents (W.comp V).carrier)]
    {g₁ : ConnectedComponents W.carrier → ℕ} {g₂ : ConnectedComponents V.carrier → ℕ}
    (hg₁ : W.IsComponentGenus g₁) (hg₂ : V.IsComponentGenus g₂) :
    ∃ G : ConnectedComponents (W.comp V).carrier → ℕ,
      (∀ r, G r + (Finset.univ.filter fun z ↦ W.compComponent V z = r).card =
        (∑ z with W.compComponent V z = r, Sum.elim g₁ g₂ z) +
          (Finset.univ.filter fun s ↦
            W.compComponent V (.inl (W.outComponent s)) = r).card + 1) ∧
      (W.comp V).IsComponentGenus G := by
  classical
  have := Fintype.ofFinite (ConnectedComponents (W.comp V).carrier)
  obtain ⟨n, hn, -⟩ := TQFT.StateSum.exists_sum_prod_counit_eq (k := ℤ) (A := ℤ)
    (ε := LinearMap.id) (I := Unit) (a := fun _ ↦ 1) (b := fun _ ↦ 1) (by simp)
    (α := fun s ↦ Sum.inl (W.outComponent s)) (β := fun s ↦ Sum.inr (V.inComponent s))
    (W.compComponent_surjective V) (W.compComponent_outComponent V) (W.compComponent_minimal V)
    (fun _ ↦ 1)
  refine ⟨fun r ↦ (∑ z with W.compComponent V z = r, Sum.elim g₁ g₂ z) + n r,
    fun r ↦ by have := hn r; dsimp only; omega, fun r ↦ ?_⟩
  have := Fintype.ofFinite (ConnectedComponents X.carrier)
  have := Fintype.ofFinite (ConnectedComponents Z.carrier)
  let fl : ConnectedComponents W.carrier → ConnectedComponents (W.comp V).carrier :=
    fun z ↦ W.compComponent V (.inl z)
  let fr : ConnectedComponents V.carrier → ConnectedComponents (W.comp V).carrier :=
    fun z ↦ W.compComponent V (.inr z)
  have h₁ := hasEulerChar_components hg₁ (Finset.univ.filter fun z ↦ fl z = r)
  have h₂ := hasEulerChar_components hg₂ (Finset.univ.filter fun z ↦ fr z = r)
  rw [Finset.coe_filter_univ] at h₁ h₂
  have h := TQFT.hasEulerChar_comp_clopen W V (S := ConnectedComponents.mk ⁻¹' {r})
    (isClopen_components (M := (W.comp V).carrier) _) h₁ h₂
  have hX : Nat.card {s // (W.comp V).inComponent s = r} =
      ∑ z with fl z = r, Nat.card {s // W.inComponent s = z} := by
    rw [← card_fibre_comp W.inComponent fl r]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun s ↦ by rw [W.inComponent_comp])
  have hZ : Nat.card {s // (W.comp V).outComponent s = r} =
      ∑ z with fr z = r, Nat.card {s // V.outComponent s = z} := by
    rw [← card_fibre_comp V.outComponent fr r]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun s ↦ by rw [W.outComponent_comp])
  have hm : (Finset.univ.filter fun s ↦ W.compComponent V (.inl (W.outComponent s)) = r).card =
      ∑ z with fl z = r, Nat.card {s // W.outComponent s = z} := by
    rw [← card_fibre_comp W.outComponent fl r, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hm' : (Finset.univ.filter fun s ↦ W.compComponent V (.inl (W.outComponent s)) = r).card =
      ∑ z with fr z = r, Nat.card {s // V.inComponent s = z} := by
    rw [← card_fibre_comp V.inComponent fr r, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [W.compComponent_outComponent, fr]
  have hF : (Finset.univ.filter fun z ↦ W.compComponent V z = r).card =
      (Finset.univ.filter fun z ↦ fl z = r).card + (Finset.univ.filter fun z ↦ fr z = r).card := by
    rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]
  have hG : (∑ z with W.compComponent V z = r, Sum.elim g₁ g₂ z) =
      (∑ z with fl z = r, g₁ z) + ∑ z with fr z = r, g₂ z := by
    simp [Finset.sum_filter, Fintype.sum_sum_type, fl, fr]
  have hnr := hn r
  refine (congrArg (HasEulerChar _) ?_).mp h
  beta_reduce
  rw [hX, hZ, hG]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have key := congrArg (fun m : ℕ ↦ (m : ℤ)) hnr
  have k₁ := congrArg (fun m : ℕ ↦ (m : ℤ)) hm
  have k₂ := congrArg (fun m : ℕ ↦ (m : ℤ)) hm'
  have k₃ := congrArg (fun m : ℕ ↦ (m : ℤ)) hF
  push_cast at key k₁ k₂ k₃ ⊢
  linear_combination 2 * key + k₁ + k₂ - 2 * k₃

end Canon.Bordism

end
